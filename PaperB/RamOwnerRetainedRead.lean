module

public import PaperB.RamOwnerRetainedView

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace PaperB.StaticLookup.RamOwnerRetention

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamLadder (atCell)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Fits eval Image)
open WordOps (add_no_wrap ltb_eq_true)
open RamForestProgram.Sweep (sub_val_exact)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
private abbrev lookupLayout (inFit : inputCap ≤ 2^bits) (workFit : workCap ≤ 2^bits) :
    RamProgram.Layout bits := ⟨16,inputCap,workCap,inFit,workFit⟩

local notation "M" => lookupLayout hi hw

/-- Address, descriptor cursor, descriptor end and payload cursor are in
registers zero through three. Register eight receives the physical address
or zero on a miss. The descriptor and payload cursors advance together. -/
def scanRetained : Phase M :=
  Phase.ofLast (#[.branchLt 1 2 1 12, .loadData 5 1, .add 6 1 4, .loadData 6 6,
    .branchLt 0 5 9 5, .sub 7 0 5, .branchLt 7 6 7 9,
    .add 8 3 7, .goto 13, .add 1 1 9, .add 3 3 6, .goto 0,
    .sub 8 0 0, .halt] : Program M)
    13 rfl rfl rfl

private def Keeps (s t : State M) : Prop :=
  (∀ r, r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 9 ∨ 10 ≤ (r : Fin 16).val → reg t r = reg s r) ∧
    t.data = s.data

private theorem Keeps.trans {s u t : State M} (first : Keeps s u) (last : Keeps u t) : Keeps s t :=
  ⟨fun r hr => (last.1 r hr).trans (first.1 r hr), last.2.trans first.2⟩

private theorem keeps_step {s t : State M} {dst : Fin 16}
    (saved : dst ≠ 0 ∧ dst ≠ 2 ∧ dst ≠ 4 ∧ dst ≠ 9 ∧ dst.val < 10)
    (regs : ∀ r, r ≠ dst → reg t r = reg s r) (mem : t.data = s.data) :
    Keeps s t := by
  refine ⟨fun r hr => regs r ?_, mem⟩
  rintro rfl
  rcases hr with eq | eq | eq | eq | high
  · exact saved.1 eq
  · exact saved.2.1 eq
  · exact saved.2.2.1 eq
  · exact saved.2.2.2.1 eq
  · exact Nat.not_le_of_lt saved.2.2.2.2 high

private theorem branchTrue {code : Program M} {input : Input M} {s : State M}
    {x y : Fin 16} {onTrue onFalse : Nat}
    (fetch : code[s.pc]? = some (.branchLt x y onTrue onFalse))
    (h : (reg s x).val < (reg s y).val) (fit : onTrue < code.size) :
    step code input s = some (.next { s with pc := onTrue }) := by
  have ok := (ltb_eq_true (reg s x) (reg s y)).mpr h
  simpa only [ok, ite_true] using
    step_branchLt_at (input := input) fetch (by simpa only [ok, ite_true] using fit)

private theorem branchFalse {code : Program M} {input : Input M} {s : State M}
    {x y : Fin 16} {onTrue onFalse : Nat}
    (fetch : code[s.pc]? = some (.branchLt x y onTrue onFalse))
    (h : (reg s y).val ≤ (reg s x).val) (fit : onFalse < code.size) :
    step code input s = some (.next { s with pc := onFalse }) := by
  have ok : WordOps.ltb (reg s x) (reg s y) = false := by
    cases eq : WordOps.ltb (reg s x) (reg s y)
    · rfl
    · exact (Nat.not_lt_of_ge h ((ltb_eq_true ..).1 eq)).elim
  simpa only [ok, Bool.false_eq_true, ite_false] using
    step_branchLt_at (input := input) fetch (by simpa only [ok, Bool.false_eq_true, ite_false] using fit)

private theorem cell_word {data : Array (Word bits)} {a v : Nat} (h : atCell data a v) :
    ∃ w, data[a]? = some w ∧ w.val = v := by
  unfold atCell at h
  cases f : data[a]? with
  | none => simp [f] at h
  | some w => exact ⟨w, rfl, by simpa [f] using h⟩

private def afterHead (s : State M) (table base : Nat) (a : Span) : Prop :=
  (reg s (1 : Fin 16)).val = table ∧ (reg s (3 : Fin 16)).val = base ∧
    (reg s (5 : Fin 16)).val = a.start ∧ (reg s (6 : Fin 16)).val = a.words

private theorem readHead (input : Input M) (s : State M)
    (pc : s.pc = 0) {table base : Nat} (cursor : (reg s (1 : Fin 16)).val = table)
    (payload : (reg s (3 : Fin 16)).val = base) (one : (reg s (4 : Fin 16)).val = 1)
    (before : (reg s (1 : Fin 16)).val < (reg s (2 : Fin 16)).val) (fits : table+2 ≤ workCap)
    (a : Span) (atStart : atCell s.data table a.start) (atLen : atCell s.data (table+1) a.words) :
    ∃ t, Steps (scanRetained (hi := hi) (hw := hw)).code input 4 s t ∧ t.pc = 4 ∧
      afterHead t table base a ∧ Keeps s t := by
  let P := scanRetained (hi := hi) (hw := hw)
  let u : State M := { s with pc := 1 }
  have enter : step P.code input s = some (.next u) :=
    branchTrue (by rw [pc] <;> rfl) before (by exact of_decide_eq_true rfl)
  obtain ⟨start, ds, startVal⟩ := cell_word atStart
  obtain ⟨count, dc, countVal⟩ := cell_word atLen
  have fetchStart : P.code[u.pc]? = some (.loadData 5 1) := rfl
  obtain ⟨v, stepStart, pcV, startV, keepV, dataV⟩ :=
    step_loadData_at (input := input) fetchStart (by change s.data[(reg s (1 : Fin 16)).val]? = _; rwa [cursor])
      (by exact of_decide_eq_true rfl)
  have pcV' : v.pc = 2 := pcV
  obtain ⟨w, stepPointer, pcW, addrW, keepW, dataW⟩ :=
    step_add_at (input := input) (s := v) (code := P.code)
      (dst := 6) (lhs := 1) (rhs := 4) (by rw [pcV'] <;> rfl) (by rw [pcV'] <;> exact of_decide_eq_true rfl)
  have pcW' : w.pc = 3 := by rw [pcW, pcV'] <;> decide
  have lenAddr : (reg w 6).val = table+1 := by
    rw [addrW, keepV 1 (by exact of_decide_eq_true rfl), keepV 4 (by exact of_decide_eq_true rfl)]
    rw [add_no_wrap]
    · change (reg s (1 : Fin 16)).val + (reg s (4 : Fin 16)).val = _
      rw [cursor, one]
    · change (reg s (1 : Fin 16)).val + (reg s (4 : Fin 16)).val < _
      rw [cursor, one]
      exact Nat.lt_of_lt_of_le (by omega : table+1 < workCap) hw
  obtain ⟨t, stepLen, pcT, lenT, keepT, dataT⟩ :=
    step_loadData_at (input := input) (s := w) (code := P.code) (dst := 6) (addr := 6)
      (by rw [pcW'] <;> rfl) (by rw [lenAddr,dataW,dataV]; exact dc) (by rw [pcW'] <;> exact of_decide_eq_true rfl)
  have across (r : Fin 16) (notStart : r ≠ 5) (notLen : r ≠ 6) :
      reg t r = reg s r := by
    rw [keepT r notLen, keepW r notLen, keepV r notStart]
    rfl
  refine ⟨t, .cons enter (.cons stepStart (.cons stepPointer (.cons stepLen (.zero _)))),
    by rw [pcT, pcW'] <;> decide, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [across 1 (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl), cursor]
  · rw [across 3 (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl), payload]
  · rw [keepT 5 (by exact of_decide_eq_true rfl), keepW 5 (by exact of_decide_eq_true rfl), startV, startVal]
  · rw [lenT, countVal]
  · exact ((keeps_step (by exact of_decide_eq_true rfl) keepV dataV).trans
      (keeps_step (by exact of_decide_eq_true rfl) keepW dataW)).trans (keeps_step (by exact of_decide_eq_true rfl) keepT dataT)


private theorem visitHead (input : Input M) (s : State M)
    (pc : s.pc = 4) {table base address : Nat} {a : Span}
    (query : (reg s (0 : Fin 16)).val = address) (fields : afterHead s table base a)
    (room : base+a.words ≤ workCap) :
    ∃ t steps, steps ≤ 5 ∧ Steps (scanRetained (hi := hi) (hw := hw)).code input steps s t ∧
      Keeps s t ∧ (if a.start ≤ address ∧ address < a.start+a.words
        then t.pc = 13 ∧ (reg t (8 : Fin 16)).val = base+(address-a.start)
        else t.pc = 9 ∧ afterHead t table base a ∧ steps ≤ 3) := by
  let P := scanRetained (hi := hi) (hw := hw)
  have fetch : P.code[s.pc]? = some (.branchLt 0 5 9 5) := by rw [pc] <;> rfl
  by_cases low : address < a.start
  · let t : State M := { s with pc := 9 }
    have go : step P.code input s = some (.next t) :=
      branchTrue fetch (by rw [query, fields.2.2.1]; exact low) (by exact of_decide_eq_true rfl)
    exact ⟨t,1,by exact of_decide_eq_true rfl,.cons go (.zero t),⟨fun _ _ => rfl,rfl⟩,
      by rw [ite_eq_right (by omega)]; exact ⟨rfl,fields,by exact of_decide_eq_true rfl⟩⟩
  · let u : State M := { s with pc := 5 }
    have go : step P.code input s = some (.next u) :=
      branchFalse fetch (by rw [query,fields.2.2.1]; omega) (by exact of_decide_eq_true rfl)
    obtain ⟨v, diff, pcV, subV, keepV, dv⟩ :=
      step_sub_at (input := input) (code := P.code) (s := u) (dst := 7) (lhs := 0) (rhs := 5) rfl (by exact of_decide_eq_true rfl)
    have pcV' : v.pc = 6 := pcV
    have sameV : Keeps s v := keeps_step (by exact of_decide_eq_true rfl) keepV dv
    have offset : (reg v (7 : Fin 16)).val = address-a.start := by
      rw [subV, sub_val_exact (by change (reg s (5 : Fin 16)).val ≤ (reg s (0 : Fin 16)).val; rw [query,fields.2.2.1]; omega)]
      change (reg s (0 : Fin 16)).val - (reg s (5 : Fin 16)).val = _
      rw [query,fields.2.2.1]
    have rowV : afterHead v table base a :=
      ⟨(congrArg Fin.val (keepV 1 (by exact of_decide_eq_true rfl))).trans fields.1,
        (congrArg Fin.val (keepV 3 (by exact of_decide_eq_true rfl))).trans fields.2.1,
        (congrArg Fin.val (keepV 5 (by exact of_decide_eq_true rfl))).trans fields.2.2.1,
        (congrArg Fin.val (keepV 6 (by exact of_decide_eq_true rfl))).trans fields.2.2.2⟩
    have choose : P.code[v.pc]? = some (.branchLt 7 6 7 9) := by rw [pcV'] <;> rfl
    by_cases high : address < a.start+a.words
    · let w : State M := { v with pc := 7 }
      have inside : step P.code input v = some (.next w) :=
        branchTrue choose (by rw [offset, rowV.2.2.2]; omega) (by exact of_decide_eq_true rfl)
      obtain ⟨out, advance, outPC, outReg, outKeep, outData⟩ :=
        step_add_at (input := input) (code := P.code) (s := w) (dst := 8) (lhs := 3) (rhs := 7) rfl (by exact of_decide_eq_true rfl)
      let t : State M := { out with pc := 13 }
      have done : step P.code input out = some (.next t) :=
        step_goto_at (by rw [show out.pc = 8 from outPC] <;> rfl) (by exact of_decide_eq_true rfl)
      have correct : (reg t (8 : Fin 16)).val = base+(address-a.start) := by
        change (reg out 8).val = _
        rw [outReg,add_no_wrap]
        · change (reg v (3 : Fin 16)).val+(reg v (7 : Fin 16)).val = _
          rw [rowV.2.1,offset]
        · change (reg v (3 : Fin 16)).val+(reg v (7 : Fin 16)).val < _
          rw [rowV.2.1,offset]
          exact Nat.lt_of_lt_of_le (by omega : base+(address-a.start) < workCap) hw
      refine ⟨t,5,by exact of_decide_eq_true rfl,.cons go (.cons diff (.cons inside (.cons advance (.cons done (.zero t))))),
        sameV.trans (keeps_step (by exact of_decide_eq_true rfl) outKeep outData), ?_⟩
      rw [ite_eq_left ⟨by omega,high⟩]
      exact ⟨rfl,correct⟩
    · let t : State M := { v with pc := 9 }
      have outside : step P.code input v = some (.next t) :=
        branchFalse choose (by rw [offset,rowV.2.2.2]; omega) (by exact of_decide_eq_true rfl)
      exact ⟨t,3,by exact of_decide_eq_true rfl,.cons go (.cons diff (.cons outside (.zero t))),sameV,
        by rw [ite_eq_right (by omega)]; exact ⟨rfl,rowV,by exact of_decide_eq_true rfl⟩⟩

private theorem advanceHead (input : Input M) (s : State M)
    (pc : s.pc = 9) {table base : Nat} {a : Span}
    (fields : afterHead s table base a) (two : (reg s (9 : Fin 16)).val = 2)
    (descRoom : table+2 < 2^bits) (payloadRoom : base+a.words < 2^bits) :
    ∃ t, Steps (scanRetained (hi := hi) (hw := hw)).code input 3 s t ∧ t.pc = 0 ∧
      Keeps s t ∧ (reg t (1 : Fin 16)).val = table+2 ∧ (reg t (3 : Fin 16)).val = base+a.words := by
  let P := scanRetained (hi := hi) (hw := hw)
  obtain ⟨v, stepTable, pcV, tableV, keepV, dv⟩ :=
    step_add_at (input := input) (code := P.code) (s := s) (dst := 1) (lhs := 1) (rhs := 9)
      (by rw [pc] <;> rfl) (by rw [pc] <;> exact of_decide_eq_true rfl)
  have pcV' : v.pc = 10 := by rw [pcV,pc] <;> decide
  obtain ⟨w, stepPayload, pcW, packW, keepW, dw⟩ :=
    step_add_at (input := input) (code := P.code) (s := v) (dst := 3) (lhs := 3) (rhs := 6)
      (by rw [pcV'] <;> rfl) (by rw [pcV'] <;> exact of_decide_eq_true rfl)
  have pcW' : w.pc = 11 := by rw [pcW,pcV'] <;> decide
  let t : State M := { w with pc := 0 }
  have back : step P.code input w = some (.next t) :=
    step_goto_at (by rw [pcW'] <;> rfl) (by exact of_decide_eq_true rfl)
  refine ⟨t,.cons stepTable (.cons stepPayload (.cons back (.zero t))),rfl,
    (keeps_step (by exact of_decide_eq_true rfl) keepV dv).trans (keeps_step (by exact of_decide_eq_true rfl) keepW dw),?_,?_⟩
  · change (reg w 1).val = _
    rw [keepW 1 (by exact of_decide_eq_true rfl),tableV, add_no_wrap]
    · rw [fields.1,two]
    · rwa [fields.1,two]
  · change (reg w 3).val = _
    rw [packW, add_no_wrap, keepV 3 (by exact of_decide_eq_true rfl),keepV 6 (by exact of_decide_eq_true rfl),fields.2.1,fields.2.2.2]
    rwa [keepV 3 (by exact of_decide_eq_true rfl),keepV 6 (by exact of_decide_eq_true rfl),fields.2.1,fields.2.2.2]


private theorem scanSteps (input : Input M) (s : State M) (rows : List Span)
    (pc : s.pc = 0) {address table base : Nat}
    (query : (reg s (0 : Fin 16)).val = address)
    (cursor : (reg s (1 : Fin 16)).val = table) (stop : (reg s (2 : Fin 16)).val = table+2*rows.length)
    (payload : (reg s (3 : Fin 16)).val = base)
    (one : (reg s (4 : Fin 16)).val = 1) (two : (reg s (9 : Fin 16)).val = 2)
    (descriptors : Descriptors s.data table rows)
    (tableFit : table+2*rows.length ≤ workCap) (payloadFit : base+payloadWords rows ≤ workCap)
    (word : workCap < 2^bits) :
    ∃ t steps, steps ≤ 10*rows.length+2 ∧
      Steps (scanRetained (hi := hi) (hw := hw)).code input steps s t ∧ t.pc = 13 ∧
      Keeps s t ∧ (reg t (8 : Fin 16)).val = (retainedAddress address rows base).getD 0 := by
  let P := scanRetained (hi := hi) (hw := hw)
  induction rows generalizing s table base with
  | nil =>
    let u : State M := {s with pc := 12}
    have stopScan : step P.code input s = some (.next u) :=
      branchFalse (by rw [pc] <;> rfl) (by rw [stop,cursor]; simp) (by exact of_decide_eq_true rfl)
    obtain ⟨t, zero, pcT, value, frame, dataT⟩ :=
      step_sub_at (code := P.code) (input := input) (s := u) (dst := 8) (lhs := 0) (rhs := 0)
        rfl (by exact of_decide_eq_true rfl)
    refine ⟨t,2,by exact of_decide_eq_true rfl,.cons stopScan (.cons zero (.zero t)),pcT, keeps_step (by exact of_decide_eq_true rfl) frame dataT,?_⟩
    rw [value,sub_val_exact (Nat.le_refl _)]
    exact Nat.sub_self _
  | cons row rest ih =>
    obtain ⟨atStart,atLength,tableTail⟩ := descriptors
    have descEnd : table+2 ≤ workCap := by simp only [List.length_cons] at tableFit; omega
    have dataEnd : base+row.words ≤ workCap := by unfold payloadWords at payloadFit; omega
    obtain ⟨h, headPath, headPC, fields, headKeep⟩ :=
      readHead input s pc cursor payload one (by rw [cursor,stop]; simp only [List.length_cons]; omega)
        descEnd row atStart atLength
    obtain ⟨u, k, visitBound, visitPath, visitKeep, outcome⟩ :=
      visitHead input h headPC (query := (congrArg Fin.val (headKeep.1 0 (by exact of_decide_eq_true rfl))).trans query)
        fields dataEnd
    have firstKeep := headKeep.trans visitKeep
    have frontPath := headPath.append visitPath
    by_cases inside : row.start ≤ address ∧ address < row.start+row.words
    · rw [ite_eq_left inside] at outcome
      exact ⟨u,4+k,by simp only [List.length_cons]; omega,frontPath,outcome.1,firstKeep,
        by simpa [retainedAddress,inside] using outcome.2⟩
    · rw [ite_eq_right inside] at outcome
      have missBound := outcome.2.2
      obtain ⟨v, movePath, reset, moveKeep, nextTable, nextBase⟩ :=
        advanceHead input u outcome.1 outcome.2.1
          ((congrArg Fin.val (firstKeep.1 9 (by exact of_decide_eq_true rfl))).trans two) (by omega) (by omega)
      have keep := firstKeep.trans moveKeep
      have same (r : Fin 16) (saved : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 9 ∨ 10 ≤ r.val) :
          (reg v r).val = (reg s r).val := congrArg Fin.val (keep.1 r saved)
      obtain ⟨t, suffix, suffixBound, trace, finished, suffixKeep, value⟩ :=
        ih v reset ((same 0 (by exact of_decide_eq_true rfl)).trans query) nextTable
          (by rw [same 2 (by exact of_decide_eq_true rfl),stop]; simp only [List.length_cons]; omega) nextBase
          ((same 4 (by exact of_decide_eq_true rfl)).trans one) ((same 9 (by exact of_decide_eq_true rfl)).trans two)
          (by rw [keep.2]; exact tableTail)
          (by simp only [List.length_cons] at tableFit; omega)
          (by unfold payloadWords at payloadFit; omega)
      refine ⟨t,(4+k)+3+suffix,by simp only [List.length_cons]; omega,
        (frontPath.append movePath).append trace,finished,keep.trans suffixKeep,?_⟩
      simpa [retainedAddress,inside] using value

/-- Reuse the same address scan for a runtime-length range stream. The
descriptor-limit, unit and stride registers are supplied by the caller. -/
theorem run_scanRetained (input : Input M) (s : State M) (rows : List Span)
    {address table base : Nat}
    (query : (reg s (0 : Fin 16)).val = address)
    (cursor : (reg s (1 : Fin 16)).val = table) (stop : (reg s (2 : Fin 16)).val = table+2*rows.length)
    (payload : (reg s (3 : Fin 16)).val = base)
    (one : (reg s (4 : Fin 16)).val = 1) (two : (reg s (9 : Fin 16)).val = 2)
    (descriptors : Descriptors s.data table rows)
    (tableFit : table+2*rows.length ≤ workCap) (payloadFit : base+payloadWords rows ≤ workCap)
    (word : workCap < 2^bits) :
    ∃ t steps, steps ≤ 10*rows.length+3 ∧
      run (scanRetained (hi := hi) (hw := hw)).code input steps (Phase.initial s) =
        some ⟨t,steps⟩ ∧
      (reg t (8 : Fin 16)).val = (retainedAddress address rows base).getD 0 ∧
      (∀ r : Fin 16, r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 9 ∨ 10 ≤ r.val → reg t r = reg s r) ∧
      t.data = s.data := by
  obtain ⟨t,steps,bound,trace,done,kept,out⟩ :=
    scanSteps input (Phase.initial s) rows rfl query cursor stop payload one two descriptors
      tableFit payloadFit word
  have halt := step_halt_at (code := (scanRetained (hi := hi) (hw := hw)).code) (input := input)
    (s := t) (by rw [done] <;> rfl)
  exact ⟨t,steps+1,by omega,trace.halts halt,out,kept.1,kept.2⟩

private def scanInputs (wide : 16 < 2^bits) : List (Op bits) :=
  [.constant 4 ⟨1,Nat.lt_trans (by exact of_decide_eq_true rfl : 1 < 16) wide⟩,
    .constant 9 ⟨2,Nat.lt_trans (by exact of_decide_eq_true rfl : 2 < 16) wide⟩,
    .constant 2 ⟨16, wide⟩, .add 2 1 2]

/-- Translate the logical address in register zero through the eight-row
owner descriptor at register one, using the packed base in register three. -/
def translateRetained (wide : 16 < 2^bits) : Phase M :=
  (opsPhase (scanInputs wide)).link scanRetained

/-- The fixed translation worker needs at most 88 instructions. Its result
in register eight is zero only on a miss when the packed base is positive. -/
theorem run_translateRetained (wide : 16 < 2^bits) (input : Input M) (s : State M)
    (rows : List Span) (count : rows.length = 8)
    {address table base : Nat}
    (query : (reg s (0 : Fin 16)).val = address) (cursor : (reg s (1 : Fin 16)).val = table)
    (payload : (reg s (3 : Fin 16)).val = base)
    (descriptors : Descriptors s.data table rows)
    (tableFit : table+16 ≤ workCap) (payloadFit : base+payloadWords rows ≤ workCap)
    (word : workCap < 2^bits) :
    let code := (translateRetained (hi := hi) (hw := hw) wide).code
    ∃ t steps states, steps ≤ 88 ∧ run code input steps (Phase.initial s) = some ⟨t,steps⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t,steps⟩ ∧
      tracePeakWords input states = footprint M ∧
      (reg t (8 : Fin 16)).val = (retainedAddress address rows base).getD 0 ∧
      (∀ r : Fin 16, 10 ≤ r.val → r.val < 15 → reg t r = reg s r) ∧ t.data = s.data := by
  intro code
  have ready : Fits workCap (scanInputs wide) (image s) := by
    have tableReg : (image s).reg 1 = table := cursor
    simp [scanInputs, Fits, Op.fits, Op.eval, Image.setReg, tableReg]
    omega
  obtain ⟨u, setup, effect⟩ := run_ops input s (scanInputs wide) ready
  have cells : u.data = s.data := by
    apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    change (image u).cell j = (image s).cell j
    rw [effect]
    rfl
  have registers (r : Fin 15) : (image u).reg r = (eval (scanInputs wide) (image s)).reg r :=
    congrArg (fun I => I.reg r) effect
  have queryU : (reg u (0 : Fin 16)).val = address := by
    change (image u).reg 0 = _
    rw [registers]
    exact query
  have cursorU : (reg u (1 : Fin 16)).val = table := by
    change (image u).reg 1 = _
    rw [registers]
    exact cursor
  have stopU : (reg u (2 : Fin 16)).val = table+2*rows.length := by
    change (image u).reg 2 = _
    rw [registers,count]
    change (reg s (1 : Fin 16)).val+16 = _
    rw [cursor]
  have payloadU : (reg u (3 : Fin 16)).val = base := by
    change (image u).reg 3 = _
    rw [registers]
    exact payload
  have oneU : (reg u (4 : Fin 16)).val = 1 := by change (image u).reg 4 = _; rw [registers] <;> rfl
  have twoU : (reg u (9 : Fin 16)).val = 2 := by change (image u).reg 9 = _; rw [registers] <;> rfl
  obtain ⟨v, k, bound, trace, done, keeps, result⟩ :=
    scanSteps input (Phase.initial u) rows rfl queryU cursorU stopU payloadU oneU twoU
      (by change Descriptors u.data table rows; rwa [cells]) (by simpa only [count] using tableFit) payloadFit word
  have halt := step_halt_at (code := (scanRetained (hi := hi) (hw := hw)).code) (input := input)
    (s := v) (by rw [done] <;> rfl)
  obtain ⟨t, states, finalRegs, finalData, ran, certified, peak⟩ :=
    run_linked_pair (opsPhase (scanInputs wide)) (scanRetained (hi := hi) (hw := hw)).code (by exact of_decide_eq_true rfl)
      setup (trace.halts halt)
  have same (r : Fin 16) : reg t r = reg v r := by
    unfold reg readReg
    simp only [finalRegs]
  refine ⟨t,5+(k+1),states,by rw [count] at bound; omega,ran,certified,peak,?_,?_,?_⟩
  · exact (congrArg Fin.val (same 8)).trans result
  · intro r saved rFits
    refine (same r).trans ((keeps.1 r (.inr (.inr (.inr (.inr saved))))).trans ?_)
    let small : Fin 15 := ⟨r.val,rFits⟩
    apply Fin.ext
    change (image u).reg small = (image s).reg small
    rw [registers]
    apply RamLayoutStraight.eval_reg_eq
    simp only [scanInputs, List.map_cons, List.map_nil, Op.destination, List.mem_cons,
      List.not_mem_nil, or_false, Option.some.injEq]
    rintro (at4 | at9 | at2 | at2)
    · have bad : r.val = 4 := congrArg Fin.val at4
      omega
    · have bad : r.val = 9 := congrArg Fin.val at9
      omega
    · have bad : r.val = 2 := congrArg Fin.val at2
      omega
    · have bad : r.val = 2 := congrArg Fin.val at2
      omega
  · exact finalData.trans (keeps.2.trans cells)

/-- A covered address is translated to a valid machine address containing the
original owner word. This connects the packed writer to a subsequent load. -/
theorem run_translateCovered (wide : 16 < 2^bits) (input : Input M) (s : State M)
    (rows : List Span) (count : rows.length = 8) (source : Array (Word bits))
    {address table base : Nat}
    (query : (reg s (0 : Fin 16)).val = address) (cursor : (reg s (1 : Fin 16)).val = table)
    (payload : (reg s (3 : Fin 16)).val = base)
    (descriptors : Descriptors s.data table rows) (view : RetainedView source s.data base rows)
    (tableFit : table+16 ≤ workCap) (payloadFit : base+payloadWords rows ≤ workCap)
    (word : workCap < 2^bits)
    (covered : ∃ span ∈ rows, span.start ≤ address ∧ address < span.start+span.words) :
    ∃ t steps physical, steps ≤ 88 ∧
      run (translateRetained (hi := hi) (hw := hw) wide).code input steps (Phase.initial s) =
        some ⟨t,steps⟩ ∧
      (reg t (8 : Fin 16)).val = physical ∧ physical < workCap ∧
      t.data[physical]? = source[address]? ∧ t.data = s.data := by
  obtain ⟨physical, found⟩ := retainedAddress_of_covered (base := base) covered
  have upper := (retainedAddress_bounds found).2
  have value := view address physical found
  obtain ⟨t, steps, _, bound, ran, _, _, out, _, kept⟩ :=
    run_translateRetained wide input s rows count query cursor payload descriptors tableFit payloadFit word
  rw [found] at out
  exact ⟨t,steps,physical,bound,ran,out,Nat.lt_of_lt_of_le upper payloadFit,
    by rw [kept]; exact value,kept⟩

private def loadResult : Phase M :=
  Phase.ofLast (#[.loadData 8 8,.halt] : Program M) 1 rfl rfl rfl

/-- Translates a covered logical address and loads its word into register eight. -/
def readRetained (wide : 16 < 2^bits) : Phase M :=
  (translateRetained wide).link loadResult

theorem run_readRetained (wide : 16 < 2^bits) (input : Input M) (s : State M)
    (rows : List Span) (count : rows.length = 8) {source : Array (Word bits)} {value : Word bits}
    {address table base : Nat}
    (query : (reg s (0 : Fin 16)).val = address) (cursor : (reg s (1 : Fin 16)).val = table)
    (payload : (reg s (3 : Fin 16)).val = base)
    (descriptors : Descriptors s.data table rows) (view : RetainedView source s.data base rows)
    (tableFit : table+16 ≤ workCap) (payloadFit : base+payloadWords rows ≤ workCap)
    (word : workCap < 2^bits)
    (covered : ∃ span ∈ rows, span.start ≤ address ∧ address < span.start+span.words)
    (readable : source[address]? = some value) :
    ∃ t steps, steps ≤ 90 ∧
      run (readRetained (hi := hi) (hw := hw) wide).code input steps (Phase.initial s) =
        some ⟨t,steps⟩ ∧ reg t (8 : Fin 16) = value ∧ t.data = s.data := by
  obtain ⟨u, steps, physical, bound, lookup, addr, _, cell, saved⟩ :=
    run_translateCovered wide input s rows count source query cursor payload descriptors view
      tableFit payloadFit word covered
  obtain ⟨v, readStep, pc, readReg, _, dataV⟩ :=
    step_loadData_at (input := input) (s := Phase.initial u) (code := (loadResult (hi := hi) (hw := hw)).code)
      (dst := 8) (addr := 8) rfl
      (by change u.data[(reg u (8 : Fin 16)).val]? = some value; rwa [addr, cell])
      (by exact of_decide_eq_true rfl)
  have halt := step_halt_at (code := (loadResult (hi := hi) (hw := hw)).code) (input := input)
    (s := v) (by rw [show v.pc = 1 from pc]; rfl)
  have loaded := (Steps.cons readStep (.zero v)).halts halt
  obtain ⟨t, _, finalRegs, finalData, ran, _, _⟩ :=
    run_linked_pair (translateRetained wide) (loadResult (hi := hi) (hw := hw)).code
      (by exact of_decide_eq_true rfl) lookup loaded
  have same : reg t (8 : Fin 16) = reg v (8 : Fin 16) := by
    unfold reg PaperB.RamProgram.readReg
    simp only [finalRegs]
  exact ⟨t,steps+2,by omega,ran,same.trans readReg,finalData.trans (dataV.trans saved)⟩

end PaperB.StaticLookup.RamOwnerRetention
