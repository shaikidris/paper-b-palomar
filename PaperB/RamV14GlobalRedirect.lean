module

public import PaperB.RamProgram
public import PaperB.RamForestPhaseLink
public import PaperB.RamDagReachKahn
public import PaperB.RamQuotientEmitter
public import PaperB.RamPrefixAndForestLoop

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-!
# 16-Register Work-Cap Embedding & Filtered-Input RAM Redirect (`M2a`)

Provides two lightweight, compositional Word-RAM program combinators for `PaperB.RamV14GlobalBuild`:
1. `embedDataOnly_run`: runs any `.loadInput`-free `Program (layout16 bits sIn sWork)` directly inside
   a larger mutable memory `bWork ≥ sWork`, preserving all registers and framing `data[sWork ..)`.
2. `stride3Code` + `run_stride3Redirect`: redirects a 16-register `Program` whose `.loadInput`
   instructions read from an external `Input` so it instead reads from a contiguous filtered-graph
   slice `data[filtBase .. filtBase + rawCap)` while leaving `data[sWork ..)` intact. Verified via
   a decidable 16-bit register-dirty forward checker (`checkSafeRedirect`) over erased `InstrShape`.
-/

namespace PaperB.RamV14GlobalRedirect

open PaperB
open PaperB.Machine (Word)
open PaperB.WordOps (add sub band ltb add_no_wrap)
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamDagReach (layout16)

/-! ### 1. Embedding `16`-Register Programs into Larger `workCap` (Same `Input`) -/

section EmbedWorkCap

private theorem reg_eq_of_regs_eq {bits : Nat} {L₁ L₂ : Layout bits}
    (hReg : L₁.registerCount = L₂.registerCount) {s₁ : State L₁} {s₂ : State L₂}
    (hEq : s₁.regs = s₂.regs) (r : Fin L₁.registerCount) :
    reg s₁ r = reg s₂ ⟨r.val, hReg ▸ r.isLt⟩ := by
  change s₁.regs[r.val]'(by rw [s₁.regs_size]; exact r.isLt) =
    s₂.regs[r.val]'(by rw [s₂.regs_size, ← hReg]; exact r.isLt)
  simp only [hEq]

private theorem writeReg_regs_eq {bits : Nat} {L₁ L₂ : Layout bits}
    (hReg : L₁.registerCount = L₂.registerCount) {s₁ : State L₁} {s₂ : State L₂}
    (hEq : s₁.regs = s₂.regs) (d : Fin L₁.registerCount) (w : Word bits) :
    (writeReg s₁ d w).regs = (writeReg s₂ ⟨d.val, hReg ▸ d.isLt⟩ w).regs := by
  simp only [writeReg, hEq]

private theorem reg_writeReg_self {bits : Nat} {L : Layout bits} (s : State L)
    (d : Fin L.registerCount) (w : Word bits) :
    reg (writeReg s d w) d = w := by
  simp [reg, readReg, writeReg]

private theorem reg_writeReg_ne {bits : Nat} {L : Layout bits} (s : State L)
    (d q : Fin L.registerCount) (w : Word bits) (h : q ≠ d) :
    reg (writeReg s d w) q = reg s q := by
  have h' : d.val ≠ q.val := fun e => h (Fin.ext e.symm)
  simp only [reg, readReg, writeReg]
  exact Array.getElem_set_ne (by rw [s.regs_size]; exact d.isLt) (by rw [s.regs_size]; exact q.isLt) h'

private theorem embedWorkCap_step {bits sIn sWork bIn bWork : Nat}
    {his : sIn ≤ 2 ^ bits} {hws : sWork ≤ 2 ^ bits}
    {hib : bIn ≤ 2 ^ bits} {hwb : bWork ≤ 2 ^ bits}
    (hLe : sWork ≤ bWork)
    {code : Array (Instr bits 16)}
    {smallIn : Input (layout16 bits sIn sWork his hws)}
    {bigIn : Input (layout16 bits bIn bWork hib hwb)}
    (hInEq : smallIn.words = bigIn.words)
    {s : State (layout16 bits sIn sWork his hws)}
    {S : State (layout16 bits bIn bWork hib hwb)}
    (hPC : S.pc = s.pc) (hRegs : S.regs = s.regs)
    (hLow : ∀ j < sWork, S.data[j]? = s.data[j]?) :
    (∀ t, step code smallIn s = some (.halted t) →
      ∃ T, step code bigIn S = some (.halted T) ∧
        T.pc = t.pc ∧ T.regs = t.regs ∧
        (∀ j < sWork, T.data[j]? = t.data[j]?) ∧
        (∀ j, sWork ≤ j → T.data[j]? = S.data[j]?)) ∧
    (∀ u, step code smallIn s = some (.next u) →
      ∃ U, step code bigIn S = some (.next U) ∧
        U.pc = u.pc ∧ U.regs = u.regs ∧
        (∀ j < sWork, U.data[j]? = u.data[j]?) ∧
        (∀ j, sWork ≤ j → U.data[j]? = S.data[j]?)) := by
  have hsSz : s.data.size = sWork := s.data_size
  have hSSz : S.data.size = bWork := S.data_size
  have hRegEq : ∀ r : Fin 16, reg S r = reg s r := fun r => by
    change S.regs[r.val]'(by rw [S.regs_size]; exact r.isLt) =
      s.regs[r.val]'(by rw [s.regs_size]; exact r.isLt)
    simp only [hRegs]
  cases hop : code[s.pc]? with
  | none =>
    constructor <;> (intro x hx; simp [step, hop] at hx)
  | some op =>
    have hAdvStep (d : Fin 16) (w : Word bits) (hStepB : step code bigIn S = some (.next { writeReg S d w with pc := S.pc + 1 }))
        (hStepS : ∀ u, step code smallIn s = some (.next u) → u = { writeReg s d w with pc := s.pc + 1 })
        (hNotHalt : ∀ t, step code smallIn s = some (.halted t) → False) :
        (∀ t, step code smallIn s = some (.halted t) →
          ∃ T, step code bigIn S = some (.halted T) ∧ T.pc = t.pc ∧ T.regs = t.regs ∧
            (∀ j < sWork, T.data[j]? = t.data[j]?) ∧ (∀ j, sWork ≤ j → T.data[j]? = S.data[j]?)) ∧
        (∀ u, step code smallIn s = some (.next u) →
          ∃ U, step code bigIn S = some (.next U) ∧ U.pc = u.pc ∧ U.regs = u.regs ∧
            (∀ j < sWork, U.data[j]? = u.data[j]?) ∧ (∀ j, sWork ≤ j → U.data[j]? = S.data[j]?)) := by
      refine ⟨fun t ht => False.elim (hNotHalt t ht), fun u hu => ?_⟩
      obtain rfl := hStepS u hu
      refine ⟨{ writeReg S d w with pc := S.pc + 1 }, hStepB, by simp [hPC], ?_, hLow, fun _ _ => rfl⟩
      simp [writeReg, hRegs]
    cases op with
    | halt =>
      constructor
      · intro t ht
        have hEq : s = t := by simpa [step, hop] using ht
        subst t
        refine ⟨S, ?_, hPC, hRegs, hLow, fun _ _ => rfl⟩
        simp [step, hPC, hop]
      · intro u hu; simp [step, hop] at hu
    | imm d w =>
      by_cases hpc : s.pc + 1 < code.size
      · exact hAdvStep d w
          (by simp [step, hPC, hop, advance, hpc])
          (fun u hu => by simp [step, hop, advance, hpc] at hu; exact hu.symm)
          (fun t ht => by simp [step, hop, advance, hpc] at ht)
      · constructor <;> (intro x hx; simp [step, hop, advance, hpc] at hx)
    | mov d r =>
      have hrEq : readReg S r = readReg s r := hRegEq r
      by_cases hpc : s.pc + 1 < code.size
      · exact hAdvStep d (readReg s r)
          (by simp [step, hPC, hop, hrEq, advance, hpc])
          (fun u hu => by simp [step, hop, advance, hpc] at hu; exact hu.symm)
          (fun t ht => by simp [step, hop, advance, hpc] at ht)
      · constructor <;> (intro x hx; simp [step, hop, advance, hpc] at hx)
    | add d x y =>
      have hxEq : readReg S x = readReg s x := hRegEq x
      have hyEq : readReg S y = readReg s y := hRegEq y
      by_cases hpc : s.pc + 1 < code.size
      · exact hAdvStep d (add (readReg s x) (readReg s y))
          (by simp [step, hPC, hop, hxEq, hyEq, advance, hpc])
          (fun u hu => by simp [step, hop, advance, hpc] at hu; exact hu.symm)
          (fun t ht => by simp [step, hop, advance, hpc] at ht)
      · constructor <;> (intro z hz; simp [step, hop, advance, hpc] at hz)
    | sub d x y =>
      have hxEq : readReg S x = readReg s x := hRegEq x
      have hyEq : readReg S y = readReg s y := hRegEq y
      by_cases hpc : s.pc + 1 < code.size
      · exact hAdvStep d (sub (readReg s x) (readReg s y))
          (by simp [step, hPC, hop, hxEq, hyEq, advance, hpc])
          (fun u hu => by simp [step, hop, advance, hpc] at hu; exact hu.symm)
          (fun t ht => by simp [step, hop, advance, hpc] at ht)
      · constructor <;> (intro z hz; simp [step, hop, advance, hpc] at hz)
    | band d x y =>
      have hxEq : readReg S x = readReg s x := hRegEq x
      have hyEq : readReg S y = readReg s y := hRegEq y
      by_cases hpc : s.pc + 1 < code.size
      · exact hAdvStep d (band (readReg s x) (readReg s y))
          (by simp [step, hPC, hop, hxEq, hyEq, advance, hpc])
          (fun u hu => by simp [step, hop, advance, hpc] at hu; exact hu.symm)
          (fun t ht => by simp [step, hop, advance, hpc] at ht)
      · constructor <;> (intro z hz; simp [step, hop, advance, hpc] at hz)
    | shr1 d r =>
      have hrEq : readReg S r = readReg s r := hRegEq r
      by_cases hpc : s.pc + 1 < code.size
      · exact hAdvStep d (shr1Word (readReg s r))
          (by simp [step, hPC, hop, hrEq, advance, hpc])
          (fun u hu => by simp [step, hop, advance, hpc] at hu; exact hu.symm)
          (fun t ht => by simp [step, hop, advance, hpc] at ht)
      · constructor <;> (intro z hz; simp [step, hop, advance, hpc] at hz)
    | loadInput d a =>
      have haEq : (readReg S a).val = (readReg s a).val := congrArg Fin.val (hRegEq a)
      cases hmem : smallIn.words[(readReg s a).val]? with
      | none => constructor <;> (intro x hx; simp [step, hop, hmem] at hx)
      | some v =>
        have hmemS : bigIn.words[(readReg S a).val]? = some v := by rw [haEq, ← hInEq, hmem]
        by_cases hpc : s.pc + 1 < code.size
        · exact hAdvStep d v
            (by simp [step, hPC, hop, hmemS, advance, hpc])
            (fun u hu => by simp [step, hop, hmem, advance, hpc] at hu; exact hu.symm)
            (fun t ht => by simp [step, hop, hmem, advance, hpc] at ht)
        · constructor <;> (intro z hz; simp [step, hop, advance, hpc] at hz)
    | loadData d a =>
      have haEq : (readReg S a).val = (readReg s a).val := congrArg Fin.val (hRegEq a)
      cases hmem : s.data[(readReg s a).val]? with
      | none => constructor <;> (intro x hx; simp [step, hop, hmem] at hx)
      | some v =>
        have hlt : (readReg s a).val < sWork := by
          by_cases hLt : (readReg s a).val < s.data.size
          · omega
          · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hLt)] at hmem; cases hmem
        have hmemS : S.data[(readReg S a).val]? = some v := by rw [haEq, hLow _ hlt, hmem]
        by_cases hpc : s.pc + 1 < code.size
        · exact hAdvStep d v
            (by simp [step, hPC, hop, hmemS, advance, hpc])
            (fun u hu => by simp [step, hop, hmem, advance, hpc] at hu; exact hu.symm)
            (fun t ht => by simp [step, hop, hmem, advance, hpc] at ht)
        · constructor <;> (intro z hz; simp [step, hop, advance, hpc] at hz)
    | storeData a r =>
      have haEq : (readReg S a).val = (readReg s a).val := congrArg Fin.val (hRegEq a)
      have hrEq : readReg S r = readReg s r := hRegEq r
      by_cases hfit : (readReg s a).val < s.data.size
      · have hfitB : (readReg S a).val < S.data.size := by omega
        by_cases hpc : s.pc + 1 < code.size
        · constructor
          · intro t ht; simp [step, hop, hfit, advance, hpc] at ht
          · intro u hu
            have huEq : u = { s with data := s.data.set (readReg s a).val (readReg s r) hfit
                                     data_size := by simp [s.data_size]
                                     pc := s.pc + 1 } := by
              simp [step, hop, hfit, advance, hpc] at hu; exact hu.symm
            subst huEq
            let U : State (layout16 bits bIn bWork hib hwb) :=
              { S with data := S.data.set (readReg S a).val (readReg S r) hfitB
                       data_size := by simp [S.data_size]
                       pc := S.pc + 1 }
            refine ⟨U, ?_, by simp [U, hPC], hRegs, ?_, ?_⟩
            · simp [step, hPC, hop, hfitB, advance, hpc, U]
            · intro j hj
              by_cases hjEq : j = (readReg s a).val
              · subst hjEq
                rw [Array.getElem?_eq_getElem (by rw [Array.size_set, hSSz]; omega),
                    Array.getElem?_eq_getElem (by rw [Array.size_set, hsSz]; exact hj),
                    Array.getElem_set_self]
                simp only [U, haEq, Array.getElem_set_self, hrEq]
              · have hN1 : (readReg S a).val ≠ j := by rw [haEq]; exact Ne.symm hjEq
                have hN2 : (readReg s a).val ≠ j := Ne.symm hjEq
                rw [Array.getElem?_eq_getElem (by rw [Array.size_set, hSSz]; omega),
                    Array.getElem?_eq_getElem (by rw [Array.size_set, hsSz]; exact hj),
                    Array.getElem_set_ne (h := hN1), Array.getElem_set_ne (h := hN2)]
                have := hLow j hj
                rwa [Array.getElem?_eq_getElem (by rw [hSSz]; omega),
                     Array.getElem?_eq_getElem (by rw [hsSz]; exact hj)] at this
            · intro j hj
              have hjNe : (readReg S a).val ≠ j := by rw [haEq]; omega
              by_cases hJb : j < S.data.size
              · rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hJb),
                    Array.getElem?_eq_getElem hJb, Array.getElem_set_ne (h := hjNe)]
              · rw [Array.getElem?_eq_none (by rw [Array.size_set]; omega),
                    Array.getElem?_eq_none (Nat.le_of_not_lt hJb)]
        · constructor <;> (intro z hz; simp [step, hop, advance, hpc] at hz)
      · constructor <;> (intro x hx; simp [step, hop, hfit] at hx)
    | branchLt x y ltPC gePC =>
      have hxEq : readReg S x = readReg s x := hRegEq x
      have hyEq : readReg S y = readReg s y := hRegEq y
      have hbEq : ltb (readReg S x) (readReg S y) = ltb (readReg s x) (readReg s y) := by
        rw [hxEq, hyEq]
      let tgt := if ltb (readReg s x) (readReg s y) then ltPC else gePC
      by_cases hpc : tgt < code.size
      · constructor
        · intro t ht; simp [step, hop, advance, tgt, hpc] at ht
        · intro u hu
          have huEq : u = { s with pc := tgt } := by
            simp [step, hop, advance, tgt, hpc] at hu; exact hu.symm
          subst huEq
          let U := { S with pc := tgt }
          refine ⟨U, ?_, rfl, hRegs, hLow, fun _ _ => rfl⟩
          simp [step, hPC, hop, hbEq, advance, tgt, hpc, U]
      · constructor <;> (intro z hz; simp [step, hop, advance, tgt, hpc] at hz)
    | goto tgt =>
      by_cases hpc : tgt < code.size
      · constructor
        · intro t ht; simp [step, hop, advance, hpc] at ht
        · intro u hu
          have huEq : u = { s with pc := tgt } := by
            simp [step, hop, advance, hpc] at hu; exact hu.symm
          subst huEq
          let U := { S with pc := tgt }
          refine ⟨U, ?_, rfl, hRegs, hLow, fun _ _ => rfl⟩
          simp [step, hPC, hop, advance, hpc, U]
      · constructor <;> (intro z hz; simp [step, hop, advance, hpc] at hz)

theorem embedWorkCap_run {bits sIn sWork bIn bWork : Nat}
    {his : sIn ≤ 2 ^ bits} {hws : sWork ≤ 2 ^ bits}
    {hib : bIn ≤ 2 ^ bits} {hwb : bWork ≤ 2 ^ bits}
    (hLe : sWork ≤ bWork)
    {code : Array (Instr bits 16)}
    {smallIn : Input (layout16 bits sIn sWork his hws)}
    {bigIn : Input (layout16 bits bIn bWork hib hwb)}
    (hInEq : smallIn.words = bigIn.words)
    {fuel : Nat}
    {s : State (layout16 bits sIn sWork his hws)} {t : State (layout16 bits sIn sWork his hws)}
    (hRun : run code smallIn fuel s = some ⟨t, fuel⟩)
    {S : State (layout16 bits bIn bWork hib hwb)}
    (hPC : S.pc = s.pc) (hRegs : S.regs = s.regs)
    (hLow : ∀ j < sWork, S.data[j]? = s.data[j]?) :
    ∃ T, run code bigIn fuel S = some ⟨T, fuel⟩ ∧
      T.pc = t.pc ∧ T.regs = t.regs ∧
      (∀ j < sWork, T.data[j]? = t.data[j]?) ∧
      (∀ j, sWork ≤ j → T.data[j]? = S.data[j]?) := by
  induction fuel generalizing s S with
  | zero => simp [run] at hRun
  | succ k ih =>
    cases hs : step code smallIn s with
    | none => simp [run, hs] at hRun
    | some tr =>
      cases tr with
      | halted t' =>
        have hEq : (⟨t', 1⟩ : Result _) = ⟨t, k + 1⟩ := by simpa [run, hs] using hRun
        cases hEq
        obtain ⟨T, hStep, hTPC, hTReg, hTLow, hTHi⟩ :=
          (embedWorkCap_step hLe hInEq hPC hRegs hLow).1 t hs
        exact ⟨T, by simp [run, hStep], hTPC, hTReg, hTLow, hTHi⟩
      | next u =>
        cases hr : run code smallIn k u with
        | none => simp [run, hs, hr] at hRun
        | some res =>
          have hEq : { res with executed := res.executed + 1 } = ⟨t, k + 1⟩ := by
            simpa [run, hs, hr] using hRun
          have hkRes : res = ⟨t, k⟩ := by cases res; cases hEq; rfl
          subst hkRes
          obtain ⟨U, hUStep, hUPC, hURegs, hULow, hUHi⟩ :=
            (embedWorkCap_step hLe hInEq hPC hRegs hLow).2 u hs
          obtain ⟨T, hTRun, hTPC, hTReg, hTLow, hTHi⟩ := ih hr hUPC hURegs hULow
          refine ⟨T, by simp [run, hUStep, hTRun], hTPC, hTReg, hTLow, fun j hj => ?_⟩
          rw [hTHi j hj, hUHi j hj]

end EmbedWorkCap

/-! ### 2. Stride-3 `.loadInput` -> `data[filtBase + ·]` Redirect & Decidable Dirty Checker -/

section Stride3Redirect

inductive InstrShape where
  | imm (dst : Fin 16)
  | mov (dst src : Fin 16)
  | add (dst lhs rhs : Fin 16)
  | sub (dst lhs rhs : Fin 16)
  | band (dst lhs rhs : Fin 16)
  | loadInput (dst addr : Fin 16)
  | loadData (dst addr : Fin 16)
  | storeData (addr src : Fin 16)
  | branchLt (lhs rhs : Fin 16) (ltPC gePC : Nat)
  | goto (target : Nat)
  | halt
  | shr1 (dst src : Fin 16)
  deriving DecidableEq, Repr

def shapeOfInstr {bits : Nat} : Instr bits 16 → InstrShape
  | .imm d _ => .imm d
  | .mov d r => .mov d r
  | .add d x y => .add d x y
  | .sub d x y => .sub d x y
  | .band d x y => .band d x y
  | .loadInput d a => .loadInput d a
  | .loadData d a => .loadData d a
  | .storeData a r => .storeData a r
  | .branchLt x y lt ge => .branchLt x y lt ge
  | .goto tgt => .goto tgt
  | .halt => .halt
  | .shr1 d r => .shr1 d r

def relocateShape (base : Nat) : InstrShape → InstrShape
  | .goto target => .goto (base + target)
  | .branchLt x y l r => .branchLt x y (base + l) (base + r)
  | op => op

theorem shapeOfInstr_relocate {bits : Nat} (base : Nat) (op : Instr bits 16) :
    shapeOfInstr (relocateInstr base op) = relocateShape base (shapeOfInstr op) := by
  cases op <;> rfl

def shapeArr {bits : Nat} (xs : Array (Instr bits 16)) : Array InstrShape :=
  ⟨xs.toList.map shapeOfInstr⟩

theorem shapeArr_eq_map {bits : Nat} (xs : Array (Instr bits 16)) :
    shapeArr xs = xs.map shapeOfInstr := by
  apply Array.ext
  · simp [shapeArr]
  · intro i hi1 hi2
    simp [shapeArr]

def joinShape (p q : Array InstrShape) (haltP : Nat) (_hFit : haltP < p.size) : Array InstrShape :=
  ⟨p.toList.set haltP (.goto p.size) ++ q.toList.map (relocateShape p.size)⟩

theorem join_map_shape {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (p q : Program (layout16 bits inputCap workCap hi hw))
    (haltP : Nat) (hFit : haltP < p.size) :
    shapeArr (join p q haltP hFit) =
      joinShape (shapeArr p) (shapeArr q) haltP (by rw [shapeArr_eq_map, Array.size_map]; exact hFit) := by
  dsimp only [join, joinShape, shapeArr]
  apply congrArg Array.mk
  simp only [Array.toList_append, Array.toList_set, Array.toList_map, List.map_append,
    List.map_set, List.map_map, shapeOfInstr]
  have hSz : ({ toList := List.map shapeOfInstr p.toList } : Array InstrShape).size = p.size := by
    change (shapeArr p).size = p.size
    rw [shapeArr_eq_map, Array.size_map]
  rw [hSz]
  congr 2
  exact funext fun op => shapeOfInstr_relocate p.size op

def pipelineShape : List (Σ p : Array InstrShape, Fin p.size) → Array InstrShape
  | [] => #[.halt]
  | ⟨p, haltP⟩ :: rest => joinShape p (pipelineShape rest) haltP.val haltP.isLt

theorem pipeline_map_shape {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (ps : List (Phase (layout16 bits inputCap workCap hi hw))) :
    shapeArr (pipeline ps) =
      pipelineShape (ps.map fun p => ⟨shapeArr p.code, ⟨p.haltPC, by rw [shapeArr_eq_map, Array.size_map]; exact p.haltFits⟩⟩) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change shapeArr (join p.code (pipeline ps) p.haltPC p.haltFits) = _
    rw [join_map_shape p.code (pipeline ps) p.haltPC p.haltFits]
    simp only [pipelineShape, List.map_cons, ih]

def readsOfShape : InstrShape → List (Fin 16)
  | .imm _ => []
  | .mov _ r => [r]
  | .add _ x y => [x, y]
  | .sub _ x y => [x, y]
  | .band _ x y => [x, y]
  | .loadInput _ a => [a]
  | .loadData _ a => [a]
  | .storeData a r => [a, r]
  | .branchLt x y _ _ => [x, y]
  | .goto _ => []
  | .halt => []
  | .shr1 _ r => [r]

@[inline] def hasBit (m : Nat) (r : Fin 16) : Bool :=
  m.testBit r.val

@[inline] def setBit (m : Nat) (r : Fin 16) : Nat :=
  m ||| (1 <<< r.val)

@[inline] def clearBit (m : Nat) (r : Fin 16) : Nat :=
  m &&& (65535 ^^^ (1 <<< r.val))

private theorem testBit_pow2_self (k : Nat) : (1 <<< k).testBit k = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self]

private theorem testBit_pow2_ne {k j : Nat} (h : j ≠ k) : (1 <<< k).testBit j = false := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  exact beq_false_of_ne h.symm

theorem hasBit_setBit_ne {m : Nat} {r q : Fin 16} (hq : q ≠ r) :
    hasBit (setBit m r) q = hasBit m q := by
  have hneq : q.val ≠ r.val := fun h => hq (Fin.ext h)
  simp [hasBit, setBit, Nat.testBit_or, testBit_pow2_ne hneq]

private theorem testBit_65535 (r : Fin 16) : (65535 : Nat).testBit r.val = true := by
  revert r; decide

theorem hasBit_clearBit_self (m : Nat) (r : Fin 16) :
    hasBit (clearBit m r) r = false := by
  have hpow : (65535 ^^^ (1 <<< r.val)).testBit r.val = false := by
    simp [Nat.testBit_xor, testBit_65535 r]
  simp [hasBit, clearBit, Nat.testBit_and, hpow]

theorem hasBit_clearBit_ne {m : Nat} {r q : Fin 16} (hq : q ≠ r) :
    hasBit (clearBit m r) q = hasBit m q := by
  have hneq : q.val ≠ r.val := fun h => hq (Fin.ext h)
  simp [hasBit, clearBit, Nat.testBit_and, Nat.testBit_xor, testBit_65535 q, testBit_pow2_ne hneq]

def iterateN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterateN f n (f x)

def outMaskOfShape (tmp : Fin 16) (m : Nat) : InstrShape → Nat
  | .imm d => clearBit m d
  | .mov d _ => clearBit m d
  | .add d _ _ => clearBit m d
  | .sub d _ _ => clearBit m d
  | .band d _ _ => clearBit m d
  | .loadData d _ => clearBit m d
  | .shr1 d _ => clearBit m d
  | .loadInput d a =>
    if d == a then setBit (clearBit m d) tmp else clearBit m d
  | .storeData _ _ => m
  | .branchLt _ _ _ _ => m
  | .goto _ => m
  | .halt => m

def succsOfShape (n k : Nat) : InstrShape → List Nat
  | .branchLt _ _ l r => [l, r]
  | .goto t => [t]
  | .halt => [n]
  | _ => [k + 1]

def stepMaskArray (shapes : Array InstrShape) (tmpOf : Fin 16 → Fin 16)
    (masks : Array Nat) : Array Nat :=
  let n := shapes.size
  (List.finRange n).foldl (fun acc k =>
    let op := shapes[k]
    let m := acc[k.val]!
    let tmp := match op with | .loadInput d _ => tmpOf d | _ => 0
    let outM := outMaskOfShape tmp m op
    (succsOfShape n k.val op).foldl (fun acc2 s =>
      if h : s < acc2.size then acc2.set s (acc2[s] ||| outM) h else acc2) acc) masks

def computeMasks (shapes : Array InstrShape) (tmpOf : Fin 16 → Fin 16) : Array Nat :=
  iterateN (stepMaskArray shapes tmpOf) 2 (Array.replicate (shapes.size + 1) 0)

def checkSafeRedirect (shapes : Array InstrShape) (tmpOf : Fin 16 → Fin 16)
    (exitLive : Fin 16 → Bool) (masks : Array Nat) : Bool :=
  masks.size == shapes.size + 1 &&
  masks[0]! == 0 &&
  (List.finRange shapes.size).all (fun k =>
    let op := shapes[k]
    let m := masks[k.val]!
    let readsOK := (readsOfShape op).all (fun r => !hasBit m r)
    let tmpOK := match op with
      | .loadInput d a => if d == a then tmpOf d != d else true
      | _ => true
    let tmp := match op with | .loadInput d _ => tmpOf d | _ => 0
    let outM := outMaskOfShape tmp m op
    let succOK := (succsOfShape shapes.size k.val op).all (fun s =>
      s ≤ shapes.size && (outM &&& masks[s]!) == outM)
    readsOK && tmpOK && succOK) &&
  (List.finRange 16).all (fun r => !exitLive r || !hasBit masks[shapes.size]! r)

/-- Stride-3 expansion of `op` at logical PC `k`:
- `.loadInput d a`: 3 instructions reading `data[filtBase + a]` into `d`
  (using `tmpOf d` when `d = a`) and falling through to `3 * (k + 1)`.
- `.branchLt` / `.goto`: 1 instruction jumping to `3 * target`.
- `.halt`: jumps to the unified trailing `.halt` at `3 * codeSize`.
- All other ops: 1 instruction + `.goto (3 * (k + 1))`. -/
def stride3InstrAt {bits : Nat} (filtBaseW : Word bits) (tmpOf : Fin 16 → Fin 16)
    (codeSize k off : Nat) (op : Instr bits 16) : Instr bits 16 :=
  match op, off with
  | .imm d w, 0 => .imm d w
  | .imm _ _, 1 => .goto (3 * (k + 1))
  | .mov d r, 0 => .mov d r
  | .mov _ _, 1 => .goto (3 * (k + 1))
  | .add d x y, 0 => .add d x y
  | .add _ _ _, 1 => .goto (3 * (k + 1))
  | .sub d x y, 0 => .sub d x y
  | .sub _ _ _, 1 => .goto (3 * (k + 1))
  | .band d x y, 0 => .band d x y
  | .band _ _ _, 1 => .goto (3 * (k + 1))
  | .shr1 d r, 0 => .shr1 d r
  | .shr1 _ _, 1 => .goto (3 * (k + 1))
  | .loadData d a, 0 => .loadData d a
  | .loadData _ _, 1 => .goto (3 * (k + 1))
  | .storeData a r, 0 => .storeData a r
  | .storeData _ _, 1 => .goto (3 * (k + 1))
  | .loadInput d a, 0 => if d = a then .imm (tmpOf d) filtBaseW else .imm d filtBaseW
  | .loadInput d a, 1 => if d = a then .add (tmpOf d) (tmpOf d) d else .add d d a
  | .loadInput d a, 2 => if d = a then .loadData d (tmpOf d) else .loadData d d
  | .branchLt x y l r, 0 => .branchLt x y (3 * l) (3 * r)
  | .goto tgt, 0 => .goto (3 * tgt)
  | .halt, 0 => .goto (3 * codeSize)
  | _, _ => .halt

def stride3Code {bits : Nat} (filtBaseW : Word bits) (tmpOf : Fin 16 → Fin 16)
    (code : Array (Instr bits 16)) : Array (Instr bits 16) :=
  Array.ofFn fun idx : Fin (3 * code.size + 1) =>
    if h : idx.val < 3 * code.size then
      let k := idx.val / 3
      let off := idx.val % 3
      have hk : k < code.size := by omega
      stride3InstrAt filtBaseW tmpOf code.size k off (code[k]'hk)
    else
      .halt

theorem stride3Code_size {bits : Nat} (filtBaseW : Word bits) (tmpOf : Fin 16 → Fin 16)
    (code : Array (Instr bits 16)) :
    (stride3Code filtBaseW tmpOf code).size = 3 * code.size + 1 := by
  simp [stride3Code]

private theorem stride3Code_fetch {bits : Nat} (filtBaseW : Word bits) (tmpOf : Fin 16 → Fin 16)
    {code : Array (Instr bits 16)} {k : Nat} {op : Instr bits 16} (hk : code[k]? = some op)
    {off : Nat} (hoff : off < 3) :
    (stride3Code filtBaseW tmpOf code)[3 * k + off]? =
      some (stride3InstrAt filtBaseW tmpOf code.size k off op) := by
  have hkLt : k < code.size := by
    by_cases hLt : k < code.size
    · exact hLt
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hLt)] at hk
      cases hk
  have hidx : 3 * k + off < 3 * code.size := by omega
  have hIn : 3 * k + off < (stride3Code filtBaseW tmpOf code).size := by
    rw [stride3Code_size]; omega
  rw [Array.getElem?_eq_getElem hIn]
  simp only [stride3Code, Array.getElem_ofFn, dite_eq_left hidx]
  have hDiv : (3 * k + off) / 3 = k := by omega
  have hMod : (3 * k + off) % 3 = off := by omega
  simp only [hDiv, hMod]
  rw [Array.getElem?_eq_getElem hkLt] at hk
  cases hk
  rfl

private theorem stride3Code_halt {bits : Nat} (filtBaseW : Word bits) (tmpOf : Fin 16 → Fin 16)
    (code : Array (Instr bits 16)) :
    (stride3Code filtBaseW tmpOf code)[3 * code.size]? = some .halt := by
  have hIn : 3 * code.size < (stride3Code filtBaseW tmpOf code).size := by
    rw [stride3Code_size]; omega
  rw [Array.getElem?_eq_getElem hIn]
  simp [stride3Code]

private theorem hasBit_subset_imp {a b : Nat} (hSub : (a &&& b) == a) {r : Fin 16}
    (hb : hasBit b r = false) : hasBit a r = false := by
  have hEq : a &&& b = a := beq_iff_eq.mp hSub
  have hb' : b.testBit r.val = false := hb
  change a.testBit r.val = false
  rw [← hEq, Nat.testBit_and, hb', Bool.and_false]

private theorem stride3_step_sim {bits rawCap sWork bIn bWork : Nat}
    {hir : rawCap ≤ 2 ^ bits} {hws : sWork ≤ 2 ^ bits}
    {hib : bIn ≤ 2 ^ bits} {hwb : bWork ≤ 2 ^ bits}
    (hFit : sWork + rawCap ≤ bWork)
    (filtBaseW : Word bits) (hBaseW : filtBaseW.val = sWork)
    (tmpOf : Fin 16 → Fin 16) (exitLive : Fin 16 → Bool)
    {code : Array (Instr bits 16)} {masks : Array Nat}
    (hSafe : checkSafeRedirect (code.map shapeOfInstr) tmpOf exitLive masks = true)
    (filtIn : Input (layout16 bits rawCap sWork hir hws))
    (bigIn : Input (layout16 bits bIn bWork hib hwb))
    {s u : State (layout16 bits rawCap sWork hir hws)}
    (hStep : step code filtIn s = some (.next u))
    {S : State (layout16 bits bIn bWork hib hwb)}
    (hPC : S.pc = 3 * s.pc)
    (hRegs : ∀ r : Fin 16, hasBit (masks[s.pc]!) r = false → reg S r = reg s r)
    (hLow : ∀ j < sWork, S.data[j]? = s.data[j]?)
    (hFilt : ∀ j < rawCap, S.data[sWork + j]? = filtIn.words[j]?) :
    ∃ (k : Nat) (U : State (layout16 bits bIn bWork hib hwb)),
      1 ≤ k ∧ k ≤ 3 ∧
      Steps (stride3Code filtBaseW tmpOf code) bigIn k S U ∧
      U.pc = 3 * u.pc ∧
      (∀ r : Fin 16, hasBit (masks[u.pc]!) r = false → reg U r = reg u r) ∧
      (∀ j < sWork, U.data[j]? = u.data[j]?) ∧
      (∀ j < rawCap, U.data[sWork + j]? = filtIn.words[j]?) ∧
      (∀ j, sWork ≤ j → U.data[j]? = S.data[j]?) := by
  have hsSz : s.data.size = sWork := s.data_size
  have hSSz : S.data.size = bWork := S.data_size
  have hParts := Bool.and_eq_true_iff.mp hSafe
  have hParts2 := Bool.and_eq_true_iff.mp hParts.1
  have hAll := List.all_eq_true.mp hParts2.2
  cases hop : code[s.pc]? with
  | none => simp [step, hop] at hStep
  | some op =>
    have hkLt : s.pc < code.size := by
      by_cases hLt : s.pc < code.size
      · exact hLt
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hLt)] at hop
        cases hop
    have hKCheck := hAll ⟨s.pc, by simpa using hkLt⟩ (List.mem_finRange _)
    have hKParts := Bool.and_eq_true_iff.mp hKCheck
    have hKParts2 := Bool.and_eq_true_iff.mp hKParts.1
    have hReads := List.all_eq_true.mp hKParts2.1
    have hTmpOK := hKParts2.2
    have hSuccs := List.all_eq_true.mp hKParts.2
    have hShapeAt : (code.map shapeOfInstr)[s.pc]'(by rw [Array.size_map]; exact hkLt) = shapeOfInstr op := by
      rw [Array.getElem_map]
      rw [Array.getElem?_eq_getElem hkLt] at hop
      cases hop; rfl
    have hReadClean : ∀ r ∈ readsOfShape (shapeOfInstr op), reg S r = reg s r := by
      intro r hr
      apply hRegs r
      have hr' := hReads r (by simpa [hShapeAt] using hr)
      simpa using hr'
    have hSuccSub : ∀ succ ∈ succsOfShape code.size s.pc (shapeOfInstr op),
        succ ≤ code.size ∧
          (outMaskOfShape (match shapeOfInstr op with | .loadInput d _ => tmpOf d | _ => 0)
            (masks[s.pc]!) (shapeOfInstr op) &&& masks[succ]!) ==
            outMaskOfShape (match shapeOfInstr op with | .loadInput d _ => tmpOf d | _ => 0)
              (masks[s.pc]!) (shapeOfInstr op) := by
      intro succ hsuc
      have hsuc' := hSuccs succ (by simpa [hShapeAt, Array.size_map] using hsuc)
      have hsp := Bool.and_eq_true_iff.mp hsuc'
      refine ⟨by simpa [Array.size_map] using decide_eq_true_iff.mp hsp.1, ?_⟩
      have hShapeFin : (code.map shapeOfInstr)[
          (⟨s.pc, by simpa using hkLt⟩ : Fin (code.map shapeOfInstr).size)] = shapeOfInstr op :=
        hShapeAt
      cases hs : shapeOfInstr op <;> simpa only [hShapeFin, hs] using hsp.2
    let prog := stride3Code filtBaseW tmpOf code
    have hProgSz : prog.size = 3 * code.size + 1 := stride3Code_size filtBaseW tmpOf code
    have hFetch0 : ∀ {op0 : Instr bits 16},
        stride3InstrAt filtBaseW tmpOf code.size s.pc 0 op = op0 →
        prog[S.pc]? = some op0 := by
      intro op0 h0
      rw [hPC, ← h0]
      simpa only [Nat.add_zero] using stride3Code_fetch filtBaseW tmpOf hop (off := 0) (by decide)
    have h2step (op0 : Instr bits 16) (h0 : stride3InstrAt filtBaseW tmpOf code.size s.pc 0 op = op0)
        (h1 : stride3InstrAt filtBaseW tmpOf code.size s.pc 1 op = .goto (3 * (s.pc + 1)))
        (hJumpIn : s.pc + 1 ≤ code.size)
        {U1 : State (layout16 bits bIn bWork hib hwb)}
        (hSt0 : step prog bigIn S = some (.next U1)) (hPC1 : U1.pc = 3 * s.pc + 1) :
        ∃ U2, Steps prog bigIn 2 S U2 ∧ U2.pc = 3 * (s.pc + 1) ∧
          U2.regs = U1.regs ∧ U2.data = U1.data := by
      have hf1 : prog[U1.pc]? = some (.goto (3 * (s.pc + 1))) := by
        rw [hPC1, ← h1]; exact stride3Code_fetch filtBaseW tmpOf hop (off := 1) (by decide)
      have hAdv1 : 3 * (s.pc + 1) < prog.size := by rw [hProgSz]; omega
      let U2 := { U1 with pc := 3 * (s.pc + 1) }
      have hSt1 : step prog bigIn U1 = some (.next U2) := by
        simp [step, hf1, advance, hAdv1, U2]
      exact ⟨U2, Steps.cons hSt0 (Steps.cons hSt1 (Steps.zero U2)), rfl, rfl, rfl⟩
    have hWriteStep (d : Fin 16) (w : Word bits) (hpc : s.pc + 1 ≤ code.size)
        (h0 : stride3InstrAt filtBaseW tmpOf code.size s.pc 0 op = op)
        (h1 : stride3InstrAt filtBaseW tmpOf code.size s.pc 1 op = .goto (3 * (s.pc + 1)))
        (hNextSucc : s.pc + 1 ∈ succsOfShape code.size s.pc (shapeOfInstr op))
        (hOutM : outMaskOfShape (match shapeOfInstr op with | .loadInput d _ => tmpOf d | _ => 0)
          (masks[s.pc]!) (shapeOfInstr op) = clearBit (masks[s.pc]!) d)
        (hU1 : step prog bigIn S = some (.next { writeReg S d w with pc := 3 * s.pc + 1 }))
        (huEq : u = { writeReg s d w with pc := s.pc + 1 }) :
        ∃ k U, 1 ≤ k ∧ k ≤ 3 ∧ Steps prog bigIn k S U ∧ U.pc = 3 * u.pc ∧
          (∀ r, hasBit (masks[u.pc]!) r = false → reg U r = reg u r) ∧
          (∀ j < sWork, U.data[j]? = u.data[j]?) ∧
          (∀ j < rawCap, U.data[sWork + j]? = filtIn.words[j]?) ∧
          (∀ j, sWork ≤ j → U.data[j]? = S.data[j]?) := by
      let U1 := { writeReg S d w with pc := 3 * s.pc + 1 }
      obtain ⟨U2, hU2St, hU2PC, hU2R, hU2D⟩ := h2step op h0 h1 hpc hU1 rfl
      have hSub := (hSuccSub (s.pc + 1) hNextSucc).2
      subst huEq
      refine ⟨2, U2, by decide, by decide, hU2St, hU2PC, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hc := hasBit_subset_imp hSub hq
        rw [hOutM] at hc
        change reg U2 q = reg (writeReg s d w) q
        have hUR : reg U2 q = reg U1 q := reg_eq_of_regs_eq rfl hU2R q
        rw [hUR]
        by_cases hqd : q = d
        · subst hqd; simp [U1, reg, readReg, writeReg]
        · change reg (writeReg S d w) q = reg (writeReg s d w) q
          rw [reg_writeReg_ne S d q w hqd, reg_writeReg_ne s d q w hqd]
          rw [hasBit_clearBit_ne hqd] at hc
          exact hRegs q hc
      · intro j hj; rw [hU2D]; exact hLow j hj
      · intro j hj; rw [hU2D]; exact hFilt j hj
      · intro j hj; rw [hU2D]; rfl
    have hAdvPC1 : 3 * s.pc + 1 < prog.size := by rw [hProgSz]; omega
    cases op with
    | halt => simp [step, hop] at hStep
    | imm d w =>
      by_cases hpc : s.pc + 1 < code.size
      · have huEq : u = { writeReg s d w with pc := s.pc + 1 } := by
          have := hStep; simp [step, hop, advance, hpc] at this; exact this.symm
        have hf0 := hFetch0 (op0 := .imm d w) rfl
        exact hWriteStep d w (Nat.le_of_lt hpc) rfl rfl (by simp [succsOfShape, shapeOfInstr]) rfl
          (by rw [step, hf0]; simp [advance, hPC, hAdvPC1]) huEq
      · simp [step, hop, advance, hpc] at hStep
    | mov d r =>
      by_cases hpc : s.pc + 1 < code.size
      · have hrEq : readReg S r = readReg s r := hReadClean r (by simp [readsOfShape, shapeOfInstr])
        have huEq : u = { writeReg s d (readReg s r) with pc := s.pc + 1 } := by
          have := hStep; simp [step, hop, advance, hpc] at this; exact this.symm
        have hf0 := hFetch0 (op0 := .mov d r) rfl
        exact hWriteStep d (readReg s r) (Nat.le_of_lt hpc) rfl rfl (by simp [succsOfShape, shapeOfInstr]) rfl
          (by rw [step, hf0]; simp [hrEq, advance, hPC, hAdvPC1]) huEq
      · simp [step, hop, advance, hpc] at hStep
    | add d x y =>
      by_cases hpc : s.pc + 1 < code.size
      · have hxEq := hReadClean x (by simp [readsOfShape, shapeOfInstr])
        have hyEq := hReadClean y (by simp [readsOfShape, shapeOfInstr])
        have huEq : u = { writeReg s d (add (readReg s x) (readReg s y)) with pc := s.pc + 1 } := by
          have := hStep; simp [step, hop, advance, hpc] at this; exact this.symm
        have hf0 := hFetch0 (op0 := .add d x y) rfl
        exact hWriteStep d (add (readReg s x) (readReg s y)) (Nat.le_of_lt hpc) rfl rfl (by simp [succsOfShape, shapeOfInstr]) rfl
          (by rw [step, hf0]; simp [hxEq, hyEq, advance, hPC, hAdvPC1]) huEq
      · simp [step, hop, advance, hpc] at hStep
    | sub d x y =>
      by_cases hpc : s.pc + 1 < code.size
      · have hxEq := hReadClean x (by simp [readsOfShape, shapeOfInstr])
        have hyEq := hReadClean y (by simp [readsOfShape, shapeOfInstr])
        have huEq : u = { writeReg s d (sub (readReg s x) (readReg s y)) with pc := s.pc + 1 } := by
          have := hStep; simp [step, hop, advance, hpc] at this; exact this.symm
        have hf0 := hFetch0 (op0 := .sub d x y) rfl
        exact hWriteStep d (sub (readReg s x) (readReg s y)) (Nat.le_of_lt hpc) rfl rfl (by simp [succsOfShape, shapeOfInstr]) rfl
          (by rw [step, hf0]; simp [hxEq, hyEq, advance, hPC, hAdvPC1]) huEq
      · simp [step, hop, advance, hpc] at hStep
    | band d x y =>
      by_cases hpc : s.pc + 1 < code.size
      · have hxEq := hReadClean x (by simp [readsOfShape, shapeOfInstr])
        have hyEq := hReadClean y (by simp [readsOfShape, shapeOfInstr])
        have huEq : u = { writeReg s d (band (readReg s x) (readReg s y)) with pc := s.pc + 1 } := by
          have := hStep; simp [step, hop, advance, hpc] at this; exact this.symm
        have hf0 := hFetch0 (op0 := .band d x y) rfl
        exact hWriteStep d (band (readReg s x) (readReg s y)) (Nat.le_of_lt hpc) rfl rfl (by simp [succsOfShape, shapeOfInstr]) rfl
          (by rw [step, hf0]; simp [hxEq, hyEq, advance, hPC, hAdvPC1]) huEq
      · simp [step, hop, advance, hpc] at hStep
    | shr1 d r =>
      by_cases hpc : s.pc + 1 < code.size
      · have hrEq := hReadClean r (by simp [readsOfShape, shapeOfInstr])
        have huEq : u = { writeReg s d (shr1Word (readReg s r)) with pc := s.pc + 1 } := by
          have := hStep; simp [step, hop, advance, hpc] at this; exact this.symm
        have hf0 := hFetch0 (op0 := .shr1 d r) rfl
        exact hWriteStep d (shr1Word (readReg s r)) (Nat.le_of_lt hpc) rfl rfl (by simp [succsOfShape, shapeOfInstr]) rfl
          (by rw [step, hf0]; simp [hrEq, advance, hPC, hAdvPC1]) huEq
      · simp [step, hop, advance, hpc] at hStep
    | loadData d a =>
      have haEq : (readReg S a).val = (readReg s a).val :=
        congrArg Fin.val (hReadClean a (by simp [readsOfShape, shapeOfInstr]))
      cases hmem : s.data[(readReg s a).val]? with
      | none => simp [step, hop, hmem] at hStep
      | some v =>
        have hlt : (readReg s a).val < sWork := by
          have hLt : (readReg s a).val < s.data.size := by
            by_cases hLt' : (readReg s a).val < s.data.size
            · exact hLt'
            · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hLt')] at hmem
              cases hmem
          simpa [hsSz] using hLt
        have hmemS : S.data[(readReg S a).val]? = some v := by rw [haEq, hLow _ hlt, hmem]
        by_cases hpc : s.pc + 1 < code.size
        · have huEq : u = { writeReg s d v with pc := s.pc + 1 } := by
            have := hStep; simp [step, hop, hmem, advance, hpc] at this; exact this.symm
          have hf0 := hFetch0 (op0 := .loadData d a) rfl
          exact hWriteStep d v (Nat.le_of_lt hpc) rfl rfl (by simp [succsOfShape, shapeOfInstr]) rfl
            (by rw [step, hf0]; simp [hmemS, advance, hPC, hAdvPC1]) huEq
        · simp [step, hop, advance, hpc] at hStep
    | storeData a r =>
      have haEq : (readReg S a).val = (readReg s a).val :=
        congrArg Fin.val (hReadClean a (by simp [readsOfShape, shapeOfInstr]))
      have hrEq : readReg S r = readReg s r :=
        hReadClean r (by simp [readsOfShape, shapeOfInstr])
      by_cases hfit : (readReg s a).val < s.data.size
      · have hLtW : (readReg s a).val < sWork := by simpa [hsSz] using hfit
        have hfitB : (readReg S a).val < S.data.size := by
          rw [hSSz, haEq]; omega
        by_cases hpc : s.pc + 1 < code.size
        · have huEq : u = { s with data := s.data.set (readReg s a).val (readReg s r) hfit
                                   data_size := by simp [s.data_size]
                                   pc := s.pc + 1 } := by
            have := hStep
            simp [step, hop, hfit, advance, hpc] at this
            exact this.symm
          have hf0 := hFetch0 (op0 := .storeData a r) rfl
          let U1 : State (layout16 bits bIn bWork hib hwb) :=
            { S with data := S.data.set (readReg S a).val (readReg S r) hfitB
                     data_size := by simp [S.data_size]
                     pc := 3 * s.pc + 1 }
          have hSt0 : step prog bigIn S = some (.next U1) := by
            rw [step, hf0]; simp [hfitB, advance, hPC, hAdvPC1, U1]
          obtain ⟨U2, hU2St, hU2PC, hU2R, hU2D⟩ := h2step (.storeData a r) rfl rfl (Nat.le_of_lt hpc) hSt0 rfl
          have hSub := (hSuccSub (s.pc + 1) (by simp [succsOfShape, shapeOfInstr])).2
          subst huEq
          refine ⟨2, U2, by decide, by decide, hU2St, hU2PC, ?_, ?_, ?_, ?_⟩
          · intro q hq
            have hc := hasBit_subset_imp hSub hq
            have hUR : reg U2 q = reg U1 q := reg_eq_of_regs_eq rfl hU2R q
            rw [hUR]
            exact hRegs q (by simpa [outMaskOfShape, shapeOfInstr] using hc)
          · intro j hj
            rw [hU2D]
            dsimp only [U1]
            by_cases hjEq : j = (readReg s a).val
            · subst hjEq
              simp only [haEq, Array.getElem?_set_self, hrEq]
            · rw [Array.getElem?_set_ne hfitB (by rw [haEq]; exact Ne.symm hjEq),
                Array.getElem?_set_ne hfit (Ne.symm hjEq)]
              exact hLow j hj
          · intro j hj
            rw [hU2D]
            dsimp only [U1]
            have hjNe : (readReg S a).val ≠ sWork + j := by rw [haEq]; omega
            rw [Array.getElem?_set_ne hfitB hjNe]
            exact hFilt j hj
          · intro j hj
            rw [hU2D]
            dsimp only [U1]
            have hjNe : (readReg S a).val ≠ j := by rw [haEq]; omega
            exact Array.getElem?_set_ne hfitB hjNe
        · simp [step, hop, advance, hpc] at hStep
      · simp [step, hop, hfit] at hStep
    | branchLt x y ltPC gePC =>
      have hxEq : readReg S x = readReg s x := hReadClean x (by simp [readsOfShape, shapeOfInstr])
      have hyEq : readReg S y = readReg s y := hReadClean y (by simp [readsOfShape, shapeOfInstr])
      have hbEq : ltb (readReg S x) (readReg S y) = ltb (readReg s x) (readReg s y) := by
        rw [hxEq, hyEq]
      have hf0 := hFetch0 (op0 := .branchLt x y (3 * ltPC) (3 * gePC)) rfl
      by_cases hlt : ltb (readReg s x) (readReg s y)
      · have hSucc := (hSuccSub ltPC (by simp [succsOfShape, shapeOfInstr])).1
        have hSub := (hSuccSub ltPC (by simp [succsOfShape, shapeOfInstr])).2
        by_cases hpc : ltPC < code.size
        · have huEq : u = { s with pc := ltPC } := by
            have := hStep; simp [step, hop, hlt, advance, hpc] at this; exact this.symm
          let U1 := { S with pc := 3 * ltPC }
          have hAdvLt : 3 * ltPC < prog.size := by rw [hProgSz]; omega
          have hSt0 : step prog bigIn S = some (.next U1) := by
            simp [step, hf0, hbEq, hlt, advance, hAdvLt, U1]
          subst huEq
          refine ⟨1, U1, by decide, by decide, Steps.cons hSt0 (Steps.zero U1), rfl, ?_, hLow, hFilt, fun _ _ => rfl⟩
          intro q hq
          exact hRegs q (by simpa [outMaskOfShape, shapeOfInstr] using hasBit_subset_imp hSub hq)
        · simp [step, hop, hlt, advance, hpc] at hStep
      · have hSucc := (hSuccSub gePC (by simp [succsOfShape, shapeOfInstr])).1
        have hSub := (hSuccSub gePC (by simp [succsOfShape, shapeOfInstr])).2
        by_cases hpc : gePC < code.size
        · have huEq : u = { s with pc := gePC } := by
            have := hStep; simp [step, hop, hlt, advance, hpc] at this; exact this.symm
          let U1 := { S with pc := 3 * gePC }
          have hAdvGe : 3 * gePC < prog.size := by rw [hProgSz]; omega
          have hSt0 : step prog bigIn S = some (.next U1) := by
            simp [step, hf0, hbEq, hlt, advance, hAdvGe, U1]
          subst huEq
          refine ⟨1, U1, by decide, by decide, Steps.cons hSt0 (Steps.zero U1), rfl, ?_, hLow, hFilt, fun _ _ => rfl⟩
          intro q hq
          exact hRegs q (by simpa [outMaskOfShape, shapeOfInstr] using hasBit_subset_imp hSub hq)
        · simp [step, hop, hlt, advance, hpc] at hStep
    | goto tgt =>
      have hf0 := hFetch0 (op0 := .goto (3 * tgt)) rfl
      have hSucc := (hSuccSub tgt (by simp [succsOfShape, shapeOfInstr])).1
      have hSub := (hSuccSub tgt (by simp [succsOfShape, shapeOfInstr])).2
      by_cases hpc : tgt < code.size
      · have huEq : u = { s with pc := tgt } := by
          have := hStep; simp [step, hop, advance, hpc] at this; exact this.symm
        let U1 := { S with pc := 3 * tgt }
        have hAdvTgt : 3 * tgt < prog.size := by rw [hProgSz]; omega
        have hSt0 : step prog bigIn S = some (.next U1) := by
          simp [step, hf0, advance, hAdvTgt, U1]
        subst huEq
        refine ⟨1, U1, by decide, by decide, Steps.cons hSt0 (Steps.zero U1), rfl, ?_, hLow, hFilt, fun _ _ => rfl⟩
        intro q hq
        exact hRegs q (by simpa [outMaskOfShape, shapeOfInstr] using hasBit_subset_imp hSub hq)
      · simp [step, hop, advance, hpc] at hStep
    | loadInput d a =>
      have haEq : (readReg S a).val = (readReg s a).val :=
        congrArg Fin.val (hReadClean a (by simp [readsOfShape, shapeOfInstr]))
      cases hmem : filtIn.words[(readReg s a).val]? with
      | none => simp [step, hop, hmem] at hStep
      | some v =>
        have haLt : (readReg s a).val < rawCap := by
          have hLt : (readReg s a).val < filtIn.words.size := by
            by_cases hLt' : (readReg s a).val < filtIn.words.size
            · exact hLt'
            · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hLt')] at hmem
              cases hmem
          simpa [filtIn.size_eq] using hLt
        have hmemS : S.data[sWork + (readReg s a).val]? = some v := by
          rw [hFilt _ haLt, hmem]
        have hNoWrap : sWork + (readReg s a).val < 2 ^ bits := by omega
        by_cases hpc : s.pc + 1 < code.size
        · have huEq : u = { writeReg s d v with pc := s.pc + 1 } := by
            have := hStep; simp [step, hop, hmem, advance, hpc] at this; exact this.symm
          have hSub := (hSuccSub (s.pc + 1) (by simp [succsOfShape, shapeOfInstr])).2
          by_cases hda : d = a
          · subst hda
            have hTmpNe : tmpOf d ≠ d := by
              have ht : ((if (d == d) = true then tmpOf d != d else true)) = true := by
                simpa [hShapeAt, shapeOfInstr] using hTmpOK
              simp only [beq_self_eq_true, ↓reduceIte] at ht
              exact bne_iff_ne.mp ht
            have hf0 : prog[S.pc]? = some (.imm (tmpOf d) filtBaseW) :=
              hFetch0 (by simp [stride3InstrAt])
            have hf1 : prog[3 * s.pc + 1]? = some (.add (tmpOf d) (tmpOf d) d) := by
              simpa [stride3InstrAt] using stride3Code_fetch filtBaseW tmpOf hop (off := 1) (by decide)
            have hf2 : prog[3 * s.pc + 2]? = some (.loadData d (tmpOf d)) := by
              simpa [stride3InstrAt] using stride3Code_fetch filtBaseW tmpOf hop (off := 2) (by decide)
            let U1 := { writeReg S (tmpOf d) filtBaseW with pc := 3 * s.pc + 1 }
            let U2 := { writeReg U1 (tmpOf d) (add (readReg U1 (tmpOf d)) (readReg U1 d)) with pc := 3 * s.pc + 2 }
            have hdU1 : readReg U1 d = readReg s d := by
              change reg (writeReg S (tmpOf d) filtBaseW) d = reg s d
              rw [reg_writeReg_ne S (tmpOf d) d _ hTmpNe.symm]
              exact hReadClean d (by simp [readsOfShape, shapeOfInstr])
            have hAddrVal : (add (readReg U1 (tmpOf d)) (readReg U1 d)).val = sWork + (readReg s d).val := by
              have htU1 : readReg U1 (tmpOf d) = filtBaseW := reg_writeReg_self S (tmpOf d) filtBaseW
              rw [htU1, hdU1, add_no_wrap _ _ (by rw [hBaseW]; exact hNoWrap), hBaseW]
            have hU2Addr : (readReg U2 (tmpOf d)).val = sWork + (readReg s d).val := by
              change (reg (writeReg U1 (tmpOf d) _) (tmpOf d)).val = _
              rw [reg_writeReg_self, hAddrVal]
            let U3 := { writeReg U2 d v with pc := 3 * (s.pc + 1) }
            have hSt0 : step prog bigIn S = some (.next U1) := by
              rw [step, hf0]; simp [advance, hPC, hAdvPC1, U1]
            have hSt1 : step prog bigIn U1 = some (.next U2) := by
              rw [step, hf1]; simp [advance, show 3 * s.pc + 2 < prog.size by rw [hProgSz]; omega, U2, U1]
            have hSt2 : step prog bigIn U2 = some (.next U3) := by
              have hmU2 : U2.data[(readReg U2 (tmpOf d)).val]? = some v := by
                change S.data[(readReg U2 (tmpOf d)).val]? = some v
                rw [hU2Addr]; exact hmemS
              rw [step, hf2]
              simp [hmU2, advance, show 3 * s.pc + 2 + 1 < prog.size by rw [hProgSz]; omega, U3, U2]
              omega
            subst huEq
            refine ⟨3, U3, by decide, by decide,
              Steps.cons hSt0 (Steps.cons hSt1 (Steps.cons hSt2 (Steps.zero U3))), rfl, ?_, hLow, hFilt, fun _ _ => rfl⟩
            intro q hq
            have hc : hasBit (setBit (clearBit (masks[s.pc]!) d) (tmpOf d)) q = false := by
              simpa [outMaskOfShape, shapeOfInstr, beq_self_eq_true] using hasBit_subset_imp hSub hq
            by_cases hqd : q = d
            · subst hqd; simp [U3, reg, readReg, writeReg]
            · have hqTmp : q ≠ tmpOf d := by
                intro hEq; subst hEq
                have : hasBit (setBit (clearBit (masks[s.pc]!) d) (tmpOf d)) (tmpOf d) = true := by
                  simp [hasBit, setBit, Nat.testBit_or]
                rw [this] at hc; cases hc
              change reg (writeReg U2 d v) q = reg (writeReg s d v) q
              rw [reg_writeReg_ne U2 d q v hqd, reg_writeReg_ne s d q v hqd]
              change reg (writeReg U1 (tmpOf d) _) q = reg s q
              rw [reg_writeReg_ne U1 (tmpOf d) q _ hqTmp]
              change reg (writeReg S (tmpOf d) _) q = reg s q
              rw [reg_writeReg_ne S (tmpOf d) q _ hqTmp]
              rw [hasBit_setBit_ne hqTmp, hasBit_clearBit_ne hqd] at hc
              exact hRegs q hc
          · have hf0 : prog[S.pc]? = some (.imm d filtBaseW) :=
              hFetch0 (by simp [stride3InstrAt, hda])
            have hf1 : prog[3 * s.pc + 1]? = some (.add d d a) := by
              simpa [stride3InstrAt, hda] using stride3Code_fetch filtBaseW tmpOf hop (off := 1) (by decide)
            have hf2 : prog[3 * s.pc + 2]? = some (.loadData d d) := by
              simpa [stride3InstrAt, hda] using stride3Code_fetch filtBaseW tmpOf hop (off := 2) (by decide)
            let U1 := { writeReg S d filtBaseW with pc := 3 * s.pc + 1 }
            have haU1 : readReg U1 a = readReg s a := by
              change reg (writeReg S d filtBaseW) a = reg s a
              rw [reg_writeReg_ne S d a _ (Ne.symm hda)]
              exact hReadClean a (by simp [readsOfShape, shapeOfInstr])
            have hAddrVal : (add (readReg U1 d) (readReg U1 a)).val = sWork + (readReg s a).val := by
              have hdU1 : readReg U1 d = filtBaseW := reg_writeReg_self S d filtBaseW
              rw [hdU1, haU1, add_no_wrap _ _ (by rw [hBaseW]; exact hNoWrap), hBaseW]
            let U2 := { writeReg U1 d (add (readReg U1 d) (readReg U1 a)) with pc := 3 * s.pc + 2 }
            have hU2Addr : (readReg U2 d).val = sWork + (readReg s a).val := by
              change (reg (writeReg U1 d _) d).val = _
              rw [reg_writeReg_self, hAddrVal]
            let U3 := { writeReg U2 d v with pc := 3 * (s.pc + 1) }
            have hSt0 : step prog bigIn S = some (.next U1) := by
              rw [step, hf0]; simp [advance, hPC, hAdvPC1, U1]
            have hSt1 : step prog bigIn U1 = some (.next U2) := by
              rw [step, hf1]; simp [advance, show 3 * s.pc + 2 < prog.size by rw [hProgSz]; omega, U2, U1]
            have hSt2 : step prog bigIn U2 = some (.next U3) := by
              have hmU2 : U2.data[(readReg U2 d).val]? = some v := by
                change S.data[(readReg U2 d).val]? = some v
                rw [hU2Addr]; exact hmemS
              rw [step, hf2]
              simp [hmU2, advance, show 3 * s.pc + 2 + 1 < prog.size by rw [hProgSz]; omega, U3, U2]
              omega
            subst huEq
            refine ⟨3, U3, by decide, by decide,
              Steps.cons hSt0 (Steps.cons hSt1 (Steps.cons hSt2 (Steps.zero U3))), rfl, ?_, hLow, hFilt, fun _ _ => rfl⟩
            intro q hq
            have hdabeq : (d == a) = false := beq_false_of_ne hda
            have hc : hasBit (clearBit (masks[s.pc]!) d) q = false := by
              simpa [outMaskOfShape, shapeOfInstr, hdabeq] using hasBit_subset_imp hSub hq
            by_cases hqd : q = d
            · subst hqd; simp [U3, reg, readReg, writeReg]
            · change reg (writeReg U2 d v) q = reg (writeReg s d v) q
              rw [reg_writeReg_ne U2 d q v hqd, reg_writeReg_ne s d q v hqd]
              change reg (writeReg U1 d _) q = reg s q
              rw [reg_writeReg_ne U1 d q _ hqd]
              change reg (writeReg S d _) q = reg s q
              rw [reg_writeReg_ne S d q _ hqd]
              rw [hasBit_clearBit_ne hqd] at hc
              exact hRegs q hc
        · simp [step, hop, advance, hpc] at hStep

private theorem stride3_steps_sim {bits rawCap sWork bIn bWork : Nat}
    {hir : rawCap ≤ 2 ^ bits} {hws : sWork ≤ 2 ^ bits}
    {hib : bIn ≤ 2 ^ bits} {hwb : bWork ≤ 2 ^ bits}
    (hFit : sWork + rawCap ≤ bWork)
    (filtBaseW : Word bits) (hBaseW : filtBaseW.val = sWork)
    (tmpOf : Fin 16 → Fin 16) (exitLive : Fin 16 → Bool)
    {code : Array (Instr bits 16)} {masks : Array Nat}
    (hSafe : checkSafeRedirect (code.map shapeOfInstr) tmpOf exitLive masks = true)
    (filtIn : Input (layout16 bits rawCap sWork hir hws))
    (bigIn : Input (layout16 bits bIn bWork hib hwb))
    {n : Nat} {s t : State (layout16 bits rawCap sWork hir hws)}
    (hSteps : Steps code filtIn n s t)
    {S : State (layout16 bits bIn bWork hib hwb)}
    (hPC : S.pc = 3 * s.pc)
    (hRegs : ∀ r : Fin 16, hasBit (masks[s.pc]!) r = false → reg S r = reg s r)
    (hLow : ∀ j < sWork, S.data[j]? = s.data[j]?)
    (hFilt : ∀ j < rawCap, S.data[sWork + j]? = filtIn.words[j]?) :
    ∃ (k : Nat) (T : State (layout16 bits bIn bWork hib hwb)),
      k ≤ 3 * n ∧
      Steps (stride3Code filtBaseW tmpOf code) bigIn k S T ∧
      T.pc = 3 * t.pc ∧
      (∀ r : Fin 16, hasBit (masks[t.pc]!) r = false → reg T r = reg t r) ∧
      (∀ j < sWork, T.data[j]? = t.data[j]?) ∧
      (∀ j < rawCap, T.data[sWork + j]? = filtIn.words[j]?) ∧
      (∀ j, sWork ≤ j → T.data[j]? = S.data[j]?) := by
  induction hSteps generalizing S with
  | zero u =>
    exact ⟨0, S, Nat.zero_le 0, Steps.zero S, hPC, hRegs, hLow, hFilt, fun _ _ => rfl⟩
  | @cons m a b c head tail ih =>
    obtain ⟨k1, U, _, hk1Le, hSt1, hUPC, hURegs, hULow, hUFilt, hUHi⟩ :=
      stride3_step_sim hFit filtBaseW hBaseW tmpOf exitLive hSafe filtIn bigIn
        head hPC hRegs hLow hFilt
    obtain ⟨k2, T, hk2Le, hSt2, hTPC, hTRegs, hTLow, hTFilt, hTHi⟩ :=
      ih hUPC hURegs hULow hUFilt
    refine ⟨k1 + k2, T, by omega, hSt1.append hSt2, hTPC, hTRegs, hTLow, hTFilt, fun j hj => ?_⟩
    rw [hTHi j hj, hUHi j hj]

theorem run_stride3Redirect {bits rawCap sWork bIn bWork : Nat}
    {hir : rawCap ≤ 2 ^ bits} {hws : sWork ≤ 2 ^ bits}
    {hib : bIn ≤ 2 ^ bits} {hwb : bWork ≤ 2 ^ bits}
    (hFit : sWork + rawCap ≤ bWork)
    (filtBaseW : Word bits) (hBaseW : filtBaseW.val = sWork)
    (tmpOf : Fin 16 → Fin 16) (exitLive : Fin 16 → Bool)
    {code : Array (Instr bits 16)} {masks : Array Nat}
    (hSafe : checkSafeRedirect (code.map shapeOfInstr) tmpOf exitLive masks = true)
    (filtIn : Input (layout16 bits rawCap sWork hir hws))
    (bigIn : Input (layout16 bits bIn bWork hib hwb))
    {steps : Nat}
    {s₀ t : State (layout16 bits rawCap sWork hir hws)}
    (hRun : run code filtIn steps s₀ = some ⟨t, steps⟩)
    {S₀ : State (layout16 bits bIn bWork hib hwb)}
    (hPC : S₀.pc = 3 * s₀.pc)
    (hRegs : S₀.regs = s₀.regs) (_hMasks0 : s₀.pc = 0)
    (hLow : ∀ j < sWork, S₀.data[j]? = s₀.data[j]?)
    (hFilt : ∀ j < rawCap, S₀.data[sWork + j]? = filtIn.words[j]?) :
    ∃ (k' : Nat) (T : State (layout16 bits bIn bWork hib hwb)),
      k' ≤ 3 * steps ∧
      run (stride3Code filtBaseW tmpOf code) bigIn k' S₀ = some ⟨T, k'⟩ ∧
      T.pc = 3 * code.size ∧
      (∀ r : Fin 16, exitLive r = true → reg T r = reg t r) ∧
      (∀ j < sWork, T.data[j]? = t.data[j]?) ∧
      (∀ j, sWork ≤ j → T.data[j]? = S₀.data[j]?) := by
  have hParts := Bool.and_eq_true_iff.mp hSafe
  have hParts2 := Bool.and_eq_true_iff.mp hParts.1
  have hParts3 := Bool.and_eq_true_iff.mp hParts2.1
  have hMasksSz : masks.size = code.size + 1 := by
    have := beq_iff_eq.mp hParts3.1; simpa [Array.size_map] using this
  have hMask0 : masks[0]! = 0 := beq_iff_eq.mp hParts3.2
  have hExitLive := List.all_eq_true.mp hParts.2
  obtain ⟨k0, tLast, hSteps, hHalt, hStepsEq⟩ := run_has_steps_then_halt hRun
  have hStateEq : t = tLast := (halted_fetch_and_state hHalt).2
  cases hStateEq
  have htHalt : code[t.pc]? = some .halt := (halted_fetch_and_state hHalt).1
  have htLt : t.pc < code.size := by
    by_cases hLt : t.pc < code.size
    · exact hLt
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hLt)] at htHalt
      cases htHalt
  have hReg0 : ∀ r : Fin 16, hasBit (masks[s₀.pc]!) r = false → reg S₀ r = reg s₀ r := by
    intro r _
    exact (reg_eq_of_regs_eq (L₁ := layout16 bits bIn bWork hib hwb)
      (L₂ := layout16 bits rawCap sWork hir hws) rfl hRegs r)
  obtain ⟨kSim, T1, hkSimLe, hStSim, hT1PC, hT1Regs, hT1Low, _, hT1Hi⟩ :=
    stride3_steps_sim hFit filtBaseW hBaseW tmpOf exitLive hSafe filtIn bigIn
      hSteps hPC hReg0 hLow hFilt
  -- From `T1.pc = 3 * t.pc`, step `.goto (3 * code.size)` then `.halt`.
  let prog := stride3Code filtBaseW tmpOf code
  have hProgSz : prog.size = 3 * code.size + 1 := stride3Code_size filtBaseW tmpOf code
  have hfJump : prog[T1.pc]? = some (.goto (3 * code.size)) := by
    rw [hT1PC]; exact stride3Code_fetch filtBaseW tmpOf htHalt (off := 0) (by decide)
  let T2 := { T1 with pc := 3 * code.size }
  have hStJump : step prog bigIn T1 = some (.next T2) := by
    simp [step, hfJump, advance, show 3 * code.size < prog.size by rw [hProgSz]; omega, T2]
  have hfHaltEnd : prog[T2.pc]? = some .halt := stride3Code_halt filtBaseW tmpOf code
  have hStHalt : step prog bigIn T2 = some (.halted T2) := by
    simp [step, hfHaltEnd]
  have hRunOut := (hStSim.append (Steps.cons hStJump (Steps.zero T2))).halts hStHalt
  have hSE : steps = k0 + 1 := hStepsEq
  have hkBound : kSim + 1 + 1 ≤ 3 * steps := by omega
  -- Exit mask at `t.pc` flows into `masks[code.size]` via `.halt`
  have hAll := List.all_eq_true.mp hParts2.2
  have hKCheck := hAll ⟨t.pc, by simpa using htLt⟩ (List.mem_finRange _)
  have hKParts := Bool.and_eq_true_iff.mp hKCheck
  have hSuccs := List.all_eq_true.mp hKParts.2
  have hShapeHalt : (code.map shapeOfInstr)[t.pc]'(by rw [Array.size_map]; exact htLt) = .halt := by
    have hInstr : code[t.pc] = .halt :=
      Option.some.inj (by simpa [Array.getElem?_eq_getElem htLt] using htHalt)
    simp [Array.getElem_map, hInstr, shapeOfInstr]
  have hExitSub : (masks[t.pc]! &&& masks[code.size]!) == masks[t.pc]! := by
    have hsuc := hSuccs code.size (by simp [hShapeHalt, succsOfShape, Array.size_map])
    have := (Bool.and_eq_true_iff.mp hsuc).2
    simpa [hShapeHalt, outMaskOfShape, Array.size_map] using this
  refine ⟨kSim + 1 + 1, T2, hkBound, hRunOut, rfl, ?_, hT1Low, hT1Hi⟩
  intro r hr
  have hLiveR := hExitLive r (List.mem_finRange r)
  have hrCleanEnd : hasBit (masks[code.size]!) r = false := by
    have : (!exitLive r || !hasBit (masks[code.size]!) r) = true := by
      simpa [Array.size_map] using hLiveR
    simp [hr] at this
    exact this
  exact hT1Regs r (hasBit_subset_imp hExitSub hrCleanEnd)

end Stride3Redirect

/-! ### 3. Concrete Verified Shapes & Certificates for Builder Subprograms -/

section ConcreteCertificates

open PaperB.RamDagReach
open PaperB.RamBuildPrefix
open PaperB.RamQuotientEmitter
open PaperB.RamPrefixAndForestLoop
open PaperB.RamFamilyForestLoop

def defaultTmp (d : Fin 16) : Fin 16 :=
  if d == ⟨13, by decide⟩ then ⟨14, by decide⟩
  else if d == ⟨4, by decide⟩ then ⟨7, by decide⟩
  else if d == ⟨12, by decide⟩ then ⟨13, by decide⟩
  else ⟨15, by decide⟩

def prefixLiveRegs (r : Fin 16) : Bool := r.val ≤ 8

private theorem dummyH10 : 10 ≤ 2 ^ 6 := by decide
private theorem dummyH5 : 5 ≤ 2 ^ 6 := by decide
private theorem dummyCap : 1 ≤ 2 ^ 6 := by decide

def dagReachKahnShapes : Array InstrShape :=
  #[.imm 0, .imm 1, .loadInput 2 0, .loadInput 3 1, .imm 5, .loadInput 4 5, .imm 5, .branchLt 5 2 8 11, .storeData 5 0, .add 5 5 1, .goto 7, .goto 12, .imm 5, .add 5 5 2, .imm 6, .branchLt 6 3 16 23, .add 7 5 6, .loadInput 8 7, .loadData 9 8, .add 9 9 1, .storeData 8 9, .add 6 6 1, .goto 15, .goto 24, .imm 5, .imm 6, .branchLt 6 2 27 34, .loadData 7 6, .branchLt 7 1 29 32, .add 8 2 5, .storeData 8 6, .add 5 5 1, .add 6 6 1, .goto 26, .goto 35, .imm 6, .imm 7, .imm 8, .add 8 8 2, .branchLt 6 5 40 60, .add 9 2 6, .loadData 9 9, .add 10 7 9, .loadInput 11 10, .add 10 10 1, .loadInput 12 10, .branchLt 11 12 47 58, .add 13 8 11, .loadInput 13 13, .loadData 14 13, .sub 14 14 1, .storeData 13 14, .branchLt 14 1 53 56, .add 15 2 5, .storeData 15 13, .add 5 5 1, .add 11 11 1, .goto 46, .add 6 6 1, .goto 39, .goto 61, .add 5 2 2, .imm 6, .branchLt 6 2 64 68, .add 7 5 6, .storeData 7 0, .add 6 6 1, .goto 63, .add 7 5 4, .storeData 7 1, .goto 71, .add 5 2 2, .imm 6, .imm 7, .add 7 7 2, .imm 8, .branchLt 8 2 77 95, .add 9 2 8, .loadData 9 9, .add 10 5 9, .loadData 10 10, .branchLt 10 1 93 82, .add 10 6 9, .loadInput 11 10, .add 10 10 1, .loadInput 12 10, .branchLt 11 12 87 93, .add 13 7 11, .loadInput 13 13, .add 13 5 13, .storeData 13 1, .add 11 11 1, .goto 86, .add 8 8 1, .goto 76, .goto 96, .add 9 2 2, .add 10 9 2, .add 11 10 2, .imm 5, .imm 8, .branchLt 8 2 102 115, .add 12 2 8, .loadData 12 12, .add 13 9 12, .loadData 13 13, .branchLt 13 1 111 107, .add 14 11 5, .storeData 14 12, .add 5 5 1, .mov 13 5, .add 14 10 12, .storeData 14 13, .add 8 8 1, .goto 101, .goto 116, .add 6 2 2, .add 6 6 6, .add 6 6 2, .imm 7, .branchLt 7 5 121 125, .add 8 6 7, .storeData 8 0, .add 7 7 1, .goto 120, .goto 126, .add 6 2 2, .add 6 6 2, .add 7 6 2, .add 8 7 2, .imm 9, .add 9 9 2, .imm 10, .branchLt 10 5 134 155, .add 13 7 10, .loadData 13 13, .imm 14, .add 14 14 13, .loadInput 11 14, .add 14 14 1, .loadInput 12 14, .branchLt 11 12 142 153, .add 13 9 11, .loadInput 13 13, .add 13 6 13, .loadData 13 13, .sub 13 13 1, .add 13 8 13, .loadData 14 13, .add 14 14 1, .storeData 13 14, .add 11 11 1, .goto 141, .add 10 10 1, .goto 133, .goto 156, .add 7 2 2, .add 7 7 7, .add 7 7 2, .add 8 7 2, .imm 6, .imm 9, .branchLt 9 5 163 170, .add 10 8 9, .storeData 10 6, .add 10 7 9, .loadData 10 10, .add 6 6 10, .add 9 9 1, .goto 162, .add 10 8 5, .storeData 10 6, .goto 173, .add 6 2 2, .add 6 6 2, .add 7 6 2, .add 7 7 2, .add 8 7 2, .add 9 8 2, .add 9 9 1, .imm 10, .branchLt 10 5 182 211, .add 13 6 2, .add 13 13 10, .loadData 13 13, .imm 14, .add 14 14 13, .loadInput 11 14, .add 14 14 1, .loadInput 12 14, .branchLt 11 12 191 209, .imm 13, .add 13 13 2, .add 13 13 11, .loadInput 13 13, .add 13 6 13, .loadData 13 13, .sub 13 13 1, .add 14 7 13, .loadData 15 14, .sub 15 15 1, .storeData 14 15, .add 14 8 13, .loadData 14 14, .add 14 14 15, .add 14 9 14, .storeData 14 10, .add 11 11 1, .goto 190, .add 10 10 1, .goto 181, .add 13 8 5, .loadData 6 13, .goto 214, .halt]

theorem dagReachKahn_map_shape {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    (dagReachKahnProgram (hi := hi) (hw := hw) h5).map shapeOfInstr = dagReachKahnShapes := by
  rw [← shapeArr_eq_map]
  dsimp only [dagReachKahnProgram]
  rw [pipeline_map_shape]
  simp only [dagReachKahnPhases, List.map_cons, List.map_nil]
  rfl

def dagReachKahnMasks : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16384,
  16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384,
  16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 0, 0, 0, 16384, 0, 0,
  0, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384,
  16384, 16384, 16384, 16384, 16384, 16384, 0, 0, 0, 0, 0, 0, 0, 16384, 16384, 16384, 16384, 16384, 0, 0, 0, 0, 0, 0,
  16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384,
  16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 16384, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 16384, 16384, 16384, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16384, 16384, 16384, 16384, 16384
]

theorem dagReachKahn_safe :
    checkSafeRedirect dagReachKahnShapes defaultTmp prefixLiveRegs dagReachKahnMasks = true := by
  decide

def adapter1Shapes : Array InstrShape :=
  shapeArr (adapter1Code (bits := 6) (inputCap := 1) (workCap := 1)
    (hi := dummyCap) (hw := dummyCap) dummyH10)

theorem adapter1_map_shape {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h10 : 10 ≤ 2 ^ bits) :
    (adapter1Code (hi := hi) (hw := hw) h10).map shapeOfInstr = adapter1Shapes := by
  rw [← shapeArr_eq_map]; rfl

theorem adapter1_safe :
    checkSafeRedirect adapter1Shapes defaultTmp prefixLiveRegs
      (computeMasks adapter1Shapes defaultTmp) = true := by
  decide

def quotientEmitShapes : Array InstrShape :=
  #[.storeData 7 0, .mov 8 0, .branchLt 8 5 3 30, .add 9 5 5, .add 10 9 9, .add 9 9 10, .add 9 9 5, .add 9 9 6, .add 9 9 8, .loadData 10 9, .add 9 9 1, .loadData 11 9, .mov 12 10, .branchLt 12 11 14 28, .add 13 5 5, .add 14 13 13, .add 14 14 14, .add 13 14 13, .add 13 13 1, .add 13 13 6, .add 13 13 12, .loadData 13 13, .sub 14 12 10, .add 14 14 1, .add 15 7 13, .storeData 15 14, .add 12 12 1, .goto 13, .add 8 8 1, .goto 2, .goto 31, .mov 8 0, .branchLt 8 5 33 38, .add 9 7 2, .add 9 9 8, .storeData 9 0, .add 8 8 1, .goto 32, .goto 39, .mov 8 0, .branchLt 8 5 41 74, .add 9 2 2, .add 9 9 9, .add 9 9 8, .loadData 9 9, .add 10 9 1, .add 10 10 1, .add 10 10 1, .add 11 10 1, .loadInput 10 10, .loadInput 11 11, .branchLt 10 11 52 72, .add 12 2 10, .add 12 12 1, .add 12 12 1, .add 12 12 1, .add 12 12 1, .loadInput 12 12, .add 13 2 2, .add 13 13 2, .add 13 13 12, .loadData 13 13, .sub 13 13 1, .add 13 6 13, .loadData 13 13, .add 14 7 2, .add 14 14 13, .loadData 15 14, .add 15 15 1, .storeData 14 15, .add 10 10 1, .goto 51, .add 8 8 1, .goto 40, .goto 75, .mov 8 0, .mov 9 0, .branchLt 9 5 78 87, .add 10 7 2, .add 10 10 9, .loadData 11 10, .storeData 10 8, .add 12 10 2, .storeData 12 8, .add 8 8 11, .add 9 9 1, .goto 77, .add 12 7 2, .add 12 12 2, .add 12 12 5, .storeData 12 8, .goto 92, .mov 8 0, .branchLt 8 5 94 220, .add 12 2 2, .add 12 12 12, .add 12 12 8, .loadData 12 12, .add 10 12 1, .add 10 10 1, .add 10 10 1, .add 11 10 1, .loadInput 10 10, .loadInput 11 11, .add 9 5 5, .add 9 9 9, .add 9 6 9, .add 9 9 8, .loadData 9 9, .branchLt 10 11 110 218, .add 12 2 10, .add 12 12 1, .add 12 12 1, .add 12 12 1, .add 12 12 1, .loadInput 12 12, .add 13 2 2, .add 13 13 2, .add 13 13 12, .loadData 13 13, .sub 13 13 1, .add 14 6 13, .loadData 14 14, .add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .storeData 15 14, .add 13 7 13, .loadData 13 13, .add 15 15 1, .storeData 15 13, .branchLt 8 14 139 136, .branchLt 14 8 139 137, .mov 12 0, .goto 184, .add 15 5 5, .add 15 15 15, .add 15 15 5, .add 15 15 5, .add 15 15 5, .add 15 15 6, .add 15 15 14, .loadData 12 15, .add 15 15 1, .loadData 13 15, .add 14 12 1, .branchLt 14 13 151 166, .sub 14 13 12, .shr1 14 14, .add 14 12 14, .add 15 5 5, .add 15 15 15, .add 15 15 15, .add 15 15 1, .add 15 15 6, .add 15 15 14, .loadData 15 15, .branchLt 9 15 162 164, .mov 13 14, .goto 149, .mov 12 14, .goto 149, .add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .loadData 14 15, .add 15 5 5, .add 15 15 15, .add 15 15 5, .add 15 15 5, .add 15 15 5, .add 15 15 6, .add 15 15 14, .loadData 14 15, .sub 12 12 14, .add 12 12 1, .add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .loadData 14 15, .add 14 14 2, .add 14 14 7, .loadData 13 14, .add 15 2 2, .add 15 15 2, .add 15 15 1, .add 15 15 7, .add 15 15 13, .storeData 15 12, .add 12 2 2, .add 12 12 2, .add 12 12 3, .add 12 12 3, .add 12 12 3, .add 12 12 7, .add 12 12 1, .add 12 12 1, .loadData 12 12, .add 15 15 3, .storeData 15 12, .add 15 15 3, .storeData 15 9, .add 13 13 1, .storeData 14 13, .add 10 10 1, .goto 109, .add 8 8 1, .goto 93, .add 8 2 2, .add 8 8 7, .add 8 8 5, .loadData 8 8, .goto 225, .halt]

private theorem qe_p0_shapes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (initSelfSlotPhase (hi := hi) (hw := hw)).code =
      #[.storeData 7 0, .mov 8 0, .branchLt 8 5 3 30, .add 9 5 5, .add 10 9 9, .add 9 9 10, .add 9 9 5, .add 9 9 6, .add 9 9 8, .loadData 10 9, .add 9 9 1, .loadData 11 9, .mov 12 10, .branchLt 12 11 14 28, .add 13 5 5, .add 14 13 13, .add 14 14 14, .add 13 14 13, .add 13 13 1, .add 13 13 6, .add 13 13 12, .loadData 13 13, .sub 14 12 10, .add 14 14 1, .add 15 7 13, .storeData 15 14, .add 12 12 1, .goto 13, .add 8 8 1, .goto 2, .halt] := by
  rfl

private theorem qe_p1_shapes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (zeroQDegPhase (hi := hi) (hw := hw)).code =
      #[.mov 8 0, .branchLt 8 5 2 7, .add 9 7 2, .add 9 9 8, .storeData 9 0, .add 8 8 1, .goto 1, .halt] := by
  rfl

private theorem qe_p2_shapes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (countQDegPhase (hi := hi) (hw := hw)).code =
      #[.mov 8 0, .branchLt 8 5 2 35, .add 9 2 2, .add 9 9 9, .add 9 9 8, .loadData 9 9, .add 10 9 1, .add 10 10 1, .add 10 10 1, .add 11 10 1, .loadInput 10 10, .loadInput 11 11, .branchLt 10 11 13 33, .add 12 2 10, .add 12 12 1, .add 12 12 1, .add 12 12 1, .add 12 12 1, .loadInput 12 12, .add 13 2 2, .add 13 13 2, .add 13 13 12, .loadData 13 13, .sub 13 13 1, .add 13 6 13, .loadData 13 13, .add 14 7 2, .add 14 14 13, .loadData 15 14, .add 15 15 1, .storeData 14 15, .add 10 10 1, .goto 12, .add 8 8 1, .goto 1, .halt] := by
  rfl

private theorem qe_p3_shapes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (qStartPrefixPhase (hi := hi) (hw := hw)).code =
      #[.mov 8 0, .mov 9 0, .branchLt 9 5 3 12, .add 10 7 2, .add 10 10 9, .loadData 11 10, .storeData 10 8, .add 12 10 2, .storeData 12 8, .add 8 8 11, .add 9 9 1, .goto 2, .add 12 7 2, .add 12 12 2, .add 12 12 5, .storeData 12 8, .halt] := by
  rfl

private theorem qe_sh_shapes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (scatterHeadCode (hi := hi) (hw := hw)) =
      #[.mov 8 0, .branchLt 8 5 2 128, .add 12 2 2, .add 12 12 12, .add 12 12 8, .loadData 12 12, .add 10 12 1, .add 10 10 1, .add 10 10 1, .add 11 10 1, .loadInput 10 10, .loadInput 11 11, .add 9 5 5, .add 9 9 9, .add 9 6 9, .add 9 9 8, .loadData 9 9, .branchLt 10 11 18 126, .add 12 2 10, .add 12 12 1, .add 12 12 1, .add 12 12 1, .add 12 12 1, .loadInput 12 12, .add 13 2 2, .add 13 13 2, .add 13 13 12, .loadData 13 13, .sub 13 13 1, .add 14 6 13, .loadData 14 14, .add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .storeData 15 14, .add 13 7 13, .loadData 13 13, .add 15 15 1, .storeData 15 13] := by
  rfl

private theorem qe_sm_shapes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (scatterMidCode (hi := hi) (hw := hw)) =
      #[.branchLt 8 14 47 44, .branchLt 14 8 47 45, .mov 12 0, .goto 92, .add 15 5 5, .add 15 15 15, .add 15 15 5, .add 15 15 5, .add 15 15 5, .add 15 15 6, .add 15 15 14, .loadData 12 15, .add 15 15 1, .loadData 13 15, .add 14 12 1, .branchLt 14 13 59 74, .sub 14 13 12, .shr1 14 14, .add 14 12 14, .add 15 5 5, .add 15 15 15, .add 15 15 15, .add 15 15 1, .add 15 15 6, .add 15 15 14, .loadData 15 15, .branchLt 9 15 70 72, .mov 13 14, .goto 57, .mov 12 14, .goto 57, .add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .loadData 14 15, .add 15 5 5, .add 15 15 15, .add 15 15 5, .add 15 15 5, .add 15 15 5, .add 15 15 6, .add 15 15 14, .loadData 14 15, .sub 12 12 14, .add 12 12 1] := by
  rfl

private theorem qe_st_shapes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (scatterTailCode (hi := hi) (hw := hw)) =
      #[.add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .loadData 14 15, .add 14 14 2, .add 14 14 7, .loadData 13 14, .add 15 2 2, .add 15 15 2, .add 15 15 1, .add 15 15 7, .add 15 15 13, .storeData 15 12, .add 12 2 2, .add 12 12 2, .add 12 12 3, .add 12 12 3, .add 12 12 3, .add 12 12 7, .add 12 12 1, .add 12 12 1, .loadData 12 12, .add 15 15 3, .storeData 15 12, .add 15 15 3, .storeData 15 9, .add 13 13 1, .storeData 14 13, .add 10 10 1, .goto 17, .add 8 8 1, .goto 1, .add 8 2 2, .add 8 8 7, .add 8 8 5, .loadData 8 8, .halt] := by
  rfl

private theorem qe_p4_shapes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (scatterQuotientArcsPhase (hi := hi) (hw := hw)).code =
      ⟨(shapeArr (scatterHeadCode (hi := hi) (hw := hw))).toList ++
        ((shapeArr (scatterMidCode (hi := hi) (hw := hw))).toList ++
         (shapeArr (scatterTailCode (hi := hi) (hw := hw))).toList)⟩ := by
  dsimp only [scatterQuotientArcsPhase, Phase.ofLast, scatterQuotientArcsCode, shapeArr]
  simp only [Array.toList_append, List.map_append]

private theorem qe_p4_lit {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    shapeArr (scatterQuotientArcsPhase (hi := hi) (hw := hw)).code =
      #[.mov 8 0, .branchLt 8 5 2 128, .add 12 2 2, .add 12 12 12, .add 12 12 8, .loadData 12 12, .add 10 12 1, .add 10 10 1, .add 10 10 1, .add 11 10 1, .loadInput 10 10, .loadInput 11 11, .add 9 5 5, .add 9 9 9, .add 9 6 9, .add 9 9 8, .loadData 9 9, .branchLt 10 11 18 126, .add 12 2 10, .add 12 12 1, .add 12 12 1, .add 12 12 1, .add 12 12 1, .loadInput 12 12, .add 13 2 2, .add 13 13 2, .add 13 13 12, .loadData 13 13, .sub 13 13 1, .add 14 6 13, .loadData 14 14, .add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .storeData 15 14, .add 13 7 13, .loadData 13 13, .add 15 15 1, .storeData 15 13, .branchLt 8 14 47 44, .branchLt 14 8 47 45, .mov 12 0, .goto 92, .add 15 5 5, .add 15 15 15, .add 15 15 5, .add 15 15 5, .add 15 15 5, .add 15 15 6, .add 15 15 14, .loadData 12 15, .add 15 15 1, .loadData 13 15, .add 14 12 1, .branchLt 14 13 59 74, .sub 14 13 12, .shr1 14 14, .add 14 12 14, .add 15 5 5, .add 15 15 15, .add 15 15 15, .add 15 15 1, .add 15 15 6, .add 15 15 14, .loadData 15 15, .branchLt 9 15 70 72, .mov 13 14, .goto 57, .mov 12 14, .goto 57, .add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .loadData 14 15, .add 15 5 5, .add 15 15 15, .add 15 15 5, .add 15 15 5, .add 15 15 5, .add 15 15 6, .add 15 15 14, .loadData 14 15, .sub 12 12 14, .add 12 12 1, .add 15 2 2, .add 15 15 2, .add 15 15 3, .add 15 15 3, .add 15 15 3, .add 15 15 7, .add 15 15 1, .loadData 14 15, .add 14 14 2, .add 14 14 7, .loadData 13 14, .add 15 2 2, .add 15 15 2, .add 15 15 1, .add 15 15 7, .add 15 15 13, .storeData 15 12, .add 12 2 2, .add 12 12 2, .add 12 12 3, .add 12 12 3, .add 12 12 3, .add 12 12 7, .add 12 12 1, .add 12 12 1, .loadData 12 12, .add 15 15 3, .storeData 15 12, .add 15 15 3, .storeData 15 9, .add 13 13 1, .storeData 14 13, .add 10 10 1, .goto 17, .add 8 8 1, .goto 1, .add 8 2 2, .add 8 8 7, .add 8 8 5, .loadData 8 8, .halt] := by
  rw [qe_p4_shapes, qe_sh_shapes, qe_sm_shapes, qe_st_shapes]
  rfl

private theorem sigma_phase_congr {a b : Array InstrShape} {h1 h2 : Nat}
    {p1 : h1 < a.size} {p2 : h2 < b.size} (ha : a = b) (hh : h1 = h2) :
    (⟨a, ⟨h1, p1⟩⟩ : Σ p : Array InstrShape, Fin p.size) = ⟨b, ⟨h2, p2⟩⟩ := by
  subst ha; subst hh; rfl

private theorem list_cons_congr {α : Type} {a b : α} {xs ys : List α}
    (ha : a = b) (hs : xs = ys) : a :: xs = b :: ys := by
  subst ha; subst hs; rfl

theorem quotientEmit_map_shape {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (quotientEmitProgram (hi := hi) (hw := hw)).map shapeOfInstr = quotientEmitShapes := by
  rw [← shapeArr_eq_map]
  dsimp only [quotientEmitProgram]
  rw [pipeline_map_shape]
  dsimp only [quotientEmitPhases]
  simp only [List.map_cons, List.map_nil]
  have h0 := qe_p0_shapes (hi := hi) (hw := hw)
  have h1 := qe_p1_shapes (hi := hi) (hw := hw)
  have h2 := qe_p2_shapes (hi := hi) (hw := hw)
  have h3 := qe_p3_shapes (hi := hi) (hw := hw)
  have h4 := qe_p4_lit (hi := hi) (hw := hw)
  have hp0 : (initSelfSlotPhase (hi := hi) (hw := hw)).haltPC = 30 := rfl
  have hp1 : (zeroQDegPhase (hi := hi) (hw := hw)).haltPC = 7 := rfl
  have hp2 : (countQDegPhase (hi := hi) (hw := hw)).haltPC = 35 := rfl
  have hp3 : (qStartPrefixPhase (hi := hi) (hw := hw)).haltPC = 16 := rfl
  have hp4 : (scatterQuotientArcsPhase (hi := hi) (hw := hw)).haltPC = 132 := rfl
  apply Eq.trans (congrArg pipelineShape
    (list_cons_congr (sigma_phase_congr (p2 := by decide) h0 hp0)
      (list_cons_congr (sigma_phase_congr (p2 := by decide) h1 hp1)
        (list_cons_congr (sigma_phase_congr (p2 := by decide) h2 hp2)
          (list_cons_congr (sigma_phase_congr (p2 := by decide) h3 hp3)
            (list_cons_congr (sigma_phase_congr (p2 := by decide) h4 hp4) rfl))))))
  rfl

def quotientEmitMasks : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768,
  32768, 40960, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 0, 0, 0, 0, 32768, 32768, 32768, 32768,
  32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768,
  32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768,
  32768, 32768, 32768, 32768, 32768, 32768, 40960, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768, 32768
]

theorem quotientEmit_safe :
    checkSafeRedirect quotientEmitShapes defaultTmp prefixLiveRegs quotientEmitMasks = true := by
  decide

end ConcreteCertificates

end PaperB.RamV14GlobalRedirect
