module

public import PaperB.RamQuotientCopyOps

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace PaperB.StaticLookup.RamQuotientSeed

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Placement sliceWords totalWords)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

structure Sources (n limit : Nat) where
  records : Nat
  drops : Nat
  occurrence : Nat
  recordsFit : records+3*n ≤ limit
  dropsFit : drops+5*n ≤ limit
  occurrenceFit : occurrence+(16*n+4) ≤ limit

def Sources.readBase {n limit : Nat} (S : Sources n limit) : CopyKind → Nat
  | .records => S.records
  | .drops => S.drops
  | .lower | .upper => S.occurrence

theorem Sources.readFit {n limit : Nat} (S : Sources n limit) (k : CopyKind) :
    S.readBase k+k.length n ≤ limit := by
  cases k
  · exact S.recordsFit
  · exact S.dropsFit
  · exact S.occurrenceFit
  · exact S.occurrenceFit

def targetBase (P : Placement n workCap) : CopyKind → Nat
  | .records | .drops => P.drops.base
  | .lower => P.lower.base
  | .upper => P.upper.base

structure Registers (P : Placement n workCap) (S : Sources n P.base) (top : Nat) (s : State M) : Prop where
  count : (image s).reg 0 = n
  records : (image s).reg 2 = S.records
  drops : (image s).reg 3 = S.drops
  occurrence : (image s).reg 4 = S.occurrence
  first : (image s).reg 5 = P.drops.base
  second : (image s).reg 6 = P.lower.base
  third : (image s).reg 7 = P.upper.base
  ceiling : (image s).reg 8 = top

theorem Registers.keep {P : Placement n workCap} {S : Sources n P.base} {top : Nat}
    {s t : State M} (R : Registers P S top s)
    (keep : ∀ r : Fin 15, r.val < 9 → r ≠ 1 → (image t).reg r = (image s).reg r) :
    Registers P S top t :=
  ⟨(keep 0 (by decide) (by decide)).trans R.count,
    (keep 2 (by decide) (by decide)).trans R.records, (keep 3 (by decide) (by decide)).trans R.drops,
    (keep 4 (by decide) (by decide)).trans R.occurrence, (keep 5 (by decide) (by decide)).trans R.first,
    (keep 6 (by decide) (by decide)).trans R.second, (keep 7 (by decide) (by decide)).trans R.third,
    (keep 8 (by decide) (by decide)).trans R.ceiling⟩

theorem copyFits (P : Placement n workCap) (k : CopyKind) :
    P.base ≤ k.start n (targetBase P k) ∧
      k.start n (targetBase P k)+k.length n ≤ P.base+totalWords n := by
  cases k <;> simp [targetBase, CopyKind.start, CopyKind.length, CopyKind.pad, CopyKind.offset,
    CopyKind.stride, CopyKind.extra, Placement.drops, Placement.lower, Placement.upper,
    totalWords, sliceWords] <;> omega

private theorem run_copyOne (wide : 21 < 2^bits) (word : workCap < 2^bits)
    (P : Placement n workCap) (S : Sources n P.base) (top : Nat)
    (input : Input M) (s : State M) (regs : Registers P S top s) (k : CopyKind) :
    ∃ t work, work ≤ 6*k.length n+27 ∧
      run (copy (hi := hi) (hw := hw) wide k).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (∀ j < k.length n, t.data[k.start n (targetBase P k)+j]? = s.data[S.readBase k+j]?) ∧
      (∀ j, j < k.start n (targetBase P k) ∨ k.start n (targetBase P k)+k.length n ≤ j →
        t.data[j]? = s.data[j]?) ∧ Registers P S top t := by
  have source : (image s).reg k.sourceReg = S.readBase k := by
    cases k with
    | records => exact regs.records
    | drops => exact regs.drops
    | lower | upper => exact regs.occurrence
  have dest : (image s).reg k.targetReg = targetBase P k := by
    cases k with
    | records | drops => exact regs.first
    | lower => exact regs.second
    | upper => exact regs.third
  obtain ⟨t, work, cost, ran, readback, frame, keep⟩ :=
    run_copyKind wide word input s k regs.count source dest
      (Nat.le_trans (S.readFit k) (copyFits P k).1) (Nat.le_trans (copyFits P k).2 P.fit)
  exact ⟨t, work, cost, ran, readback, frame, regs.keep keep⟩

def seedPipeline : List (Phase M) → Phase M
  | [] => Phase.ofLast (#[.halt] : Program M) 0 rfl rfl rfl
  | p :: rest => p.link (seedPipeline rest)

theorem seedPipeline_code (ps : List (Phase M)) :
    (seedPipeline ps).code = pipeline ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change join p.code (seedPipeline ps).code p.haltPC p.haltFits =
      join p.code (pipeline ps) p.haltPC p.haltFits
    rw [ih]

def copyAll (wide : 21 < 2^bits) : Phase M :=
  seedPipeline [copy wide .records, copy wide .drops, copy wide .lower, copy wide .upper]

def Readback (P : Placement n workCap) (S : Sources n P.base)
    (original current : Array (Word bits)) : Prop :=
  ∀ k : CopyKind, ∀ j < k.length n,
    current[k.start n (targetBase P k)+j]? = original[S.readBase k+j]?

theorem run_copyAll (wide : 21 < 2^bits) (word : workCap < 2^bits)
    (P : Placement n workCap) (S : Sources n P.base) (top : Nat)
    (input : Input M) (s : State M) (regs : Registers P S top s) :
    ∃ t work states, work ≤ 240*n+157 ∧
      run (copyAll (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (copyAll (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧ Registers P S top t ∧ Readback P S s.data t.data ∧
      (∀ j, j < P.base ∨ P.base+totalWords n ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, wa, ca, ra, rowsA, frameA, regsA⟩ := run_copyOne wide word P S top input s regs .records
  obtain ⟨b, wb, cb, rb, rowsB, frameB, regsB⟩ := run_copyOne wide word P S top input a regsA .drops
  obtain ⟨c, wc, cc, rc, rowsC, frameC, regsC⟩ := run_copyOne wide word P S top input b regsB .lower
  obtain ⟨d, wd, cd, rd, rowsD, frameD, regsD⟩ := run_copyOne wide word P S top input c regsC .upper
  have phases : PhasesRun input [copy wide .records, copy wide .drops, copy wide .lower, copy wide .upper]
      s (Phase.initial d) (wa+(wb+(wc+(wd+1)))) := .cons ra (.cons rb (.cons rc (.cons rd .nil)))
  obtain ⟨t, states, regsT, dataT, ran, trace, peak⟩ := run_pipeline phases
  simp only [← seedPipeline_code] at ran trace
  have before (k : CopyKind) (i : Nat) (lo : i < P.base) :
      i < k.start n (targetBase P k) := Nat.lt_of_lt_of_le lo (copyFits P k).1
  have old (k : CopyKind) (i : Nat) (inRange : i < k.length n) :
      S.readBase k+i < P.base := by have := S.readFit k; omega
  have order (k k' : CopyKind) (separate : k.start n (targetBase P k)+k.length n ≤ k'.start n (targetBase P k'))
      (i : Nat) (inRange : i < k.length n) :
      k.start n (targetBase P k)+i < k'.start n (targetBase P k') := by omega
  have ab : CopyKind.records.start n (targetBase P .records)+CopyKind.records.length n ≤
      CopyKind.drops.start n (targetBase P .drops) := by
    simp [CopyKind.start, CopyKind.length, CopyKind.pad, CopyKind.offset, CopyKind.stride, CopyKind.extra, targetBase] <;> omega
  have bc : CopyKind.drops.start n (targetBase P .drops)+CopyKind.drops.length n ≤
      CopyKind.lower.start n (targetBase P .lower) := by
    simp [CopyKind.start, CopyKind.length, CopyKind.pad, CopyKind.offset, CopyKind.stride, CopyKind.extra,
      targetBase, Placement.drops, Placement.lower, sliceWords]
    omega
  have cd' : CopyKind.lower.start n (targetBase P .lower)+CopyKind.lower.length n ≤
      CopyKind.upper.start n (targetBase P .upper) := by
    simp [CopyKind.start, CopyKind.length, CopyKind.pad, CopyKind.offset, CopyKind.stride, CopyKind.extra,
      targetBase, Placement.lower, Placement.upper, sliceWords]
    omega
  have ac' : CopyKind.records.start n (targetBase P .records)+CopyKind.records.length n ≤
      CopyKind.lower.start n (targetBase P .lower) := by omega
  have ad' : CopyKind.records.start n (targetBase P .records)+CopyKind.records.length n ≤
      CopyKind.upper.start n (targetBase P .upper) := by omega
  have bd : CopyKind.drops.start n (targetBase P .drops)+CopyKind.drops.length n ≤
      CopyKind.upper.start n (targetBase P .upper) := by omega
  have held (r : Fin 15) : (image t).reg r = (image d).reg r := by
    unfold image
    change (t.regs[r.val]'_).val = ((Phase.initial d).regs[r.val]'_).val
    simp only [regsT]
    rfl
  refine ⟨t, _, states, ?_, ran, trace, peak, regsD.keep (fun r _ _ => held r), ?_, ?_⟩
  · simp [CopyKind.length, CopyKind.stride, CopyKind.extra] at ca cb cc cd
    omega
  · intro k j inRange
    rw [dataT, Phase.initial_data]
    cases k with
    | records =>
      rw [frameD _ (Or.inl (order .records .upper ad' j inRange)),
        frameC _ (Or.inl (order .records .lower ac' j inRange)),
        frameB _ (Or.inl (order .records .drops ab j inRange)), rowsA j inRange]
    | drops =>
      have native := old .drops j inRange
      rw [frameD _ (Or.inl (order .drops .upper bd j inRange)),
        frameC _ (Or.inl (order .drops .lower bc j inRange)), rowsB j inRange,
        frameA _ (Or.inl (before .records _ native))]
    | lower =>
      have native := old .lower j inRange
      rw [frameD _ (Or.inl (order .lower .upper cd' j inRange)), rowsC j inRange,
        frameB _ (Or.inl (before .drops _ native)), frameA _ (Or.inl (before .records _ native))]
    | upper =>
      have native := old .upper j inRange
      rw [rowsD j inRange, frameC _ (Or.inl (before .lower _ native)),
        frameB _ (Or.inl (before .drops _ native)), frameA _ (Or.inl (before .records _ native))]
  · intro j outside
    have good (k : CopyKind) :
        j < k.start n (targetBase P k) ∨ k.start n (targetBase P k)+k.length n ≤ j := by
      obtain ⟨l, r⟩ := copyFits P k
      omega
    rw [dataT, Phase.initial_data, frameD j (good .upper), frameC j (good .lower),
      frameB j (good .drops), frameA j (good .records)]

end PaperB.StaticLookup.RamQuotientSeed
