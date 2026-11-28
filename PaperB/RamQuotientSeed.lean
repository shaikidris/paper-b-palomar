module

public import PaperB.RamQuotientCopy
public import PaperB.RamQuotientSeedHeader

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 1400

namespace PaperB.StaticLookup.RamQuotientSeed

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamForestProgram.DepthSeek (Records)
open RamWeightedSlices

variable {bits workCap : Nat}

structure Initialized {n : Nat} (P : Placement n workCap) (S : Sources n P.base)
    (top : Nat) (original current : Array (Word bits)) : Prop where
  copied : Readback P S original current
  first : HeaderWords .drops n top P.drops.base current
  lower : HeaderWords .lower n top P.lower.base current
  upper : HeaderWords .upper n top P.upper.base current

structure NativeRows {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat} {F : JumpForest}
    {valid : ValidJumpForest F} (D : RamCanonicalDrops.Numbering H rank F valid)
    (O : Occurrence.Forest F.size) {limit : Nat} (S : Sources F.size limit)
    (orig : Array (Word bits)) : Prop where
  records : Records S.records F orig
  dropTable : ∃ B : RamEndpointRows.Banks F.size orig.size,
    B.rows = S.drops ∧ RamCanonicalDrops.PackedDrops D B orig
  occurrence : Occurrence.Scan.PackedTree O S.occurrence orig

private theorem copiedAt {n : Nat} {P : Placement n workCap} {S : Sources n P.base}
    {x y : Array (Word bits)} (copied : Readback P S x y) (k : CopyKind)
    {j val : Nat} (inside : j < k.length n)
    (old : RamLadder.atCell x (S.readBase k+j) val) :
    RamLadder.atCell y (k.start n (targetBase P k)+j) val := by
  unfold RamLadder.atCell
  rw [copied k j inside]
  exact old

private theorem localAt (slot : Slot workCap) {data : Array (Word bits)} (size : data.size = workCap)
    {addr val : Nat} (inside : addr < slot.words)
    (found : RamLadder.atCell data (slot.base+addr) val) :
    RamLadder.atCell (slot.view data) addr val := by
  unfold RamLadder.atCell
  rw [slot.viewRead size inside]
  exact found

private theorem headerAt {n : Nat} (slot : Slot workCap) (k : HeaderKind) {top : Nat}
    {data : Array (Word bits)} (size : data.size = workCap) (room : 13 ≤ slot.words)
    (header : HeaderWords k n top slot.base data) (i : Fin 13) :
    RamLadder.atCell (slot.view data) i.val (k.fields n top i) :=
  localAt slot size (Nat.lt_of_lt_of_le i.isLt room) (header i)

theorem Initialized.dropSeed
    {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat} {F : JumpForest}
    {valid : ValidJumpForest F} (D : RamCanonicalDrops.Numbering H rank F valid)
    (O : Occurrence.Forest F.size) {P : Placement F.size workCap} {S : Sources F.size P.base}
    {top : Nat} {x y : Array (Word bits)} (size : y.size = workCap)
    (native : NativeRows D O S x) (init : Initialized P S top x y) :
    DropSeed D (P.drops.view y) := by
  have room : 13+3*F.size ≤ P.drops.words := by
    change _ ≤ sliceWords F.size
    unfold sliceWords
    omega
  have actualSize := P.drops.viewSize size
  have stored (j : Nat) (inside : j < 3*F.size) (val : Nat)
      (word : RamLadder.atCell x (S.records+j) val) :
      RamLadder.atCell (P.drops.view y) (sourceBase+j) val := by
    apply localAt P.drops size (by unfold sourceBase; omega)
    have out := copiedAt init.copied .records (j := j) (val := val) inside word
    change RamLadder.atCell y (P.drops.base+13+0*F.size+j) val at out
    unfold sourceBase
    simpa only [Nat.zero_mul, Nat.add_zero, Nat.add_assoc] using out
  have records : Records sourceBase F (P.drops.view y) := by
    refine ⟨native.records.valid, by rw [actualSize]; exact room, ?_, ?_, ?_⟩
    · intro i fit
      exact stored (3*i) (by omega) _ (native.records.parent i fit)
    · intro i fit
      have rd := stored (1+3*i) (by omega) _ (by simpa only [RamLadder.atCell, ← Nat.add_assoc] using native.records.depth i fit)
      simpa only [RamLadder.atCell, ← Nat.add_assoc] using rd
    · intro i fit
      have rd := stored (2+3*i) (by omega) _ (by simpa only [RamLadder.atCell, ← Nat.add_assoc] using native.records.jump i fit)
      simpa only [RamLadder.atCell, ← Nat.add_assoc] using rd
  obtain ⟨B, base, oldDrops⟩ := native.dropTable
  have dropCopy (j : Nat) (inside : j < 5*F.size) (val : Nat)
      (word : RamLadder.atCell x (B.rows+j) val) :
      RamLadder.atCell (P.drops.view y) ((dropBank F.size).rows+j) val := by
    have limit := (dropBank F.size).fits
    apply localAt P.drops size (by change _ < sliceWords F.size; omega)
    have read : RamLadder.atCell x (S.drops+j) val := by rw [← base]; exact word
    have out := copiedAt init.copied .drops (j := j) (val := val) inside read
    change RamLadder.atCell y (P.drops.base+17+3*F.size+j) val at out
    have addr : P.drops.base + ((dropBank F.size).rows+j) = P.drops.base+17+3*F.size+j := by
      change P.drops.base+(13+3*F.size+4+j) = _
      omega
    rwa [addr]
  have drops : RamCanonicalDrops.PackedDrops D (dropBank F.size) (P.drops.view y) := by
    constructor
    intro v
    have atRow := oldDrops.row v
    have idx := (D.packed v).isLt
    refine ⟨dropCopy (5*(D.packed v).val) (by omega) _ atRow.birthLeft, ?_, ?_, ?_, ?_⟩
    · have h := dropCopy (5*(D.packed v).val+1) (by omega) _ (by simpa only [← Nat.add_assoc] using atRow.birthRight)
      simpa only [← Nat.add_assoc] using h
    · have h := dropCopy (5*(D.packed v).val+2) (by omega) _ (by simpa only [← Nat.add_assoc] using atRow.dropLeft)
      simpa only [← Nat.add_assoc] using h
    · have h := dropCopy (5*(D.packed v).val+3) (by omega) _ (by simpa only [← Nat.add_assoc] using atRow.dropRight)
      simpa only [← Nat.add_assoc] using h
    · have h := dropCopy (5*(D.packed v).val+4) (by omega) _ (by simpa only [← Nat.add_assoc] using atRow.weight)
      simpa only [← Nat.add_assoc] using h
  have field := headerAt P.drops .drops size (by omega : 13 ≤ P.drops.words) init.first
  refine ⟨records, drops, ⟨field 0, field 5, field 1, field 2⟩,
    ?_⟩
  rintro ⟨j, bound⟩
  have eq : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact field 6
  · exact field 7
  · exact field 8
  · exact field 9
  · exact field 10
  · exact field 11
  · exact field 12

private theorem occurrenceSeed {n : Nat} {P : Placement n workCap} {S : Sources n P.base}
    {top : Nat} {x y : Array (Word bits)} (size : y.size = workCap)
    (O : Occurrence.Forest n) (native : Occurrence.Scan.PackedTree O S.occurrence x)
    (init : Initialized P S top x y) (upper : Bool) :
    OccurrenceSeed O top ((if upper then P.upper else P.lower).view y) := by
  let slot := if upper then P.upper else P.lower
  have cap : slot.words = sliceWords (4*n+1) := by cases upper <;> rfl
  have move : ∀ j < 16*n+4, y[slot.base+sourceBase+j]? = x[S.occurrence+j]? := by
    cases upper
    · simpa [slot, CopyKind.start, CopyKind.offset, CopyKind.pad, targetBase, sourceBase, Sources.readBase, CopyKind.length, CopyKind.stride, CopyKind.extra]
        using init.copied .lower
    · simpa [slot, CopyKind.start, CopyKind.offset, CopyKind.pad, targetBase, sourceBase, Sources.readBase, CopyKind.length, CopyKind.stride, CopyKind.extra]
        using init.copied .upper
  have packed (j : Nat) (inside : j < 16*n+4) (val : Nat)
      (old : RamLadder.atCell x (S.occurrence+j) val) : RamLadder.atCell (slot.view y) (sourceBase+j) val := by
    apply localAt slot size (by rw [cap]; unfold sourceBase sliceWords; omega)
    unfold RamLadder.atCell
    rw [← Nat.add_assoc, move j inside]
    exact old
  have rows : Occurrence.Scan.PackedTree O sourceBase (slot.view y) := by
    intro v
    obtain ⟨w, cells, shape⟩ := native v
    have fit := v.id.isLt
    refine ⟨w, ⟨packed (4*v.id.val) (by omega) _ cells.parent, ?_, ?_, ?_⟩, shape⟩
    · have a := packed (4*v.id.val+1) (by omega) _ (by simpa only [← Nat.add_assoc] using cells.kind)
      simpa only [← Nat.add_assoc] using a
    · have a := packed (4*v.id.val+2) (by omega) _ (by simpa only [← Nat.add_assoc] using cells.lo)
      simpa only [← Nat.add_assoc] using a
    · have a := packed (4*v.id.val+3) (by omega) _ (by simpa only [← Nat.add_assoc] using cells.hi)
      simpa only [← Nat.add_assoc] using a
  have head : HeaderWords (if upper then .upper else .lower) n top slot.base y := by
    cases upper
    · exact init.lower
    · exact init.upper
  have field := headerAt slot _ size (by rw [cap]; unfold sliceWords; omega) head
  refine ⟨rows, ?_, ?_⟩
  · cases upper
    · exact ⟨field 0, field 5, field 1, field 2⟩
    · exact ⟨field 0, field 5, field 1, field 2⟩
  · rintro ⟨j, bound⟩
    have eq : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases upper <;> exact field 6
    · cases upper <;> exact field 7
    · cases upper <;> exact field 8
    · cases upper <;> exact field 9
    · cases upper <;> exact field 10
    · cases upper <;> exact field 11
    · cases upper <;> exact field 12

theorem Initialized.lowerSeed {n : Nat} {P : Placement n workCap} {S : Sources n P.base}
    {top : Nat} {x y : Array (Word bits)} (size : y.size = workCap)
    (O : Occurrence.Forest n) (native : Occurrence.Scan.PackedTree O S.occurrence x)
    (init : Initialized P S top x y) : OccurrenceSeed O top (P.lower.view y) :=
  occurrenceSeed size O native init false

theorem Initialized.upperSeed {n : Nat} {P : Placement n workCap} {S : Sources n P.base}
    {top : Nat} {x y : Array (Word bits)} (size : y.size = workCap)
    (O : Occurrence.Forest n) (native : Occurrence.Scan.PackedTree O S.occurrence x)
    (init : Initialized P S top x y) : OccurrenceSeed O top (P.upper.view y) :=
  occurrenceSeed size O native init true

end PaperB.StaticLookup.RamQuotientSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 1600

namespace PaperB.StaticLookup.RamQuotientSeed

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamLayoutStraight (Op Image Fits eval)
open RamWeightedSlices (outerLayout Placement sliceWords totalWords)
open RamLadder (atCell)

variable {bits inputCap workCap n : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def headerBase (P : Placement n workCap) : HeaderKind → Nat
  | .drops => P.drops.base
  | .lower => P.lower.base
  | .upper => P.upper.base

def Stable (s t : State M) : Prop :=
  ∀ r : Fin 15, r = 0 ∨ (5 ≤ r.val ∧ r.val ≤ 8) → (image t).reg r = (image s).reg r

theorem header_span (P : Placement n workCap) (k : HeaderKind) :
    P.base ≤ headerBase P k ∧ headerBase P k+13 ≤ P.base+totalWords n := by
  cases k <;> simp [headerBase, Placement.drops, Placement.lower, Placement.upper,
    sliceWords, totalWords] <;> omega

private theorem run_header (wide : 21 < 2^bits) (word : workCap < 2^bits)
    (P : Placement n workCap) (input : Input M) (s : State M) (k : HeaderKind)
    {origin : State M} {S : Sources n P.base} {top : Nat}
    (R : Registers P S top origin) (eq : Stable origin s) (positive : 0 < n) :
    ∃ t, run (installHeader (hi := hi) (hw := hw) wide k).code input 51 (Phase.initial s) =
      some ⟨t, 51⟩ ∧ HeaderWords k n top (headerBase P k) t.data ∧ Stable origin t ∧
      ∀ j, j < headerBase P k ∨ headerBase P k+13 ≤ j → t.data[j]? = s.data[j]? := by
  have endFits := P.fit
  have range := (header_span P k).2
  have room : headerBase P k+13 ≤ workCap := Nat.le_trans range endFits
  have sizeFit : sliceWords (k.nodes n) ≤ workCap := by
    cases k
    · change sliceWords n ≤ workCap
      have fit := P.drops.fits
      change P.base+sliceWords n ≤ workCap at fit
      omega
    · change sliceWords (4*n+1) ≤ workCap
      have fit := P.lower.fits
      change P.lower.base+sliceWords (4*n+1) ≤ workCap at fit
      omega
    · change sliceWords (4*n+1) ≤ workCap
      have fit := P.upper.fits
      change P.upper.base+sliceWords (4*n+1) ≤ workCap at fit
      omega
  have count := (eq 0 (Or.inl rfl)).trans R.count
  have roof := (eq 8 (Or.inr ⟨by decide, by decide⟩)).trans R.ceiling
  have bases : (image s).reg k.dest = headerBase P k := by
    cases k
    · exact (eq 5 (Or.inr ⟨by decide, by decide⟩)).trans R.first
    · exact (eq 6 (Or.inr ⟨by decide, by decide⟩)).trans R.second
    · exact (eq 7 (Or.inr ⟨by decide, by decide⟩)).trans R.third
  obtain ⟨t, ran, payload, frame, keep⟩ :=
    run_installHeader wide word input s k positive room sizeFit count bases roof
  exact ⟨t, ran, payload, fun r old => (keep r old).trans (eq r old), frame⟩

private theorem payload_outside_header (P : Placement n workCap) (k : CopyKind) (h : HeaderKind)
    {j : Nat} (inRange : j < k.length n) :
    let addr := k.start n (targetBase P k)+j
    addr < headerBase P h ∨ headerBase P h+13 ≤ addr := by
  cases k <;> cases h <;>
    simp [headerBase, CopyKind.start, CopyKind.length, CopyKind.offset, CopyKind.pad,
      CopyKind.stride, CopyKind.extra, targetBase, Placement.drops, Placement.lower, Placement.upper,
      sliceWords] at inRange ⊢ <;> omega

private theorem header_order (P : Placement n workCap) :
    P.drops.base+13 ≤ P.lower.base ∧ P.lower.base+13 ≤ P.upper.base := by
  simp [Placement.drops, Placement.lower, Placement.upper, sliceWords] <;> omega

/-- Copy the four payloads and install the header of each weighted window. -/
def prepareWindows (wide : 21 < 2^bits) : Phase M :=
  seedPipeline [copyAll wide, installHeader wide .drops, installHeader wide .lower,
    installHeader wide .upper]

theorem run_prepareWindows (wide : 21 < 2^bits) (word : workCap < 2^bits)
    (P : Placement n workCap) (S : Sources n P.base) (top : Nat)
    (input : Input M) (s : State M) (regs : Registers P S top s) (positive : 0 < n) :
    ∃ t work, work ≤ 240*n+311 ∧
      run (prepareWindows (hi := hi) (hw := hw) wide).code input work (Phase.initial s) =
        some ⟨t, work⟩ ∧ Initialized P S top s.data t.data ∧ Stable s t ∧
      (∀ j, j < P.base ∨ P.base+totalWords n ≤ j → t.data[j]? = s.data[j]?) := by
  obtain ⟨a, wa, _, ca, ra, _, _, regsA, payload, frameA⟩ :=
    run_copyAll wide word P S top input s regs
  obtain ⟨b, rb, first, keepB, frameB⟩ :=
    run_header wide word P input a .drops regsA (fun _ _ => rfl) positive
  obtain ⟨c, rc, lower, keepC, frameC⟩ :=
    run_header wide word P input b .lower regsA keepB positive
  obtain ⟨d, rd, upper, keepD, frameD⟩ :=
    run_header wide word P input c .upper regsA keepC positive
  have phases : PhasesRun input [copyAll wide, installHeader wide .drops, installHeader wide .lower,
      installHeader wide .upper] s (Phase.initial d) (wa+(51+(51+(51+1)))) :=
    .cons ra (.cons rb (.cons rc (.cons rd .nil)))
  obtain ⟨t, _, regsT, dataT, ran, _, _⟩ := run_pipeline phases
  rw [← seedPipeline_code] at ran
  rw [Phase.initial_data] at dataT
  have ordered := header_order P
  refine ⟨t, _, by omega, ran, ?_, ?_, ?_⟩
  · rw [dataT]
    refine ⟨?_, ?_, ?_, upper⟩
    · intro k j inRange
      rw [frameD _ (payload_outside_header P k .upper inRange),
        frameC _ (payload_outside_header P k .lower inRange),
        frameB _ (payload_outside_header P k .drops inRange), payload k j inRange]
    · intro j
      unfold atCell
      have bound := j.isLt
      rw [frameD _ (.inl (by change _ < P.upper.base; omega)),
        frameC _ (.inl (by change _ < P.lower.base; omega))]
      exact first j
    · intro j
      unfold atCell
      have bound := j.isLt
      rw [frameD _ (.inl (by change _ < P.upper.base; omega))]
      exact lower j
  · intro r kept
    unfold image
    change (t.regs[r.val]'_).val = (s.regs[r.val]'_).val
    simp only [regsT]
    change (image d).reg r = (image s).reg r
    rw [keepD r kept]
    rcases kept with h | ⟨low, high⟩
    · subst r
      exact regsA.count.trans regs.count.symm
    · have h : r.val = 5 ∨ r.val = 6 ∨ r.val = 7 ∨ r.val = 8 := by omega
      rcases h with h | h | h | h
      · have r5 : r = 5 := Fin.ext h
        subst r
        exact regsA.first.trans regs.first.symm
      · have r6 : r = 6 := Fin.ext h
        subst r
        exact regsA.second.trans regs.second.symm
      · have r7 : r = 7 := Fin.ext h
        subst r
        exact regsA.third.trans regs.third.symm
      · have r8 : r = 8 := Fin.ext h
        subst r
        exact regsA.ceiling.trans regs.ceiling.symm
  · intro j outside
    have bound (k : HeaderKind) : j < headerBase P k ∨ headerBase P k+13 ≤ j := by
      obtain ⟨left, right⟩ := header_span P k
      omega
    rw [dataT, frameD j (bound .upper), frameC j (bound .lower),
      frameB j (bound .drops), frameA j outside]

end PaperB.StaticLookup.RamQuotientSeed
