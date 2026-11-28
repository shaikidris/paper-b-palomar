module

public import PaperB.RamQuotientCopyOps

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

namespace PaperB.StaticLookup.RamQuotientSeed

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamLayoutStraight (Op Image Fits eval)
open RamWeightedSlices (outerLayout arena dropBank)
open RamForestProgram.RawBuild (rawWorkCap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

inductive HeaderKind where
  | drops
  | lower
  | upper

def HeaderKind.dest : HeaderKind → Fin 15
  | .drops => 5
  | .lower => 6
  | .upper => 7

def HeaderKind.isDrop : HeaderKind → Bool
  | .drops => true
  | .lower | .upper => false

def HeaderKind.nodes (kind : HeaderKind) (n : Nat) : Nat :=
  if kind.isDrop then n else 4*n+1

def HeaderKind.fields (kind : HeaderKind) (n top : Nat) (i : Fin 13) : Nat :=
  let A := arena (kind.nodes n)
  match i.val with
  | 0 => A.parents.parents
  | 1 => A.columns.base
  | 5 => A.edges.base
  | 6 => if kind.isDrop then 13 else 0
  | 7 => if kind.isDrop then (dropBank n).rows+4 else 0
  | 8 => A.weights.base
  | 9 => A.parents.parents
  | 10 => kind.nodes n
  | 11 => if kind.isDrop then 0 else 13
  | 12 => if kind.isDrop then 0 else top
  | _ => 0

def HeaderWords (kind : HeaderKind) (n top base : Nat) (data : Array (Word bits)) : Prop :=
  ∀ i : Fin 13, RamLadder.atCell data (base+i.val) (kind.fields n top i)

private def lit (wide : 21 < 2^bits) (v : Nat) (small : v ≤ 21) : Word bits :=
  ⟨v, Nat.lt_of_le_of_lt small wide⟩

private def valuesOps (wide : 21 < 2^bits) (kind : HeaderKind) : List (Op bits) :=
  [.constant 1 (lit wide 1 (by decide)), .copy 10 0] ++
  (if kind.isDrop then [] else [.add 10 10 10, .add 10 10 10, .add 10 10 1]) ++
  [.copy 11 10, .add 11 11 11, .add 11 11 11, .add 11 11 11, .add 11 11 11, .add 11 11 11,
   .constant 3 (lit wide 17 (by decide)), .add 11 11 3,
   .add 12 11 10, .add 13 12 10, .add 14 13 10, .add 14 14 10, .subtract 14 14 1, .subtract 14 14 1,
   .constant 2 (lit wide 13 (by decide)), .constant 3 0, .constant 4 (lit wide 21 (by decide))] ++
  (if kind.isDrop then [.add 4 4 0, .add 4 4 0, .add 4 4 0] else [])

private def writeSources (kind : HeaderKind) : List (Fin 15) :=
  [12, 14, 3, 3, 3, 13, (if kind.isDrop then 2 else 3), (if kind.isDrop then 4 else 3),
   11, 12, 10, (if kind.isDrop then 3 else 2), (if kind.isDrop then 3 else 8)]


private def storeOps (regs : List (Fin 15)) : List (Op bits) :=
  regs.flatMap (fun r => [.store 9 r, .add 9 9 1])

private theorem store_length (regs : List (Fin 15)) :
    (storeOps (bits := bits) regs).length = 2*regs.length := by
  induction regs with
  | nil => rfl
  | cons r rs ih =>
    simp only [storeOps, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    change 2 + (storeOps (bits := bits) rs).length = _
    rw [ih]
    omega

private theorem store_contract (regs : List (Fin 15)) (I : Image) (base : Nat)
    (ptr : I.reg 9 = base) (one : I.reg 1 = 1) (bound : base+regs.length ≤ workCap)
    (strict : workCap < 2^bits) (fresh : ∀ r ∈ regs, r ≠ 9) :
    let result := eval (storeOps (bits := bits) regs) I
    Fits workCap (storeOps (bits := bits) regs) I ∧
      (∀ j (fit : j < regs.length), result.cell (base+j) = some (I.reg (regs[j]'fit))) ∧
      (∀ j, j < base ∨ base+regs.length ≤ j → result.cell j = I.cell j) ∧
      ∀ r, r ≠ 9 → result.reg r = I.reg r := by
  induction regs generalizing I base with
  | nil => exact ⟨trivial, fun j bad => False.elim (Nat.not_lt_zero j bad), fun _ _ => rfl, fun _ _ => rfl⟩
  | cons head tail ih =>
    let J := (I.setCell base (I.reg head)).setReg 9 (base+1)
    have pass : (Op.add (bits := bits) 9 9 1).eval ((Op.store (bits := bits) 9 head).eval I) = J := by
      simp only [Op.eval]
      change (I.setCell (I.reg 9) (I.reg head)).setReg 9 (I.reg 9+I.reg 1) = _
      rw [ptr, one]
    have jq : J.reg 9 = base+1 := by simp [J, Image.setReg]
    have keep (r : Fin 15) (other : r ≠ 9) : J.reg r = I.reg r := by
      simp [J, Image.setReg, Image.setCell, other]
    have limit : base+1+tail.length ≤ workCap := by simp at bound; omega
    obtain ⟨safe, written, frame, regs⟩ :=
      ih J (base+1) jq ((keep 1 (by decide)).trans one) limit
        (fun r mem => fresh r (List.mem_cons.mpr (Or.inr mem)))
    have suffix : storeOps (bits := bits) (head::tail) =
        Op.store 9 head :: Op.add 9 9 1 :: storeOps (bits := bits) tail := rfl
    have evalEq : eval (storeOps (bits := bits) (head::tail)) I =
        eval (storeOps (bits := bits) tail) J := by
      rw [suffix]
      change eval (storeOps (bits := bits) tail)
        ((Op.add (bits := bits) 9 9 1).eval ((Op.store (bits := bits) 9 head).eval I)) = _
      rw [pass]
    dsimp only
    rw [evalEq]
    refine ⟨?_, ?_, ?_, fun r ne => (regs r ne).trans (keep r ne)⟩
    · rw [suffix]
      change I.reg 9 < workCap ∧ (I.reg 9+I.reg 1 < 2^bits) ∧
        Fits workCap (storeOps (bits := bits) tail)
          ((Op.add (bits := bits) 9 9 1).eval ((Op.store (bits := bits) 9 head).eval I))
      rw [pass, ptr, one]
      exact ⟨by omega, by omega, safe⟩
    · intro j fit
      cases j with
      | zero =>
        rw [Nat.add_zero, frame base (Or.inl (by omega))]
        simp [J, Image.setReg, Image.setCell]
      | succ j =>
        rw [show base+(j+1) = base+1+j by omega, written j (by simpa using fit)]
        exact congrArg some (keep _ (fresh _ (List.getElem_mem fit)))
    · intro j outside
      have safe : j < base+1 ∨ base+1+tail.length ≤ j := by simp at outside; omega
      rw [frame j safe]
      have different : j ≠ base := by simp at outside; omega
      simp [J, Image.setReg, Image.setCell, different]

private def setupOps (wide : 21 < 2^bits) (kind : HeaderKind) : List (Op bits) :=
  valuesOps wide kind ++ [.copy 9 kind.dest]

private def setupHeader (wide : 21 < 2^bits) (kind : HeaderKind) : Phase M :=
  opsPhase (setupOps wide kind)

def installHeader (wide : 21 < 2^bits) (kind : HeaderKind) : Phase M :=
  (setupHeader wide kind).link (opsPhase (storeOps (writeSources kind)))

private theorem headerCost (wide : 21 < 2^bits) (kind : HeaderKind) :
    (setupOps wide kind).length+1+((storeOps (bits := bits) (writeSources kind)).length+1) = 51 := by
  cases kind <;> rfl

private theorem stableLow (wide : 21 < 2^bits) (kind : HeaderKind) (I : Image) (r : Fin 15)
    (keep : r = 0 ∨ (5 ≤ r.val ∧ r.val ≤ 8)) :
    (eval (setupOps wide kind) I).reg r = I.reg r := by
  apply RamLayoutStraight.eval_reg_eq
  have other (j : Fin 15) (neq : j ≠ 0) (span : j.val < 5 ∨ 8 < j.val) : r ≠ j := by
    intro e; rw [e] at keep
    rcases keep with keep | ⟨low, high⟩
    · exact neq keep
    · omega
  cases kind <;>
    simp [setupOps, valuesOps, HeaderKind.isDrop, HeaderKind.dest, Op.destination,
      other 1 (by decide) (by decide), other 2 (by decide) (by decide), other 3 (by decide) (by decide),
      other 4 (by decide) (by decide), other 9 (by decide) (by decide), other 10 (by decide) (by decide),
      other 11 (by decide) (by decide), other 12 (by decide) (by decide), other 13 (by decide) (by decide),
      other 14 (by decide) (by decide)]

set_option linter.unusedSimpArgs false in
/-- Write the arena pointers and all seven local arguments. The three
window bases, original node count and rank ceiling stay live. -/
theorem run_installHeader (wide : 21 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (kind : HeaderKind) {n base top : Nat}
    (positive : 0 < n) (room : base+13 ≤ workCap)
    (sizeFit : RamWeightedSlices.sliceWords (kind.nodes n) ≤ workCap)
    (count : (image s).reg 0 = n) (dest : (image s).reg kind.dest = base)
    (topAt : (image s).reg 8 = top) :
    ∃ t, run (installHeader (hi := hi) (hw := hw) wide kind).code input 51 (Phase.initial s) =
      some ⟨t, 51⟩ ∧ HeaderWords kind n top base t.data ∧
      (∀ j, j < base ∨ base+13 ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 15, r = 0 ∨ (5 ≤ r.val ∧ r.val ≤ 8) → (image t).reg r = (image s).reg r) := by
  let I := image s
  have countI : I.reg 0 = n := count
  have destI : I.reg kind.dest = base := dest
  have safe : Fits workCap (setupOps wide kind) I := by
    cases kind <;> simp [HeaderKind.dest] at destI
    all_goals
      simp [setupOps, valuesOps, Fits, Op.fits, Op.eval, Image.setReg, lit, HeaderKind.dest,
        HeaderKind.isDrop, countI, destI]
      simp [RamWeightedSlices.sliceWords, HeaderKind.nodes, HeaderKind.isDrop] at sizeFit
      omega
  obtain ⟨a, ra, state⟩ := run_ops input s (setupOps wide kind) safe
  let J := image a
  have init : J = eval (setupOps wide kind) I := state
  have ptr : J.reg 9 = base := by
    rw [init]
    cases kind <;> simp [HeaderKind.dest] at destI
    all_goals simp [eval, setupOps, valuesOps, Op.eval, Image.setReg, lit, HeaderKind.dest, HeaderKind.isDrop, destI]
  have one : J.reg 1 = 1 := by rw [init]; cases kind <;> rfl
  have rsLen : (writeSources kind).length = 13 := rfl
  have fresh : ∀ r ∈ writeSources kind, r ≠ 9 := by cases kind <;> decide
  obtain ⟨safeB, wrote, frame, keep⟩ := store_contract (bits := bits) (writeSources kind) J base ptr one
    (by rw [rsLen]; exact room) word fresh
  obtain ⟨b, rb, stateB⟩ := run_ops input a (storeOps (writeSources kind)) safeB
  obtain ⟨t, _, regsT, dataT, ran, _, _⟩ :=
    run_linked_pair (setupHeader wide kind) (opsPhase (storeOps (writeSources kind))).code
      (Nat.zero_lt_of_lt (opsPhase (hi := hi) (hw := hw) (storeOps (writeSources kind))).haltFits) ra rb
  rw [headerCost] at ran
  have same : (image a).cell = (image s).cell := by
    rw [state]
    cases kind <;> rfl
  refine ⟨t, ran, ?_, ?_, ?_⟩
  · intro j
    unfold RamLadder.atCell
    rw [dataT]
    change (image b).cell (base+j.val) = some (kind.fields n top j)
    rw [stateB, wrote j.val (by rw [rsLen]; exact j.isLt)]
    congr 1
    have iv := j.isLt
    have choices : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
        j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 := by omega
    have topI : I.reg 8 = top := topAt
    rcases choices with e | e | e | e | e | e | e | e | e | e | e | e | e
    all_goals
      rw [init]
      cases kind <;>
        simp [eval, setupOps, valuesOps, writeSources, Op.eval, Image.setReg, lit, HeaderKind.dest,
          HeaderKind.isDrop, HeaderKind.nodes, HeaderKind.fields, RamWeightedSlices.arena, RamWeightedSlices.dropBank,
          RamWeightedSlices.sourceBase, Reconstruction.UnionForest.RamMerge.Build.Arena.packed,
          rawWorkCap, countI, topI, e] <;> omega
  · intro j outside
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ e => Fin.ext e)
    rw [dataT]
    change (image b).cell j = (image s).cell j
    rw [stateB, frame j (by rw [rsLen]; exact outside)]
    exact congrFun same j
  · intro r kept
    have ne : r ≠ 9 := by
      intro eq
      rw [eq] at kept
      rcases kept with h | ⟨_, h⟩
      · contradiction
      · exact False.elim (by omega)
    have eq : (image t).reg r = (image b).reg r := by
      unfold image
      change (t.regs[r.val]'_).val = ((Phase.initial b).regs[r.val]'_).val
      simp only [regsT]
      rfl
    rw [eq, stateB, keep r ne, init]
    exact stableLow wide kind I r kept

end PaperB.StaticLookup.RamQuotientSeed
