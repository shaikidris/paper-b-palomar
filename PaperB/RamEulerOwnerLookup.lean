module

public import PaperB.RamStaticEulerTables

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerOwnerLookup

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open WordOps (add_no_wrap)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- From the immutable owner bank and an Euler position, return the
descriptor address, start, inclusive end, shape and minimum-position
cell. Only registers 2–8 are written. -/
private def queryCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.add 7 0 1, .loadInput 2 7, .loadInput 3 2, .imm 8 ⟨1, wide⟩,
    .add 7 2 8, .loadInput 4 7, .add 7 7 8, .loadInput 5 7, .add 7 7 8,
    .loadInput 6 7, .halt]

def queryPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (queryCode (hi := hi) (hw := hw) wide) 10 rfl rfl rfl

abbrev callerRegister (r : Fin 15) : Prop := r.val < 2 ∨ 9 ≤ r.val

private theorem caller_ne {r written : Fin 15} (p : callerRegister r)
    (lower : 2 ≤ written.val) (upper : written.val < 9) : r ≠ written := by
  intro same
  subst r
  unfold callerRegister at p
  omega

private theorem cell_fits (input : Input M) {a v : Nat}
    (read : (input.words[a]?).map Fin.val = some v) : a < inputCap := by
  obtain ⟨w, found, _⟩ := word_mem_eq_of_map_val read
  have fit := (Array.getElem?_eq_some_iff.mp found).1
  change a < input.words.size at fit
  rwa [input.size_eq] at fit

private theorem loadCell (wide : 1 < 2 ^ bits) (input : Input M)
    {s : State M} {pc addr value : Nat} {dst pointer : Fin 15}
    (loc : s.pc = pc)
    (fetch : (queryCode (hi := hi) (hw := hw) wide)[pc]? = some (.loadInput dst pointer))
    (next : pc + 1 < 11) (address : (reg s pointer).val = addr)
    (read : (input.words[addr]?).map Fin.val = some value) :
    ∃ t, step (queryCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = pc + 1 ∧ (reg t dst).val = value ∧
      (∀ r : Fin 15, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨word, cell, wordVal⟩ := word_mem_eq_of_map_val read
  obtain ⟨t, load, pcT, out, keep, memory⟩ := step_loadInput_at (input := input)
    (code := queryCode (hi := hi) (hw := hw) wide) (s := s) (d := dst) (addr := pointer)
    (loc.symm ▸ fetch) (by rw [loc]; exact next) (by rw [address]; exact cell)
  exact ⟨t, load, pcT.trans (congrArg (· + 1) loc), by rw [out, wordVal], keep, memory⟩

private theorem addAddress (wide : 1 < 2 ^ bits) (input : Input M)
    {s : State M} {pc x y : Nat} {a b : Fin 15} (loc : s.pc = pc)
    (fetch : (queryCode (hi := hi) (hw := hw) wide)[pc]? = some (.add 7 a b))
    (next : pc + 1 < 11) (left : (reg s a).val = x) (right : (reg s b).val = y)
    (fits : x + y < inputCap) :
    ∃ t, step (queryCode (hi := hi) (hw := hw) wide) input s = some (.next t) ∧
      t.pc = pc + 1 ∧ (reg t 7).val = x + y ∧
      (∀ r : Fin 15, r ≠ 7 → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, add, pcT, sum, keep, memory⟩ := step_add15_at (input := input)
    (code := queryCode (hi := hi) (hw := hw) wide) (s := s) (d := 7) (lhs := a) (rhs := b)
    (loc.symm ▸ fetch) (by rw [loc]; exact next)
  have fit : (reg s a).val + (reg s b).val < 2 ^ bits := by rw [left, right]; omega
  exact ⟨t, add, pcT.trans (congrArg (· + 1) loc), by rw [sum, add_no_wrap _ _ fit, left, right],
    keep, memory⟩

private theorem readOffset (wide : 1 < 2 ^ bits) (input : Input M)
    {s : State M} {pc base value : Nat} {a d : Fin 15} (loc : s.pc = pc)
    (add : (queryCode (hi := hi) (hw := hw) wide)[pc]? = some (.add 7 a 8))
    (fetch : (queryCode (hi := hi) (hw := hw) wide)[pc + 1]? = some (.loadInput d 7))
    (next : pc + 2 < 11) (baseReg : (reg s a).val = base) (one : (reg s 8).val = 1)
    (read : (input.words[base + 1]?).map Fin.val = some value) (distinct : d ≠ 7) :
    ∃ t, Steps (queryCode (hi := hi) (hw := hw) wide) input 2 s t ∧
      t.pc = pc + 2 ∧ (reg t d).val = value ∧ (reg t 7).val = base + 1 ∧
      (∀ r : Fin 15, r ≠ d → r ≠ 7 → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨u, address, upc, ptr, keepU, frameU⟩ :=
    addAddress wide input loc add (by omega) baseReg one (cell_fits input read)
  obtain ⟨t, load, tpc, cell, keepT, frameT⟩ :=
    loadCell wide input upc fetch next ptr read
  exact ⟨t, .cons address (.cons load (.zero t)), tpc, cell, by rw [keepT 7 distinct.symm, ptr],
    fun r h₁ h₂ => (keepT r h₁).trans (keepU r h₂), frameT.trans frameU⟩

/-- Return all four descriptor words and the owner pointer in a fixed
eleven-instruction read-only query. -/
theorem run_queryPhase (wide : 1 < 2 ^ bits) (input : Input M)
    (s : State M) (ownerBase position descriptor lo last shape positionCell : Nat)
    (baseReg : (reg s 0).val = ownerBase) (positionReg : (reg s 1).val = position)
    (owner : (input.words[ownerBase + position]?).map Fin.val = some descriptor)
    (start : (input.words[descriptor]?).map Fin.val = some lo)
    (stop : (input.words[descriptor + 1]?).map Fin.val = some last)
    (codeWord : (input.words[descriptor + 2]?).map Fin.val = some shape)
    (pos : (input.words[descriptor + 3]?).map Fin.val = some positionCell) :
    ∃ t, run (queryPhase (hi := hi) (hw := hw) wide).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      (reg t 2).val = descriptor ∧ (reg t 3).val = lo ∧ (reg t 4).val = last ∧
      (reg t 5).val = shape ∧ (reg t 6).val = positionCell ∧
      t.data = s.data ∧ (∀ r, callerRegister r → reg t r = reg s r) := by
  let code := queryCode (hi := hi) (hw := hw) wide
  obtain ⟨a, address, apc, ptr, keepA, dataA⟩ :=
    addAddress wide input (s := Phase.initial s) (pc := 0) (a := 0) (b := 1) rfl rfl
      (by decide) baseReg positionReg (cell_fits input owner)
  obtain ⟨b, loadOwner, bpc, header, keepB, dataB⟩ :=
    loadCell wide input (pc := 1) (dst := 2) (pointer := 7) apc rfl (by decide) ptr owner
  obtain ⟨c, loadStart, cpc, left, keepC, dataC⟩ :=
    loadCell wide input (pc := 2) (dst := 3) (pointer := 2) bpc rfl (by decide) header start
  obtain ⟨d, init, dpc, unit, keepD, dataD⟩ := step_imm_at (input := input) (code := code)
    (s := c) (d := 8) (w := ⟨1, wide⟩) (by rw [cpc]; rfl) (by rw [cpc]; change 4 < 11; decide)
  have addrD : (reg d 2).val = descriptor := by rw [keepD 2 (by decide), keepC 2 (by decide), header]
  have unitD : (reg d 8).val = 1 := by rw [unit]
  obtain ⟨e, readEnd, epc, right, ptrE, keepE, dataE⟩ :=
    readOffset wide input (pc := 4) (a := 2) (d := 4)
      (dpc.trans (congrArg (· + 1) cpc)) rfl rfl (by decide) addrD unitD stop (by decide)
  have oneE : (reg e 8).val = 1 := by rw [keepE 8 (by decide) (by decide), unitD]
  obtain ⟨f, readShape, fpc, shapeF, ptrF, keepF, dataF⟩ :=
    readOffset wide input (pc := 6) (a := 7) (d := 5)
      epc rfl rfl (by decide) ptrE oneE codeWord (by decide)
  have oneF : (reg f 8).val = 1 := by rw [keepF 8 (by decide) (by decide), oneE]
  obtain ⟨t, readPosition, tpc, cell, _, keepT, dataT⟩ :=
    readOffset wide input (pc := 8) (a := 7) (d := 6)
      fpc rfl rfl (by decide) ptrF oneF pos (by decide)
  have path : Steps code input 10 (Phase.initial s) t :=
    (((Steps.cons address (.cons loadOwner (.cons loadStart (.cons init (.zero d))))).append readEnd).append
      readShape).append readPosition
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  refine ⟨t, path.halts halt, ?_, ?_, ?_, ?_, cell,
    dataT.trans (dataF.trans (dataE.trans (dataD.trans (dataC.trans (dataB.trans dataA))))), ?_⟩
  · rw [keepT 2 (by decide) (by decide), keepF 2 (by decide) (by decide),
      keepE 2 (by decide) (by decide), addrD]
  · rw [keepT 3 (by decide) (by decide), keepF 3 (by decide) (by decide),
      keepE 3 (by decide) (by decide), keepD 3 (by decide), left]
  · rw [keepT 4 (by decide) (by decide), keepF 4 (by decide) (by decide), right]
  · rw [keepT 5 (by decide) (by decide), shapeF]
  · intro r h
    have notTwo : r ≠ 2 := caller_ne h (by decide) (by decide)
    have notThree : r ≠ 3 := caller_ne h (by decide) (by decide)
    have notFour : r ≠ 4 := caller_ne h (by decide) (by decide)
    have notFive : r ≠ 5 := caller_ne h (by decide) (by decide)
    have notSix : r ≠ 6 := caller_ne h (by decide) (by decide)
    have notSeven : r ≠ 7 := caller_ne h (by decide) (by decide)
    have notEight : r ≠ 8 := caller_ne h (by decide) (by decide)
    exact (keepT r notSix notSeven).trans ((keepF r notFive notSeven).trans
      ((keepE r notFour notSeven).trans ((keepD r notEight).trans
        ((keepC r notThree).trans ((keepB r notTwo).trans (keepA r notSeven))))))

/-- The descriptor registers point to the canonical block containing
the given Euler position and to its exact shape code. -/
structure DescriptorAt {length width arenaCap : Nat}
    (B : RamBlockMetadata.Banks length (blockCount length width) arenaCap)
    (values : Fin length → Nat) (k : Fin (blockCount length width)) (s : State M) : Prop where
  descriptor : (reg s 2).val = B.descriptor + 4 * k.val
  start : (reg s 3).val = k.val * width
  last : (reg s 4).val = RamBlockMetadata.blockLast k
  shape : ∃ fits : k.val * width + (RamBlockMetadata.blockLast k + 1 - k.val * width) ≤ length,
    ∃ small : RamBlockMetadata.blockLast k + 1 - k.val * width ≤ width,
      (reg s 5).val = (blockShape values (k.val * width)
        (RamBlockMetadata.blockLast k + 1 - k.val * width) fits small).val
  positionCell : (reg s 6).val = B.positionMinimum + k.val

/-- The physical owner lookup returns the partition's actual containing
block and its record. It neither changes nor allocates working words. -/
theorem run_position (wide : 1 < 2 ^ bits) (input : Input M) {length width arenaCap : Nat}
    (B : RamBlockMetadata.Banks length (blockCount length width) arenaCap)
    (values : Fin length → Nat) (positive : 0 < width) (nonempty : 0 < length) (i : Fin length)
    (s : State M) (owner : (reg s 0).val = B.source + length) (position : (reg s 1).val = i.val)
    (sealed : ∀ k, RamBlockMetadata.BlockPublished B values k input.words) :
    ∃ t, run (queryPhase (hi := hi) (hw := hw) wide).code input 11 (Phase.initial s) = some ⟨t, 11⟩ ∧
      DescriptorAt B values ((uniformPartition length width positive nonempty).owner i) t ∧
      t.data = s.data ∧ (∀ r, callerRegister r → reg t r = reg s r) := by
  let P := uniformPartition length width positive nonempty
  let k := P.owner i
  have contained := P.contains i
  have blockStart : P.start k = k.val * width := by
    simp only [P, uniformPartition, Array.getElem_ofFn]
  have blockStop : P.stop k = min ((k.val + 1) * width) length := by
    simp only [P, uniformPartition, Array.getElem_ofFn]
  have lower : k.val * width ≤ i.val := by
    rw [← blockStart]
    exact contained.1
  have upper : i.val < min (k.val * width + width) length := by
    have inside : i.val < min ((k.val + 1) * width) length := by
      rw [← blockStop]
      exact contained.2
    rwa [Nat.succ_mul] at inside
  have last : i.val ≤ RamBlockMetadata.blockLast k := by
    unfold RamBlockMetadata.blockLast
    omega
  obtain ⟨_, fits, small, _, row⟩ := (sealed k).minPos
  obtain ⟨t, ran, descriptor, first, stop, shape, cell, memory, keep⟩ :=
    run_queryPhase wide input s _ _ _ _ _ _ _ owner position (row.owner i.val lower last)
      row.start row.stop row.code row.positionCell
  exact ⟨t, ran, ⟨descriptor, first, stop, ⟨fits, small, shape⟩, cell⟩, memory, keep⟩

end PaperB.StaticLookup.RamEulerOwnerLookup
