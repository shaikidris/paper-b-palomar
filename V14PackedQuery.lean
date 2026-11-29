module

public import V14PackedROM
public import V14WidthTransport
public import PaperB.RamV14Contract

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14PackedQuery

open RamProgram RamProgram.PackedROM
open OracleContract
open RamV14WidthTransport (instr residentQueryCode concreteQueryCode_resident lcaBaseSize_le laBaseSize_le)
open RamV14QueryDispatch
open StaticLookup.RamOwnerUniformVM (uniformOwnerLookup uniformOwnerCodeLen)

attribute [local irreducible] v14QueryArray residentQueryCode

private theorem pcOffset_le_twice {bits : Nat} (code : Array (Instr bits 15)) (i : Nat) :
    pcOffset code i ≤ 2 * i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    change pcOffset code j + (match code[j]? with | some op => opLen op | none => 1) ≤ 2 * (j + 1)
    have h : (match code[j]? with | some op => opLen op | none => 1) ≤ 2 := by
      split
      next op _ => cases op <;> simp [opLen]
      next _ => decide
    omega

private theorem residentSize_eq :
    residentQueryCode.size = (computeLayoutPCs 5 (by decide) uniformOwnerLookup.codeLen).offHalt + segHaltSize := by
  unfold residentQueryCode
  exact v14QueryArray_size (bits := 5) (by decide) uniformOwnerLookup

private theorem layout_count (bits : Nat) (wide : 24 < 2 ^ bits) (ownerLen : Nat) :
    (computeLayoutPCs bits wide ownerLen).offHalt + segHaltSize =
      212 + lcaSegSize bits wide + 3 * laSegSize bits wide + ownerLen := by
  simp only [computeLayoutPCs, segTSize, segFail0Size, segFail1Size, segCompSize,
    segLCAPrepSize, segCheckDSize, segPrepVSize, segPrepYSize, segUVYSize,
    segSingleSize, segFalseSize, segTrueSize, segHaltSize]
  omega

private theorem queryLayoutArith (a b c : Nat)
    (ha : a ≤ 2000) (hb : b ≤ 2000) (hc : c ≤ 340000) :
    212 + a + 3 * b + c ≤ 400000 := by omega

private theorem lcaSegBound : lcaSegSize 5 (by decide) ≤ 2000 := by
  unfold lcaSegSize
  exact Nat.le_trans (pcOffset_le_twice _ _) (Nat.mul_le_mul_left 2 lcaBaseSize_le)

private theorem laSegBound : laSegSize 5 (by decide) ≤ 2000 := by
  unfold laSegSize
  exact Nat.le_trans (pcOffset_le_twice _ _) (Nat.mul_le_mul_left 2 laBaseSize_le)

private theorem ownerLenBound : uniformOwnerLookup.codeLen ≤ 340000 := by
  change 97 + 50 * 6769 + 50 ≤ 340000
  decide

private theorem queryLayoutBound :
    212 + lcaSegSize 5 (by decide) + 3 * laSegSize 5 (by decide) + uniformOwnerLookup.codeLen ≤ 400000 :=
  queryLayoutArith _ _ _ lcaSegBound laSegBound ownerLenBound

theorem residentQuerySize : residentQueryCode.size ≤ 400000 :=
  Nat.le_trans (Nat.le_of_eq residentSize_eq)
    (Nat.le_trans (Nat.le_of_eq (layout_count 5 (by decide) uniformOwnerLookup.codeLen)) queryLayoutBound)

/-- One immutable query image, fixed before the graph is supplied. -/
def packedQueryROM : Array (Row 21) :=
  pack (residentQueryCode.map (instr (by decide : 5 ≤ 21)))

theorem packedQueryROM_storage : PackedROM.storageWords packedQueryROM ≤ 2000000 := by
  simpa only [packedQueryROM, pack_storage, Array.size_map] using
    Nat.mul_le_mul_left 5 residentQuerySize

private theorem queryROM_fit (bits : Nat) (width : 21 ≤ bits) :
    residentQueryCode.size < 2 ^ bits :=
  Nat.lt_of_le_of_lt residentQuerySize
    (Nat.lt_of_lt_of_le (by decide : 400000 < 2 ^ 21) (Nat.pow_le_pow_right (by decide) width))

private theorem instr_compose {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c)
    (op : Instr a 16) :
    widenInstr bc (instr ab op) = instr (Nat.le_trans ab bc) op := by
  cases op <;> rfl

private theorem packedQuery_image (bits cap : Nat) (width : 21 ≤ bits) (hc : cap ≤ 2 ^ bits)
    (hw : queryWorkCapV14 ≤ 2 ^ bits) (ht : 2 < 2 ^ bits) :
    packedQueryROM.map (Row.widen width) = pack (v14QueryCode uniformOwnerLookup bits cap hc hw ht) := by
  have bound : (residentQueryCode.map (instr (by decide : 5 ≤ 21))).size < 2 ^ 21 := by
    simpa only [Array.size_map] using queryROM_fit 21 (Nat.le_refl _)
  unfold packedQueryROM
  rw [pack_widen width _ (by decide) bound, concreteQueryCode_resident, Array.map_map]
  congr 2
  exact funext (instr_compose (by decide) width)

/-- The phase supplies the query ABI only. The packed interpreter reads
the immutable ROM directly and never constructs a query instruction array. -/
def observePacked (I : WordIndex) (width : 21 ≤ I.bits) (F : FailureSet I.vertices)
    (t : Fin I.vertices) : Option QueryObservation :=
  if h : I.words.size ≤ 2 ^ I.bits ∧ queryWorkCapV14 ≤ 2 ^ I.bits ∧
      2 < 2 ^ I.bits ∧ I.vertices ≤ 2 ^ I.bits then
    let p : SealedQueryR.Phase I.bits 16 :=
      {index := I.words, workCap := queryWorkCapV14, hR := by decide, hI := h.1,
       hWork := h.2.1, code := #[]}
    let s := p.initialState (SealedQuery.Params.encode h.2.2.2 h.2.2.1 F t)
    (runResident packedQueryROM width p.input OracleContractV14.masterQueryFuelV14 s).map fun out =>
      let report := p.report s out
      ⟨report.answer, report.operations⟩
  else none

/-- The packed query has the same answer and core work observation as
the existing program. Record-fetch work and resident storage can now
be included explicitly in the contract. -/
theorem observePacked_execution_eq (I : WordIndex) (width : 21 ≤ I.bits)
    (F : FailureSet I.vertices) (t : Fin I.vertices) :
    observePacked I width F t = OracleContractV14.executeQueryV14
      (v14QueryCode uniformOwnerLookup) I F t := by
  unfold observePacked OracleContractV14.executeQueryV14
  split
  next h =>
    have fit : (v14QueryCode uniformOwnerLookup I.bits I.words.size h.1 h.2.1 h.2.2.1).size < 2 ^ I.bits := by
      rw [concreteQueryCode_resident, Array.size_map]
      exact queryROM_fit I.bits width
    have wide : 16 ≤ 2 ^ I.bits := Nat.le_trans (by decide : 16 ≤ 2 ^ 21)
      (Nat.pow_le_pow_right (by decide) width)
    let p : SealedQueryR.Phase I.bits 16 :=
      {index := I.words, workCap := queryWorkCapV14, hR := by decide, hI := h.1,
       hWork := h.2.1, code := #[]}
    let s := p.initialState (SealedQuery.Params.encode h.2.2.2 h.2.2.1 F t)
    let code := v14QueryCode uniformOwnerLookup I.bits I.words.size h.1 h.2.1 h.2.2.1
    have runEq : runResident packedQueryROM width p.input OracleContractV14.masterQueryFuelV14 s =
        run code p.input OracleContractV14.masterQueryFuelV14 s :=
      runResident_eq packedQueryROM width code p.input wide fit
        (packedQuery_image I.bits I.words.size width h.1 h.2.1 h.2.2.1) _ s
    let report (out : Result p.layout) : QueryObservation :=
      ⟨(p.report s out).answer, (p.report s out).operations⟩
    apply Eq.trans (congrArg (Option.map report) runEq)
    simp only [SealedQueryR.Phase.observe]
    let view (o : SealedQuery.Observation) : QueryObservation :=
      ⟨o.answer, o.operations⟩
    exact (Option.map_map view (p.report s)
      (run code p.input OracleContractV14.masterQueryFuelV14 s)).symm
  next => rfl

structure ChargedObservation where
  answer : Bool
  operations : Nat
  liveWords : Nat

/-- A conservative word-RAM charge for a core transition allows five
ROM reads, address arithmetic, opcode tests and dispatch, register field
decoding, and the core instruction. Initialization is covered by the
same factor. The final unit accounts for the answer read. -/
def observeCharged (I : WordIndex) (width : 21 ≤ I.bits) (F : FailureSet I.vertices)
    (t : Fin I.vertices) : Option ChargedObservation :=
  (observePacked I width F t).map fun q =>
    ⟨q.answer, 64 * q.operations + 1,
      I.words.size + 16 + 64 + 16 + PackedROM.storageWords packedQueryROM⟩

/-- Exact transfer from the checked query answer, including the additional
work budget and the resident code in the live-word bound. -/
theorem observeCharged_of_success (I : WordIndex) (width : 21 ≤ I.bits)
    (F : FailureSet I.vertices) (t : Fin I.vertices) {q : QueryObservation} {budget : Nat}
    (ran : OracleContractV14.executeQueryV14 (v14QueryCode uniformOwnerLookup) I F t = some q)
    (work : q.operations ≤ budget) :
    ∃ out, observeCharged I width F t = some out ∧ out.answer = q.answer ∧
      out.operations ≤ 64 * budget + 1 ∧ out.liveWords ≤ I.words.size + 2000096 := by
  refine ⟨⟨q.answer, 64 * q.operations + 1,
    I.words.size + 16 + 64 + 16 + PackedROM.storageWords packedQueryROM⟩, ?_, rfl, ?_, ?_⟩
  · rw [observeCharged, observePacked_execution_eq, ran]
    rfl
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 64 work) 1
  · have bound := packedQueryROM_storage
    change I.words.size + 16 + 64 + 16 + PackedROM.storageWords packedQueryROM ≤ _
    omega

end PaperB.RamV14PackedQuery

#print axioms PaperB.RamV14PackedQuery.observePacked_execution_eq
#print axioms PaperB.RamV14PackedQuery.packedQueryROM_storage
#print axioms PaperB.RamV14PackedQuery.observeCharged_of_success
