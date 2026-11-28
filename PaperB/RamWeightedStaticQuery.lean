module

public import PaperB.RamWeightedStaticTree

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)
open RamLevelTableBuild (pipelinePhase pipelinePhase_code)
open RamStaticTreeBanks (tourWords)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def tailCode (wide : 3 < 2 ^ bits) : Program M :=
  #[.imm 2 ⟨2, by omega⟩, .loadData 2 2, .add 2 2 0, .loadInput 0 2,
    .imm 3 ⟨3, wide⟩, .loadData 3 3, .add 3 3 0, .loadInput 1 3, .halt]

/-- Recover the edge ID at the reconstruction node, then use it to
read the original edge weight. Scratch cells 2 and 3 hold the bases. -/
def tail (wide : 3 < 2 ^ bits) : Phase M :=
  Phase.ofLast (tailCode (hi := hi) (hw := hw) wide) 8 rfl rfl rfl

private theorem input_address (input : Input M) {addr value : Nat}
    (read : atCell input.words addr value) :
    addr < inputCap ∧ ∃ word, input.words[addr]? = some word ∧ word.val = value := by
  obtain ⟨word, found, val⟩ := word_mem_eq_of_map_val read
  refine ⟨?_, word, found, val⟩
  by_cases inside : addr < inputCap
  · exact inside
  · have size : input.words.size = inputCap := input.size_eq
    rw [Array.getElem?_eq_none (by omega : input.words.size ≤ addr)] at found
    cases found

theorem run_tail (wide : 3 < 2 ^ bits) (input : Input M) (s : State M)
    (scratch : 3 < workCap) {labels weights node edge weight : Nat}
    (point : (reg s 0).val = node) (labelBase : atCell s.data 2 labels)
    (weightBase : atCell s.data 3 weights)
    (labelAt : atCell input.words (labels + node) edge)
    (weightAt : atCell input.words (weights + edge) weight) :
    ∃ t, run (tail (hi := hi) (hw := hw) wide).code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      (reg t 0).val = edge ∧ (reg t 1).val = weight ∧ t.data = s.data := by
  let code := tailCode (hi := hi) (hw := hw) wide
  obtain ⟨labelFit, ew, labelRead, eVal⟩ := input_address input labelAt
  obtain ⟨weightFit, ww, weightRead, wVal⟩ := input_address input weightAt
  obtain ⟨a, aStep, aPc, aImm, aKeep, aMem⟩ := step_imm_at (input := input) (code := code)
    (s := Phase.initial s) (d := 2) (w := ⟨2, by omega⟩) rfl (by change 1 < 9; decide)
  have aPc : a.pc = 1 := aPc
  have aAddr : (reg a 2).val = 2 := congrArg Fin.val aImm
  obtain ⟨b, bStep, bPc, bVal, bKeep, bMem⟩ := step_loadData_reg (input := input) (code := code)
    (s := a) (dst := 2) (addrReg := 2) (by rw [aPc]; rfl) (by rw [aPc]; change 2 < 9; decide)
    (by rw [aAddr]; omega) (by rw [aAddr, aMem]; exact labelBase)
  have bPc : b.pc = 2 := bPc.trans (congrArg (·+1) aPc)
  have bNode : (reg b 0).val = node := by rw [bKeep 0 (by decide), aKeep 0 (by decide)]; exact point
  obtain ⟨c, cStep, cPc, cSum, _, cMem⟩ := step_add15_at (input := input) (code := code)
    (s := b) (d := 2) (lhs := 2) (rhs := 0) (by rw [bPc]; rfl) (by rw [bPc]; change 3 < 9; decide)
  have cPc : c.pc = 3 := cPc.trans (congrArg (·+1) bPc)
  have cAddr : (reg c 2).val = labels+node := by
    rw [cSum, WordOps.add_no_wrap _ _ (by rw [bVal, bNode]; omega), bVal, bNode]
  obtain ⟨d, dStep, dPc, dRead, _, dMem⟩ := step_loadInput_at (input := input) (code := code)
    (s := c) (d := 0) (addr := 2) (w := ew) (by rw [cPc]; rfl) (by rw [cPc]; change 4 < 9; decide)
    (by rw [cAddr]; exact labelRead)
  have dPc : d.pc = 4 := dPc.trans (congrArg (·+1) cPc)
  have dEdge : (reg d 0).val = edge := by rw [dRead, eVal]
  obtain ⟨e, eStep, ePc, eImm, eKeep, eMem⟩ := step_imm_at (input := input) (code := code)
    (s := d) (d := 3) (w := ⟨3, wide⟩) (by rw [dPc]; rfl) (by rw [dPc]; change 5 < 9; decide)
  have ePc : e.pc = 5 := ePc.trans (congrArg (·+1) dPc)
  have eAddr : (reg e 3).val = 3 := congrArg Fin.val eImm
  obtain ⟨f, fStep, fPc, fVal, fKeep, fMem⟩ := step_loadData_reg (input := input) (code := code)
    (s := e) (dst := 3) (addrReg := 3) (by rw [ePc]; rfl) (by rw [ePc]; change 6 < 9; decide)
    (by rw [eAddr]; exact scratch)
    (by rw [eAddr, eMem, dMem, cMem, bMem, aMem]; exact weightBase)
  have fPc : f.pc = 6 := fPc.trans (congrArg (·+1) ePc)
  have fEdge : (reg f 0).val = edge := by rw [fKeep 0 (by decide), eKeep 0 (by decide)]; exact dEdge
  obtain ⟨g, gStep, gPc, gSum, gKeep, gMem⟩ := step_add15_at (input := input) (code := code)
    (s := f) (d := 3) (lhs := 3) (rhs := 0) (by rw [fPc]; rfl) (by rw [fPc]; change 7 < 9; decide)
  have gPc : g.pc = 7 := gPc.trans (congrArg (·+1) fPc)
  have gAddr : (reg g 3).val = weights+edge := by
    rw [gSum, WordOps.add_no_wrap _ _ (by rw [fVal, fEdge]; omega), fVal, fEdge]
  obtain ⟨t, tStep, tPc, tRead, tKeep, tMem⟩ := step_loadInput_at (input := input) (code := code)
    (s := g) (d := 1) (addr := 3) (w := ww) (by rw [gPc]; rfl) (by rw [gPc]; change 8 < 9; decide)
    (by rw [gAddr]; exact weightRead)
  have stop : t.pc = 8 := tPc.trans (congrArg (·+1) gPc)
  have halt := step_halt_at (code := code) (input := input) (s := t) (by rw [stop]; rfl)
  have path : Steps code input 8 (Phase.initial s) t :=
    .cons aStep (.cons bStep (.cons cStep (.cons dStep (.cons eStep (.cons fStep
      (.cons gStep (.cons tStep (.zero t))))))))
  refine ⟨t, path.halts halt, ?_, by rw [tRead, wVal], ?_⟩
  · rw [tKeep 0 (by decide), gKeep 0 (by decide)]; exact fEdge
  · rw [tMem, gMem, fMem, eMem, dMem, cMem, bMem, aMem]; rfl

private def setupOps (wide : 3 < 2 ^ bits) : List (Op bits) :=
  [.constant 4 ⟨1, Nat.lt_trans (by decide : 1 < 3) wide⟩, .subtract 7 7 4, .add 10 7 10, .add 11 7 11,
    .constant 4 ⟨2, Nat.lt_trans (by decide : 2 < 3) wide⟩, .store 4 5, .constant 4 ⟨3, wide⟩, .store 4 6]

/-- Convert original vertices to reconstruction leaf IDs and save the
two edge-column addresses across the LCA call. -/
def setup (wide : 3 < 2 ^ bits) : Phase M := RamLayoutStraight.phase (setupOps wide)

private theorem setup_kept (wide : 3 < 2 ^ bits) (I : Image) (r : Fin 15)
    (keep : r ≠ 4 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 11) :
    (eval (setupOps wide) I).reg r = I.reg r := by
  apply RamLayoutStraight.eval_reg_eq
  simp [setupOps, Op.destination, keep.1, keep.2.1, keep.2.2.1, keep.2.2.2]

theorem run_setup (wide : 3 < 2 ^ bits) (input : Input M) (s : State M)
    (scratch : 3 < workCap) {n : Nat} (nodeFit : nodeCount n ≤ 2 ^ bits)
    (x y : Fin n) (count : (reg s 7).val = n)
    (left : (reg s 10).val = x.val) (right : (reg s 11).val = y.val) :
    ∃ t, run (setup (hi := hi) (hw := hw) wide).code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      (reg t 10).val = (leafId x).val ∧ (reg t 11).val = (leafId y).val ∧
      atCell t.data 2 (reg s 5).val ∧ atCell t.data 3 (reg s 6).val ∧
      (∀ r : Fin 15, r ≠ 4 → r ≠ 7 → r ≠ 10 → r ≠ 11 → (reg t r).val = (reg s r).val) := by
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have safe : Fits workCap (setupOps wide) I := by
    simp [setupOps, Fits, Op.fits, Op.eval, Image.setReg, I, count, left, right]
    have xpos := (leafId x).isLt
    have ypos := (leafId y).isLt
    change n-1+x.val < nodeCount n at xpos
    change n-1+y.val < nodeCount n at ypos
    omega
  obtain ⟨u, _, ran, _, _, after⟩ := RamLayoutStraight.run_phase input s (setupOps wide)
    (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨u, ran, ?_, ?_, ?_, ?_, fun r a b c d => (after.1 r).trans
    (setup_kept wide I r ⟨a,b,c,d⟩)⟩
  · rw [after.1 10]
    simp [setupOps, eval, Op.eval, Image.setCell, Image.setReg, I, count, left, leafId]
  · rw [after.1 11]
    simp [setupOps, eval, Op.eval, Image.setCell, Image.setReg, I, count, right, leafId]
  · unfold atCell
    rw [after.2 2]
    rfl
  · unfold atCell
    rw [after.2 3]
    rfl


def query (wide : 3 < 2 ^ bits) : Phase M :=
  pipelinePhase [setup wide, RamEulerLCA.queryPhase (Nat.lt_trans (by decide : 1 < 3) wide), tail wide]

/-- Indirect loads through a certified reconstruction LCA return the
original edge and its weight. The order determines the requested extremum. -/
theorem run_query (wide : 3 < 2 ^ bits) (input : Input M) (s : State M)
    (scratch : 3 < workCap) {n width extra arenaCap : Nat} {root : Fin n}
    {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) {reverse : Bool} {bound : Nat} {weight : Fin n → Nat}
    {xs : List PaperB.PairLookup.Key}
    (sorted : WeightedOrder.Sorted root reverse bound weight xs)
    (bounded : ∀ v, weight v ≤ bound)
    (B : RamStaticEulerTables.Banks (tourWords (nodeCount n)) width (extra+1) arenaCap)
    (positive : 0 < width) (lengthFit : tourWords (nodeCount n) ≤ 2^bits)
    (table : RamStaticEulerTables.QueryPayload B input
      (fun i => (finalDepth T sorted.order) ((buildEulerColumns (final_tree T sorted.order)).vertex i))
      positive (Fin.pos ((buildEulerColumns (final_tree T sorted.order)).first (rootId root))))
    (firstBase visitBase labelsBase weightsBase : Nat)
    (columns : RamEulerLCA.Columns (buildEulerColumns (final_tree T sorted.order)) firstBase visitBase input.words)
    (labelAt : ∀ a : Fin (nodeCount n), atCell input.words (labelsBase + a.val)
      ((final parent sorted.order).label a).val)
    (weightAt : ∀ v : Fin n, atCell input.words (weightsBase + v.val) (weight v))
    (x y : Fin n) (distinct : x ≠ y)
    (count : (reg s 7).val = n) (left : (reg s 10).val = x.val) (right : (reg s 11).val = y.val)
    (first : (reg s 2).val = firstBase) (visit : (reg s 3).val = visitBase)
    (labelAddr : (reg s 5).val = labelsBase) (weightAddr : (reg s 6).val = weightsBase)
    (owner : (reg s 0).val = B.euler.metadata.source + tourWords (nodeCount n))
    (micro : (reg s 12).val = B.micro.base) (control : (reg s 13).val = B.euler.control)
    (depthBase : (reg s 14).val = B.euler.metadata.source) :
    ∃ t states work, ∃ edge : Fin n, work ≤ 168 ∧
      run (query (hi := hi) (hw := hw) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      SuccessfulTrace (query (hi := hi) (hw := hw) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
      tracePeakWords input states = footprint M ∧
      (reg t 0).val = edge.val ∧ (reg t 1).val = weight edge ∧
      edge ≠ root ∧ Separates parent edge x y ∧
      (∀ e, e ≠ root → Separates parent e x y →
        if reverse then weight edge ≤ weight e else weight e ≤ weight edge) := by
  let small : 1 < 2^bits := Nat.lt_trans (by decide : 1 < 3) wide
  have nodeFit : nodeCount n ≤ 2^bits := by
    unfold tourWords at lengthFit
    omega
  obtain ⟨a, start, leftA, rightA, savedLabels, savedWeights, keep⟩ :=
    run_setup wide input s scratch nodeFit x y count left right
  obtain ⟨b, _, wc, z, cost, lca, _, _, got, zl, zr, low, frame⟩ :=
    RamEulerLCA.run_queryPhase small input (final_tree T sorted.order)
      (buildEulerColumns (final_tree T sorted.order)) B positive lengthFit table firstBase visitBase columns
      (leafId x) (leafId y) a (by omega)
      (by rw [keep 2 (by decide) (by decide) (by decide) (by decide), first])
      (by rw [keep 3 (by decide) (by decide) (by decide) (by decide), visit])
      leftA rightA
      ((keep 0 (by decide) (by decide) (by decide) (by decide)).trans owner)
      (by rw [keep 12 (by decide) (by decide) (by decide) (by decide), micro])
      ((keep 13 (by decide) (by decide) (by decide) (by decide)).trans control)
      (by rw [keep 14 (by decide) (by decide) (by decide) (by decide), depthBase])
  obtain ⟨i, join, sep, last⟩ :=
    (replay T sorted.order).lca_last_edge_at T (final_tree T sorted.order) distinct zl zr low
  let edge := sorted.order.edge i
  have label : (final parent sorted.order).label z = edge := by
    rw [join]
    exact (labels T sorted.order).atJoin i
  obtain ⟨c, finish, edgeOut, weightOut, _⟩ :=
    run_tail wide input b scratch (labels := labelsBase) (weights := weightsBase) (edge := edge.val) got
      (by unfold atCell; rw [frame 2 (by decide) (by decide), ← labelAddr]; exact savedLabels)
      (by unfold atCell; rw [frame 3 (by decide) (by decide), ← weightAddr]; exact savedWeights)
      (by rw [← label]; exact labelAt z) (weightAt edge)
  have phases : PhasesRun input [setup wide, RamEulerLCA.queryPhase small, tail wide]
      s (Phase.initial c) (9+(wc+(9+1))) := .cons start (.cons lca (.cons finish .nil))
  obtain ⟨t, states, regs, _, ran, trace, peak⟩ := run_pipeline phases
  simp only [← pipelinePhase_code] at ran trace
  have out (r : Fin 15) : reg t r = reg c r := by
    change t.regs[r.val]'_ = (Phase.initial c).regs[r.val]'_
    simp only [regs]
    rfl
  refine ⟨t, states, _, edge, by omega, ran, trace, peak, by rw [out, edgeOut],
    by rw [out, weightOut], sorted.order.nonroot i, sep, ?_⟩
  intro e real separates
  have rank : sorted.order.rank e ≤ sorted.order.rank edge := by
    change sorted.order.rank e ≤ sorted.order.rank (sorted.order.edge i)
    rw [sorted.order.atRank]
    exact last e real separates
  cases reverse with
  | false => exact sorted.increasing real (sorted.order.nonroot i) rank
  | true => exact sorted.decreasing bounded real (sorted.order.nonroot i) rank

/-- The two edge columns lie in the prefix supplied to the static readers.
    In particular no construction-only word is needed for an edge query. -/
theorem run_fromResident {wordBits n cap queryCap : Nat} (wide : 3 < 2 ^ wordBits)
    (A : Build.Arena n cap) (room : A.columns.limit + 5*nodeCount n ≤ cap)
    {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    (T : ValidDepthTree root parent depth) {reverse : Bool} {bound : Nat} {weight : Fin n → Nat}
    {xs : List PaperB.PairLookup.Key} (sorted : WeightedOrder.Sorted root reverse bound weight xs)
    (bounded : ∀ v, weight v ≤ bound) (queryFit : queryCap ≤ 2 ^ wordBits) (scratch : 3 < queryCap)
    {data : Array (Word wordBits)} (labels : Columns A.columns (final parent sorted.order) data)
    (weights : ∀ v : Fin n, atCell data (A.weights.base+v.val) (weight v))
    (x y : Fin n) (distinct : x ≠ y) :
    let R := TreeRecords.recordBanks A room
    let S := RamTreeSourceDirectory.source R
    let p := RamStaticTreeBanks.placement (nodeCount n) S.limit
    ∀ (arena : p.endOfArena ≤ cap) (word : p.endOfArena < 2 ^ wordBits),
    RamTreeStaticBuild.Resident R arena word (final_tree T sorted.order)
      (final_parent_earlier T sorted.order) queryFit data →
    let idx := RamStaticTreeBanks.banks S (Nat.zero_lt_of_lt (rootId root).isLt) arena
    let limit := idx.header+12
    let limitFit : limit ≤ 2 ^ wordBits := Nat.le_of_lt (Nat.lt_of_le_of_lt (RamStaticTreeBanks.retained_le_arena S) word)
    let L := layout wordBits limit queryCap limitFit queryFit
    ∃ live : limit ≤ data.size,
      let input := RamStaticEulerSeal.prefixInput (hi := limitFit) (hw := queryFit) data live
      ∀ (s : State L), (reg s 7).val = n → (reg s 10).val = x.val → (reg s 11).val = y.val →
      (reg s 2).val = idx.firstBase → (reg s 3).val = idx.visitBase →
      (reg s 5).val = A.columns.labels → (reg s 6).val = A.weights.base →
      (reg s 0).val = idx.euler.euler.metadata.source + tourWords (nodeCount n) →
      (reg s 12).val = idx.euler.micro.base → (reg s 13).val = idx.euler.euler.control →
      (reg s 14).val = idx.euler.euler.metadata.source →
      ∃ (t : State L) (states : List (State L)) (work : Nat), ∃ edge : Fin n, work ≤ 168 ∧
        run (query (hi := limitFit) (hw := queryFit) wide).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
        SuccessfulTrace (query (hi := limitFit) (hw := queryFit) wide).code input (Phase.initial s) states ⟨t, work⟩ ∧
        tracePeakWords input states = footprint L ∧
        (reg t 0).val = edge.val ∧ (reg t 1).val = weight edge ∧
        edge ≠ root ∧ Separates parent edge x y ∧
        (∀ e, e ≠ root → Separates parent e x y →
          if reverse then weight edge ≤ weight e else weight e ≤ weight edge) := by
  intro R S p arena word resident idx limit limitFit L
  obtain ⟨_, live, _, table, columns⟩ := resident
  refine ⟨live, ?_⟩
  intro input s count left right first visit labelAddr weightAddr owner micro control depthBase
  have baseBelow : A.columns.limit ≤ S.limit := by
    change A.columns.limit ≤ (RamTreeSourceDirectory.source (TreeRecords.recordBanks A room)).limit
    simp only [RamTreeSourceDirectory.source, RamTreeSourceDirectory.directoryBase,
      RamTreeTraversal.entryBase, RamTreeTraversal.visitBase, RamTreeTraversal.firstBase,
      RamTreeRecords.Banks.limit, RamTreeRecords.Banks.depth, RamTreeRecords.Banks.rank,
      TreeRecords.recordBanks]
    omega
  have retained : S.limit ≤ limit := by
    change S.limit ≤ (RamStaticTreeBanks.placement (nodeCount n) S.limit).header+12
    dsimp [RamStaticTreeBanks.placement]
    omega
  have labelsIn (z : Fin (nodeCount n)) : atCell input.words (A.columns.labels+z.val)
      ((final parent sorted.order).label z).val := by
    have h := z.isLt
    have col : A.columns.labels + nodeCount n = A.columns.limit := rfl
    unfold atCell
    have addr : A.columns.labels+z.val < limit := by omega
    rw [RamStaticEulerSeal.prefix_read (hi := limitFit) (hw := queryFit) data live addr]
    exact labels.labels z
  have weightsIn (v : Fin n) : atCell input.words (A.weights.base+v.val) (weight v) := by
    have h := v.isLt
    have apart := A.apart
    have par := A.parents.before
    have edges := A.edges.before
    have col : A.columns.base ≤ A.columns.limit := by
      unfold Banks.limit Banks.labels Banks.links Banks.tops Banks.mass
      omega
    unfold atCell
    have addr : A.weights.base+v.val < limit := by omega
    rw [RamStaticEulerSeal.prefix_read (hi := limitFit) (hw := queryFit) data live addr]
    exact weights v
  have lengthFit : tourWords (nodeCount n) ≤ 2^wordBits := by
    have span : tourWords (nodeCount n) ≤ p.endOfArena := by
      dsimp [p, RamStaticTreeBanks.placement]
      omega
    omega
  exact run_query wide input s scratch T sorted bounded idx.euler (blockWidth_pos _) lengthFit
    table idx.firstBase idx.visitBase A.columns.labels A.weights.base columns labelsIn weightsIn
    x y distinct count left right first visit labelAddr weightAddr owner micro control depthBase

end PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery
