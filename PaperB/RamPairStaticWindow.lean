module

public import PaperB.RamDecodeDrops
public import PaperB.RamReadWindow
public import PaperB.RamEulerLCA
public import PaperB.RamLevelQuery

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace PaperB.StaticLookup.RamPairStaticWindow

open Machine (Word)
open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout Slot)
open RamWeightedWindow (Scratch)
open RamDataSliceAdapter (liftReg)
open RamReadWindow (localLayout localInput localState localState_reg)
open RamDecodeDrops (regEq)
open RamQuotientSeed (image)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

def common (wide : 1 < 2^bits) (S : Slot workCap) (scratch : Scratch workCap) (pin ptr : Word bits) :
    Phase M :=
  Compare.normalize (RamReadWindow.code (read := S) (scratch := scratch.slot) pin ptr
    (RamEulerLCA.queryPhase wide).code)

/-- Run the ordinary LCA reader in the resident slice. The local
two-word Euler workspace uses the same bounded window as the drop
and occurrence readers. -/
theorem run_common (wide : 1 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (S : Slot workCap) (scratch : Scratch workCap) (pin ptr : Word bits)
    (place : RamReadWindow.Placement S scratch.slot pin ptr s)
    {n length width extra arenaCap : Nat} {root : Fin n} {parent : Fin n → Fin n}
    {depth : Fin n → Nat} (tree : ValidDepthTree root parent depth)
    (tour : EulerColumns root parent length)
    (T : RamStaticEulerTables.Banks length width (extra+1) arenaCap)
    (positive : 0 < width) (lengthFit : length ≤ 2^bits)
    (resident : RamStaticEulerTables.QueryPayload T (localInput S scratch.slot s)
      (fun i => depth (tour.vertex i)) positive (Fin.pos (tour.first root)))
    (firstBase visitBase : Nat) (columns : RamEulerLCA.Columns tour firstBase visitBase (S.view s.data))
    (x y : Fin n)
    (first : (image s).reg 2 = firstBase) (visit : (image s).reg 3 = visitBase)
    (left : (image s).reg 10 = x.val) (right : (image s).reg 11 = y.val)
    (owner : (image s).reg 0 = T.euler.metadata.source+length)
    (micro : (image s).reg 12 = T.micro.base) (control : (image s).reg 13 = T.euler.control)
    (depthBase : (image s).reg 14 = T.euler.metadata.source) :
    ∃ t work a, work ≤ 598 ∧
      run (common wide S scratch pin ptr).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      (image t).reg 0 = a.val ∧ IsForestAncestor parent a x ∧ IsForestAncestor parent a y ∧
      (∀ z, IsForestAncestor parent z x → IsForestAncestor parent z y → IsForestAncestor parent z a) ∧
      (∀ j, j < scratch.base ∨ scratch.base+4 ≤ j → t.data[j]? = s.data[j]?) := by
  let localS := localState S scratch.slot s
  have register (i : Fin 15) : (reg localS i).val = (image s).reg i :=
    congrArg Fin.val (localState_reg S scratch.slot s i)
  obtain ⟨v, _, count, a, bound, ranV, _, _, id, above1, above2, greatest, _⟩ :=
    RamEulerLCA.run_queryPhase wide (localInput S scratch.slot s) tree tour T positive lengthFit resident
      firstBase visitBase columns x y localS (by change 1 < 4; decide)
      ((register 2).trans first) ((register 3).trans visit) ((register 10).trans left)
      ((register 11).trans right) ((register 0).trans owner) ((register 12).trans micro)
      ((register 13).trans control) ((register 14).trans depthBase)
  obtain ⟨u, total, _, cost, _, runU, _, _, simulation, mem⟩ :=
    RamReadWindow.run_inWindow word input s S scratch.slot pin ptr place
      (RamEulerLCA.queryPhase wide).code ranV
  obtain ⟨t, runT, regs, data⟩ := Compare.run_normalize input runU
  refine ⟨t,total+1,a,by omega,runT,?_,above1,above2,greatest,?_⟩
  · exact (regEq regs 0).trans ((congrArg Fin.val (simulation 0)).trans id)
  · intro j outside
    rw [data, mem j outside]

def ancestor (wide : 11 < 2^bits) (S : Slot workCap) (scratch : Scratch workCap) (pin ptr : Word bits) :
    Phase M :=
  Compare.normalize (RamReadWindow.code (read := S) (scratch := scratch.slot) pin ptr
    (RamLevelQuery.queryPhase wide).code)

/-- Run the ordinary level-ancestor reader on the same resident tree
slice. The tree index stays in place during the outer execution. -/
theorem run_ancestor (wide : 11 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (S : Slot workCap) (scratch : Scratch workCap) (pin ptr : Word bits)
    (place : RamReadWindow.Placement S scratch.slot pin ptr s)
    {n length width : Nat} {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
    {order : LadderHeights.Order root parent} {tour : EulerColumns root parent length}
    {positive : 0 < width} {nonempty : 0 < length} {header : Nat}
    (tree : ValidDepthTree root parent depth)
    (resident : RamLevelQuery.Payload (depth := depth) (localInput S scratch.slot s) header tour order
      positive nonempty)
    (x : Fin n) (h : Nat) (above : h ≤ depth x)
    (hFit : h+width < 2^bits) (bFit : width+width < 2^bits)
    (vertex : (image s).reg 3 = x.val) (level : (image s).reg 14 = h)
    (desc : (image s).reg 13 = header) :
    ∃ t work a, work ≤ 414 ∧
      run (ancestor wide S scratch pin ptr).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      (image t).reg 3 = a.val ∧ IsForestAncestor parent a x ∧ depth a = h ∧
      (∀ j, j < scratch.base ∨ scratch.base+4 ≤ j → t.data[j]? = s.data[j]?) := by
  let localS := localState S scratch.slot s
  have register (i : Fin 15) : (reg localS i).val = (image s).reg i :=
    congrArg Fin.val (localState_reg S scratch.slot s i)
  obtain ⟨v, a, count, _, bound, ranV, _, _, id, on, atHeight, _⟩ :=
    RamLevelQuery.run_levelAncestor wide (localInput S scratch.slot s) tree resident x h above hFit bFit localS
      ((register 3).trans vertex) ((register 14).trans level) ((register 13).trans desc)
  obtain ⟨u, total, _, cost, _, runU, _, _, simulation, mem⟩ :=
    RamReadWindow.run_inWindow word input s S scratch.slot pin ptr place
      (RamLevelQuery.queryPhase wide).code ranV
  obtain ⟨t, runT, regs, data⟩ := Compare.run_normalize input runU
  refine ⟨t,total+1,a,by omega,runT,?_,on,atHeight,?_⟩
  · exact (regEq regs 3).trans ((congrArg Fin.val (simulation 3)).trans id)
  · intro j outside
    rw [data, mem j outside]

end PaperB.StaticLookup.RamPairStaticWindow
