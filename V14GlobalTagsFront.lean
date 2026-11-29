module

public import V14TaggedStages
public import V14TaggedRedirect

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperB.RamV14GlobalTags

open Machine (Word)
open RamProgram RamProgram.FixedROM RamProgram.PackedROM
open RamV14WidthTransport RamV14ProgramTags RamV14TaggedStages RamV14TaggedRedirect
open RamV14GlobalPack RamV14GlobalRedirect RamV14GlobalBuild RamDagReach RamReducibleFilter
open RamDataSliceAdapter (liftProgram)
open StaticLookup.RamGlobalStaticTree (globalStaticTreePhase)

def tagJoinAt {small : Nat} (left right : Array (Slot small)) (pc : Nat) : Array (Slot small) :=
  left.setIfInBounds pc (.fixed (.goto left.size)) ++ right.map (Slot.relocate left.size)

def tagLink {small : Nat} (left right : Array (Slot small)) : Array (Slot small) :=
  tagJoinAt left right (left.size - 1)

theorem exec_tagJoinAt {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : small ≤ bits) (args : Parameters bits)
    (base tail : Array (Slot small)) (pc pc' : Nat)
    (first second : Program (layout16 bits inputCap workCap hi hw))
    (firstEq : base.map (Slot.exec width args) = first)
    (secondEq : tail.map (Slot.exec width args) = second)
    (pcEq : pc = pc') (valid : pc' < first.size) :
    (tagJoinAt base tail pc).map (Slot.exec width args) = join first second pc' valid := by
  subst pc'
  have length : base.size = first.size := by
    simpa only [Array.size_map] using congrArg (fun a : Array (Instr bits 16) => a.size) firstEq
  have inside : pc < base.size := by rwa [length]
  have same : tagJoinAt base tail pc = tagJoin base tail pc inside := by
    unfold tagJoinAt tagJoin Array.setIfInBounds
    rw [dite_eq_left inside]
  rw [same]
  have exactJoin := exec_join (hi := hi) (hw := hw) width args base tail pc inside
  rw [exactJoin]
  congr

theorem exec_tagLink {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : small ≤ bits) (args : Parameters bits)
    {base tail : Array (Slot small)} {first second : Program (layout16 bits inputCap workCap hi hw)}
    (firstEq : base.map (Slot.exec width args) = first)
    (secondEq : tail.map (Slot.exec width args) = second)
    (valid : 0 < first.size) :
    (tagLink base tail).map (Slot.exec width args) = joinHalt first second valid := by
  have length : base.size = first.size := by
    simpa only [Array.size_map] using congrArg (fun a : Array (Instr bits 16) => a.size) firstEq
  exact exec_tagJoinAt width args base tail _ _ first second firstEq secondEq
    (congrArg (fun n => n - 1) length) (Nat.sub_lt valid Nat.one_pos)

private def baseDfs :=
  reducibleDfsAndFilterPhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 5 ≤ 2 ^ 21)

private theorem dfsWidth {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) (fit : 5 ≤ 2 ^ bits) :
    PhaseWidth width baseDfs (reducibleDfsAndFilterPhase (hi := hi) (hw := hw) fit) := by
  apply phaseWidth_of_code width
  unfold baseDfs
  rw [reducibleDfsAndFilterPhase_code, reducibleDfsAndFilterPhase_code]
  exact reducibleDfsAndFilterProgram_width (hi := hi) (hw := hw) fit width

def tagged1ab : Array (Slot 21) :=
  tagJoinAt (baseDfs.code.map Slot.fixed)
    ((copyFiltAndClearCode (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 5 ≤ 2 ^ 21)).map Slot.fixed)
    baseDfs.haltPC

def tagged2a : Array (Slot 21) :=
  taggedStride defaultTmp
    (dagReachKahnProgram (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 5 ≤ 2 ^ 21))

def tagged2b : Array (Slot 21) :=
  (prepDenseInCode (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 5 ≤ 2 ^ 21)).map Slot.fixed

def tagged3 : Array (Slot 21) :=
  taggedLift ⟨0, by decide⟩
    (globalStaticTreePhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21)).code

def tagged12ab : Array (Slot 21) := tagLink (tagLink tagged1ab tagged2a) tagged2b

def taggedFront : Array (Slot 21) := tagLink (tagLink tagged12ab tagged3) tagged3b

open Lean in
local macro "p12ab" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," n:term "," m:term
    "," wide:term "," hbits:term "," pref:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamV14GlobalBuild 0) ++ `PaperB.RamV14GlobalBuild.v14Code12ab
  `(@$(mkIdent name) $b $i $w $hi $hw $n $m $wide $hbits $pref)

open Lean in
local macro "global_front" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," n:term "," m:term
    "," wide:term "," hbits:term "," pref:term "," gti:term "," gtw:term "," ptr:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamV14GlobalBuild 0) ++ `PaperB.RamV14GlobalBuild.v14FrontCode
  `(@$(mkIdent name) $b $i $w $hi $hw $n $m $wide $hbits $pref $gti $gtw $ptr)

open Lean Elab Tactic in
local elab "unfold_global" which:ident : tactic => do
  let root := (Name.num `_private.PaperB.RamV14GlobalBuild 0) ++ `PaperB.RamV14GlobalBuild
  evalTactic (← `(tactic| unfold $(mkIdent (Name.str root which.getId.toString))))

theorem exec_tagged1ab {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) (args : Parameters bits) (fit : 5 ≤ 2 ^ bits) :
    tagged1ab.map (Slot.exec width args) =
      join (reducibleDfsAndFilterPhase (hi := hi) (hw := hw) fit).code (copyFiltAndClearCode fit)
        (reducibleDfsAndFilterPhase (hi := hi) (hw := hw) fit).haltPC
        (reducibleDfsAndFilterPhase (hi := hi) (hw := hw) fit).haltFits := by
  unfold tagged1ab
  have dfs := dfsWidth (hi := hi) (hw := hw) width fit
  exact exec_tagJoinAt width args _ _ _ _ _ _
    ((exec_fixed width args _).trans dfs.1)
    ((exec_fixed width args _).trans (copyFiltAndClearCode_width (hi := hi) (hw := hw) fit width))
    dfs.2 (reducibleDfsAndFilterPhase (hi := hi) (hw := hw) fit).haltFits

theorem exec_tagged12ab {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) (args : Parameters bits) (n m : Nat)
    (wide : 32 ≤ 2 ^ bits) (fits : workCap < 2 ^ bits) (pref : prefixCapV14 n m ≤ workCap)
    (filterBase : args.filteredArena.val = filtBaseV14 n m) :
    tagged12ab.map (Slot.exec width args) = p12ab(bits,inputCap,workCap,hi,hw,n,m,wide,fits,pref) := by
  unfold tagged12ab
  unfold_global v14Code12ab
  dsimp only
  have fit : 5 ≤ 2 ^ bits := Nat.le_trans (by decide : 5 ≤ 32) wide
  have work : prefixCapV14 n m ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_of_le_of_lt pref fits)
  have tag := exec_taggedStride width args defaultTmp
    (dagReachKahnProgram (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 5 ≤ 2 ^ 21))
  rw [dagReachKahnProgram_width (hi := hi) (hw := work) fit width] at tag
  let val : Word bits := ⟨filtBaseV14 n m, by unfold filtBaseV14; rw [← prefixCapV14]; omega⟩
  have same : args.filteredArena = val := Fin.ext filterBase
  rw [same] at tag
  apply exec_tagLink width args
  · apply exec_tagLink width args
    · exact exec_tagged1ab (hi := hi) (hw := hw) width args fit
    · exact tag
  · exact (exec_fixed width args _).trans (prepDenseInCode_width (hi := hi) (hw := hw) fit width)

private theorem intoLiftProgram {bits inputCap workCap subIn subWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hsi : subIn ≤ 2 ^ bits} {hsw : subWork ≤ 2 ^ bits}
    (inPtr dataPtr : Word bits)
    (code : Program (RamForestProgram.layout bits subIn subWork hsi hsw))
    (loaded : Array (Instr bits 16))
    (runs : loaded = RamDataSliceAdapter.liftCode inPtr dataPtr code) :
    loaded = liftProgram (regs := 15) (subL := RamForestProgram.layout bits subIn subWork hsi hsw)
        (bigL := layout16 bits inputCap workCap hi hw) rfl rfl inPtr dataPtr code := runs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem exec_tagged3 {bits inputCap workCap subIn subWork : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} {hsi : subIn ≤ 2 ^ bits} {hsw : subWork ≤ 2 ^ bits}
    (width : 21 ≤ bits) (args : Parameters bits) (wide : 32 ≤ 2 ^ bits)
    (dataSlot : Word bits) (same : args.treePointer = dataSlot) :
    tagged3.map (Slot.exec width args) =
      liftProgram (regs := 15) (subL := RamForestProgram.layout bits subIn subWork hsi hsw)
        (bigL := layout16 bits inputCap workCap hi hw) rfl rfl
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 32) wide⟩ dataSlot
        (globalStaticTreePhase (hi := hsi) (hw := hsw) (Nat.lt_of_lt_of_le (by decide : 16 < 32) wide)).code := by
  have g := globalStaticTreePhase_width (hi := hsi) (hw := hsw)
    (Nat.lt_of_lt_of_le (by decide : 16 < 32) wide) width
  have tag := exec_taggedLift width args ⟨0, by decide⟩
    (globalStaticTreePhase (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21)).code
  rw [g.1, same] at tag
  exact intoLiftProgram (hi := hi) (hw := hw) _ _ _ _ tag

private theorem exec_twoLinks {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : small ≤ bits) (args : Parameters bits)
    {a b c : Array (Slot small)} {a' b' c' : Program (layout16 bits inputCap workCap hi hw)}
    (first : a.map (Slot.exec width args) = a') (second : b.map (Slot.exec width args) = b')
    (third : c.map (Slot.exec width args) = c') (pos : 0 < a'.size)
    (joinedPos : 0 < (joinHalt a' b' pos).size) :
    (tagLink (tagLink a b) c).map (Slot.exec width args) =
      joinHalt (joinHalt a' b' pos) c' joinedPos :=
  exec_tagLink width args (exec_tagLink width args first second pos) third joinedPos

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem exec_taggedFront {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) (args : Parameters bits) (n m : Nat)
    (wide : 32 ≤ 2 ^ bits) (fits : workCap < 2 ^ bits) (pref : prefixCapV14 n m ≤ workCap)
    (gti : gtSubInCapV14 n m ≤ 2 ^ bits) (gtw : gtSubWorkCapV14 n ≤ 2 ^ bits)
    (ptr : gtPtrSlotV14 n m < 2 ^ bits)
    (filterBase : args.filteredArena.val = filtBaseV14 n m) (treePointer : args.treePointer.val = gtPtrSlotV14 n m) :
    taggedFront.map (Slot.exec width args) = global_front(bits,inputCap,workCap,hi,hw,n,m,wide,fits,pref,gti,gtw,ptr) := by
  unfold taggedFront
  unfold_global v14FrontCode
  dsimp only
  have eq : args.treePointer = ⟨gtPtrSlotV14 n m, ptr⟩ := Fin.ext treePointer
  exact exec_twoLinks width args
    (exec_tagged12ab (hi := hi) (hw := hw) width args n m wide fits pref filterBase)
    (exec_tagged3 (hi := hi) (hw := hw) (hsi := gti) (hsw := gtw) width args wide _ eq)
    (exec_tagged3b (hi := hi) (hw := hw) width wide args n m ptr treePointer) _ _

end PaperB.RamV14GlobalTags

#print axioms PaperB.RamV14GlobalTags.exec_tagged12ab
#print axioms PaperB.RamV14GlobalTags.exec_taggedFront
