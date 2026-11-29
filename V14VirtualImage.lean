module

public import V14WidthTransport
public import V14OwnerOperands
import Lean

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14VirtualImage

open Machine (Word)
open RamProgram RamV14WidthTransport RamV14OwnerOperands
open StaticLookup
open RamOwnerFamilyLoop (vPreCode v_caps_lt vIt vCtrl vRow vPins vSlots vOuterIn vOuterCap
  vOwnerIn vOwnerCap vExitCap)

def zeroOperand (bits : Nat) : Word bits := ⟨0, Nat.pow_pos (by decide)⟩

private theorem exitPinsZero {bits : Nat} (wide : 5969 < 2 ^ bits) (width : 21 ≤ bits) :
    (vPins wide).localInput = word width (vPins (by decide : 5969 < 2 ^ 21)).localInput := rfl

private theorem exitPinsOne {bits : Nat} (wide : 5969 < 2 ^ bits) (width : 21 ≤ bits) :
    (vPins wide).localWork = word width (vPins (by decide : 5969 < 2 ^ 21)).localWork := rfl

set_option maxHeartbeats 1000000 in
/-- The only two differences between the actual pre-worker and the zero
template are the immediate operands that size the exit staging arena. -/
theorem virtualPrePatched {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits) :
    (vPreCode hw wide arena).toList =
      ((vPreAt hw wide arena (zeroOperand bits)).toList.set
        (vStagePC hw wide arena + 34) (.imm 3 (vCapacity (hw := hw) (wide := wide) (arena := arena)))).set
        (vStagePC hw wide arena + 146) (.imm 14 (vCapacity (hw := hw) (wide := wide) (arena := arena))) := by
  rw [← vPreAt_actual hw wide arena]
  unfold vPreAt
  have sizes := v_caps_lt hw wide arena
  have exitSame :=
    ownerExitROM_staging_irrel (hi := sizes.2.2.1) (hw := sizes.2.2.2.1)
      (by omega : 100 ≤ 2 ^ bits) width
      (Nat.le_of_lt (vCapacity (hw := hw) (wide := wide) (arena := arena)).isLt)
      (Nat.le_of_lt (zeroOperand bits).isLt)
      sizes.2.2.2.2.1
      (vPins (by decide : 5969 < 2 ^ 21)).localInput
      (vPins (by decide : 5969 < 2 ^ 21)).localWork
  rw [← exitPinsZero wide width, ← exitPinsOne wide width] at exitSame
  exact preProgram_patch (hi := sizes.2.2.1) (hw := sizes.2.2.2.1)
    #[] (vIt workCap arena) (vCtrl workCap arena) (vRow workCap arena) (vRow workCap arena)
    (vSlots workCap wide arena) (vPins wide) (zeroOperand bits)
    (vCapacity (hw := hw) (wide := wide) (arena := arena)) sizes.2.1 wide #[.halt] exitSame

open Lean Meta Elab Tactic in
private meta partial def codeDefs (env : Environment) (pending : List Name) (seen : NameSet) :
    NameSet :=
  match pending with
  | [] => seen
  | n :: rest =>
    if seen.contains n then codeDefs env rest seen
    else
      match env.find? n with
      | some (.defnInfo info) =>
        if (n.toString.startsWith "PaperB." || n.toString.startsWith "_private.PaperB.") &&
            !n.toString.contains '#'
        then codeDefs env (info.value.getUsedConstants.toList ++ rest) (seen.insert n)
        else codeDefs env rest seen
      | _ => codeDefs env rest seen

open Lean Elab Tactic in
local elab "normalize_code_arrays" id:ident : tactic => do
  let root ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let names := (codeDefs env [root, ``instr, ``word, ``symInstr] {}).toArray
  let defs ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  evalTactic (← `(tactic| simp (config := { maxSteps := 60000 }) [$defs,*]))



section ZeroImage

open RamOwnerCompleteIter (metaAndControlsBlock)
open RamOwnerCallEntry (writeLookupArgs lookupReload)
open RamOwnerPrefixSources (graphCode)

private abbrev refWide : 5969 < 2 ^ 21 := by decide
private abbrev refArena : 5000 ≤ 5000 := Nat.le_refl _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
private theorem metadata_width {bits workCap : Nat} (width : 21 ≤ bits)
    (hw : workCap ≤ 2 ^ bits) (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (entry : Nat) :
    (metaAndControlsBlock entry (vIt 5000 refArena) (vCtrl 5000 refArena) (vRow 5000 refArena)
      (zeroOperand 21) (v_caps_lt (by decide) refWide refArena).2.1
      (by decide : 16 < 2 ^ 21)).map (instr width) =
    metaAndControlsBlock entry (vIt workCap arena) (vCtrl workCap arena) (vRow workCap arena)
      (zeroOperand bits) (v_caps_lt hw wide arena).2.1
      (Nat.lt_trans (by decide : 16 < 5969) wide) := by
  normalize_code_arrays metaAndControlsBlock <;> (repeat
    first | constructor | rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
private theorem savedArgs_width {bits workCap : Nat} (width : 21 ≤ bits)
    (hw : workCap ≤ 2 ^ bits) (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) :
    (writeLookupArgs (ow := Nat.le_of_lt (v_caps_lt (by decide) refWide refArena).2.1)
      (vRow 5000 refArena) (vSlots 5000 refWide refArena)).map (instr width) =
    writeLookupArgs (ow := Nat.le_of_lt (v_caps_lt hw wide arena).2.1)
      (vRow workCap arena) (vSlots workCap wide arena) := by
  normalize_code_arrays writeLookupArgs <;> (repeat
    first | constructor | rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
private theorem payloadBlock_width {bits : Nat} (width : 21 ≤ bits)
    (wide : 5969 < 2 ^ bits) :
    (RamOwnerPayload.block refWide).map (instr width) = RamOwnerPayload.block wide := by
  normalize_code_arrays RamOwnerPayload.block <;> (repeat
    first | constructor | rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
private theorem reload_width {bits workCap : Nat} (width : 21 ≤ bits)
    (hw : workCap ≤ 2 ^ bits) (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) :
    (lookupReload (ow := Nat.le_of_lt (v_caps_lt (by decide) refWide refArena).2.1)
      (vRow 5000 refArena) (⟨16, by decide⟩ : Word 21)).map (instr width) =
      lookupReload (ow := Nat.le_of_lt (v_caps_lt hw wide arena).2.1) (vRow workCap arena)
        (⟨16, by omega⟩ : Word bits) := by
  normalize_code_arrays lookupReload <;> (repeat
    first | constructor | rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
private theorem exitEntry_width {bits workCap : Nat} (width : 21 ≤ bits)
    (hw : workCap ≤ 2 ^ bits) (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) :
    (graphCode (RamOwnerExitEntry.program (hi := (v_caps_lt (by decide) refWide refArena).1)
      (hw := Nat.le_of_lt (v_caps_lt (by decide) refWide refArena).2.1)
      (vCtrl 5000 refArena) (vRow 5000 refArena) (vSlots 5000 refWide refArena) (vPins refWide)
      (zeroOperand 21) (by decide : 16 < 2 ^ 21)).code).map (instr width) =
    graphCode (RamOwnerExitEntry.program (hi := (v_caps_lt hw wide arena).1)
      (hw := Nat.le_of_lt (v_caps_lt hw wide arena).2.1) (vCtrl workCap arena) (vRow workCap arena)
      (vSlots workCap wide arena) (vPins wide) (zeroOperand bits) (by omega : 16 < 2 ^ bits)).code := by
  normalize_code_arrays graphCode
  normalize_code_arrays RamOwnerExitEntry.program <;> (repeat
    first | constructor | rfl)


open Lean Elab Tactic in
local elab "unfold_owner" source:ident defs:ident* "done" : tactic => do
  let root := Name.num (Name.str `_private.PaperB source.getId.toString) 0
  let p := root ++ Name.str `PaperB.StaticLookup source.getId.toString
  let names := defs.map fun suffix => mkIdent (Name.str p suffix.getId.toString)
  evalTactic (← `(tactic| unfold $names:ident*))

private theorem appendTwo {α : Type} {a b c d : Array α} (left : a = b) (right : c = d) :
    a ++ c = b ++ d := by rw [left, right]

private theorem map_size {small big regs : Nat} {width : small ≤ big}
    {a : Array (Instr small regs)} {b : Array (Instr big regs)}
    (same : a.map (instr width) = b) : a.size = b.size := by
  simpa only [Array.size_map] using congrArg Array.size same

open Lean in
local macro "pre_meta_zero" "(" b:term "," h:term "," wide:term "," ar:term ")" : term => do
  let n := (Name.num `_private.PaperB.RamOwnerCompleteIter 0) ++
    `PaperB.StaticLookup.RamOwnerCompleteIter.preMetadata
  `(@$(mkIdent n) $b _ _ (v_caps_lt $h $wide $ar).1 (Nat.le_of_lt (v_caps_lt $h $wide $ar).2.1)
      _ _ (v_caps_lt $h $wide $ar).2.2.1 (v_caps_lt $h $wide $ar).2.2.2.1
      #[] (vIt _ $ar) (vCtrl _ $ar) (vRow _ $ar) (vPins $wide) (zeroOperand $b)
      (v_caps_lt $h $wide $ar).2.1 $wide)

set_option maxHeartbeats 1000000 in
private theorem preMetaWidth {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits) :
    (pre_meta_zero(21, (by decide : 5000 ≤ 2 ^ 21), refWide, refArena)).map (instr width) =
     pre_meta_zero(bits, hw, wide, arena) := by
  let a := v_caps_lt (by decide : 5000 ≤ 2 ^ 21) refWide refArena
  let b := v_caps_lt hw wide arena
  have initial : (#[] : Array (Instr 21 17)).map (instr width) = #[] := Array.map_empty
  have start := preStage_width (ho₀ := a.1) (hc₀ := Nat.le_of_lt a.2.1)
    (ho₁ := b.1) (hc₁ := Nat.le_of_lt b.2.1)
    (hi₀ := a.2.2.1) (hw₀ := a.2.2.2.1) (hi₁ := b.2.2.1) (hw₁ := b.2.2.2.1)
    width (by omega : 30 ≤ 2 ^ bits) initial
    (vIt 5000 refArena) (vIt workCap arena) rfl (vPins refWide) a.2.1 b.2.1
  rw [show liftPins width (vPins refWide) = vPins wide by rfl] at start
  have metadata := metadata_width width hw wide arena
  unfold_owner RamOwnerCompleteIter preMetadata done
  dsimp only
  rw [Array.map_append, Array.map_append]
  have entrySame := map_size start
  have move : (#[.mov 6 16] : Array (Instr 21 17)).map (instr width) = #[.mov 6 16] := by
    rw [List.map_toArray]
    rfl
  refine appendTwo (appendTwo start ?_) move
  rw [List.map_toArray, metadata, entrySame]

private theorem exitEntryBlockWidth {small big i₀ w₀ i₁ w₁ : Nat}
    {hi₀ : i₀ ≤ 2 ^ small} {hw₀ : w₀ ≤ 2 ^ small}
    {hi₁ : i₁ ≤ 2 ^ big} {hw₁ : w₁ ≤ 2 ^ big}
    {body₀ : Program (Layout.mk 17 i₀ w₀ hi₀ hw₀)} {body₁ : Program (Layout.mk 17 i₁ w₁ hi₁ hw₁)}
    {entry₀ entry₁ : Nat} (width : small ≤ big) (body : body₀.map (instr width) = body₁)
    (entry : entry₀ = entry₁) :
    (RamOwnerExitGraphEntry.block body₀ entry₀).map (instr width) =
      RamOwnerExitGraphEntry.block body₁ entry₁ := by
  unfold RamOwnerExitGraphEntry.block
  rw [← Array.toList_map, returningBlock_width width _ _ body, map_size body, entry]

private theorem saveBlocksWidth {small big : Nat} (width : small ≤ big)
    {a b c : List (Instr small 17)} {a' b' c' : List (Instr big 17)}
    (ab : a.map (instr width) = a') (bb : b.map (instr width) = b')
    (cb : c.map (instr width) = c') :
    ((a ++ b) ++ c).map (instr width) = (a' ++ b') ++ c' := by
  simp only [List.map_append, ab, bb, cb]

open RamOwnerCallEntry (Slots LookupResumeRow)
open RamOwnerExitEntry (Pins Control)

set_option maxHeartbeats 900000 in
private theorem preShellWidth {b₀ b₁ i₀ w₀ i₁ w₁ u₀ v₀ u₁ v₁ z₀ z₁ : Nat}
    {hi₀ : i₀ ≤ 2 ^ b₀} {hw₀ : w₀ ≤ 2 ^ b₀} {hi₁ : i₁ ≤ 2 ^ b₁} {hw₁ : w₁ ≤ 2 ^ b₁}
    {hu₀ : u₀ ≤ 2 ^ b₀} {hv₀ : v₀ ≤ 2 ^ b₀} {hu₁ : u₁ ≤ 2 ^ b₁} {hv₁ : v₁ ≤ 2 ^ b₁}
    {hz₀ : z₀ ≤ 2 ^ b₀} {hz₁ : z₁ ≤ 2 ^ b₁}
    (width : b₀ ≤ b₁)
    (pre₀ after₀ : Program (Layout.mk 17 i₀ w₀ hi₀ hw₀))
    (pre₁ after₁ : Program (Layout.mk 17 i₁ w₁ hi₁ hw₁))
    (row₀ : LookupResumeRow w₀) (row₁ : LookupResumeRow w₁) (slots₀ : Slots b₀ w₀)
    (slots₁ : Slots b₁ w₁) (ctrl₀ : Control w₀) (ctrl₁ : Control w₁)
    (pins₀ : Pins b₀) (pins₁ : Pins b₁)
    (cap₀ : Word b₀) (cap₁ : Word b₁) (wide₀ : 5969 < 2 ^ b₀) (wide₁ : 5969 < 2 ^ b₁)
    (ip : word width pins₀.graphInput = pins₁.graphInput)
    (wp : word width pins₀.graphWork = pins₁.graphWork)
    (pre : pre₀.map (instr width) = pre₁)
    (after : after₀.map (instr width) = after₁)
    (payload : (RamOwnerPayload.block wide₀).map (instr width) = RamOwnerPayload.block wide₁)
    (arg : (writeLookupArgs (ow := hw₀) row₀ slots₀).map (instr width) =
      writeLookupArgs (ow := hw₁) row₁ slots₁)
    (exitEntry : (graphCode (RamOwnerExitEntry.program (hi := hi₀) (hw := hw₀) ctrl₀ row₀ slots₀
      pins₀ cap₀ (by omega : 16 < 2 ^ b₀)).code).map (instr width) =
      graphCode (RamOwnerExitEntry.program (hi := hi₁) (hw := hw₁) ctrl₁ row₁ slots₁
        pins₁ cap₁ (by omega : 16 < 2 ^ b₁)).code)
    (exit : (RamOwnerExitROM.program (hi := hu₀) (hw := hv₀) (Nat.le_of_lt cap₀.isLt) hz₀
      (by omega : 100 ≤ 2 ^ b₀) pins₀.localInput pins₀.localWork).map (instr width) =
      RamOwnerExitROM.program (hi := hu₁) (hw := hv₁) (Nat.le_of_lt cap₁.isLt) hz₁
        (by omega : 100 ≤ 2 ^ b₁) pins₁.localInput pins₁.localWork)
    (reload : (lookupReload (ow := hw₀) row₀ (⟨16, by omega⟩ : Word b₀)).map (instr width) =
       lookupReload (ow := hw₁) row₁ (⟨16, by omega⟩ : Word b₁)) :
    (RamOwnerGraphROM.preRetain_with_entry (hi := hu₀) (hw := hv₀) (hn := hz₀) pre₀
      row₀ slots₀ ctrl₀ pins₀ cap₀ wide₀ after₀).map (instr width) =
      RamOwnerGraphROM.preRetain_with_entry (hi := hu₁) (hw := hv₁) (hn := hz₁) pre₁
        row₁ slots₁ ctrl₁ pins₁ cap₁ wide₁ after₁ := by
  unfold RamOwnerGraphROM.preRetain_with_entry
  dsimp only
  unfold_owner RamOwnerGraphROM exitEntryBody exitProgram descriptorWidth done
  rw [← ip, ← wp]
  have entry := exitEntryBlockWidth width exitEntry (congrArg (fun p : Nat => p + 33 + 26) (map_size pre))
  exact assemblePreRetain_width width pre (saveBlocksWidth width payload arg entry)
    exit reload after pins₀.graphInput pins₀.graphWork

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem virtualPreZero_width {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits) :
    (vPreAt (workCap := 5000) (by decide) (by decide : 5969 < 2 ^ 21) (by decide) (zeroOperand 21)).map (instr width) =
      vPreAt hw wide arena (zeroOperand bits) := by
  unfold vPreAt RamOwnerCompleteIter.preProgram
  dsimp only
  let a := v_caps_lt (by decide : 5000 ≤ 2 ^ 21) refWide refArena
  let b := v_caps_lt hw wide arena
  have savePayload := payloadBlock_width width wide
  have saveArgs := savedArgs_width width hw wide arena
  have entryMap := exitEntry_width width hw wide arena
  have exiting := ownerExitROM_width (hsi := a.2.2.1) (hsw := a.2.2.2.1)
    (hi := b.2.2.1) (hw := b.2.2.2.1) (by omega : 100 ≤ 2 ^ bits) width
    (Nat.le_of_lt (zeroOperand 21).isLt) a.2.2.2.2.1
    (Nat.le_of_lt (zeroOperand bits).isLt) b.2.2.2.2.1 (vPins refWide).localInput (vPins refWide).localWork
  have reload := reload_width width hw wide arena
  have finalHalt : (#[Instr.halt] : Array (Instr 21 17)).map (instr width) = #[Instr.halt] := by
    rw [List.map_toArray]
    rfl
  have pre := preMetaWidth hw wide arena width
  rw [← exitPinsZero wide width, ← exitPinsOne wide width] at exiting
  exact preShellWidth width _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl) (by rfl)
    pre finalHalt savePayload saveArgs entryMap exiting reload

set_option maxHeartbeats 900000 in
theorem vStagePC_fixed {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (width : 21 ≤ bits) :
    vStagePC (by decide : 5000 ≤ 2 ^ 21) (by decide) (by decide) =
      vStagePC hw wide arena := by
  let a := v_caps_lt (by decide : 5000 ≤ 2 ^ 21) refWide refArena
  let b := v_caps_lt hw wide arena
  have initial : (#[] : Array (Instr 21 17)).map (instr width) = #[] := Array.map_empty
  have same := preStage_width (ho₀ := a.1) (hc₀ := Nat.le_of_lt a.2.1)
    (ho₁ := b.1) (hc₁ := Nat.le_of_lt b.2.1)
    (hi₀ := a.2.2.1) (hw₀ := a.2.2.2.1) (hi₁ := b.2.2.1) (hw₁ := b.2.2.2.1)
    width (by omega : 30 ≤ 2 ^ bits) initial
    (vIt 5000 refArena) (vIt workCap arena) rfl (vPins refWide) a.2.1 b.2.1
  rw [show liftPins width (vPins refWide) = vPins wide by rfl] at same
  exact map_size same

end ZeroImage


private theorem getTwoLiterals {α : Type} (arr : Array α) (i j : Nat) (a b : α)
    (ib : i < arr.size) (jb : j < arr.size) (ne : i ≠ j)
    (eq : arr.toList = (arr.toList.set i a).set j b) :
    arr[i] = a ∧ arr[j] = b := by
  have edits : arr = (arr.set i a ib).set j b (by simpa using jb) := by
    apply Array.toList_inj.mp
    simpa only [Array.toList_set] using eq
  constructor
  · have value := congrArg (fun x : Array α => x[i]?) edits
    rw [Array.getElem?_set_ne _ (Ne.symm ne), Array.getElem?_set_self, Array.getElem?_eq_getElem ib] at value
    exact Option.some.inj value
  · have value := congrArg (fun x : Array α => x[j]?) edits
    rw [Array.getElem?_set_self, Array.getElem?_eq_getElem jb] at value
    exact Option.some.inj value

set_option maxHeartbeats 1100000 in
theorem virtualPreLiterals {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (wide : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) (capacity : Word bits) :
    let p : Array (Instr bits 17) := vPreAt hw wide arena capacity
    let start := vStagePC hw wide arena
    p[start + 34]? = some (.imm 3 capacity) ∧ p[start + 146]? = some (.imm 14 capacity) := by
  intro p start
  have fits : start + 146 < p.size := vStagePC_fits hw wide arena capacity
  have firstFits : start + 34 < p.size := by omega
  have ne : start + 34 ≠ start + 146 := by omega
  have two : p.toList = (p.toList.set (start + 34) (.imm 3 capacity)).set (start + 146) (.imm 14 capacity) := by
    dsimp only [p]
    unfold vPreAt
    have sizes := v_caps_lt hw wide arena
    exact preProgram_patch (hi := sizes.2.2.1) (hw := sizes.2.2.2.1)
      #[] (vIt workCap arena) (vCtrl workCap arena) (vRow workCap arena) (vRow workCap arena)
      (vSlots workCap wide arena) (vPins wide) capacity capacity sizes.2.1 wide #[.halt] rfl
  have hit := getTwoLiterals p (start + 34) (start + 146) _ _ firstFits fits ne two
  rw [Array.getElem?_eq_getElem firstFits, Array.getElem?_eq_getElem fits, hit.1, hit.2]
  exact ⟨rfl, rfl⟩


open RamDagReach (layout16)
open RamOwnerFamilyLoop (compileVM vmStride encodeInstrAt)

set_option maxHeartbeats 1000000 in
private theorem compileTwo {bits regs i w j v : Nat}
    {hi : i ≤ 2 ^ bits} {hw : w ≤ 2 ^ bits} {hj : j ≤ 2 ^ bits} {hv : v ≤ 2 ^ bits}
    (wide : 24 < 2 ^ bits) (registers : regs ≤ 17) (entry exitPC : Nat)
    (code updated : Program (Layout.mk regs j v hj hv))
    (p q : Nat) (insideP : p < code.size) (insideQ : q < code.size) (ne : q ≠ p)
    (a b : Fin regs) (old value : Word bits)
    (oldA : code[p]? = some (.imm a old)) (oldB : code[q]? = some (.imm b old))
    (changed : updated.toList = (code.toList.set p (.imm a value)).set q (.imm b value)) :
    let compile := compileVM (hi := hi) (hw := hw) wide registers entry exitPC
    let aNative := encodeInstrAt wide registers entry exitPC p (.imm a value) 0
    let bNative := encodeInstrAt wide registers entry exitPC q (.imm b value) 0
    (compile updated).toList =
      ((compile code).toList.set (vmStride * p) aNative).set (vmStride * q) bNative := by
  intro compile aNative bNative
  let once := code.set p (.imm a value) insideP
  have fits : q < once.size := by simpa only [once, Array.size_set] using insideQ
  have twice : updated = once.set q (.imm b value) fits := by
    apply Array.toList_inj.mp
    simpa only [once, Array.toList_set] using changed
  have oldFirst : code[p] = .imm a old := by
    rw [Array.getElem?_eq_getElem insideP] at oldA
    exact Option.some.inj oldA
  have oldSecond : once[q] = .imm b old := by
    have pos : once[q]? = some (.imm b old) := by
      unfold once
      rw [Array.getElem?_set_ne _ (Ne.symm ne), oldB]
    rw [Array.getElem?_eq_getElem fits] at pos
    exact Option.some.inj pos
  have editP := compileVM_patchImm (hi := hi) (hw := hw) wide registers entry exitPC code
    p insideP a old value oldFirst
  have editQ := compileVM_patchImm (hi := hi) (hw := hw) wide registers entry exitPC once
    q fits b old value oldSecond
  have lp := congrArg Array.toList editP
  have lq := congrArg Array.toList editQ
  simp only [Array.toList_set] at lp lq
  change (compile once).toList = ((compile code).toList.set (vmStride * p) aNative) at lp
  change (compile (once.set q (.imm b value) fits)).toList =
    ((compile once).toList.set (vmStride * q) bNative) at lq
  rw [twice, lq, lp]

theorem compileOwnerTwo {bits i w j v : Nat}
    {hi : i ≤ 2 ^ bits} {hw : w ≤ 2 ^ bits} {hj : j ≤ 2 ^ bits} {hv : v ≤ 2 ^ bits}
    (wide : 24 < 2 ^ bits) (entry exitPC : Nat)
    (code updated : Program (Layout.mk 17 j v hj hv)) (p q : Nat)
    (insideP : p < code.size) (insideQ : q < code.size) (ne : q ≠ p) (old value : Word bits)
    (oldA : code[p]? = some (.imm 3 old)) (oldB : code[q]? = some (.imm 14 old))
    (changed : updated.toList = (code.toList.set p (.imm 3 value)).set q (.imm 14 value)) :
    (compileVM (hi := hi) (hw := hw) wide (by decide : 17 ≤ 17) entry exitPC updated).toList =
      (((compileVM (hi := hi) (hw := hw) wide (by decide : 17 ≤ 17) entry exitPC code).toList.set
        (vmStride * p) (.imm 13 value))).set (vmStride * q) (.imm 13 value) :=
  compileTwo wide (by decide) entry exitPC code updated p q insideP insideQ ne 3 14 old value oldA oldB changed

end PaperB.RamV14VirtualImage

#print axioms PaperB.RamV14VirtualImage.virtualPrePatched
#print axioms PaperB.RamV14VirtualImage.virtualPreZero_width

#print axioms PaperB.RamV14VirtualImage.virtualPreLiterals

#print axioms PaperB.RamV14VirtualImage.compileOwnerTwo

#print axioms PaperB.RamV14VirtualImage.vStagePC_fixed
