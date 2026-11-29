module

public import PaperB.RamV14QueryDispatch
public import PaperB.RamOwnerUniformVM
public import PaperB.RamOwnerFamilyLoopParts
public import PaperB.RamV14GlobalPack
public import PaperB.RamReducibleFilter
public import PaperB.RamV14GlobalBuild
import Lean

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.RamV14WidthTransport

open Machine (Word)
open RamProgram RamV14QueryDispatch

/-- Re-interpret a bounded constant at a larger word width. Only the proof
of fit changes. The mathematical word value is identical. -/
def word {small big : Nat} (width : small ≤ big) (value : Word small) : Word big :=
  ⟨value.val, Nat.lt_of_lt_of_le value.isLt (Nat.pow_le_pow_right (by decide) width)⟩

/-- Widen only literal operands. Every opcode, register and program counter
comes unchanged from the resident instruction. -/
def instr {small big regs : Nat} (width : small ≤ big) : Instr small regs → Instr big regs
  | .imm d w => .imm d (word width w)
  | .mov d r => .mov d r
  | .add d x y => .add d x y
  | .sub d x y => .sub d x y
  | .band d x y => .band d x y
  | .loadInput d a => .loadInput d a
  | .loadData d a => .loadData d a
  | .storeData a r => .storeData a r
  | .branchLt x y p q => .branchLt x y p q
  | .goto pc => .goto pc
  | .halt => .halt
  | .shr1 d r => .shr1 d r

theorem pcOffset_width {small big : Nat} (width : small ≤ big)
    (code : Array (Instr small 15)) (i : Nat) :
    pcOffset (code.map (instr width)) i = pcOffset code i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [pcOffset, ih, Array.getElem?_map]
    cases h : code[i]? with
    | none => rfl
    | some op => cases op <;> rfl

private theorem translateOp_width {small big : Nat} (width : small ≤ big)
    (base ret : Nat) (off : Nat → Nat) (op : Instr small 15) :
    translateOp base ret off (instr width op) = (translateOp base ret off op).map (instr width) := by
  cases op <;> rfl

private theorem translateRange_width {small big : Nat} (width : small ≤ big)
    (base ret : Nat) (code : Array (Instr small 15)) (i count : Nat) :
    translateRange base ret (code.map (instr width)) i count =
      (translateRange base ret code i count).map (instr width) := by
  induction count generalizing i with
  | zero => rfl
  | succ count ih =>
    simp only [translateRange, Array.getElem?_map, ih, List.map_append]
    have offsets : pcOffset (code.map (instr width)) = pcOffset code :=
      funext (pcOffset_width width code)
    rw [offsets]
    cases h : code[i]? with
    | none => rfl
    | some op =>
      simp only [Option.map_some, translateOp_width]

/-- Relocating a resident 15-register program and widening the literal
operands commute, including all branch destinations. -/
theorem translateProgram_width {small big : Nat} (width : small ≤ big)
    (base ret : Nat) (code : Array (Instr small 15)) :
    translateProgram base ret (code.map (instr width)) =
      (translateProgram base ret code).map (instr width) := by
  simp only [translateProgram, Array.size_map, translateRange_width, List.map_toArray]

private theorem segT_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) (b f t : Nat) :
    (segT 5 (by decide) b f t).map (instr width) = segT bits wide b f t := by
  unfold segT
  rw [List.map_toArray]
  rfl

private theorem segFail0_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) (b s f t : Nat) :
    (segFail0 5 (by decide) b s f t).map (instr width) = segFail0 bits wide b s f t := by
  unfold segFail0
  rw [List.map_toArray]
  rfl

private theorem segFail1_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) (b s f t : Nat) :
    (segFail1 5 (by decide) b s f t).map (instr width) = segFail1 bits wide b s f t := by
  unfold segFail1
  rw [List.map_toArray]
  rfl

private theorem segComp_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) (b s : Nat) :
    (segComp 5 (by decide) b s).map (instr width) = segComp bits wide b s := by
  unfold segComp
  rw [List.map_toArray]
  rfl

private theorem segLCAPrep_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) :
    (segLCAPrep 5 (by decide)).map (instr width) = segLCAPrep bits wide := by
  unfold segLCAPrep
  rw [List.map_toArray]
  rfl

private theorem segCheckD_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) (b t : Nat) :
    (segCheckD 5 (by decide) b t).map (instr width) = segCheckD bits wide b t := by
  unfold segCheckD
  rw [List.map_toArray]
  rfl

private theorem segPrepV_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) :
    (segPrepV 5 (by decide)).map (instr width) = segPrepV bits wide := by
  unfold segPrepV
  rw [List.map_toArray]
  rfl

private theorem segPrepY_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) :
    (segPrepY 5 (by decide)).map (instr width) = segPrepY bits wide := by
  unfold segPrepY
  rw [List.map_toArray]
  rfl

private theorem segUVY_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) (b s t : Nat) :
    (segUVY 5 (by decide) b s t).map (instr width) = segUVY bits wide b s t := by
  unfold segUVY
  rw [List.map_toArray]
  rfl

private theorem segSingle_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) (b f t : Nat) :
    (segSingle 5 (by decide) b f t).map (instr width) = segSingle bits wide b f t := by
  unfold segSingle
  rw [List.map_toArray]
  rfl

private theorem segFalse_width {bits : Nat} (width : 5 ≤ bits) :
    (segFalse 5).map (instr width) = segFalse bits := by
  unfold segFalse
  rw [List.map_toArray]
  rfl

private theorem segTrue_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) :
    (segTrue 5 (by decide)).map (instr width) = segTrue bits wide := by
  unfold segTrue
  rw [List.map_toArray]
  rfl

private theorem segHalt_width {bits : Nat} (width : 5 ≤ bits) :
    (segHalt 5).map (instr width) = segHalt bits := by
  unfold segHalt
  rw [List.map_toArray]
  rfl

/-- Width transport for the complete query, reduced to the LCA, level
ancestor and owner-reader resident-code identities. The dispatch and
relocation require no additional graph- or width-dependent code. -/
theorem queryArray_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits)
    (owner : OwnerCodeFactory)
    (hlca : (lcaRawCode 5 (by decide)).map (instr width) = lcaRawCode bits wide)
    (hla : (laRawCode 5 (by decide)).map (instr width) = laRawCode bits wide)
    (howner : ∀ start stop,
      (owner.code 5 (by decide) start stop).map (instr width) = owner.code bits wide start stop) :
    (v14QueryArray 5 (by decide) owner).map (instr width) = v14QueryArray bits wide owner := by
  have hlcaLen : (lcaRawCode bits wide).size = (lcaRawCode 5 (by decide)).size := by
    rw [← hlca, Array.size_map]
  have hlaLen : (laRawCode bits wide).size = (laRawCode 5 (by decide)).size := by
    rw [← hla, Array.size_map]
  have hlcaPC : lcaSegSize bits wide = lcaSegSize 5 (by decide) := by
    unfold lcaSegSize
    rw [hlcaLen, ← hlca, pcOffset_width]
  have hlaPC : laSegSize bits wide = laSegSize 5 (by decide) := by
    unfold laSegSize
    rw [hlaLen, ← hla, pcOffset_width]
  have layout : computeLayoutPCs bits wide owner.codeLen = computeLayoutPCs 5 (by decide) owner.codeLen := by
    simp only [computeLayoutPCs, hlcaPC, hlaPC]
  unfold v14QueryArray v14SegList
  dsimp only
  rw [layout]
  simp only [concatSegs, Array.map_append, Array.map_empty, ← translateProgram_width,
    segT_width wide width, segFail0_width wide width, segFail1_width wide width, segComp_width wide width, segLCAPrep_width wide width,
    segCheckD_width wide width, segPrepV_width wide width, segPrepY_width wide width, segUVY_width wide width, segSingle_width wide width,
    segFalse_width width, segTrue_width wide width, segHalt_width width, hlca, hla, howner]

open StaticLookup.RamOwnerUniformQuery (SymInstr symLookupPhase)
open StaticLookup.RamOwnerUniformVM

def symInstr {small big : Nat} (width : small ≤ big) : SymInstr small → SymInstr big
  | .fixed op => .fixed (instr width op)
  | .immBoard dst k fits => .immBoard dst k fits
  | .immDropKeys dst => .immDropKeys dst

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
theorem lcaRawCode_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) :
    (lcaRawCode 5 (by decide)).map (instr width) = lcaRawCode bits wide := by
  normalize_code_arrays lcaRawCode

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
theorem laRawCode_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) :
    (laRawCode 5 (by decide)).map (instr width) = laRawCode bits wide := by
  normalize_code_arrays laRawCode

private theorem compileSymInstrList_width {bits : Nat} (wide : 24 < 2 ^ bits)
    (width : 5 ≤ bits) (body post pc : Nat) (op : SymInstr 5) :
    (compileSymInstrList (by decide) body post pc op).map (instr width) =
      compileSymInstrList wide body post pc (symInstr width op) := by
  cases op with
  | fixed op =>
    cases op <;>
      simp [compileSymInstrList, loadRegList, loadSymReg, storeSymReg, loadSlot, storeSlot,
        setSlotAddr, symInstr, instr, word, wLit] <;> decide
  | immBoard =>
    simp [compileSymInstrList, loadSlot, storeSymReg, storeSlot, setSlotAddr,
      symInstr, instr, word, wLit] <;> decide
  | immDropKeys =>
    simp [compileSymInstrList, loadSlot, storeSymReg, storeSlot, setSlotAddr,
      symInstr, instr, word, wLit] <;> decide

private theorem symBodyArray_width {bits : Nat} (wide : 24 < 2 ^ bits)
    (width : 5 ≤ bits) (body post : Nat) (code : Array (SymInstr 5)) :
    (symBodyArray (by decide) body post code).map (instr width) =
      symBodyArray wide body post (code.map (symInstr width)) := by
  unfold symBodyArray
  apply Array.ext
  · simp
  · intro i h _
    have hi : i < symStride * code.size := by
      simpa only [Array.size_map, Array.size_ofFn] using h
    have hpc : i / symStride < code.size := Nat.div_lt_of_lt_mul hi
    simp only [Array.getElem_map, Array.getElem_ofFn]
    rw [← compileSymInstrList_width wide width, List.getElem?_map]
    cases (compileSymInstrList (by decide) body post (i / symStride)
      code[i / symStride])[i % symStride]? <;> rfl

private theorem prelude_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits)
    (base body ret : Nat) :
    (preludeList (by decide : 24 < 2 ^ 5) base body ret).map (instr width) =
      preludeList wide base body ret := by
  simp [preludeList, wLit, word, instr] <;> decide

private theorem postlude_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits)
    (post ret : Nat) :
    (postludeList (by decide : 24 < 2 ^ 5) post ret).map (instr width) =
      postludeList wide post ret := by
  simp [postludeList, wLit, word, instr] <;> decide

theorem uniformOwnerCode_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits)
    (hsym : ((symLookupPhase (bits := 5) (by decide)).code.map (symInstr width)) =
      (symLookupPhase (wide28_of_gt_24 wide)).code)
    (base ret : Nat) :
    (uniformOwnerCode 5 (by decide) base ret).map (instr width) =
      uniformOwnerCode bits wide base ret := by
  simp only [uniformOwnerCode, Array.map_append, List.map_toArray, prelude_width wide width,
    postlude_width wide width, symBodyArray_width wide width, hsym]

/-- The complete query inherits a five-bit literal template from the
symbolic owner lookup. Widening preserves each operand value. -/
theorem concreteQueryArray_width {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits)
    (hsym : ((symLookupPhase (bits := 5) (by decide)).code.map (symInstr width)) =
      (symLookupPhase (wide28_of_gt_24 wide)).code) :
    (v14QueryArray 5 (by decide) uniformOwnerLookup).map (instr width) =
      v14QueryArray bits wide uniformOwnerLookup :=
  queryArray_width wide width (hlca := lcaRawCode_width wide width)
    (hla := laRawCode_width wide width) uniformOwnerLookup (uniformOwnerCode_width wide width hsym)

open RamDataSliceAdapter (liftCode liftInstrAt)

private theorem liftInstrAt_width {small big regs : Nat} (width : small ≤ big)
    (input data : Word small) (exit pc off : Nat) (op : Instr small regs) :
    instr width (liftInstrAt input data exit pc op off) =
      liftInstrAt (word width input) (word width data) exit pc (instr width op) off := by
  match off with
  | 0 => cases op <;> rfl
  | 1 => cases op <;> rfl
  | 2 => cases op <;> rfl
  | 3 => cases op <;> rfl
  | off + 4 => cases op <;> rfl

/-- The actual stride-4 register and data-slot lift commutes with widening.
This is shared by the static-tree builder and symbolic owner lookup. -/
theorem liftCode_width {small big regs : Nat} (width : small ≤ big)
    (input data : Word small) (code : Array (Instr small regs)) :
    (liftCode input data code).map (instr width) =
      liftCode (word width input) (word width data) (code.map (instr width)) := by
  unfold liftCode
  apply Array.ext
  · simp
  · intro i _ _
    simp only [Array.getElem_map, Array.getElem_ofFn, Array.size_map]
    split
    · exact liftInstrAt_width ..
    · rfl

open StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery (query)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- The weighted lookup repeatedly used by the symbolic owner program
also has an invariant literal array. -/
theorem weightedQuery_width {bits : Nat} (wide : 3 < 2 ^ bits) (width : 5 ≤ bits) :
    ((query (bits := 5) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
      (by decide)).code.map (instr width)) =
    (query (bits := bits) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
      wide).code := by
  normalize_code_arrays query <;> decide

open StaticLookup.RamOwnerUniformQuery (SymPhase symJoin symRelocate symReturnInstr)

private theorem symInstr_relocate {small big : Nat} (width : small ≤ big)
    (base : Nat) (op : SymInstr small) :
    symInstr width (symRelocate base op) = symRelocate base (symInstr width op) := by
  cases op with
  | fixed op => cases op <;> rfl
  | immBoard | immDropKeys => rfl

private theorem symInstr_return {small big : Nat} (width : small ≤ big)
    (base ret : Nat) (op : SymInstr small) :
    symInstr width (symReturnInstr base ret op) = symReturnInstr base ret (symInstr width op) := by
  cases op with
  | fixed op => cases op <;> rfl
  | immBoard | immDropKeys => rfl

/-- Width transport preserves the exit PC and halt instruction of an owner
phase. It acts on the code at each stage, without expanding linked arrays. -/
def symPhaseWidth {small big : Nat} (width : small ≤ big) (phase : SymPhase small) :
    SymPhase big where
  code := phase.code.map (symInstr width)
  haltPC := phase.haltPC
  haltFits := by simpa only [Array.size_map] using phase.haltFits
  haltAt := by simp only [Array.getElem?_map, phase.haltAt, Option.map_some]; rfl

private theorem symPhaseFields {bits : Nat} {p q : SymPhase bits}
    (code : p.code = q.code) (pc : p.haltPC = q.haltPC) : p = q := by
  cases p
  cases q
  dsimp only at code pc
  cases code
  cases pc
  rfl

theorem symJoin_width {small big : Nat} (width : small ≤ big)
    (left right : Array (SymInstr small)) (pc : Nat) (fit : pc < left.size) :
    (symJoin left right pc fit).map (symInstr width) =
      symJoin (left.map (symInstr width)) (right.map (symInstr width)) pc (by simpa using fit) := by
  have commute : (symInstr width) ∘ symRelocate left.size =
      symRelocate left.size ∘ (symInstr width) :=
    funext (symInstr_relocate width left.size)
  simp only [symJoin, Array.map_append, Array.map_set, Array.size_map, Array.map_map,
    commute, symInstr, instr]

theorem symPhaseWidth_link {small big : Nat} (width : small ≤ big) (p q : SymPhase small) :
    symPhaseWidth width (p.link q) = (symPhaseWidth width p).link (symPhaseWidth width q) := by
  apply symPhaseFields
  · exact symJoin_width width _ _ _ _
  · simp only [symPhaseWidth, SymPhase.link, Array.size_map]

theorem symPhaseWidth_branch {small big : Nat} (width : small ≤ big) (l r : Fin 16)
    (yes no : Array (SymInstr small)) :
    symPhaseWidth width (SymPhase.branch l r yes no) =
      SymPhase.branch l r (yes.map (symInstr width)) (no.map (symInstr width)) := by
  apply symPhaseFields
  · have commute (base ret : Nat) : (symInstr width) ∘ symReturnInstr base ret =
        symReturnInstr base ret ∘ (symInstr width) :=
      funext (symInstr_return width base ret)
    simp only [symPhaseWidth, SymPhase.branch, Array.size_map, Array.map_append, Array.map_map, commute]
    simp only [List.map_toArray, List.map_cons, List.map_nil, symInstr, instr]
  · simp only [symPhaseWidth, SymPhase.branch, Array.size_map]

theorem symPhaseWidth_pipeline {small big : Nat} (width : small ≤ big) (ps : List (SymPhase small)) :
    symPhaseWidth width (SymPhase.pipeline ps) = SymPhase.pipeline (ps.map (symPhaseWidth width)) := by
  induction ps with
  | nil => apply symPhaseFields <;> simp [symPhaseWidth, SymPhase.pipeline, symInstr, instr]
  | cons first rest ih =>
    simp only [SymPhase.pipeline, symPhaseWidth_link, ih, List.map_cons]

theorem symPhaseWidth_seedPipeline {small big : Nat} (width : small ≤ big) (ps : List (SymPhase small)) :
    symPhaseWidth width (SymPhase.seedPipeline ps) = SymPhase.seedPipeline (ps.map (symPhaseWidth width)) := by
  induction ps with
  | nil => apply symPhaseFields <;> simp [symPhaseWidth, SymPhase.seedPipeline, symInstr, instr]
  | cons first rest ih =>
    simp only [SymPhase.seedPipeline, symPhaseWidth_link, ih, List.map_cons]

open StaticLookup.RamOwnerUniformQuery (SymOp SymWord symOpToInstr)

def symWordWidth {small big : Nat} (width : small ≤ big) : SymWord small → SymWord big
  | .lit w => .lit (word width w)
  | .boardOff k fit => .boardOff k fit
  | .dropKeys => .dropKeys

def symOpWidth {small big : Nat} (width : small ≤ big) : SymOp small → SymOp big
  | .constant d w => .constant d (symWordWidth width w)
  | .copy d a => .copy d a
  | .add d a b => .add d a b
  | .subtract d a b => .subtract d a b
  | .read d a => .read d a
  | .store a v => .store a v

private theorem symOpToInstr_width {small big : Nat} (width : small ≤ big) (op : SymOp small) :
    symInstr width (symOpToInstr op) = symOpToInstr (symOpWidth width op) := by
  cases op with
  | constant _ w => cases w <;> rfl
  | copy | add | subtract | read | store => rfl

theorem symPhaseWidth_ofOps {small big : Nat} (width : small ≤ big) (ops : List (SymOp small)) :
    symPhaseWidth width (SymPhase.ofOps ops) = SymPhase.ofOps (ops.map (symOpWidth width)) := by
  apply symPhaseFields
  · have commute : (symInstr width) ∘ symOpToInstr = symOpToInstr ∘ (symOpWidth width) :=
      funext (symOpToInstr_width width)
    simp only [symPhaseWidth, SymPhase.ofOps, Array.map_append, List.map_toArray, List.map_map,
      List.map_cons, List.map_nil, symInstr, instr, commute]
  · simp only [symPhaseWidth, SymPhase.ofOps, List.length_map]

open Lean in
private meta def ownerDef (n : String) : Name :=
  Name.str ((Name.num `_private.PaperB.RamOwnerUniformQuery 0) ++
    `PaperB.StaticLookup.RamOwnerUniformQuery) n

open Lean in
local macro "setupPhase" : term => pure (mkIdent (ownerDef "symSetupPhase"))

open Lean Elab Tactic in
local elab "normalize_owner" id:str : tactic => do
  let env ← getEnv
  let names := (codeDefs env [ownerDef id.getString, ``instr, ``word, ``symInstr] {}).toArray
  let defs ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  evalTactic (← `(tactic| simp (config := { maxSteps := 60000 }) [$defs,*]))

set_option linter.unusedSimpArgs false in
private theorem ownerSetup_width {bits : Nat} (wide : 28 < 2 ^ bits) (width : 5 ≤ bits) :
    symPhaseWidth width (setupPhase (by decide : 28 < 2 ^ 5)) = setupPhase wide := by
  apply symPhaseFields
  · change (setupPhase (by decide : 28 < 2 ^ 5)).code.map (symInstr width) = (setupPhase wide).code
    normalize_owner "symSetupPhase" <;> decide
  · rfl

theorem symPhaseWidth_normalize {small big : Nat} (width : small ≤ big)
    (code : Array (SymInstr small)) :
    symPhaseWidth width (SymPhase.normalize code) =
      SymPhase.normalize (code.map (symInstr width)) := by
  apply symPhaseFields
  · have commute : (symInstr width) ∘ symReturnInstr 0 code.size =
        symReturnInstr 0 code.size ∘ (symInstr width) :=
      funext (symInstr_return width 0 code.size)
    simp only [symPhaseWidth, SymPhase.normalize, Array.size_map, Array.map_append,
      Array.map_map, commute, List.map_toArray, List.map_cons, List.map_nil, symInstr, instr]
  · simp only [symPhaseWidth, SymPhase.normalize, Array.size_map]

private theorem symCode_width {small big : Nat} (width : small ≤ big) (p : SymPhase small) :
    p.code.map (symInstr width) = (symPhaseWidth width p).code := rfl

open Lean in
local macro "liftSym" : term => pure (mkIdent (ownerDef "symLiftCode"))

private theorem liftSym_width {small big : Nat} (width : small ≤ big)
    (pin ptr : Word small) (code : Array (Instr small 15)) :
    (liftSym pin ptr code).map (symInstr width) =
      liftSym (word width pin) (word width ptr) (code.map (instr width)) := by
  change (((liftCode pin ptr code).map SymInstr.fixed).map (symInstr width)) =
    (liftCode (word width pin) (word width ptr) (code.map (instr width))).map SymInstr.fixed
  rw [← liftCode_width]
  simp only [Array.map_map]
  rfl

open Lean in
local macro "asInstr15(" b:term ", " l:term ")" : term =>
  `(@$(mkIdent (ownerDef "toInstr15")) $b $l rfl)

private abbrev zeroLayout (bits : Nat) : Layout bits :=
  RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _)

private theorem ownerInstruction_map15 {bits : Nat} (code : Program (zeroLayout bits)) :
    code.map (asInstr15(bits, zeroLayout bits)) = code := by
  exact Array.map_id code

open Lean in
local macro "candidateCommon" : term => pure (mkIdent (ownerDef "symCandCommon"))

set_option maxHeartbeats 900000 in
private theorem ownerCandidateCommon_width {bits : Nat} (wide : 28 < 2 ^ bits)
    (width : 5 ≤ bits) :
    symPhaseWidth width (candidateCommon (by decide : 28 < 2 ^ 5)) = candidateCommon wide := by
  have targetWide : 24 < 2 ^ bits := Nat.lt_trans (by decide : 24 < 28) wide
  let p5 : Word 5 := ⟨7, by decide⟩
  let q5 : Word 5 := ⟨20, by decide⟩
  change symPhaseWidth width (SymPhase.normalize (liftSym p5 q5
    ((lcaRawCode 5 (by decide)).map (asInstr15(5, zeroLayout 5))))) =
    SymPhase.normalize (liftSym (word width p5) (word width q5)
      ((lcaRawCode bits targetWide).map (asInstr15(bits, zeroLayout bits))))
  rw [ownerInstruction_map15 (lcaRawCode 5 (by decide)),
    ownerInstruction_map15 (lcaRawCode bits targetWide),
    symPhaseWidth_normalize, liftSym_width, lcaRawCode_width targetWide width]

open Lean in
local macro "chooseChild" : term => pure (mkIdent (ownerDef "symCandChooseChild"))

open Lean Elab Tactic in
local elab "normalize_recognition" id:str : tactic => do
  let preservedDefs : Array Name := #[
    ``SymPhase.link, ``SymPhase.branch, ``SymPhase.pipeline, ``SymPhase.seedPipeline,
    ``SymPhase.ofOps, ``SymPhase.normalize, ownerDef "symLiftCode",
    ownerDef "toInstr15", ownerDef "symCandCommon", ownerDef "symWeightedCode",
    ``symJoin,
    ownerDef (if id.getString == "symRecognize" then "symCandChooseChild" else "symCandCommon"),
    ``StaticLookup.RamEulerLCA.queryPhase, ``StaticLookup.RamLevelQuery.queryPhase]
  let env ← getEnv
  let stop := preservedDefs.foldl (fun (seen : NameSet) n => seen.insert n) {}
  let names := ((codeDefs env [ownerDef id.getString] stop).toArray).filter (!stop.contains ·)
  let defs ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  evalTactic (← `(tactic| simp only [symPhaseWidth_link, symPhaseWidth_branch,
    symPhaseWidth_pipeline, symPhaseWidth_seedPipeline, symPhaseWidth_ofOps,
    symPhaseWidth_normalize, symJoin_width, liftSym_width, ownerInstruction_map15,
    symCode_width, List.map_cons, List.map_nil, List.map_append,
    symOpWidth, symWordWidth, word, $defs,*]))

set_option linter.unusedSimpArgs false in
private theorem ownerChooseChild_width {bits : Nat} (wide : 28 < 2 ^ bits) (width : 5 ≤ bits) :
    symPhaseWidth width (chooseChild (by decide : 28 < 2 ^ 5)) = chooseChild wide := by
  normalize_recognition "symCandChooseChild"
  have targetWide : 24 < 2 ^ bits := Nat.lt_trans (by decide : 24 < 28) wide
  have la := laRawCode_width targetWide width
  have castSmall := ownerInstruction_map15 (laRawCode 5 (by decide))
  have castBig := ownerInstruction_map15 (laRawCode bits targetWide)
  unfold laRawCode at castSmall castBig la
  rw [castSmall, castBig, la]
  rfl

open Lean in
local macro "ownerRecognize" : term => pure (mkIdent (ownerDef "symRecognize"))

set_option linter.unusedSimpArgs false in
private theorem ownerRecognize_width {bits : Nat} (wide : 28 < 2 ^ bits) (width : 5 ≤ bits) :
    symPhaseWidth width (ownerRecognize (by decide : 28 < 2 ^ 5)) = ownerRecognize wide := by
  normalize_recognition "symRecognize"
  rw [ownerCandidateCommon_width wide width, ownerChooseChild_width wide width]
  rfl

open Lean in
local macro "ownerWeightedCode" : term => pure (mkIdent (ownerDef "symWeightedCode"))

private theorem ownerWeighted_width {bits : Nat} (wide : 28 < 2 ^ bits) (width : 5 ≤ bits)
    (pin ptr : Word 5) :
    (ownerWeightedCode (by decide : 28 < 2 ^ 5) pin ptr).map (symInstr width) =
      ownerWeightedCode wide (word width pin) (word width ptr) := by
  let w5 := (query (bits := 5) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _)
    (hw := Nat.zero_le _) (by decide)).code
  let w := (query (bits := bits) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _)
    (hw := Nat.zero_le _) (Nat.lt_trans (by decide : 3 < 28) wide)).code
  have same : w5.map (instr width) = w := weightedQuery_width _ width
  change (liftSym pin ptr (w5.map (asInstr15(5, zeroLayout 5)))).map (symInstr width) =
    liftSym (word width pin) (word width ptr) (w.map (asInstr15(bits, zeroLayout bits)))
  rw [ownerInstruction_map15 w5, ownerInstruction_map15 w, liftSym_width, same]

open Lean in
local macro "ownerSelect" : term => pure (mkIdent (ownerDef "symSelectHit"))

private theorem opsHaltPC {bits : Nat} (ops : List (SymOp bits)) :
    (SymPhase.ofOps ops).haltPC = ops.length := rfl

private theorem mapHaltWidth {small big : Nat} (width : small ≤ big) :
    (#[SymInstr.fixed (.halt : Instr small 16)]).map (symInstr width) =
      #[SymInstr.fixed (.halt : Instr big 16)] := by
  rw [List.map_toArray]
  rfl

private theorem mkWideZero {bits : Nat} (h : (0 : Word 5).val < 2 ^ bits) :
    (⟨(0 : Word 5).val, h⟩ : Word bits) = 0 := by
  apply Fin.ext
  simp

set_option maxHeartbeats 950000 in
set_option linter.unusedSimpArgs false in
private theorem ownerSelect_width {bits : Nat} (wide : 28 < 2 ^ bits) (width : 5 ≤ bits) :
    symPhaseWidth width (ownerSelect (by decide : 28 < 2 ^ 5)) = ownerSelect wide := by
  normalize_recognition "symSelectHit"
  simp only [ownerWeighted_width wide width, word, opsHaltPC, List.length_cons,
    List.length_nil, List.length_append, mapHaltWidth, mkWideZero,
    Bool.false_eq_true, ite_false, ite_true, symOpWidth, symWordWidth]

theorem symLookupPhase_width {bits : Nat} (wide : 28 < 2 ^ bits) (width : 5 ≤ bits) :
    ((symLookupPhase (bits := 5) (by decide)).code.map (symInstr width)) =
      (symLookupPhase wide).code := by
  rw [symCode_width]
  apply congrArg SymPhase.code
  unfold symLookupPhase
  simp only [symPhaseWidth_link, symPhaseWidth_pipeline, List.map_cons, List.map_nil,
    ownerSetup_width wide width, ownerRecognize_width wide width, ownerSelect_width wide width,
    symPhaseWidth_ofOps, symOpWidth, symWordWidth, word, mkWideZero]

theorem concreteQueryArray_fixed {bits : Nat} (wide : 24 < 2 ^ bits) (width : 5 ≤ bits) :
    (v14QueryArray 5 (by decide) uniformOwnerLookup).map (instr width) =
      v14QueryArray bits wide uniformOwnerLookup :=
  concreteQueryArray_width wide width (symLookupPhase_width (wide28_of_gt_24 wide) width)

/-- The resident query instructions are fixed before a graph or query is
supplied. The word-width proof later gives the same literal values. -/
def residentQueryCode : Array (Instr 5 16) :=
  v14QueryArray 5 (by decide) uniformOwnerLookup

/-- The exact query constructor used by the v1.4 observation runs the
resident query program whenever the observation's scratch capacity fits. -/
theorem concreteQueryCode_resident (bits cap : Nat) (hc : cap ≤ 2 ^ bits)
    (hw : RamV14QueryDispatch.queryWorkCapV14 ≤ 2 ^ bits) (ht : 2 < 2 ^ bits) :
    v14QueryCode uniformOwnerLookup bits cap hc hw ht =
      residentQueryCode.map (instr (show 5 ≤ bits from by
        by_cases enough : 5 ≤ bits
        · exact enough
        · have small : bits ≤ 4 := by omega
          have powSmall : 2 ^ bits ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) small
          change 64 ≤ 2 ^ bits at hw
          omega)) := by
  have wide : 24 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide : 24 < RamV14QueryDispatch.queryWorkCapV14) hw
  unfold v14QueryCode
  rw [dite_eq_left wide]
  exact (concreteQueryArray_fixed wide _).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
theorem lcaBaseSize_le : (lcaRawCode 5 (by decide)).size ≤ 1000 := by
  normalize_code_arrays lcaRawCode <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
theorem laBaseSize_le : (laRawCode 5 (by decide)).size ≤ 1000 := by
  normalize_code_arrays laRawCode <;> decide

open RamV14GlobalPack (copyFiltAndClearCode prepDenseInCode packFixedHeaderCode)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
set_option linter.unusedSimpArgs false in
theorem copyFiltAndClearCode_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 5 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (copyFiltAndClearCode (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).map (instr width) =
      copyFiltAndClearCode (hi := hi) (hw := hw) fit := by
  normalize_code_arrays copyFiltAndClearCode <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
set_option linter.unusedSimpArgs false in
theorem prepDenseInCode_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 5 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (prepDenseInCode (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).map (instr width) =
      prepDenseInCode (hi := hi) (hw := hw) fit := by
  normalize_code_arrays prepDenseInCode <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem packFixedHeaderCode_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 24 < 2 ^ bits) (width : 21 ≤ bits) :
    (packFixedHeaderCode (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).map (instr width) =
      packFixedHeaderCode (hi := hi) (hw := hw) fit := by
  normalize_code_arrays packFixedHeaderCode <;> decide

open RamReducibleFilter (reducibleDfsAndFilterProgram)
open RamDagReach (dagReachKahnProgram)
open RamPrefixAndForestLoop (adapter1Code adapter2Code)
open RamQuotientEmitter (quotientEmitProgram)
open RamSealedPacker (shiftToZeroPhase)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
set_option linter.unusedSimpArgs false in
theorem reducibleDfsAndFilterProgram_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 5 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (reducibleDfsAndFilterProgram (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).map (instr width) =
      reducibleDfsAndFilterProgram (hi := hi) (hw := hw) fit := by
  normalize_code_arrays reducibleDfsAndFilterProgram <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
set_option linter.unusedSimpArgs false in
theorem dagReachKahnProgram_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 5 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (dagReachKahnProgram (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).map (instr width) =
      dagReachKahnProgram (hi := hi) (hw := hw) fit := by
  normalize_code_arrays dagReachKahnProgram <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
set_option linter.unusedSimpArgs false in
theorem adapter1Code_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 10 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (adapter1Code (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).map (instr width) =
      adapter1Code (hi := hi) (hw := hw) fit := by
  normalize_code_arrays adapter1Code <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
set_option linter.unusedSimpArgs false in
theorem adapter2Code_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) :
    (adapter2Code (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _)).map (instr width) =
      adapter2Code (hi := hi) (hw := hw) := by
  normalize_code_arrays adapter2Code <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
set_option linter.unusedSimpArgs false in
theorem quotientEmitProgram_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) :
    (quotientEmitProgram (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _)).map (instr width) =
      quotientEmitProgram (hi := hi) (hw := hw) := by
  normalize_code_arrays quotientEmitProgram <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
set_option linter.unusedSimpArgs false in
theorem shiftToZeroPhase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 32 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    ((shiftToZeroPhase (bits := 21) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).code).map (instr width) =
      (shiftToZeroPhase (hi := hi) (hw := hw) fit).code := by
  normalize_code_arrays shiftToZeroPhase <;> decide

open StaticLookup.RamGlobalStaticTree (recordPrepPhase sourceDirPhase)
open StaticLookup.RamEulerScatter (domThenEulerPhase)
open StaticLookup.RamStaticTreePacked (packedBuildPhase)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem recordPrepPhase_code_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (width : 21 ≤ bits) :
    ((recordPrepPhase (bits := 21) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _)).code).map (instr width) =
    (recordPrepPhase (hi := hi) (hw := hw)).code := by
  normalize_code_arrays recordPrepPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem recordPrepPhase_haltPC_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
     :
    (recordPrepPhase (bits := 21) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _)).haltPC =
    (recordPrepPhase (hi := hi) (hw := hw)).haltPC := by
  normalize_code_arrays recordPrepPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem sourceDirPhase_code_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (fit : 16 < 2 ^ bits)
    (width : 21 ≤ bits) :
    ((sourceDirPhase (bits := 21) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).code).map (instr width) =
    (sourceDirPhase (hi := hi) (hw := hw) fit).code := by
  normalize_code_arrays sourceDirPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem sourceDirPhase_haltPC_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (fit : 16 < 2 ^ bits)
     :
    (sourceDirPhase (bits := 21) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide)).haltPC =
    (sourceDirPhase (hi := hi) (hw := hw) fit).haltPC := by
  normalize_code_arrays sourceDirPhase <;> decide


section LinkedProgramWidth

open RamProgram.FixedROM (Phase join)
open RamDomAndStaticTree (linkNonEmpty)

variable {small big input₀ work₀ input₁ work₁ : Nat}
  {hi₀ : input₀ ≤ 2 ^ small} {hw₀ : work₀ ≤ 2 ^ small}
  {hi₁ : input₁ ≤ 2 ^ big} {hw₁ : work₁ ≤ 2 ^ big}

local notation "L₀" => RamForestProgram.layout small input₀ work₀ hi₀ hw₀
local notation "L₁" => RamForestProgram.layout big input₁ work₁ hi₁ hw₁

private theorem relocate_width {regs : Nat} (width : small ≤ big) (base : Nat)
    (op : Instr small regs) : instr width (relocateInstr base op) =
      relocateInstr base (instr width op) := by
  cases op <;> rfl

variable {regs : Nat}

local notation "Generic₀" => Layout.mk regs input₀ work₀ hi₀ hw₀
local notation "Generic₁" => Layout.mk regs input₁ work₁ hi₁ hw₁

def PhaseWidth (width : small ≤ big) (p : Phase Generic₀) (q : Phase Generic₁) : Prop :=
  p.code.map (instr width) = q.code ∧ p.haltPC = q.haltPC

/-- Transport a linked instruction segment without unfolding either side. -/
theorem joinCode_width (width : small ≤ big)
    {front tail : Program Generic₀} {front' tail' : Program Generic₁}
    {pc pc' : Nat} (atPC : pc < front.size) (atPC' : pc' < front'.size)
    (frontEq : front.map (instr width) = front') (tailEq : tail.map (instr width) = tail')
    (pcEq : pc = pc') :
    (join front tail pc atPC).map (instr width) = join front' tail' pc' atPC' := by
  have sizeEq : front.size = front'.size := by
    simpa only [Array.size_map] using congrArg Array.size frontEq
  have reloc : (instr (regs := regs) width) ∘ relocateInstr front.size =
      relocateInstr front.size ∘ instr width := funext (relocate_width width _)
  simp only [join, Array.map_append, Array.map_set, Array.map_map, instr, reloc]
  rw [← Array.map_map, tailEq]
  have updateEq :
      (front.map (instr width)).set pc (.goto front.size)
        (by simpa only [Array.size_map] using atPC) =
      front'.set pc' (.goto front'.size) atPC' := by
    apply Array.ext
    · simp only [Array.size_set, Array.size_map, sizeEq]
    · intro j _ _
      simp only [Array.getElem_set, pcEq, sizeEq, frontEq]
  rw [updateEq, sizeEq]

theorem phaseLink_width (width : small ≤ big) {p₀ q₀ : Phase Generic₀} {p₁ q₁ : Phase Generic₁}
    (hp : PhaseWidth width p₀ p₁) (hq : PhaseWidth width q₀ q₁) :
    PhaseWidth width (p₀.link q₀) (p₁.link q₁) := by
  refine ⟨joinCode_width width p₀.haltFits p₁.haltFits hp.1 hq.1 hp.2, ?_⟩
  have hsize : p₀.code.size = p₁.code.size := by
    simpa only [Array.size_map] using congrArg Array.size hp.1
  simp only [Phase.link, hsize, hq.2]

inductive PhaseWidths (width : small ≤ big) : List (Phase Generic₀) → List (Phase Generic₁) → Prop
  | nil : PhaseWidths width [] []
  | cons {p q ps qs} : PhaseWidth width p q → PhaseWidths width ps qs →
      PhaseWidths width (p :: ps) (q :: qs)

theorem phaseNonempty_width (width : small ≤ big) {ps : List (Phase Generic₀)}
    {qs : List (Phase Generic₁)} (tail : PhaseWidths width ps qs) :
    ∀ {p : Phase Generic₀} {q : Phase Generic₁}, PhaseWidth width p q →
      PhaseWidth width (linkNonEmpty p ps) (linkNonEmpty q qs) := by
  induction tail with
  | nil => intro _ _ same; exact same
  | cons h _ ih =>
    intro p q head
    exact phaseLink_width width head (ih h)

theorem phaseWidth_of_code (width : small ≤ big) {p : Phase Generic₀} {q : Phase Generic₁}
    (code : p.code.map (instr width) = q.code) : PhaseWidth width p q := by
  refine ⟨code, q.uniqueHalt p.haltPC ?_⟩
  rw [← code, Array.getElem?_map, p.haltAt]
  rfl

open StaticLookup.RamLevelTableBuild (pipelinePhase)

theorem pipelinePhase_width (width : small ≤ big) {ps : List (Phase L₀)} {qs : List (Phase L₁)}
    (same : PhaseWidths width ps qs) :
    PhaseWidth width (pipelinePhase ps) (pipelinePhase qs) := by
  induction same with
  | nil =>
    apply phaseWidth_of_code width
    change (#[Instr.halt] : Array (Instr small 15)).map (instr width) = #[Instr.halt]
    rw [List.map_toArray]
    rfl
  | cons h _ ih => exact phaseLink_width width h ih

end LinkedProgramWidth


open StaticLookup.RamEulerScatter (domEulerSetup scatterPhase)
open StaticLookup.RamTreeRecords.Build (build)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem domEulerSetup_phase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 1 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (domEulerSetup (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _)
      (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21)) (domEulerSetup (hi := hi) (hw := hw) fit) := by
  constructor <;> normalize_code_arrays domEulerSetup <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem scatterPhase_phase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 1 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (scatterPhase (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _)
      (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21)) (scatterPhase (hi := hi) (hw := hw) fit) := by
  constructor <;> normalize_code_arrays scatterPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem build_phase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 1 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (build (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _)
      (hw := Nat.zero_le _) (by decide : 1 < 2 ^ 21)) (build (hi := hi) (hw := hw) fit) := by
  constructor <;> normalize_code_arrays build <;> decide


open StaticLookup

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
set_option linter.unusedSimpArgs false in
theorem treeDimensions_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 2 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidths width
      (RamTreeDimensions.phases (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 2 < 2 ^ 21))
      (RamTreeDimensions.phases (hi := hi) (hw := hw) fit) := by
  unfold RamTreeDimensions.phases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays RamTreeDimensions.phases <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
set_option linter.unusedSimpArgs false in
theorem treeTableSizes_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) :
    PhaseWidths width
      (RamTreeTableSizes.phases (bits := 21) (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _))
      (RamTreeTableSizes.phases (hi := hi) (hw := hw)) := by
  unfold RamTreeTableSizes.phases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays RamTreeTableSizes.phases <;> decide


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem staticEulerPhases_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidths width
      (RamEulerTableBuild.buildPhases (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (RamEulerTableBuild.buildPhases (hi := hi) (hw := hw) fit) := by
  unfold RamEulerTableBuild.buildPhases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays RamEulerTableBuild.buildPhases <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem staticLevelPhases_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidths width
      (RamLevelTableBuild.phases (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (RamLevelTableBuild.phases (hi := hi) (hw := hw) fit) := by
  unfold RamLevelTableBuild.phases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays RamLevelTableBuild.phases <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem staticJumpPhases_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidths width
      (RamJumpTableBuild.phases (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (RamJumpTableBuild.phases (hi := hi) (hw := hw) fit) := by
  unfold RamJumpTableBuild.phases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · apply phaseWidth_of_code width
    normalize_code_arrays RamJumpTableBuild.phases <;> decide
  · exact pipelinePhase_width width (treeDimensions_width _ width)
  · apply phaseWidth_of_code width
    normalize_code_arrays RamJumpTableBuild.phases <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays RamJumpTableBuild.phases <;> decide

private theorem storeSeqInstrs_width {small big k : Nat} (width : small ≤ big)
    (ptr one : Fin k) (regs : List (Fin k)) :
    (ExitSummaryBuild.storeSeqInstrs (bits := small) ptr one regs).map (instr width) =
      ExitSummaryBuild.storeSeqInstrs (bits := big) ptr one regs := by
  induction regs with
  | nil => rfl
  | cons v rest ih =>
    cases rest with
    | nil => rfl
    | cons w tail =>
      simpa only [ExitSummaryBuild.storeSeqInstrs, List.map_cons, instr] using
        congrArg (fun xs => Instr.storeData ptr v :: Instr.add ptr ptr one :: xs) ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem staticFinishPhases_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidths width
      (RamStaticTreeFinish.phases (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (RamStaticTreeFinish.phases (hi := hi) (hw := hw) fit) := by
  unfold RamStaticTreeFinish.phases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays RamStaticTreeFinish.phases
  all_goals first | exact storeSeqInstrs_width width _ _ _ | decide

theorem packedBuildPhase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamStaticTreePacked.packedBuildPhase (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (RamStaticTreePacked.packedBuildPhase (hi := hi) (hw := hw) fit) := by
  unfold RamStaticTreePacked.packedBuildPhase RamStaticTreeFinish.buildPhase
    RamJumpTableBuild.buildPhase RamLevelTableBuild.buildPhase
  apply phaseLink_width width
  · exact pipelinePhase_width width (treeDimensions_width _ width)
  apply phaseLink_width width
  · exact pipelinePhase_width width (treeTableSizes_width width)
  apply phaseLink_width width
  · apply phaseLink_width width
    · apply phaseLink_width width
      · exact pipelinePhase_width width (staticEulerPhases_width fit width)
      · exact pipelinePhase_width width (staticLevelPhases_width fit width)
    · exact pipelinePhase_width width (staticJumpPhases_width fit width)
  · exact pipelinePhase_width width (staticFinishPhases_width fit width)

open RamDomBuild (domSkewBuildPhase domSkewBuildProgram)
open RamDomAndStaticTree (domSkewAndStaticTreePhase)
open RamEulerScatter (domThenEulerPhase)
open RamGlobalStaticTree (globalStaticTreePhase)

open Lean in
local macro "unfold_dom_tail" : tactic => do
  let modulePrefix := (Name.num `_private.PaperB.RamDomAndStaticTree 0) ++
    `PaperB.RamDomAndStaticTree
  let names := ["domAndStaticTreeTail", "finishPhases", "csrPhases"].map
    fun suffix => mkIdent (Name.str modulePrefix suffix)
  let lemmas ← names.toArray.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:term)
  `(tactic| simp only [$lemmas,*, List.append])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem domSkewBuildPhase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 10 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (domSkewBuildPhase (inputCap := 0) (workCap := 0)
        (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≤ 2 ^ 21))
      (domSkewBuildPhase hi hw fit) := by
  apply phaseWidth_of_code width
  change (domSkewBuildProgram _ _ _).map (instr width) = domSkewBuildProgram hi hw fit
  normalize_code_arrays domSkewBuildProgram <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
theorem domSkewAndStaticTreePhase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 10 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (domSkewAndStaticTreePhase (inputCap := 0) (workCap := 0)
        (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≤ 2 ^ 21))
      (domSkewAndStaticTreePhase hi hw fit) := by
  unfold domSkewAndStaticTreePhase
  apply phaseNonempty_width width
  · unfold_dom_tail
    repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
    all_goals apply phaseWidth_of_code width
    all_goals normalize_code_arrays domSkewAndStaticTreePhase <;> decide
  · exact domSkewBuildPhase_width fit width

theorem domThenEulerPhase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 10 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (domThenEulerPhase (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 10 ≤ 2 ^ 21))
      (domThenEulerPhase (hi := hi) (hw := hw) fit) := by
  unfold domThenEulerPhase
  apply phaseNonempty_width width
  · exact .cons (domEulerSetup_phase_width _ width) (.cons (scatterPhase_phase_width _ width) .nil)
  · exact domSkewAndStaticTreePhase_width fit width

theorem globalStaticTreePhase_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (globalStaticTreePhase (inputCap := 0) (workCap := 0)
        (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (globalStaticTreePhase (hi := hi) (hw := hw) fit) := by
  unfold globalStaticTreePhase
  apply phaseNonempty_width width
  · exact .cons ⟨recordPrepPhase_code_width width, recordPrepPhase_haltPC_width⟩
      (.cons (build_phase_width _ width)
        (.cons ⟨sourceDirPhase_code_width fit width, sourceDirPhase_haltPC_width fit⟩
          (.cons (packedBuildPhase_width fit width) .nil)))
  · exact domThenEulerPhase_width _ width

open RamFamilyForestLoop (familyForestLoopCode)

private theorem arrayAppend_congr {α : Type} {a b c d : Array α}
    (left : a = b) (right : c = d) : a ++ c = b ++ d := by
  rw [left, right]

open Lean in
local macro "unfold_family_lift" : tactic => do
  let name := (Name.num `_private.PaperB.RamFamilyForestLoopProgram 0) ++
    `PaperB.RamFamilyForestLoop.liftedRawSlice
  `(tactic| unfold $(mkIdent name))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
set_option linter.unusedSimpArgs false in
theorem familyForestLoopCode_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 32 ≤ 2 ^ bits) (width : 21 ≤ bits) (code : Array (Instr 21 15)) :
    (familyForestLoopCode (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) code (by decide)).map (instr width) =
      familyForestLoopCode (hi := hi) (hw := hw) (code.map (instr width)) fit := by
  unfold familyForestLoopCode
  simp only [Array.map_append, Array.size_map]
  apply arrayAppend_congr
  · apply arrayAppend_congr
    · normalize_code_arrays familyForestLoopCode <;> decide
    · unfold_family_lift
      let commute : (instr (regs := 16) width) ∘ relocateInstr RamFamilyForestLoop.offRaw =
          relocateInstr RamFamilyForestLoop.offRaw ∘ instr width :=
        funext (relocate_width width _)
      rw [Array.size_map, Array.map_map, commute, ← Array.map_map, Array.map_extract,
        liftCode_width]
      rfl
  · normalize_code_arrays familyForestLoopCode <;> decide


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem forestStage1_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 4 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamForestProgram.RawBuild.stage1Phase (hi := hbi) (hw := hbw) (by decide : 4 ≤ 2 ^ 21))
      (RamForestProgram.RawBuild.stage1Phase (hi := hi) (hw := hw) fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamForestProgram.RawBuild.stage1Phase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem forestDictSort_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamForestProgram.DictSort.dictSortPhase hbi hbw (by decide : 8 ≤ 2 ^ 21))
      (RamForestProgram.DictSort.dictSortPhase hi hw fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamForestProgram.DictSort.dictSortPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem forestSweepInit_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamForestProgram.Sweep.sweepInitPhase hbi hbw (by decide : 8 ≤ 2 ^ 21))
      (RamForestProgram.Sweep.sweepInitPhase hi hw fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamForestProgram.Sweep.sweepInitPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem forestCutoffSweepLoop_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (cutoff : 30 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamForestProgram.Sweep.modeSweepLoopPhase hbi hbw (by decide : 8 ≤ 2 ^ 21) (.cutoff (by decide)))
      (RamForestProgram.Sweep.modeSweepLoopPhase hi hw fit (.cutoff cutoff)) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamForestProgram.Sweep.modeSweepLoopPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem forestSweepTail_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamForestProgram.Sweep.sweepStage2cPhase hbi hbw (by decide : 8 ≤ 2 ^ 21))
      (RamForestProgram.Sweep.sweepStage2cPhase hi hw fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamForestProgram.Sweep.sweepStage2cPhase <;> decide

open RamProgram.FixedROM (Phase)
open RamForestProgram.Sweep (modeSweepPhase)
open RamForestProgram.RawBuild (modeLargeFrontPhase modeLargeBuildProgram)
open RamForestProgram.Finish (parentFinishPhase parentFinishPhase_code fullPackedFinishProgram)
open RamFamilyForestLoop (modeFamilyForestLoopProgram)

open Lean in
local macro "prefix_copy_phase" : term => do
  let name := (Name.num `_private.PaperB.RamForestPackedFinish 0) ++
    `PaperB.RamForestProgram.Finish.prefixCopyPhase
  pure (mkIdent name)

private def packedForestFinishPhase {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Phase (RamForestProgram.layout bits inputCap workCap hi hw) :=
  (prefix_copy_phase).link parentFinishPhase

private theorem packedForestFinishPhase_code {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (packedForestFinishPhase (hi := hi) (hw := hw)).code =
      fullPackedFinishProgram (hi := hi) (hw := hw) := by
  simp only [packedForestFinishPhase, Phase.link, parentFinishPhase_code, fullPackedFinishProgram]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
set_option linter.unusedSimpArgs false in
private theorem packedForestFinishPhase_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) :
    PhaseWidth width
      (packedForestFinishPhase (bits := 21) (hi := hbi) (hw := hbw))
      (packedForestFinishPhase (hi := hi) (hw := hw)) := by
  unfold packedForestFinishPhase
  apply phaseLink_width width <;> apply phaseWidth_of_code width
  · normalize_code_arrays fullPackedFinishProgram <;> decide
  · normalize_code_arrays parentFinishPhase <;> decide

theorem modeCutoffFront_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (cutoff : 30 ≤ 2 ^ bits) (width : 21 ≤ bits) :
 PhaseWidth width
      (modeLargeFrontPhase hbi hbw (by decide : 8 ≤ 2 ^ 21) (.cutoff (by decide)))
      (modeLargeFrontPhase hi hw fit (.cutoff cutoff)) := by
  unfold modeLargeFrontPhase modeSweepPhase
  exact phaseLink_width width (forestStage1_width _ width)
    (phaseLink_width width (forestDictSort_width fit width)
      (phaseLink_width width (forestSweepInit_width fit width)
        (phaseLink_width width (forestCutoffSweepLoop_width fit cutoff width)
          (forestSweepTail_width fit width))))

theorem modeCutoffLargeBuildProgram_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (cutoff : 30 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (modeLargeBuildProgram (inputCap := 0) (workCap := 0)
      (Nat.zero_le _) (Nat.zero_le _) (by decide : 8 ≤ 2 ^ 21) (.cutoff (by decide))).map
      (instr width) = modeLargeBuildProgram hi hw fit (.cutoff cutoff) := by
  unfold modeLargeBuildProgram
  rw [← packedForestFinishPhase_code, ← packedForestFinishPhase_code]
  exact (phaseLink_width width (modeCutoffFront_width fit cutoff width) (packedForestFinishPhase_width width)).1

theorem modeCutoffFamilyForestLoopProgram_width {bits inputCap workCap subIn subWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hsi : subIn ≤ 2 ^ bits) (hsw : subWork ≤ 2 ^ bits)
    (fit : 32 ≤ 2 ^ bits) (cutoff : 30 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (modeFamilyForestLoopProgram (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (subInCap := 0) (subWorkCap := 0)
      (Nat.zero_le _) (Nat.zero_le _) (by decide : 32 ≤ 2 ^ 21) (.cutoff (by decide))).map
      (instr width) =
      modeFamilyForestLoopProgram (hi := hi) (hw := hw) hsi hsw fit (.cutoff cutoff) := by
  unfold modeFamilyForestLoopProgram
  rw [familyForestLoopCode_width fit width, modeCutoffLargeBuildProgram_width _ cutoff width]

open PaperB.StaticLookup.RamOwnerFamilyLoop (encodeInstrAt compileVM)

private theorem encodeInstrAt_width {small big regs : Nat} (width : small ≤ big)
    (smallWide : 24 < 2 ^ small) (bigWide : 24 < 2 ^ big) (registers : regs ≤ 17)
    (base returnPC pc offset : Nat) (op : Instr small regs) :
    instr width (encodeInstrAt smallWide registers base returnPC pc op offset) =
      encodeInstrAt bigWide registers base returnPC pc (instr width op) offset := by
  match offset with
  | 0 => cases op <;> rfl
  | 1 => cases op <;> rfl
  | 2 => cases op <;> rfl
  | 3 => cases op <;> rfl
  | 4 => cases op <;> rfl
  | 5 => cases op <;> rfl
  | 6 => cases op <;> rfl
  | 7 => cases op <;> rfl
  | 8 => cases op <;> rfl
  | offset + 9 => cases op <;> rfl

theorem compileVM_width {small big regs input₀ work₀ input₁ work₁ subIn₀ subWork₀ subIn₁ subWork₁ : Nat}
    {hi₀ : input₀ ≤ 2 ^ small} {hw₀ : work₀ ≤ 2 ^ small}
    {hi₁ : input₁ ≤ 2 ^ big} {hw₁ : work₁ ≤ 2 ^ big}
    {si₀ : subIn₀ ≤ 2 ^ small} {sw₀ : subWork₀ ≤ 2 ^ small}
    {si₁ : subIn₁ ≤ 2 ^ big} {sw₁ : subWork₁ ≤ 2 ^ big}
    (width : small ≤ big) (smallWide : 24 < 2 ^ small) (bigWide : 24 < 2 ^ big)
    (registers : regs ≤ 17) (base returnPC : Nat)
    (code : Program (Layout.mk regs subIn₀ subWork₀ si₀ sw₀)) :
    (compileVM (hi := hi₀) (hw := hw₀) smallWide registers base returnPC code).map (instr width) =
      compileVM (hi := hi₁) (hw := hw₁) (shi := si₁) (shw := sw₁) bigWide registers
        base returnPC (code.map (instr width)) := by
  unfold compileVM
  apply Array.ext
  · simp
  · intro i _ _
    simp only [Array.getElem_map, Array.getElem_ofFn]
    exact encodeInstrAt_width width smallWide bigWide registers _ _ _ _ _

open PaperB.StaticLookup.RamOwnerFamilyLoop (vRetainCode)
open PaperB.StaticLookup.RamOwnerRetention (prepareDescriptors packLookup)

open Lean in
local macro "retention_span" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," wide:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamOwnerRetention 0) ++
    `PaperB.StaticLookup.RamOwnerRetention.spanPhase
  `(@$(mkIdent name) $b $i $w $hi $hw $wide)

open Lean in
local macro "retention_copies" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," wide:term "," k:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamOwnerRetention 0) ++
    `PaperB.StaticLookup.RamOwnerRetention.packPhases
  `(@$(mkIdent name) $b $i $w $hi $hw $wide $k)

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem retention_span_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 1 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (retention_span(21, baseIn, baseWork, hbi, hbw, (by decide : 1 < 2 ^ 21)))
      (retention_span(bits, inputCap, workCap, hi, hw, fit)) := by
  apply phaseWidth_of_code width
  normalize_code_arrays packLookup
  erw [Array.map_append, List.map_toArray, List.map_toArray]
  rfl

private theorem retention_copies_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 1 < 2 ^ bits) (width : 21 ≤ bits) (k : Nat) :
    PhaseWidth width
      (retention_copies(21, baseIn, baseWork, hbi, hbw, (by decide : 1 < 2 ^ 21), k))
      (retention_copies(bits, inputCap, workCap, hi, hw, fit, k)) := by
  induction k with
  | zero =>
    apply phaseWidth_of_code width
    change (#[Instr.halt] : Array (Instr 21 16)).map (instr width) = #[Instr.halt]
    rw [List.map_toArray]
    rfl
  | succ k ih =>
    exact phaseLink_width width (retention_span_width fit width) ih

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem retentionDescriptors_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (wide : 5950 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (prepareDescriptors (hi := hbi) (hw := hbw) (by decide : 5950 < 2 ^ 21))
      (prepareDescriptors (hi := hi) (hw := hw) wide) := by
  apply phaseWidth_of_code width
  normalize_code_arrays prepareDescriptors <;> decide

set_option maxHeartbeats 800000 in
theorem vRetainCode_width {bits workCap : Nat}
    (hw : workCap ≤ 2 ^ bits) (wide : 5969 < 2 ^ bits) (fit : 5000 ≤ workCap)
    (width : 21 ≤ bits) :
    (vRetainCode (bits := 21) (workCap := 5000) (by decide) (by decide) (by decide)).map
      (instr width) = vRetainCode hw wide fit := by
  unfold vRetainCode RamOwnerRetention.retainFromRegisters packLookup
  exact (phaseLink_width width (retentionDescriptors_width _ width)
    (retention_copies_width _ width 8)).1


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1050000 in
set_option linter.unusedSimpArgs false in
theorem ownerLookupPlacement_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (wide : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamOwnerLookupPlacement.prepare (hi := hbi) (hw := hbw) (by decide : 2500 < 2 ^ 21))
      (RamOwnerLookupPlacement.prepare (hi := hi) (hw := hw) wide) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamOwnerLookupPlacement.prepare <;> decide

open StaticLookup.Occurrence (rowPhase)
open StaticLookup.Occurrence.Scan (buildPhase loopCode)
open RamForestProgram.Sweep (mapHaltToGoto)

open Lean Elab Tactic in
local elab "occ_unfold" "[" defs:ident* "]" : tactic => do
  let p := (Name.num `_private.PaperB.RamOccurrenceScan 0) ++ `PaperB.StaticLookup.Occurrence.Scan
  let ids := defs.map fun suffix => mkIdent (Name.str p suffix.getId.toString)
  evalTactic (← `(tactic| unfold $ids:ident*))

open Lean in
local macro "occ_phase" "(" name:str "," b:term "," i:term "," w:term "," hi:term "," hw:term "," wide:term ")" : term => do
  let p := (Name.num `_private.PaperB.RamOccurrenceScan 0) ++ `PaperB.StaticLookup.Occurrence.Scan
  `(@$(mkIdent (Name.str p name.getString)) $b $i $w $hi $hw $wide)

private theorem mapHaltToGoto_width {small big : Nat} (width : small ≤ big) (base ret : Nat)
    (op : Instr small 15) :
    instr width (mapHaltToGoto base ret op) = mapHaltToGoto base ret (instr width op) := by
  cases op <;> rfl


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1050000 in
set_option linter.unusedSimpArgs false in
private theorem occurrenceRow_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (rowPhase (hi := hbi) (hw := hbw) (by decide : 16 < 2 ^ 21)) (rowPhase (hi := hi) (hw := hw) fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays rowPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1050000 in
set_option linter.unusedSimpArgs false in
private theorem occurrenceRoot_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 18 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (occ_phase("rootPhase",21, baseIn, baseWork, hbi, hbw, (by decide : 18 < 2 ^ 21))) (occ_phase("rootPhase",bits, inputCap, workCap, hi, hw, fit)) := by
  apply phaseWidth_of_code width
  normalize_code_arrays buildPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1050000 in
set_option linter.unusedSimpArgs false in
private theorem occurrenceAdvance_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 18 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (occ_phase("advancePhase",21, baseIn, baseWork, hbi, hbw, (by decide : 18 < 2 ^ 21))) (occ_phase("advancePhase",bits, inputCap, workCap, hi, hw, fit)) := by
  apply phaseWidth_of_code width
  normalize_code_arrays loopCode <;> decide

private theorem occurrenceWorker_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 18 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (occ_phase("worker",21,baseIn,baseWork,hbi,hbw,(by decide : 18 < 2 ^ 21)))
      (occ_phase("worker",bits,inputCap,workCap,hi,hw,fit)) := by
  occ_unfold [worker]
  exact phaseLink_width width (occurrenceRow_width _ width) (occurrenceAdvance_width fit width)

private theorem occurrenceLoop_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 18 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (occ_phase("loopPhase",21,baseIn,baseWork,hbi,hbw,(by decide : 18 < 2 ^ 21)))
      (occ_phase("loopPhase",bits,inputCap,workCap,hi,hw,fit)) := by
  apply phaseWidth_of_code width
  change (loopCode (hi := hbi) (hw := hbw) (by decide : 18 < 2 ^ 21)).map (instr width) =
    loopCode (hi := hi) (hw := hw) fit
  unfold loopCode
  occ_unfold [front endPC]
  let a := occ_phase("worker",21,baseIn,baseWork,hbi,hbw,(by decide : 18 < 2 ^ 21))
  let b := occ_phase("worker",bits,inputCap,workCap,hi,hw,fit)
  have workerEq : a.code.map (instr width) = b.code :=
    (occurrenceWorker_width fit width).1
  have lengthEq : a.code.size = b.code.size := by
    simpa only [Array.size_map] using congrArg Array.size workerEq
  change ((#[Instr.branchLt 0 1 1 (1 + a.code.size)] ++
    a.code.map (mapHaltToGoto 1 0)) ++ #[Instr.halt]).map (instr width) =
    (#[Instr.branchLt 0 1 1 (1 + b.code.size)] ++
    b.code.map (mapHaltToGoto 1 0)) ++ #[Instr.halt]
  have commute : (instr width) ∘ mapHaltToGoto 1 0 = mapHaltToGoto 1 0 ∘ (instr width) :=
    funext (mapHaltToGoto_width width 1 0)
  simp only [Array.map_append, Array.map_map, commute, List.map_toArray, List.map_cons,
    List.map_nil, instr, lengthEq]
  rw [← Array.map_map, workerEq]

theorem occurrenceScan_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 18 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (buildPhase (hi := hbi) (hw := hbw) (by decide : 18 < 2 ^ 21))
      (buildPhase (hi := hi) (hw := hw) fit) := by
  unfold buildPhase
  exact phaseLink_width width (occurrenceRoot_width fit width) (occurrenceLoop_width fit width)

open StaticLookup.RamQuotientSources (embedded)
open StaticLookup.RamOwnerLookupPlacement (loadOccurrence occurrenceProgram dropProgram reload)

theorem embedded_width {small big input₀ work₀ input₁ work₁ : Nat}
    {hi₀ : input₀ ≤ 2 ^ small} {hw₀ : work₀ ≤ 2 ^ small}
    {hi₁ : input₁ ≤ 2 ^ big} {hw₁ : work₁ ≤ 2 ^ big}
    (width : small ≤ big)
    {p : Phase (RamForestProgram.layout small input₀ work₀ hi₀ hw₀)}
    {q : Phase (RamForestProgram.layout big input₁ work₁ hi₁ hw₁)}
    (same : PhaseWidth width p q) :
    PhaseWidth width (embedded p) (embedded q) := by
  refine ⟨?_, same.2⟩
  simp only [embedded, embedProgram, Array.map_map, ← same.1]
  erw [Array.map_map]
  congr 1
  funext op
  cases op <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1050000 in
set_option linter.unusedSimpArgs false in
private theorem lookupLoadOccurrence_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (loadOccurrence (hi := hbi) (hw := hbw) (by decide : 2500 < 2 ^ 21))
      (loadOccurrence (hi := hi) (hw := hw) fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays loadOccurrence <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1050000 in
set_option linter.unusedSimpArgs false in
private theorem lookupDrop_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (dropProgram (hi := hbi) (hw := hbw) (by decide : 2500 < 2 ^ 21))
      (dropProgram (hi := hi) (hw := hw) fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays dropProgram <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1050000 in
set_option linter.unusedSimpArgs false in
private theorem lookupReload_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (reload (hi := hbi) (hw := hbw) (by decide : 2500 < 2 ^ 21))
      (reload (hi := hi) (hw := hw) fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays reload <;> decide

theorem ownerLookupFront_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (RamOwnerLookupFront.build (hi := hbi) (hw := hbw) (by decide : 2500 < 2 ^ 21))
      (RamOwnerLookupFront.build (hi := hi) (hw := hw) fit) := by
  unfold RamOwnerLookupFront.build occurrenceProgram
  exact phaseLink_width width
    (phaseLink_width width (lookupLoadOccurrence_width fit width)
      (embedded_width width (occurrenceScan_width _ width)))
    (phaseLink_width width (lookupDrop_width fit width) (lookupReload_width fit width))

open StaticLookup.RamLevelTableBuild (pipelinePhase)

open Lean Elab Tactic in
local elab "unfold_ordinary_phases" moduleId:ident : tactic => do
  let moduleName := moduleId.getId
  let p := Name.num (Name.str `_private.PaperB moduleName.toString) 0
  let n := Name.str `PaperB.StaticLookup moduleName.toString
  evalTactic (← `(tactic| unfold $(mkIdent (Name.str (p ++ n) "phases"))))


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem treeTraversal_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) :
    PhaseWidth width (RamTreeTraversal.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _))
      (RamTreeTraversal.build (hi := hi) (hw := hw)) := by
  unfold RamTreeTraversal.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays RamTreeTraversal.build <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem treeEuler_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (fit : 2 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (RamTreeTraversal.Euler.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 2 < 2 ^ 21))
      (RamTreeTraversal.Euler.build (hi := hi) (hw := hw) fit) := by
  unfold RamTreeTraversal.Euler.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · exact treeTraversal_width width
  · apply phaseWidth_of_code width
    normalize_code_arrays RamTreeTraversal.Euler.build <;> decide
  · exact scatterPhase_phase_width _ width

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem treeStatic_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (RamTreeStaticBuild.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (RamTreeStaticBuild.build (hi := hi) (hw := hw) fit) := by
  unfold RamTreeStaticBuild.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · apply phaseWidth_of_code width
    normalize_code_arrays RamTreeStaticBuild.build <;> decide
  · exact packedBuildPhase_width fit width

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem orderedTree_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (RamOrderedTreeBuild.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (RamOrderedTreeBuild.build (hi := hi) (hw := hw) fit) := by
  unfold RamOrderedTreeBuild.build
  unfold_ordinary_phases RamOrderedTreeBuild
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · exact build_phase_width _ width
  · exact treeEuler_width _ width
  · exact treeStatic_width fit width

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem pairTree_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (RamPairTreeBuild.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by decide : 16 < 2 ^ 21))
      (RamPairTreeBuild.build (hi := hi) (hw := hw) fit) := by
  unfold RamPairTreeBuild.build
  unfold_ordinary_phases RamPairTreeBuild
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · apply phaseWidth_of_code width
    normalize_code_arrays RamPairTreeBuild.build <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays RamPairTreeBuild.build <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays RamPairTreeBuild.build <;> decide
  · exact orderedTree_width fit width
open StaticLookup.Reconstruction.UnionForest.RamMerge

open Lean Elab Tactic in
local elab "unfold_weighted_init" : tactic => do
  let n := (Name.num `_private.PaperB.RamWeightedInit 0) ++
    `PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.Init.phases
  evalTactic (← `(tactic| unfold $(mkIdent n)))


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem weightedSort_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (width : 21 ≤ bits) (reverse : Bool) :
    PhaseWidth width (StaticLookup.Reconstruction.WeightedSort.Prepare.sortFromWeights (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 8 ≤ 2 ^ 21) reverse)
      (StaticLookup.Reconstruction.WeightedSort.Prepare.sortFromWeights (hi := hi) (hw := hw) fit reverse) := by
  unfold StaticLookup.Reconstruction.WeightedSort.Prepare.sortFromWeights
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · apply phaseWidth_of_code width
    cases reverse <;> normalize_code_arrays StaticLookup.Reconstruction.WeightedSort.Prepare.sortFromWeights <;> decide
  · apply phaseWidth_of_code width
    cases reverse <;> normalize_code_arrays StaticLookup.Reconstruction.WeightedSort.Prepare.sortFromWeights <;> decide
  · apply phaseWidth_of_code width
    cases reverse <;> normalize_code_arrays StaticLookup.Reconstruction.WeightedSort.Prepare.sortFromWeights <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem weightedGather_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (Gather.gather (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 8 ≤ 2 ^ 21))
      (Gather.gather (hi := hi) (hw := hw) fit) := by
  unfold Gather.gather
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · apply phaseWidth_of_code width
    normalize_code_arrays Gather.gather <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays Gather.gather <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays Gather.gather <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem weightedReconstruct_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 2 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (Init.reconstructPhase (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 2 < 2 ^ 21))
      (Init.reconstructPhase (hi := hi) (hw := hw) fit) := by
  unfold Init.reconstructPhase
  unfold_weighted_init
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · apply phaseWidth_of_code width
    normalize_code_arrays Init.reconstructPhase <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays Init.reconstructPhase <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays Init.reconstructPhase <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays Init.reconstructPhase <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays Init.reconstructPhase <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays Init.reconstructPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem weightedBuild_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (width : 21 ≤ bits) (reverse : Bool) :
    PhaseWidth width (Build.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 8 ≤ 2 ^ 21) reverse)
      (Build.build (hi := hi) (hw := hw) fit reverse) := by
  unfold Build.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · exact weightedSort_width fit width reverse
  · exact weightedGather_width fit width
  · exact weightedReconstruct_width _ width

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem weightedRecords_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (width : 21 ≤ bits) (reverse : Bool) :
    PhaseWidth width (TreeRecords.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 8 ≤ 2 ^ 21) reverse)
      (TreeRecords.build (hi := hi) (hw := hw) fit reverse) := by
  unfold TreeRecords.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · exact weightedBuild_width fit width reverse
  · apply phaseWidth_of_code width
    cases reverse <;> normalize_code_arrays TreeRecords.build <;> decide
  · exact build_phase_width _ width

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem weightedEuler_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 8 ≤ 2 ^ bits) (width : 21 ≤ bits) (reverse : Bool) :
    PhaseWidth width (TreeEuler.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 8 ≤ 2 ^ 21) reverse)
      (TreeEuler.build (hi := hi) (hw := hw) fit reverse) := by
  unfold TreeEuler.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · exact weightedRecords_width fit width reverse
  · exact treeEuler_width _ width

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem weightedStatic_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) (reverse : Bool) :
    PhaseWidth width (WeightedStatic.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 16 < 2 ^ 21) reverse)
      (WeightedStatic.build (hi := hi) (hw := hw) fit reverse) := by
  unfold WeightedStatic.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · exact weightedEuler_width _ width reverse
  · exact treeStatic_width fit width

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem dropBuild_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (RamDropWeightInputs.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 16 < 2 ^ 21))
      (RamDropWeightInputs.build (hi := hi) (hw := hw) fit) := by
  unfold RamDropWeightInputs.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · apply phaseWidth_of_code width
    normalize_code_arrays RamDropWeightInputs.build <;> decide
  · apply phaseWidth_of_code width
    normalize_code_arrays RamDropWeightInputs.build <;> decide
  · exact weightedStatic_width fit width true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
theorem occurrenceWeightBuild_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) (upper : Bool) :
    PhaseWidth width (Occurrence.Weights.build (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
        (by decide : 16 < 2 ^ 21) upper)
      (Occurrence.Weights.build (hi := hi) (hw := hw) fit upper) := by
  unfold Occurrence.Weights.build
  apply pipelinePhase_width width
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  · apply phaseWidth_of_code width
    cases upper <;> normalize_code_arrays Occurrence.Weights.build <;> decide
  · apply phaseWidth_of_code width
    cases upper <;> normalize_code_arrays Occurrence.Weights.build <;> decide
  · exact weightedStatic_width fit width (!upper)
open StaticLookup.RamWeightedSlices (tripleCode)

theorem tripleCode_width {small big i₀ w₀ i₁ w₁ : Nat}
    {hi₀ : i₀ ≤ 2 ^ small} {hw₀ : w₀ ≤ 2 ^ small}
    {hi₁ : i₁ ≤ 2 ^ big} {hw₁ : w₁ ≤ 2 ^ big}
    (width : small ≤ big) (drop lower upper : Array (Instr small 15))
    (pin d l u : Word small) :
    (tripleCode (hi := hi₀) (hw := hw₀) drop lower upper pin d l u).map (instr width) =
      tripleCode (hi := hi₁) (hw := hw₁) (drop.map (instr width))
        (lower.map (instr width)) (upper.map (instr width))
        (word width pin) (word width d) (word width l) (word width u) := by
  unfold tripleCode
  apply joinCode_width width
  · exact liftCode_width width pin d drop
  · apply joinCode_width width
    · exact liftCode_width width pin l lower
    · exact liftCode_width width pin u upper
    · rw [Array.size_map]
  · rw [Array.size_map]

open StaticLookup.RamWeightedSlices (packedProgram)
open StaticLookup.RamWeightedSlices (sliceWords subLayout)
open StaticLookup.RamTreeBuildCapacity (drop_capacity occurrence_capacity)

private theorem dropBuild_fromWidth {bits smallCap largeCap : Nat}
    {smallFit : smallCap ≤ 2 ^ 21} {largeFit : largeCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamDropWeightInputs.build (hi := Nat.zero_le _) (hw := smallFit) (by decide : 16 < 2 ^ 21))
      (RamDropWeightInputs.build (hi := Nat.zero_le _) (hw := largeFit) fit) := by
  apply phaseWidth_of_code width
  rw [drop_capacity (hx := smallFit) (hy := Nat.zero_le _) (by decide : 16 < 2 ^ 21)]
  exact (dropBuild_width fit width).1

private theorem occurrenceWeightBuild_fromWidth {bits smallCap largeCap : Nat}
    {smallFit : smallCap ≤ 2 ^ 21} {largeFit : largeCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) (upper : Bool) :
    PhaseWidth width
      (Occurrence.Weights.build (hi := Nat.zero_le _) (hw := smallFit) (by decide : 16 < 2 ^ 21) upper)
      (Occurrence.Weights.build (hi := Nat.zero_le _) (hw := largeFit) fit upper) := by
  apply phaseWidth_of_code width
  rw [occurrence_capacity (hx := smallFit) (hy := Nat.zero_le _) (by decide : 16 < 2 ^ 21) upper]
  exact (occurrenceWeightBuild_width fit width upper).1

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem weightedArgument_width {bits smallCap largeCap : Nat}
    {smallFit : smallCap ≤ 2 ^ 21} {largeFit : largeCap ≤ 2 ^ bits}
    (fit : 12 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamWeightedArguments.load (hi := Nat.zero_le _) (hw := smallFit) (by decide : 12 < 2 ^ 21))
      (RamWeightedArguments.load (hi := Nat.zero_le _) (hw := largeFit) fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamWeightedArguments.load <;> decide

open Lean in
local macro "weighted_from_header" "(" b:term "," c:term "," fits:term "," wide:term "," body:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamWeightedQuotientBuild 0) ++
    `PaperB.StaticLookup.RamWeightedSlices.fromHeader
  `(@$(mkIdent name) $b $c $fits $wide $body)

private theorem weightedFromHeader_width {bits smallCap largeCap : Nat}
    {smallFit : smallCap ≤ 2 ^ 21} {largeFit : largeCap ≤ 2 ^ bits}
    {p : Phase (subLayout smallCap smallFit)} {q : Phase (subLayout largeCap largeFit)}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits) (same : PhaseWidth width p q) :
    PhaseWidth width
      (weighted_from_header(21, smallCap, smallFit, (by decide : 16 < 2 ^ 21), p))
      (weighted_from_header(bits, largeCap, largeFit, fit, q)) := by
  apply pipelinePhase_width width
  exact .cons (weightedArgument_width (by omega) width) (.cons same .nil)

private theorem tripleCongr {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (pin d l u : Word bits)
    {d₀ d₁ l₀ l₁ u₀ u₁ : Array (Instr bits 15)}
    (hd : d₀ = d₁) (hl : l₀ = l₁) (hu : u₀ = u₁) :
    tripleCode (hi := hi) (hw := hw) d₀ l₀ u₀ pin d l u =
      tripleCode (hi := hi) (hw := hw) d₁ l₁ u₁ pin d l u := by
  rw [hd, hl, hu]

theorem weightedPackedProgram_width {bits inputCap workCap baseIn baseWork : Nat}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 16 < 2 ^ bits) (width : 21 ≤ bits)
    (n : Nat) (smallDrop : sliceWords n < 2 ^ 21) (smallOcc : sliceWords (4 * n + 1) < 2 ^ 21)
    (largeDrop : sliceWords n < 2 ^ bits) (largeOcc : sliceWords (4 * n + 1) < 2 ^ bits)
    (pin d l u : Word 21) :
    (packedProgram (hi := hbi) (hw := hbw)
      n (by decide : 16 < 2 ^ 21) smallDrop smallOcc pin d l u).map (instr width) =
      packedProgram (hi := hi) (hw := hw) n fit largeDrop largeOcc
        (word width pin) (word width d) (word width l) (word width u) := by
  let baseWide : 16 < 2 ^ 21 := by decide
  let smallD := weighted_from_header(21, sliceWords n, Nat.le_of_lt smallDrop, baseWide,
    RamDropWeightInputs.build (hi := Nat.zero_le _) (hw := Nat.le_of_lt smallDrop) baseWide)
  let largeD := weighted_from_header(bits, sliceWords n, Nat.le_of_lt largeDrop, fit,
    RamDropWeightInputs.build (hi := Nat.zero_le _) (hw := Nat.le_of_lt largeDrop) fit)
  let smallO (upper : Bool) := weighted_from_header(21, sliceWords (4 * n + 1),
    Nat.le_of_lt smallOcc, baseWide,
    Occurrence.Weights.build (hi := Nat.zero_le _) (hw := Nat.le_of_lt smallOcc) baseWide upper)
  let largeO (upper : Bool) := weighted_from_header(bits, sliceWords (4 * n + 1),
    Nat.le_of_lt largeOcc, fit,
    Occurrence.Weights.build (hi := Nat.zero_le _) (hw := Nat.le_of_lt largeOcc) fit upper)
  have drops : smallD.code.map (instr width) = largeD.code :=
    (weightedFromHeader_width fit width (dropBuild_fromWidth fit width)).1
  have occurrences (upper : Bool) : (smallO upper).code.map (instr width) = (largeO upper).code :=
    (weightedFromHeader_width fit width (occurrenceWeightBuild_fromWidth fit width upper)).1
  change (tripleCode smallD.code (smallO false).code (smallO true).code pin d l u).map (instr width) =
    tripleCode largeD.code (largeO false).code (largeO true).code
      (word width pin) (word width d) (word width l) (word width u)
  calc
    _ = tripleCode (hi := hi) (hw := hw) (smallD.code.map (instr width))
          ((smallO false).code.map (instr width)) ((smallO true).code.map (instr width))
          (word width pin) (word width d) (word width l) (word width u) :=
        tripleCode_width width _ _ _ pin d l u
    _ = _ := tripleCongr _ _ _ _ drops (occurrences false) (occurrences true)

open StaticLookup.RamQuotientArena (headerAddresses directoryPointers headerPorts)

open Lean Elab Tactic in
local elab "unfold_window_def" source:ident ns:ident defs:ident* "done" : tactic => do
  let root := Name.num (Name.str `_private.PaperB source.getId.toString) 0
  let p := root ++ Name.str `PaperB.StaticLookup ns.getId.toString
  let names := defs.map fun suffix => mkIdent (Name.str p suffix.getId.toString)
  evalTactic (← `(tactic| unfold $names:ident*))

open Lean in
local macro "window_phase" "(" nm:str "," b:term "," i:term "," w:term "," hi:term "," hw:term "," wide:term "," p:term ")" : term => do
  let root := Name.num `_private.PaperB.RamPairTreeWindow 0
  let id := mkIdent (Name.str (root ++ `PaperB.StaticLookup.RamPairTreeWindow) nm.getString)
  `(@$id $b $i $w $hi $hw $wide $p)

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem pairSeed_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 16 < 2 ^ bits) (ptr : 21 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (window_phase("seed", 21, baseIn, baseWork, hbi, hbw, (by decide : 16 < 2 ^ 21),
        (headerAddresses (by decide : 21 < 2 ^ 21)).treePtrs))
      (window_phase("seed", bits, inputCap, workCap, hi, hw, fit, (headerAddresses ptr).treePtrs)) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamPairTreeWindow.build
  simp [headerAddresses, RamQuotientWindows.Addresses.treePtrs, word]
  exact ⟨rfl, rfl, rfl⟩

private theorem pairBeforeLift_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 16 < 2 ^ bits) (ptr : 21 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (window_phase("beforeLift", 21, baseIn, baseWork, hbi, hbw, (by decide : 16 < 2 ^ 21),
        (headerAddresses (by decide : 21 < 2 ^ 21)).treePtrs))
      (window_phase("beforeLift", bits, inputCap, workCap, hi, hw, fit, (headerAddresses ptr).treePtrs)) := by
  unfold_window_def RamPairTreeWindow RamPairTreeWindow beforeLift done
  apply phaseLink_width width (pairSeed_width fit ptr width)
  apply phaseWidth_of_code width
  normalize_code_arrays RamPairTreeWindow.build <;> decide

theorem pairWindow_width {bits inputCap workCap baseIn baseWork : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
    (fit : 16 < 2 ^ bits) (ptr : 21 < 2 ^ bits) (width : 21 ≤ bits) :
    (RamPairTreeWindow.build (hi := hbi) (hw := hbw) 0 (by decide : 16 < 2 ^ 21)
      (Nat.zero_le _) (headerAddresses (by decide : 21 < 2 ^ 21)).treePtrs).map (instr width) =
      RamPairTreeWindow.build (hi := hi) (hw := hw) 0 fit (Nat.zero_le _)
        (headerAddresses ptr).treePtrs := by
  unfold RamPairTreeWindow.build
  unfold_window_def RamPairTreeWindow RamPairTreeWindow throughWindow done
  have front := pairBeforeLift_width (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw) fit ptr width
  apply joinCode_width width _ _ front.1 _ front.2
  rw [liftCode_width width]
  erw [(pairTree_width (hi := Nat.zero_le _) (hw := Nat.zero_le _) fit width).1]
  rfl


open StaticLookup.RamQuotientSeed (seedPipeline CopyKind HeaderKind)
open StaticLookup.RamWeightedSlices (outerLayout)

section OwnerNativeWindows

variable {bits baseIn baseWork inputCap workCap : Nat}
  {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
  {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}

local notation "S" => outerLayout 21 baseIn baseWork hbi hbw
local notation "T" => outerLayout bits inputCap workCap hi hw

theorem seedPipeline_width (width : 21 ≤ bits)
    {ps : List (Phase S)} {qs : List (Phase T)} (same : PhaseWidths width ps qs) :
    PhaseWidth width (seedPipeline ps) (seedPipeline qs) := by
  induction same with
  | nil =>
    apply phaseWidth_of_code width
    change (#[Instr.halt] : Array (Instr 21 16)).map (instr width) = #[Instr.halt]
    rw [List.map_toArray]
    rfl
  | cons head _ ih =>
    exact phaseLink_width width head ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
private theorem copyWindow_width (fit : 21 < 2 ^ bits) (width : 21 ≤ bits) (k : CopyKind) :
    PhaseWidth width
      (RamQuotientSeed.copy (hi := hbi) (hw := hbw) (by decide : 21 < 2 ^ 21) k)
      (RamQuotientSeed.copy (hi := hi) (hw := hw) fit k) := by
  unfold RamQuotientSeed.copy
  apply phaseLink_width width <;> apply phaseWidth_of_code width
  all_goals cases k <;> normalize_code_arrays RamQuotientSeed.copy <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1150000 in
set_option linter.unusedSimpArgs false in
private theorem installWindowHeader_width (fit : 21 < 2 ^ bits) (width : 21 ≤ bits)
    (k : HeaderKind) :
    PhaseWidth width
      (RamQuotientSeed.installHeader (hi := hbi) (hw := hbw) (by decide : 21 < 2 ^ 21) k)
      (RamQuotientSeed.installHeader (hi := hi) (hw := hw) fit k) := by
  unfold RamQuotientSeed.installHeader
  apply phaseLink_width width <;> apply phaseWidth_of_code width
  all_goals cases k <;> normalize_code_arrays RamQuotientSeed.installHeader <;> decide

private theorem prepareWindows_width (fit : 21 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamQuotientSeed.prepareWindows (hi := hbi) (hw := hbw) (by decide : 21 < 2 ^ 21))
      (RamQuotientSeed.prepareWindows (hi := hi) (hw := hw) fit) := by
  unfold RamQuotientSeed.prepareWindows
  apply seedPipeline_width width
  refine .cons ?_ (.cons (installWindowHeader_width fit width .drops)
    (.cons (installWindowHeader_width fit width .lower)
      (.cons (installWindowHeader_width fit width .upper) .nil)))
  unfold RamQuotientSeed.copyAll
  exact seedPipeline_width width
    (.cons (copyWindow_width fit width .records) (.cons (copyWindow_width fit width .drops)
      (.cons (copyWindow_width fit width .lower) (.cons (copyWindow_width fit width .upper) .nil))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
set_option linter.unusedSimpArgs false in
private theorem nativeWindowPrepare_width (fit : 21 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamQuotientSeed.prepare (hi := hbi) (hw := hbw) (by decide : 21 < 2 ^ 21)
        (headerAddresses (by decide : 21 < 2 ^ 21)).weighted)
      (RamQuotientSeed.prepare (hi := hi) (hw := hw) fit (headerAddresses fit).weighted) := by
  unfold RamQuotientSeed.prepare
  apply phaseLink_width width (prepareWindows_width fit width)
  apply phaseWidth_of_code width
  normalize_code_arrays RamQuotientSeed.writePointers
  simp [headerAddresses, word]
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1250000 in
private theorem nativeWeightedWidth (fit : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    let a := (headerAddresses (by decide : 21 < 2 ^ 21)).weighted
    let b := (headerAddresses (by omega : 21 < 2 ^ bits)).weighted
    (RamQuotientSeed.fromNative (hi := hbi) (hw := hbw)
      0 (by decide : 21 < 2 ^ 21) (by decide) (by decide) a).map (instr width) =
      RamQuotientSeed.fromNative (hi := hi) (hw := hw) 0 (by omega : 21 < 2 ^ bits)
        (by unfold sliceWords; omega) (by unfold sliceWords; omega) b := by
  dsimp only
  unfold RamQuotientSeed.fromNative
  dsimp only
  have top := nativeWindowPrepare_width (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw)
    (by omega : 21 < 2 ^ bits) width
  apply joinCode_width width _ _ top.1 _ top.2
  exact weightedPackedProgram_width (by omega : 16 < 2 ^ bits) width 0 (by decide) (by decide)
    (by unfold sliceWords; omega) (by unfold sliceWords; omega) _ _ _ _

open Lean in
local macro "ordinary_tail" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," wide:term "," a:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamQuotientWindows 0) ++
    `PaperB.StaticLookup.RamQuotientWindows.ordinaryTail
  `(@$(mkIdent name) $b $i $w $hi $hw 0 $wide (Nat.zero_le _) $a)

open Lean in
local macro "ordinary_load" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," wide:term "," a:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamQuotientWindows 0) ++
    `PaperB.StaticLookup.RamQuotientWindows.load
  `(@$(mkIdent name) $b $i $w $hi $hw $wide $a)

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem ordinaryLoad_width (fit : 16 < 2 ^ bits) (ptr : 21 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (ordinary_load(21, baseIn, baseWork, hbi, hbw, (by decide : 16 < 2 ^ 21),
        headerAddresses (by decide : 21 < 2 ^ 21)))
      (ordinary_load(bits, inputCap, workCap, hi, hw, fit, headerAddresses ptr)) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamQuotientWindows.build
  simp [headerAddresses, word]
  rfl

private theorem ordinaryTail_width (fit : 16 < 2 ^ bits) (ptr : 21 < 2 ^ bits) (width : 21 ≤ bits) :
    (ordinary_tail(21, baseIn, baseWork, hbi, hbw, (by decide : 16 < 2 ^ 21),
      headerAddresses (by decide : 21 < 2 ^ 21))).map (instr width) =
      ordinary_tail(bits, inputCap, workCap, hi, hw, fit, headerAddresses ptr) := by
  unfold_window_def RamQuotientWindows RamQuotientWindows ordinaryTail done
  dsimp only
  have first := ordinaryLoad_width (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw) fit ptr width
  exact joinCode_width width _ _ first.1 (pairWindow_width fit ptr width) first.2

theorem quotientWindows_width (fit : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    (RamQuotientWindows.build (hi := hbi) (hw := hbw) 0 (by decide : 21 < 2 ^ 21)
      (by decide) (by decide) (Nat.zero_le _) (headerAddresses (by decide : 21 < 2 ^ 21))).map
      (instr width) =
    RamQuotientWindows.build (hi := hi) (hw := hw) 0 (by omega : 21 < 2 ^ bits)
      (by unfold sliceWords; omega) (by unfold sliceWords; omega) (Nat.zero_le _)
      (headerAddresses (by omega : 21 < 2 ^ bits)) := by
  unfold RamQuotientWindows.build
  dsimp only
  have first := nativeWeightedWidth (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw) fit width
  apply joinCode_width width _ _ first (ordinaryTail_width _ _ width)
  have same := congrArg Array.size first
  rw [Array.size_map] at same
  exact congrArg (· - 1) same

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem weightedDirectory_width (fit : 28 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamWeightedDirectory.publish (hi := hbi) (hw := hbw) (by decide : 28 < 2 ^ 21))
      (RamWeightedDirectory.publish (hi := hi) (hw := hw) fit) := by
  unfold RamWeightedDirectory.publish
  apply phaseLink_width width
  · apply phaseWidth_of_code width
    normalize_code_arrays RamWeightedDirectory.publish <;> decide
  · apply phaseLink_width width <;> apply phaseWidth_of_code width
    all_goals normalize_code_arrays RamWeightedDirectory.publish <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem quotientPublish_width (fit : 28 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamQuotientDirectory.publish (hi := hbi) (hw := hbw) (by decide : 28 < 2 ^ 21)
        (headerAddresses (by decide : 21 < 2 ^ 21)) (directoryPointers (by decide : 21 < 2 ^ 21)))
      (RamQuotientDirectory.publish (hi := hi) (hw := hw) fit
        (headerAddresses (by omega : 21 < 2 ^ bits)) (directoryPointers (by omega : 21 < 2 ^ bits))) := by
  unfold RamQuotientDirectory.publish
  unfold_window_def RamQuotientDirectory RamQuotientDirectory pass done
  apply phaseLink_width width
  all_goals apply phaseLink_width width _ (weightedDirectory_width fit width)
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays RamQuotientDirectory.publish
  all_goals simp [headerAddresses, directoryPointers, word]
  all_goals repeat' first | constructor | rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem quotientHeader_width (fit : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (RamQuotientHeader.prepare (hi := hbi) (hw := hbw)
        (headerPorts (by decide : 21 < 2 ^ 21)) (by decide : 2500 < 2 ^ 21))
      (RamQuotientHeader.prepare (hi := hi) (hw := hw) (headerPorts (by omega : 21 < 2 ^ bits)) fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays RamQuotientHeader.prepare
  simp [headerPorts, headerAddresses, directoryPointers, word]
  repeat' first | constructor | rfl

set_option maxHeartbeats 1200000 in
theorem ownerLookupBuild_width (fit : 2500 < 2 ^ bits) (width : 21 ≤ bits) :
    (RamOwnerLookupComplete.buildFromRegisters (hi := hbi) (hw := hbw)
      (by decide : 2500 < 2 ^ 21)).map (instr width) =
      RamOwnerLookupComplete.buildFromRegisters (hi := hi) (hw := hw) fit := by
  unfold RamOwnerLookupComplete.buildFromRegisters RamOwnerLookupComplete.runtimeBuild
    RamOwnerLookupComplete.uniformBuild RamOwnerLookupComplete.build
    RamQuotientHeader.linkedBuild RamQuotientDirectory.build
  dsimp only
  have p := ownerLookupPlacement_width (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw) fit width
  have f := ownerLookupFront_width (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw) fit width
  have h := quotientHeader_width (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw) fit width
  have windows := quotientWindows_width (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw) fit width
  have publish := quotientPublish_width (hi := hi) (hw := hw) (hbi := hbi) (hbw := hbw) (by omega) width
  apply joinCode_width width _ _ p.1 _ p.2
  apply joinCode_width width _ _ f.1 _ f.2
  apply joinCode_width width _ _ h.1 _ h.2
  have lengths := congrArg Array.size windows
  rw [Array.size_map] at lengths
  exact joinCode_width width _ _ windows publish.1 (congrArg (· - 1) lengths)

theorem ownerVirtualBuild_width {work : Nat}
    (room : work ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (fitsWork : 5000 ≤ work)
    (width : 21 ≤ bits) :
    (PaperB.StaticLookup.RamOwnerFamilyLoop.vBuildCode
      (bits := 21) (workCap := 5000) (by decide) (by decide) (by decide)).map (instr width) =
      PaperB.StaticLookup.RamOwnerFamilyLoop.vBuildCode room fit fitsWork := by
  unfold PaperB.StaticLookup.RamOwnerFamilyLoop.vBuildCode
  exact ownerLookupBuild_width _ width

end OwnerNativeWindows

open RamProgram.ExitSummaryBuild

section ExitWorkerWidth

variable {bits smallIn smallWork inputCap workCap : Nat}
  {hsi : smallIn ≤ 2 ^ 21} {hsw : smallWork ≤ 2 ^ 21}
  {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}

local notation "Small" => RamForestProgram.layout 21 smallIn smallWork hsi hsw
local notation "Wide" => RamForestProgram.layout bits inputCap workCap hi hw

private theorem phaseWidths_append (width : 21 ≤ bits)
    {as bs : List (Phase Small)} {cs ds : List (Phase Wide)}
    (a : PhaseWidths width as cs) (b : PhaseWidths width bs ds) :
    PhaseWidths width (as ++ bs) (cs ++ ds) := by
  induction a with
  | nil => exact b
  | cons head _ tail => exact .cons head tail


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1450000 in
set_option linter.unusedSimpArgs false in
theorem exitStage1_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidths width (stage1Phases (hi := hsi) (hw := hsw) (by decide : 100 ≤ 2 ^ 21))
      (stage1Phases (hi := hi) (hw := hw) fit) := by
  unfold stage1Phases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays stage1Phases <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1450000 in
set_option linter.unusedSimpArgs false in
theorem exitCSR_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidths width (csrKahnPhases (hi := hsi) (hw := hsw) (by decide : 100 ≤ 2 ^ 21))
      (csrKahnPhases (hi := hi) (hw := hw) fit) := by
  unfold csrKahnPhases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays csrKahnPhases <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1450000 in
set_option linter.unusedSimpArgs false in
theorem exitStage3_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidths width (stage3Phases (hi := hsi) (hw := hsw) (by decide : 100 ≤ 2 ^ 21))
      (stage3Phases (hi := hi) (hw := hw) fit) := by
  unfold stage3Phases
  repeat' first | apply PhaseWidths.nil | apply PhaseWidths.cons
  all_goals apply phaseWidth_of_code width
  all_goals normalize_code_arrays stage3Phases <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1250000 in
set_option linter.unusedSimpArgs false in
theorem exitMeta_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (initMetaPhase hsi hsw (by decide : 100 ≤ 2 ^ 21))
      (initMetaPhase hi hw fit) := by
  apply phaseWidth_of_code width
  normalize_code_arrays initMetaPhase <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem exitStepA_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) (pc : Nat) :
    (step4AInstrs pc (by decide : 100 ≤ 2 ^ 21)).map (instr width) = step4AInstrs pc fit := by
  unfold step4AInstrs
  simp only [List.map_append]
  congr 1
  all_goals normalize_code_arrays step4AInstrs <;> decide

private theorem listAppend_congr {α : Type} {a b c d : List α}
    (left : a = b) (right : c = d) : a ++ c = b ++ d := by
  rw [left, right]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option linter.unusedSimpArgs false in
private theorem exitStepNode_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) (pc : Nat) :
    (step4BOneNodeInstrs pc (by decide : 100 ≤ 2 ^ 21)).map (instr width) =
      step4BOneNodeInstrs pc fit := by
  unfold step4BOneNodeInstrs
  simp only [List.map_append]
  repeat' apply listAppend_congr
  all_goals normalize_code_arrays step4BOneNodeInstrs <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option linter.unusedSimpArgs false in
private theorem exitStepB_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) (pc : Nat) :
    (step4BInstrs pc (by decide : 100 ≤ 2 ^ 21)).map (instr width) = step4BInstrs pc fit := by
  unfold step4BInstrs
  simp only [List.map_append, exitStepNode_width fit width]
  repeat' first | rfl | apply listAppend_congr
  all_goals normalize_code_arrays step4BInstrs <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
theorem exitStage4_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width (stage4Phase (hi := hsi) (hw := hsw) (by decide : 100 ≤ 2 ^ 21))
      (stage4Phase (hi := hi) (hw := hw) fit) := by
  apply phaseWidth_of_code width
  unfold stage4Phase mkHaltPhase stage4Instrs stage4LoopInstrs
  simp only [Phase.ofLast, List.map_toArray, List.map_append,
    exitStepA_width fit width, exitStepB_width fit width]
  normalize_code_arrays metaLoadInstrs
  normalize_code_arrays metaStoreInstrs <;> decide

theorem exitSummaryProgram_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (exitSummaryBuildProgram (hi := hsi) (hw := hsw) (by decide : 100 ≤ 2 ^ 21)).map
      (instr width) = exitSummaryBuildProgram (hi := hi) (hw := hw) fit := by
  unfold exitSummaryBuildProgram
  exact (phaseNonempty_width width
    (phaseWidths_append width (exitStage1_width fit width)
      (phaseWidths_append width (exitCSR_width fit width)
        (phaseWidths_append width (exitStage3_width fit width)
          (.cons (exitStage4_width fit width) .nil))))
    (exitMeta_width fit width)).1

end ExitWorkerWidth

open StaticLookup.RamOwnerReturn (returningBlock)
open StaticLookup.RamOwnerExitSetup (stageFromRegisters)
open StaticLookup.RamOwnerExitPipeline (restoreBlock)

theorem returningBlock_width {small big regs i₀ w₀ i₁ w₁ : Nat}
    {hi₀ : i₀ ≤ 2 ^ small} {hw₀ : w₀ ≤ 2 ^ small}
    {hi₁ : i₁ ≤ 2 ^ big} {hw₁ : w₁ ≤ 2 ^ big}
    (width : small ≤ big) (base ret : Nat)
    {a : Program (Layout.mk regs i₀ w₀ hi₀ hw₀)}
    {b : Program (Layout.mk regs i₁ w₁ hi₁ hw₁)}
    (same : a.map (instr width) = b) :
    (returningBlock a base ret).map (instr width) = returningBlock b base ret := by
  unfold returningBlock
  rw [← same, Array.map_map, Array.map_map]
  congr 1
  funext op
  cases op <;> rfl

section OwnerExitWidth

variable {bits smallIn smallWork inputCap workCap refStage refNative stage native : Nat}
  {hsi : smallIn ≤ 2 ^ 21} {hsw : smallWork ≤ 2 ^ 21}
  {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
private theorem stageFromRegisters_width (fit : 1 < 2 ^ bits) (width : 21 ≤ bits) :
    PhaseWidth width
      (stageFromRegisters (hi := hsi) (hw := hsw) (by decide : 1 < 2 ^ 21))
      (stageFromRegisters (hi := hi) (hw := hw) fit) := by
  unfold stageFromRegisters
  apply phaseLink_width width
  · apply phaseWidth_of_code width
    normalize_code_arrays stageFromRegisters <;> decide
  · exact retention_copies_width fit width 8

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem restoreBlock_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits) (pin : Word 21) :
    (restoreBlock (by decide : 100 ≤ 2 ^ 21) pin).map (instr width) =
      restoreBlock fit (word width pin) := by
  normalize_code_arrays restoreBlock <;> decide

set_option maxHeartbeats 1500000 in
theorem ownerExitROM_width (fit : 100 ≤ 2 ^ bits) (width : 21 ≤ bits)
    (rs : refStage ≤ 2 ^ 21) (rn : refNative ≤ 2 ^ 21)
    (ss : stage ≤ 2 ^ bits) (nn : native ≤ 2 ^ bits) (pin workPin : Word 21) :
    (RamOwnerExitROM.program (hi := hsi) (hw := hsw) rs rn (by decide : 100 ≤ 2 ^ 21)
      pin workPin).map (instr width) =
      RamOwnerExitROM.program (hi := hi) (hw := hw) ss nn fit
        (word width pin) (word width workPin) := by
  unfold RamOwnerExitROM.program RamOwnerExitROM.assemble
  unfold_window_def RamOwnerExitROM RamOwnerExitROM nativeBody done
  let p := stageFromRegisters (hi := hsi) (hw := hsw) (by decide : 1 < 2 ^ 21)
  let q := stageFromRegisters (hi := hi) (hw := hw) (Nat.lt_of_lt_of_le (by decide : 1 < 100) fit)
  have hStage : p.code.map (instr width) = q.code :=
    (stageFromRegisters_width _ width).1
  have hRestore := restoreBlock_width fit width pin
  have hExit := exitSummaryProgram_width (hsi := rs) (hsw := rn) (hi := ss) (hw := nn) fit width
  have stages : p.code.size = q.code.size := by
    have hs := congrArg (fun a : Array (Instr bits 16) => a.size) hStage
    erw [Array.size_map] at hs
    exact hs
  have restores : (restoreBlock (by decide : 100 ≤ 2 ^ 21) pin).length =
      (restoreBlock fit (word width pin)).length := by
    simpa only [List.length_map] using congrArg List.length hRestore
  simp only [Array.map_append]
  apply arrayAppend_congr
  · apply arrayAppend_congr
    · change (returningBlock p.code 0 p.code.size).map (instr width) =
        returningBlock q.code 0 q.code.size
      erw [returningBlock_width width _ _ hStage, stages]
      rfl
    · rw [List.map_toArray, hRestore]
  · change ((liftCode pin workPin (exitSummaryBuildProgram (hi := rs) (hw := rn)
        (by decide : 100 ≤ 2 ^ 21))).map
        (relocateInstr (p.code.size + (restoreBlock (by decide : 100 ≤ 2 ^ 21) pin).length))).map
          (instr width) =
      (liftCode (word width pin) (word width workPin) (exitSummaryBuildProgram (hi := ss) (hw := nn) fit)).map
        (relocateInstr (q.code.size + (restoreBlock fit (word width pin)).length))
    have commute : (instr (regs := 16) width) ∘ relocateInstr (p.code.size +
          (restoreBlock (by decide : 100 ≤ 2 ^ 21) pin).length) =
        relocateInstr (p.code.size + (restoreBlock (by decide : 100 ≤ 2 ^ 21) pin).length) ∘
          instr width := funext (relocate_width width _)
    rw [Array.map_map, commute, ← Array.map_map, liftCode_width width, hExit, stages, restores]

end OwnerExitWidth

theorem embedCode_width {small big source target i₀ w₀ i₁ w₁ j₀ v₀ j₁ v₁ : Nat}
    {hi₀ : i₀ ≤ 2 ^ small} {hw₀ : w₀ ≤ 2 ^ small}
    {hi₁ : i₁ ≤ 2 ^ big} {hw₁ : w₁ ≤ 2 ^ big}
    {hj₀ : j₀ ≤ 2 ^ small} {hv₀ : v₀ ≤ 2 ^ small}
    {hj₁ : j₁ ≤ 2 ^ big} {hv₁ : v₁ ≤ 2 ^ big}
    (width : small ≤ big) (mapReg : Fin source → Fin target)
    {a : Program (Layout.mk source i₀ w₀ hi₀ hw₀)}
    {b : Program (Layout.mk source i₁ w₁ hi₁ hw₁)}
    (same : a.map (instr width) = b) :
    (@embedProgram small (Layout.mk source i₀ w₀ hi₀ hw₀) (Layout.mk target j₀ v₀ hj₀ hv₀)
      mapReg a).map (instr width) =
    @embedProgram big (Layout.mk source i₁ w₁ hi₁ hw₁) (Layout.mk target j₁ v₁ hj₁ hv₁) mapReg b := by
  unfold embedProgram
  rw [← same, Array.map_map, Array.map_map]
  congr 1
  funext op
  cases op <;> rfl

open Lean in
local macro "counted_front" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," wide:term ")" : term => do
  let modulePrefix := (Name.num `_private.PaperB.RamOwnerLiveForest 0) ++
    `PaperB.StaticLookup.RamOwnerLiveForest.ownerFront
  `(@$(mkIdent modulePrefix) $b $i $w $hi $hw $wide)

open Lean in
local macro "counted_finish" "(" b:term "," i:term "," w:term "," hi:term "," hw:term ")" : term => do
  let modulePrefix := (Name.num `_private.PaperB.RamOwnerLiveForest 0) ++
    `PaperB.StaticLookup.RamOwnerLiveForest.ownerFinish
  `(@$(mkIdent modulePrefix) $b $i $w $hi $hw)

section CountedForest

variable {bits baseIn baseWork inputCap workCap : Nat}
  {hbi : baseIn ≤ 2 ^ 21} {hbw : baseWork ≤ 2 ^ 21}
  {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}

private theorem ownerFront_width (fit : 30 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (counted_front(21, baseIn, baseWork, hbi, hbw, (by decide : 30 ≤ 2 ^ 21))).map (instr width) =
      counted_front(bits, inputCap, workCap, hi, hw, fit) := by
  unfold_window_def RamOwnerLiveForest RamOwnerLiveForest ownerFront done
  exact embedCode_width width (RamDataSliceAdapter.liftReg : Fin 15 → Fin 16)
    (modeCutoffFront_width _ fit width).1

private theorem ownerFinish_width (width : 21 ≤ bits) :
    (counted_finish(21, baseIn, baseWork, hbi, hbw)).map (instr width) =
      counted_finish(bits, inputCap, workCap, hi, hw) := by
  unfold_window_def RamOwnerLiveForest RamOwnerLiveForest ownerFinish done
  exact embedCode_width width (RamDataSliceAdapter.liftReg : Fin 15 → Fin 16)
    (by
      rw [← packedForestFinishPhase_code, ← packedForestFinishPhase_code]
      exact (packedForestFinishPhase_width width).1)

open Lean in
local macro "captured_count" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," wide:term ")" : term => do
  let modulePrefix := (Name.num `_private.PaperB.RamOwnerLiveForest 0) ++
    `PaperB.StaticLookup.RamOwnerLiveForest.captureCount
  `(@$(mkIdent modulePrefix) $b $i $w $hi $hw $wide)

private theorem captureCount_width (fit : 30 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (captured_count(21, baseIn, baseWork, hbi, hbw, (by decide : 30 ≤ 2 ^ 21))).map (instr width) =
      captured_count(bits, inputCap, workCap, hi, hw, fit) := by
  unfold_window_def RamOwnerLiveForest RamOwnerLiveForest captureCount done
  rw [List.map_toArray]
  rfl

open StaticLookup.RamOwnerLiveForest (countedProgram)

theorem countedProgram_width (fit : 30 ≤ 2 ^ bits) (width : 21 ≤ bits) :
    (countedProgram (hi := hbi) (hw := hbw) (by decide : 30 ≤ 2 ^ 21)).map (instr width) =
      countedProgram (hi := hi) (hw := hw) fit := by
  unfold countedProgram
  let f := counted_front(21, baseIn, baseWork, hbi, hbw, (by decide : 30 ≤ 2 ^ 21))
  let g := counted_front(bits, inputCap, workCap, hi, hw, fit)
  let x := counted_finish(21, baseIn, baseWork, hbi, hbw)
  let y := counted_finish(bits, inputCap, workCap, hi, hw)
  let c := captured_count(21, baseIn, baseWork, hbi, hbw, (by decide : 30 ≤ 2 ^ 21))
  let d := captured_count(bits, inputCap, workCap, hi, hw, fit)
  let p : Array (Instr 21 16) := returningBlock f 0 f.size ++ c
  let q : Array (Instr bits 16) := returningBlock g 0 g.size ++ d
  let xb : Array (Instr 21 16) := returningBlock x p.size (p.size + x.size)
  let yb : Array (Instr bits 16) := returningBlock y q.size (q.size + y.size)
  change ((p ++ xb) ++ #[(.halt : Instr 21 16)]).map (instr width) =
    (q ++ yb) ++ #[(.halt : Instr bits 16)]
  have front : f.map (instr width) = g := ownerFront_width fit width
  have finish : x.map (instr width) = y := ownerFinish_width width
  have capture : c.map (instr width) = d := captureCount_width fit width
  have sizes {a : Array (Instr 21 16)} {b : Array (Instr bits 16)}
      (maps : a.map (instr width) = b) : a.size = b.size := by
    rw [← maps, Array.size_map]
  have ready : p.map (instr width) = q := by
    dsimp only [p, q]
    erw [Array.map_append]
    apply arrayAppend_congr
    · erw [returningBlock_width width _ _ front, sizes front]
      rfl
    · exact capture
  erw [Array.map_append, Array.map_append]
  apply arrayAppend_congr
  · apply arrayAppend_congr ready
    dsimp only [xb, yb]
    erw [returningBlock_width width _ _ finish, sizes ready, sizes finish]
    rfl
  · rw [List.map_toArray]
    rfl

end CountedForest


section OwnerStageFront

open StaticLookup.RamOwnerGraphROM (appendCountedForest appendOwnerBody)

theorem ownerExitROM_staging_irrel {bits inputCap workCap stage₀ stage₁ native : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (wide : 100 ≤ 2 ^ bits) (width : 21 ≤ bits)
    (s₀ : stage₀ ≤ 2 ^ bits) (s₁ : stage₁ ≤ 2 ^ bits)
    (hn : native ≤ 2 ^ bits) (pin workPin : Word 21) :
    RamOwnerExitROM.program (hi := hi) (hw := hw) s₀ hn wide
        (word width pin) (word width workPin) =
      RamOwnerExitROM.program (hi := hi) (hw := hw) s₁ hn wide
        (word width pin) (word width workPin) := by
  let z : 0 ≤ 2 ^ 21 := Nat.zero_le _
  exact (ownerExitROM_width (hsi := z) (hsw := z) wide width z z s₀ hn pin workPin).symm.trans
    (ownerExitROM_width (hsi := z) (hsw := z) wide width z z s₁ hn pin workPin)

theorem appendOwnerBody_width {small big i₀ w₀ i₁ w₁ : Nat}
    {hi₀ : i₀ ≤ 2 ^ small} {hw₀ : w₀ ≤ 2 ^ small} {hi₁ : i₁ ≤ 2 ^ big} {hw₁ : w₁ ≤ 2 ^ big}
    (width : small ≤ big)
    {pre₀ : Program (Layout.mk 17 i₀ w₀ hi₀ hw₀)} {pre₁ : Program (Layout.mk 17 i₁ w₁ hi₁ hw₁)}
    {body₀ : Array (Instr small 16)} {body₁ : Array (Instr big 16)}
    (preMap : pre₀.map (instr width) = pre₁) (bodyMap : body₀.map (instr width) = body₁)
    (pin workPin : Word small) :
    (appendOwnerBody pre₀ pin workPin body₀).map (instr width) =
      appendOwnerBody pre₁ (word width pin) (word width workPin) body₁ := by
  unfold appendOwnerBody
  unfold_window_def RamOwnerGraphROM RamOwnerGraphROM exitBody done
  erw [Array.map_append]
  apply arrayAppend_congr preMap
  have preSize : pre₀.size = pre₁.size := by
    have h := congrArg (fun a : Array (Instr big 17) => a.size) preMap
    erw [Array.size_map] at h
    exact h
  have bodySize : body₀.size = body₁.size := by
    simpa only [Array.size_map] using congrArg Array.size bodyMap
  have commute : (instr (regs := 17) width) ∘ relocateInstr pre₀.size =
      relocateInstr pre₀.size ∘ instr width := funext (relocate_width width _)
  erw [Array.map_map, commute, ← Array.map_map, Array.map_extract, liftCode_width width,
    bodyMap, bodySize, preSize]

theorem appendCountedForest_width {bits i₀ w₀ i₁ w₁ li₀ lw₀ li₁ lw₁ : Nat}
    {hi₀ : i₀ ≤ 2 ^ 21} {hw₀ : w₀ ≤ 2 ^ 21} {hi₁ : i₁ ≤ 2 ^ bits} {hw₁ : w₁ ≤ 2 ^ bits}
    {hsi : li₀ ≤ 2 ^ 21} {hsw : lw₀ ≤ 2 ^ 21} {hti : li₁ ≤ 2 ^ bits} {htw : lw₁ ≤ 2 ^ bits}
    (width : 21 ≤ bits) (fit : 30 ≤ 2 ^ bits)
    {pre₀ : Program (Layout.mk 17 i₀ w₀ hi₀ hw₀)} {pre₁ : Program (Layout.mk 17 i₁ w₁ hi₁ hw₁)}
    (preMap : pre₀.map (instr width) = pre₁) (pin workPin : Word 21) :
    (appendCountedForest (localHi := hsi) (localHw := hsw) pre₀ pin workPin (by decide)).map
        (instr width) =
      appendCountedForest (localHi := hti) (localHw := htw) pre₁ (word width pin) (word width workPin) fit := by
  unfold appendCountedForest
  exact appendOwnerBody_width width preMap (countedProgram_width fit width) pin workPin

end OwnerStageFront


section OwnerSourceCopy

variable {bits baseIn baseWork inputCap workCap : Nat}
  {hi₀ : baseIn ≤ 2 ^ 21} {hw₀ : baseWork ≤ 2 ^ 21}
  {hi₁ : inputCap ≤ 2 ^ bits} {hw₁ : workCap ≤ 2 ^ bits}

open StaticLookup.RamOwnerSourceCopy (program)
open StaticLookup.RamOwnerPrefixSources (graphCode)

open Lean in
local macro "source_prepare" "(" b:term "," i:term "," w:term "," hi:term "," hw:term "," fit:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamOwnerSourceCopy 0) ++
    `PaperB.StaticLookup.RamOwnerSourceCopy.prepare
  `(@$(mkIdent name) $b $i $w $hi $hw $fit)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
private theorem sourceCopyPrepare_width (width : 21 ≤ bits) (fit : 3 < 2 ^ bits) :
    PhaseWidth width
      (source_prepare(21, baseIn, baseWork, hi₀, hw₀, (by decide : 3 < 2 ^ 21)))
      (source_prepare(bits, inputCap, workCap, hi₁, hw₁, fit)) := by
  apply phaseWidth_of_code width
  normalize_code_arrays StaticLookup.RamOwnerSourceCopy.program <;> decide

theorem graphSourceCopy_width (width : 21 ≤ bits) (fit : 3 < 2 ^ bits) :
    (graphCode (program (hi := hi₀) (hw := hw₀) (by decide : 3 < 2 ^ 21)).code).map (instr width) =
      graphCode (program (hi := hi₁) (hw := hw₁) fit).code := by
  have same : PhaseWidth width
      (program (hi := hi₀) (hw := hw₀) (by decide : 3 < 2 ^ 21))
      (program (hi := hi₁) (hw := hw₁) fit) := by
    unfold program packLookup
    exact phaseLink_width width (sourceCopyPrepare_width width fit)
      (retention_copies_width (Nat.lt_trans (by decide : 1 < 3) fit) width 8)
  unfold graphCode
  unfold_window_def RamOwnerPrefixSources RamOwnerPrefixSources graphMap done
  exact embedCode_width width (RamDataSliceAdapter.liftReg : Fin 16 → Fin 17) same.1

end OwnerSourceCopy


section OwnerPreStage

open StaticLookup.RamOwnerCompleteIter (IterSlots stagePrelude)
open StaticLookup.RamOwnerExitEntry (Pins)

def liftPins {small big : Nat} (width : small ≤ big) (p : Pins small) : Pins big :=
  ⟨word width p.graphInput, word width p.graphWork, word width p.localInput, word width p.localWork⟩

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
private theorem stagePrelude_width {bits c₀ c₁ : Nat} (width : 21 ≤ bits)
    (it₀ : IterSlots c₀) (it₁ : IterSlots c₁) (same : it₀.base = it₁.base)
    (fit₀ : c₀ < 2 ^ 21) (fit₁ : c₁ < 2 ^ bits) :
    (stagePrelude it₀ fit₀).map (instr width) = stagePrelude it₁ fit₁ := by
  normalize_code_arrays stagePrelude
  exact same

open Lean in
local macro "pre_stage" "(" b:term "," o:term "," c:term "," oi:term "," ow:term
    "," i:term "," w:term "," hi:term "," hw:term "," pre:term "," it:term
    "," pins:term "," fit:term "," wide:term ")" : term => do
  let name := (Name.num `_private.PaperB.RamOwnerCompleteIter 0) ++
    `PaperB.StaticLookup.RamOwnerCompleteIter.preStage
  `(@$(mkIdent name) $b $o $c $oi $ow $i $w $hi $hw $pre $it $pins $fit $wide)

set_option backward.privateInPublic.warn false in
set_option maxHeartbeats 1500000 in
theorem preStage_width {bits o₀ c₀ o₁ c₁ i₀ w₀ i₁ w₁ : Nat}
    {ho₀ : o₀ ≤ 2 ^ 21} {hc₀ : c₀ ≤ 2 ^ 21} {ho₁ : o₁ ≤ 2 ^ bits} {hc₁ : c₁ ≤ 2 ^ bits}
    {hi₀ : i₀ ≤ 2 ^ 21} {hw₀ : w₀ ≤ 2 ^ 21} {hi₁ : i₁ ≤ 2 ^ bits} {hw₁ : w₁ ≤ 2 ^ bits}
    (width : 21 ≤ bits) (wide : 30 ≤ 2 ^ bits)
    {pre₀ : Program (Layout.mk 17 o₀ c₀ ho₀ hc₀)} {pre₁ : Program (Layout.mk 17 o₁ c₁ ho₁ hc₁)}
    (preMap : pre₀.map (instr width) = pre₁)
    (it₀ : IterSlots c₀) (it₁ : IterSlots c₁) (same : it₀.base = it₁.base)
    (pins : Pins 21) (fit₀ : c₀ < 2 ^ 21) (fit₁ : c₁ < 2 ^ bits) :
    (pre_stage(21, o₀, c₀, ho₀, hc₀, i₀, w₀, hi₀, hw₀, pre₀, it₀, pins, fit₀, (by decide : 30 ≤ 2 ^ 21))).map
        (instr width) =
      pre_stage(bits, o₁, c₁, ho₁, hc₁, i₁, w₁, hi₁, hw₁, pre₁, it₁, (liftPins width pins), fit₁, wide) := by
  unfold_window_def RamOwnerCompleteIter RamOwnerCompleteIter preStage preCounted stageCopyProg done
  dsimp only [liftPins]
  have counted := appendCountedForest_width (hsi := hi₀) (hsw := hw₀) (hti := hi₁) (htw := hw₁)
    width wide preMap pins.graphInput pins.graphWork
  have prelude := stagePrelude_width width it₀ it₁ same fit₀ fit₁
  have copyMap := graphSourceCopy_width (hi₀ := ho₀) (hw₀ := hc₀) (hi₁ := ho₁) (hw₁ := hc₁)
    width (Nat.lt_of_lt_of_le (by decide : 3 < 30) wide)
  have mappedMoves : (#[.mov 11 15, .mov 16 15] : Array (Instr 21 17)).map (instr width) =
      #[.mov 11 15, .mov 16 15] := by
    rw [List.map_toArray]
    rfl
  have mapSizes {a : Array (Instr 21 17)} {b : Array (Instr bits 17)}
      (mapAB : a.map (instr width) = b) : a.size = b.size := by
    simpa only [Array.size_map] using congrArg Array.size mapAB
  have midMap := arrayAppend_congr
    (arrayAppend_congr counted (show (stagePrelude it₀ fit₀).toArray.map (instr width) =
      (stagePrelude it₁ fit₁).toArray by rw [List.map_toArray, prelude])) mappedMoves
  rw [← Array.map_append, ← Array.map_append] at midMap
  erw [Array.map_append]
  apply arrayAppend_congr midMap
  have mids := mapSizes midMap
  have copies := mapSizes copyMap
  rw [returningBlock_width width _ _ copyMap]
  rw [mids, copies]

end OwnerPreStage


section OwnerPreRetainWidth

open StaticLookup.RamOwnerGraphROM (assemblePreRetain appendOwnerBody)

theorem assemblePreRetain_width {small big i₀ w₀ i₁ w₁ : Nat}
    {hi₀ : i₀ ≤ 2 ^ small} {hw₀ : w₀ ≤ 2 ^ small}
    {hi₁ : i₁ ≤ 2 ^ big} {hw₁ : w₁ ≤ 2 ^ big}
    (width : small ≤ big)
    {pre₀ after₀ : Program (Layout.mk 17 i₀ w₀ hi₀ hw₀)}
    {pre₁ after₁ : Program (Layout.mk 17 i₁ w₁ hi₁ hw₁)}
    {save₀ reload₀ : List (Instr small 17)} {save₁ reload₁ : List (Instr big 17)}
    {exit₀ : Array (Instr small 16)} {exit₁ : Array (Instr big 16)}
    (preMap : pre₀.map (instr width) = pre₁) (saveMap : save₀.map (instr width) = save₁)
    (exitMap : exit₀.map (instr width) = exit₁) (reloadMap : reload₀.map (instr width) = reload₁)
    (afterMap : after₀.map (instr width) = after₁) (pin arenaPin : Word small) :
    (assemblePreRetain pre₀ save₀ pin arenaPin exit₀ reload₀ after₀).map (instr width) =
      assemblePreRetain pre₁ save₁ (word width pin) (word width arenaPin) exit₁ reload₁ after₁ := by
  have saved : (pre₀ ++ save₀.toArray : Array (Instr small 17)).map (instr width) =
      (pre₁ ++ save₁.toArray : Array (Instr big 17)) := by
    have savedList : save₀.toArray.map (instr width) = save₁.toArray := by
      rw [List.map_toArray, saveMap]
    rw [Array.map_append]
    exact arrayAppend_congr preMap savedList
  have body := appendOwnerBody_width (hi₀ := hi₀) (hw₀ := hw₀) (hi₁ := hi₁) (hw₁ := hw₁)
    width saved exitMap pin arenaPin
  unfold assemblePreRetain
  dsimp only
  have reloadList : reload₀.toArray.map (instr width) = reload₁.toArray := by
    rw [List.map_toArray, reloadMap]
  rw [Array.map_append, Array.map_append]
  exact arrayAppend_congr (arrayAppend_congr body reloadList) afterMap

end OwnerPreRetainWidth


section GlobalDirectoryShift

open RamV14GlobalPack (shiftDirAndTotalCode)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem shiftDirAndTotalCode_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 24 < 2 ^ bits) (width : 21 ≤ bits) :
    (shiftDirAndTotalCode (bits := 21) (hi := Nat.zero_le _) (hw := Nat.zero_le _)
      (by decide : 24 < 2 ^ 21)).map (instr width) =
      shiftDirAndTotalCode (hi := hi) (hw := hw) fit := by
  normalize_code_arrays shiftDirAndTotalCode <;> decide

end GlobalDirectoryShift

end PaperB.RamV14WidthTransport

#print axioms PaperB.RamV14WidthTransport.translateProgram_width
#print axioms PaperB.RamV14WidthTransport.queryArray_width
#print axioms PaperB.RamV14WidthTransport.lcaRawCode_width
#print axioms PaperB.RamV14WidthTransport.laRawCode_width
#print axioms PaperB.RamV14WidthTransport.concreteQueryArray_width
#print axioms PaperB.RamV14WidthTransport.liftCode_width
#print axioms PaperB.RamV14WidthTransport.weightedQuery_width
#print axioms PaperB.RamV14WidthTransport.symPhaseWidth_link
#print axioms PaperB.RamV14WidthTransport.symPhaseWidth_branch
#print axioms PaperB.RamV14WidthTransport.symPhaseWidth_pipeline
#print axioms PaperB.RamV14WidthTransport.symPhaseWidth_seedPipeline
#print axioms PaperB.RamV14WidthTransport.symPhaseWidth_ofOps
#print axioms PaperB.RamV14WidthTransport.ownerSetup_width
#print axioms PaperB.RamV14WidthTransport.symPhaseWidth_normalize
#print axioms PaperB.RamV14WidthTransport.ownerCandidateCommon_width
#print axioms PaperB.RamV14WidthTransport.ownerChooseChild_width
#print axioms PaperB.RamV14WidthTransport.ownerRecognize_width
#print axioms PaperB.RamV14WidthTransport.ownerWeighted_width
#print axioms PaperB.RamV14WidthTransport.ownerSelect_width
#print axioms PaperB.RamV14WidthTransport.concreteQueryArray_fixed
#print axioms PaperB.RamV14WidthTransport.concreteQueryCode_resident
#print axioms PaperB.RamV14WidthTransport.copyFiltAndClearCode_width
#print axioms PaperB.RamV14WidthTransport.prepDenseInCode_width
#print axioms PaperB.RamV14WidthTransport.packFixedHeaderCode_width
#print axioms PaperB.RamV14WidthTransport.reducibleDfsAndFilterProgram_width
#print axioms PaperB.RamV14WidthTransport.dagReachKahnProgram_width
#print axioms PaperB.RamV14WidthTransport.adapter1Code_width
#print axioms PaperB.RamV14WidthTransport.adapter2Code_width
#print axioms PaperB.RamV14WidthTransport.quotientEmitProgram_width
#print axioms PaperB.RamV14WidthTransport.shiftToZeroPhase_width
#print axioms PaperB.RamV14WidthTransport.recordPrepPhase_code_width
#print axioms PaperB.RamV14WidthTransport.recordPrepPhase_haltPC_width
#print axioms PaperB.RamV14WidthTransport.sourceDirPhase_code_width
#print axioms PaperB.RamV14WidthTransport.sourceDirPhase_haltPC_width
#print axioms PaperB.RamV14WidthTransport.domEulerSetup_phase_width
#print axioms PaperB.RamV14WidthTransport.scatterPhase_phase_width
#print axioms PaperB.RamV14WidthTransport.build_phase_width
#print axioms PaperB.RamV14WidthTransport.phaseNonempty_width
#print axioms PaperB.RamV14WidthTransport.treeDimensions_width
#print axioms PaperB.RamV14WidthTransport.treeTableSizes_width

#print axioms PaperB.RamV14WidthTransport.packedBuildPhase_width

#print axioms PaperB.RamV14WidthTransport.globalStaticTreePhase_width

#print axioms PaperB.RamV14WidthTransport.familyForestLoopCode_width

#print axioms PaperB.RamV14WidthTransport.modeCutoffFamilyForestLoopProgram_width

#print axioms PaperB.RamV14WidthTransport.compileVM_width

#print axioms PaperB.RamV14WidthTransport.vRetainCode_width
#print axioms PaperB.RamV14WidthTransport.ownerLookupPlacement_width

#print axioms PaperB.RamV14WidthTransport.occurrenceScan_width

#print axioms PaperB.RamV14WidthTransport.ownerLookupFront_width

#print axioms PaperB.RamV14WidthTransport.pairTree_width

#print axioms PaperB.RamV14WidthTransport.dropBuild_width
#print axioms PaperB.RamV14WidthTransport.occurrenceWeightBuild_width

#print axioms PaperB.RamV14WidthTransport.tripleCode_width

#print axioms PaperB.RamV14WidthTransport.weightedPackedProgram_width

#print axioms PaperB.RamV14WidthTransport.pairWindow_width

#print axioms PaperB.RamV14WidthTransport.quotientWindows_width

#print axioms PaperB.RamV14WidthTransport.ownerVirtualBuild_width

#print axioms PaperB.RamV14WidthTransport.exitSummaryProgram_width

#print axioms PaperB.RamV14WidthTransport.ownerExitROM_width

#print axioms PaperB.RamV14WidthTransport.countedProgram_width

#print axioms PaperB.RamV14WidthTransport.appendCountedForest_width

#print axioms PaperB.RamV14WidthTransport.graphSourceCopy_width

#print axioms PaperB.RamV14WidthTransport.preStage_width

#print axioms PaperB.RamV14WidthTransport.assemblePreRetain_width

#print axioms PaperB.RamV14WidthTransport.shiftDirAndTotalCode_width
