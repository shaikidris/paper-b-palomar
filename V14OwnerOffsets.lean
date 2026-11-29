module

public import V14WidthTransport
import Lean

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperB.RamV14OwnerShell

open StaticLookup.RamOwnerFamilyLoop

open Lean Elab Tactic in
local elab "rewrite_lengths" op:ident bwide:ident : tactic => do
  let root := (Name.num `_private.PaperB.RamOwnerFamilyLoopParts 0) ++
    `PaperB.StaticLookup.RamOwnerFamilyLoop
  let len := mkIdent (Name.str root (op.getId.toString ++ "_len"))
  evalTactic (← `(tactic| rw [$len $bwide, $len (bits := 21) (by decide)]))

theorem offIter_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offIter bits wide = offIter 21 (by decide) := by
  unfold offIter
  rewrite_lengths initOps wide

theorem offPrep_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offPrep bits wide = offPrep 21 (by decide) := by
  unfold offPrep
  rw [offIter_fixed wide]

theorem offLarge_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offLarge bits wide = offLarge 21 (by decide) := by
  unfold offLarge
  rw [offPrep_fixed wide]
  rewrite_lengths prepOps wide

theorem offSetupPre_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offSetupPre bits wide = offSetupPre 21 (by decide) := by
  unfold offSetupPre
  rw [offLarge_fixed wide]

theorem offCopySrc_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offCopySrc bits wide = offCopySrc 21 (by decide) := by
  unfold offCopySrc
  rw [offSetupPre_fixed wide]
  rewrite_lengths setupPreOps wide

theorem offPrepHead_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offPrepHead bits wide = offPrepHead 21 (by decide) := by
  unfold offPrepHead
  rw [offCopySrc_fixed wide]

theorem offCopyHead_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offCopyHead bits wide = offCopyHead 21 (by decide) := by
  unfold offCopyHead
  rw [offPrepHead_fixed wide]
  rewrite_lengths prepHeadCopyOps wide

theorem offPrepTail_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offPrepTail bits wide = offPrepTail 21 (by decide) := by
  unfold offPrepTail
  rw [offCopyHead_fixed wide]

theorem offCopyTail_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offCopyTail bits wide = offCopyTail 21 (by decide) := by
  unfold offCopyTail
  rw [offPrepTail_fixed wide]
  rewrite_lengths prepTailCopyOps wide

theorem offPrepRawSrc_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offPrepRawSrc bits wide = offPrepRawSrc 21 (by decide) := by
  unfold offPrepRawSrc
  rw [offCopyTail_fixed wide]

theorem offCopyRawSrc_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offCopyRawSrc bits wide = offCopyRawSrc 21 (by decide) := by
  unfold offCopyRawSrc
  rw [offPrepRawSrc_fixed wide]
  rewrite_lengths prepRawSrcOps wide

theorem offPrepRawHead_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offPrepRawHead bits wide = offPrepRawHead 21 (by decide) := by
  unfold offPrepRawHead
  rw [offCopyRawSrc_fixed wide]

theorem offCopyRawHead_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offCopyRawHead bits wide = offCopyRawHead 21 (by decide) := by
  unfold offCopyRawHead
  rw [offPrepRawHead_fixed wide]
  rewrite_lengths prepRawHeadOps wide

theorem offFinPre_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offFinPre bits wide = offFinPre 21 (by decide) := by
  unfold offFinPre
  rw [offCopyRawHead_fixed wide]

theorem offVMPre_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offVMPre bits wide = offVMPre 21 (by decide) := by
  unfold offVMPre
  rw [offFinPre_fixed wide]
  rewrite_lengths finishPreSetupOps wide

theorem offSetupLookup_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offSetupLookup bits wide = offSetupLookup 21 (by decide) := by
  unfold offSetupLookup
  rw [offVMPre_fixed wide]

theorem offVMLookup_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offVMLookup bits wide = offVMLookup 21 (by decide) := by
  unfold offVMLookup
  rw [offSetupLookup_fixed wide]
  rewrite_lengths setupLookupOps wide

theorem offSetupRetain_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offSetupRetain bits wide = offSetupRetain 21 (by decide) := by
  unfold offSetupRetain
  rw [offVMLookup_fixed wide]

theorem offVMRetain_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offVMRetain bits wide = offVMRetain 21 (by decide) := by
  unfold offVMRetain
  rw [offSetupRetain_fixed wide]
  rewrite_lengths setupRetainOps wide

theorem offPrepDesc_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offPrepDesc bits wide = offPrepDesc 21 (by decide) := by
  unfold offPrepDesc
  rw [offVMRetain_fixed wide]

theorem offCopyDesc_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offCopyDesc bits wide = offCopyDesc 21 (by decide) := by
  unfold offCopyDesc
  rw [offPrepDesc_fixed wide]
  rewrite_lengths prepDescCopyOps wide

theorem offPrepPay_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offPrepPay bits wide = offPrepPay 21 (by decide) := by
  unfold offPrepPay
  rw [offCopyDesc_fixed wide]

theorem offCopyPay_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offCopyPay bits wide = offCopyPay 21 (by decide) := by
  unfold offCopyPay
  rw [offPrepPay_fixed wide]
  rewrite_lengths prepPayCopyOps wide

theorem offDirUpd_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offDirUpd bits wide = offDirUpd 21 (by decide) := by
  unfold offDirUpd
  rw [offCopyPay_fixed wide]

theorem offNextIter_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offNextIter bits wide = offNextIter 21 (by decide) := by
  unfold offNextIter
  rw [offDirUpd_fixed wide]
  rewrite_lengths dirUpdateOps wide

theorem offEpi_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offEpi bits wide = offEpi 21 (by decide) := by
  unfold offEpi
  rw [offNextIter_fixed wide]
  rewrite_lengths nextIterOps wide

theorem offHalt_fixed {bits : Nat} (wide : 5969 < 2 ^ bits) :
    offHalt bits wide = offHalt 21 (by decide) := by
  unfold offHalt
  rw [offEpi_fixed wide]
  rewrite_lengths epiOps wide

open Machine (Word)
open RamProgram RamV14WidthTransport
open StaticLookup.RamLayoutStraight (Op)
open StaticLookup.RamOwnerUniformQuery (SymInstr)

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


/-- Widen the only value-bearing operand of a straight-line operation. -/
def widenOp {small big : Nat} (width : small ≤ big) : Op small → Op big
  | .constant dst value => .constant dst (word width value)
  | .copy dst src => .copy dst src
  | .add dst left right => .add dst left right
  | .subtract dst left right => .subtract dst left right
  | .read dst address => .read dst address
  | .store address src => .store address src

theorem widenOp_instr {small big : Nat} (width : small ≤ big) (op : Op small) :
    instr width op.instr = (widenOp width op).instr := by
  cases op <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem epiOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (epiOps (bits := 21) (by decide)).map (widenOp width) = epiOps fit := by
  normalize_code_arrays epiOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem nextIterOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (nextIterOps (bits := 21) (by decide)).map (widenOp width) = nextIterOps fit := by
  normalize_code_arrays nextIterOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem dirUpdateOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (dirUpdateOps (bits := 21) (by decide)).map (widenOp width) = dirUpdateOps fit := by
  normalize_code_arrays dirUpdateOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem prepPayCopyOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (prepPayCopyOps (bits := 21) (by decide)).map (widenOp width) = prepPayCopyOps fit := by
  normalize_code_arrays prepPayCopyOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem prepDescCopyOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (prepDescCopyOps (bits := 21) (by decide)).map (widenOp width) = prepDescCopyOps fit := by
  normalize_code_arrays prepDescCopyOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem setupRetainOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (setupRetainOps (bits := 21) (by decide)).map (widenOp width) = setupRetainOps fit := by
  normalize_code_arrays setupRetainOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem setupLookupOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (setupLookupOps (bits := 21) (by decide)).map (widenOp width) = setupLookupOps fit := by
  normalize_code_arrays setupLookupOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem finishPreSetupOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (finishPreSetupOps (bits := 21) (by decide)).map (widenOp width) = finishPreSetupOps fit := by
  normalize_code_arrays finishPreSetupOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem prepRawHeadOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (prepRawHeadOps (bits := 21) (by decide)).map (widenOp width) = prepRawHeadOps fit := by
  normalize_code_arrays prepRawHeadOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem prepRawSrcOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (prepRawSrcOps (bits := 21) (by decide)).map (widenOp width) = prepRawSrcOps fit := by
  normalize_code_arrays prepRawSrcOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem prepTailCopyOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (prepTailCopyOps (bits := 21) (by decide)).map (widenOp width) = prepTailCopyOps fit := by
  normalize_code_arrays prepTailCopyOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem prepHeadCopyOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (prepHeadCopyOps (bits := 21) (by decide)).map (widenOp width) = prepHeadCopyOps fit := by
  normalize_code_arrays prepHeadCopyOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem setupPreOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (setupPreOps (bits := 21) (by decide)).map (widenOp width) = setupPreOps fit := by
  normalize_code_arrays setupPreOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem prepOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (prepOps (bits := 21) (by decide)).map (widenOp width) = prepOps fit := by
  normalize_code_arrays prepOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
theorem initOps_width {bits : Nat} (width : 21 ≤ bits) (fit : 5969 < 2 ^ bits) :
    (initOps (bits := 21) (by decide)).map (widenOp width) = initOps fit := by
  normalize_code_arrays initOps <;> simp [widenOp, word, Fin.val_ofNat] <;> (repeat first | constructor | (apply Nat.mod_eq_of_lt; omega))


open RamDagReach (layout16 rM rRoot r5)
open RamV14GlobalPack (copyRangeCode copyRangeCode_size)
open StaticLookup.RamQuotientSeed (opsPhase)
open RamProgram.FixedROM (Phase)

section NativeFragments

variable {small big i₀ w₀ i₁ w₁ : Nat}
  {hi₀ : i₀ ≤ 2 ^ small} {hw₀ : w₀ ≤ 2 ^ small}
  {hi₁ : i₁ ≤ 2 ^ big} {hw₁ : w₁ ≤ 2 ^ big}

private theorem subBlock_width (width : small ≤ big) (pc ret : Nat)
    {a : Program (layout16 small i₀ w₀ hi₀ hw₀)} {b : Program (layout16 big i₁ w₁ hi₁ hw₁)}
    (same : a.map (instr width) = b) :
    (subBlock pc ret a).map (instr width) = subBlock pc ret b := by
  unfold subBlock
  rw [← same, Array.map_map, Array.map_map]
  congr 1
  funext op
  cases op <;> rfl

private def opBlock {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (pc ret : Nat) (ops : List (Op bits)) :
    Program (layout16 bits inputCap workCap hi hw) :=
  subBlock pc ret (opsPhase (hi := hi) (hw := hw) ops).code

private theorem opBlock_width (width : small ≤ big) (pc ret : Nat)
    (ops : List (Op small)) :
    (opBlock (hi := hi₀) (hw := hw₀) pc ret ops).map (instr width) =
      opBlock (hi := hi₁) (hw := hw₁) pc ret (ops.map (widenOp width)) := by
  unfold opBlock
  apply subBlock_width width
  simp only [opsPhase]
  apply embedCode_width width (fun r : Fin 15 => ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
  have mapped : ((ops.map Op.instr).map (instr width)) = (ops.map (widenOp width)).map Op.instr := by
    rw [List.map_map, List.map_map]
    exact congrArg (fun f : Op small → Instr big 15 => ops.map f) (funext (widenOp_instr width))
  simp only [StaticLookup.RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase, Phase.ofLast,
    List.map_toArray, List.map_append, mapped, List.map_cons, List.map_nil, instr]

private def copyBlock {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (pc ret : Nat) : Program (layout16 bits inputCap workCap hi hw) :=
  subBlock pc ret (copyRangeCode (hi := hi) (hw := hw) rM rRoot r5)

private theorem copyBlock_width (width : small ≤ big) (pc ret : Nat) :
    (copyBlock (hi := hi₀) (hw := hw₀) pc ret).map (instr width) =
      copyBlock (hi := hi₁) (hw := hw₁) pc ret := by
  unfold copyBlock
  apply subBlock_width width
  unfold copyRangeCode
  rw [List.map_toArray]
  rfl

open Lean in
local macro "owner_check" "(" tag:str "," b:term "," i:term "," w:term "," hi:term "," hw:term
    "," wide:term "," no:term "," yes:term ")" : term => do
  let root := (Name.num `_private.PaperB.RamOwnerFamilyLoopParts 0) ++
    `PaperB.StaticLookup.RamOwnerFamilyLoop
  `(@$(mkIdent (Name.str root tag.getString)) $b $i $w $hi $hw $wide $no $yes)

open Lean Elab Tactic in
local elab "unfold_owner_check" tag:ident : tactic => do
  let root := (Name.num `_private.PaperB.RamOwnerFamilyLoopParts 0) ++
    `PaperB.StaticLookup.RamOwnerFamilyLoop
  let name := mkIdent (Name.str root tag.getId.toString)
  evalTactic (← `(tactic| unfold $name))

private theorem iterCheck_width (width : small ≤ big)
    (fit₀ : 5969 < 2 ^ small) (fit₁ : 5969 < 2 ^ big) (pc ret : Nat) :
    (owner_check("iterCheckBlock", small, i₀, w₀, hi₀, hw₀, fit₀, pc, ret)).map (instr width) =
      owner_check("iterCheckBlock", big, i₁, w₁, hi₁, hw₁, fit₁, pc, ret) := by
  unfold_owner_check iterCheckBlock
  rw [List.map_toArray]
  rfl

private theorem largeCheck_width (width : small ≤ big)
    (fit₀ : 5969 < 2 ^ small) (fit₁ : 5969 < 2 ^ big) (pc ret : Nat) :
    (owner_check("largeCheckBlock", small, i₀, w₀, hi₀, hw₀, fit₀, pc, ret)).map (instr width) =
      owner_check("largeCheckBlock", big, i₁, w₁, hi₁, hw₁, fit₁, pc, ret) := by
  unfold_owner_check largeCheckBlock
  rw [List.map_toArray]
  rfl



/-- Native owner code before its virtual pre-worker. -/
def ownerBefore {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits) : Program (layout16 bits inputCap workCap hi hw) :=
  let blk := opBlock (hi := hi) (hw := hw)
  let cpy := copyBlock (hi := hi) (hw := hw)
  blk 0 (offIter bits hWide) (initOps hWide) ++
  owner_check("iterCheckBlock", bits, inputCap, workCap, hi, hw, hWide, (offPrep bits hWide), (offEpi bits hWide)) ++
  blk (offPrep bits hWide) (offLarge bits hWide) (prepOps hWide) ++
  owner_check("largeCheckBlock", bits, inputCap, workCap, hi, hw, hWide, (offNextIter bits hWide), (offSetupPre bits hWide)) ++
  blk (offSetupPre bits hWide) (offCopySrc bits hWide) (setupPreOps hWide) ++
  cpy (offCopySrc bits hWide) (offPrepHead bits hWide) ++
  blk (offPrepHead bits hWide) (offCopyHead bits hWide) (prepHeadCopyOps hWide) ++
  cpy (offCopyHead bits hWide) (offPrepTail bits hWide) ++
  blk (offPrepTail bits hWide) (offCopyTail bits hWide) (prepTailCopyOps hWide) ++
  cpy (offCopyTail bits hWide) (offPrepRawSrc bits hWide) ++
  blk (offPrepRawSrc bits hWide) (offCopyRawSrc bits hWide) (prepRawSrcOps hWide) ++
  cpy (offCopyRawSrc bits hWide) (offPrepRawHead bits hWide) ++
  blk (offPrepRawHead bits hWide) (offCopyRawHead bits hWide) (prepRawHeadOps hWide) ++
  cpy (offCopyRawHead bits hWide) (offFinPre bits hWide) ++
  blk (offFinPre bits hWide) (offVMPre bits hWide) (finishPreSetupOps hWide)

/-- Native owner code after its virtual pre-worker. -/
def ownerAfter {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits)
    (lookup retain : Program (layout16 bits inputCap workCap hi hw)) : Program (layout16 bits inputCap workCap hi hw) :=
  let blk := opBlock (hi := hi) (hw := hw)
  let cpy := copyBlock (hi := hi) (hw := hw)
  blk (offSetupLookup bits hWide) (offVMLookup bits hWide) (setupLookupOps hWide) ++
  lookup ++
  blk (offSetupRetain bits hWide) (offVMRetain bits hWide) (setupRetainOps hWide) ++
  retain ++
  blk (offPrepDesc bits hWide) (offCopyDesc bits hWide) (prepDescCopyOps hWide) ++
  cpy (offCopyDesc bits hWide) (offPrepPay bits hWide) ++
  blk (offPrepPay bits hWide) (offCopyPay bits hWide) (prepPayCopyOps hWide) ++
  cpy (offCopyPay bits hWide) (offDirUpd bits hWide) ++
  blk (offDirUpd bits hWide) (offNextIter bits hWide) (dirUpdateOps hWide) ++
  blk (offNextIter bits hWide) (offIter bits hWide) (nextIterOps hWide) ++
  blk (offEpi bits hWide) (offHalt bits hWide) (epiOps hWide) ++
  #[.halt]

set_option maxHeartbeats 1300000 in
theorem ownerBefore_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 5969 < 2 ^ bits) (width : 21 ≤ bits) :
    (ownerBefore (hi := Nat.zero_le _) (hw := (by decide : 5000 ≤ 2 ^ 21)) (by decide : 5969 < 2 ^ 21)).map (instr width) =
      ownerBefore (hi := hi) (hw := hw) fit := by
  unfold ownerBefore
  dsimp only
  simp only [Array.map_append,
    offIter_fixed fit,
    offPrep_fixed fit,
    offLarge_fixed fit,
    offSetupPre_fixed fit,
    offCopySrc_fixed fit,
    offPrepHead_fixed fit,
    offCopyHead_fixed fit,
    offPrepTail_fixed fit,
    offCopyTail_fixed fit,
    offPrepRawSrc_fixed fit,
    offCopyRawSrc_fixed fit,
    offPrepRawHead_fixed fit,
    offCopyRawHead_fixed fit,
    offFinPre_fixed fit,
    offVMPre_fixed fit,
    offNextIter_fixed fit,
    offEpi_fixed fit,
    @opBlock_width 21 bits 0 5000 inputCap workCap (Nat.zero_le _) (by decide) hi hw width,
    finishPreSetupOps_width width fit,
    prepRawHeadOps_width width fit,
    prepRawSrcOps_width width fit,
    prepTailCopyOps_width width fit,
    prepHeadCopyOps_width width fit,
    setupPreOps_width width fit,
    prepOps_width width fit,
    initOps_width width fit,
    @copyBlock_width 21 bits 0 5000 inputCap workCap (Nat.zero_le _) (by decide) hi hw width,
    @iterCheck_width 21 bits 0 5000 inputCap workCap (Nat.zero_le _) (by decide) hi hw width (by decide) fit,
    @largeCheck_width 21 bits 0 5000 inputCap workCap (Nat.zero_le _) (by decide) hi hw width (by decide) fit]

set_option maxHeartbeats 1300000 in
theorem ownerAfter_width {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (fit : 5969 < 2 ^ bits) (width : 21 ≤ bits)
    (lookup₀ retain₀ : Array (Instr 21 16))
    (lookup₁ retain₁ : Program (layout16 bits inputCap workCap hi hw))
    (lookupEq : lookup₀.map (instr width) = lookup₁) (retainEq : retain₀.map (instr width) = retain₁) :
    (ownerAfter (hi := Nat.zero_le _) (hw := (by decide : 5000 ≤ 2 ^ 21)) (by decide : 5969 < 2 ^ 21) lookup₀ retain₀).map (instr width) =
      ownerAfter (hi := hi) (hw := hw) fit lookup₁ retain₁ := by
  have haltEq : (#[Instr.halt] : Array (Instr 21 16)).map (instr width) = #[Instr.halt] := by
    rw [List.map_toArray]
    rfl
  unfold ownerAfter
  dsimp only
  simp only [Array.map_append,
    offIter_fixed fit,
    offSetupLookup_fixed fit,
    offVMLookup_fixed fit,
    offSetupRetain_fixed fit,
    offVMRetain_fixed fit,
    offPrepDesc_fixed fit,
    offCopyDesc_fixed fit,
    offPrepPay_fixed fit,
    offCopyPay_fixed fit,
    offDirUpd_fixed fit,
    offNextIter_fixed fit,
    offEpi_fixed fit,
    offHalt_fixed fit,
    @opBlock_width 21 bits 0 5000 inputCap workCap (Nat.zero_le _) (by decide) hi hw width,
    epiOps_width width fit,
    nextIterOps_width width fit,
    dirUpdateOps_width width fit,
    prepPayCopyOps_width width fit,
    prepDescCopyOps_width width fit,
    setupRetainOps_width width fit,
    setupLookupOps_width width fit,
    @copyBlock_width 21 bits 0 5000 inputCap workCap (Nat.zero_le _) (by decide) hi hw width,
    lookupEq,
    retainEq,
    haltEq]


private theorem opBlock_size {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (pc ret : Nat) (ops : List (Op bits)) :
    (opBlock (hi := hi) (hw := hw) pc ret ops).size = ops.length + 1 := by
  unfold opBlock
  erw [subBlock_size]
  simp only [opsPhase]
  erw [size_embedProgram]
  simp only [StaticLookup.RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase,
    Phase.ofLast, List.size_toArray, List.length_append, List.length_map, List.length_cons, List.length_nil]

private theorem copyBlock_size {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (pc ret : Nat) :
    (copyBlock (hi := hi) (hw := hw) pc ret).size = 9 := by
  unfold copyBlock
  rw [subBlock_size, copyRangeCode_size]

private theorem iterCheck_size {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (fit : 5969 < 2 ^ bits) (pc ret : Nat) :
    (owner_check("iterCheckBlock", bits, inputCap, workCap, hi, hw, fit, pc, ret)).size = 7 := rfl

private theorem largeCheck_size {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (fit : 5969 < 2 ^ bits) (pc ret : Nat) :
    (owner_check("largeCheckBlock", bits, inputCap, workCap, hi, hw, fit, pc, ret)).size = 5 := rfl

theorem ownerBefore_size {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (fit : 5969 < 2 ^ bits) :
    (ownerBefore (hi := hi) (hw := hw) fit).size = offVMPre bits fit := by
  unfold ownerBefore
  dsimp only
  simp only [Array.size_append, @opBlock_size bits inputCap workCap hi hw, @copyBlock_size bits inputCap workCap hi hw,
    @iterCheck_size bits inputCap workCap hi hw, @largeCheck_size bits inputCap workCap hi hw]
  unfold offVMPre offFinPre offCopyRawHead offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail
    offPrepTail offCopyHead offPrepHead offCopySrc offSetupPre offLarge offPrep offIter
  omega

def nativeOwnerPre {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap)
    (p : Program (Layout.mk 17 (vOuterIn workCap) (vOuterCap workCap) (v_caps_lt hw fit arena).1
      (Nat.le_of_lt (v_caps_lt hw fit arena).2.1))) : Program (layout16 bits inputCap workCap hi hw) :=
  compileVM (Nat.lt_trans (by decide : 24 < 5969) fit) (by decide)
    (offVMPre bits fit) (offSetupLookup bits fit) p

def nativeOwnerLookup {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) :
    Program (layout16 bits inputCap workCap hi hw) :=
  compileVM (Nat.lt_trans (by decide : 24 < 5969) fit) (by decide)
    (offVMLookup bits fit) (offSetupRetain bits fit) (vBuildCode hw fit arena)

def nativeOwnerRetain {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) :
    Program (layout16 bits inputCap workCap hi hw) :=
  compileVM (Nat.lt_trans (by decide : 24 < 5969) fit) (by decide)
    (offVMRetain bits fit) (offPrepDesc bits fit) (vRetainCode hw fit arena)

open Lean Elab Tactic in
local elab "unfold_ops_phase_code" : tactic => do
  let name := (Name.num `_private.PaperB.RamOwnerFamilyLoopParts 0) ++
    `PaperB.StaticLookup.RamOwnerFamilyLoop.opsPhaseCode
  evalTactic (← `(tactic| unfold $(mkIdent name)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem realOwner_split {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    (hw : workCap ≤ 2 ^ bits) (fit : 5969 < 2 ^ bits) (arena : 5000 ≤ workCap) :
    realOwnerCode (hi := hi) hw fit arena =
      (ownerBefore (hi := hi) (hw := hw) fit ++ nativeOwnerPre (hi := hi) hw fit arena (vPreCode hw fit arena)) ++
        ownerAfter (hi := hi) (hw := hw) fit
          (nativeOwnerLookup (hi := hi) hw fit arena) (nativeOwnerRetain (hi := hi) hw fit arena) := by
  unfold realOwnerCode ownerBefore ownerAfter nativeOwnerPre nativeOwnerLookup nativeOwnerRetain
  dsimp only
  unfold opBlock copyBlock
  unfold_ops_phase_code
  simp only [Array.append_assoc]

end NativeFragments

end PaperB.RamV14OwnerShell

#print axioms PaperB.RamV14OwnerShell.offVMPre_fixed
#print axioms PaperB.RamV14OwnerShell.offHalt_fixed

#print axioms PaperB.RamV14OwnerShell.realOwner_split
#print axioms PaperB.RamV14OwnerShell.ownerBefore_width
#print axioms PaperB.RamV14OwnerShell.ownerAfter_width
#print axioms PaperB.RamV14OwnerShell.ownerBefore_size
