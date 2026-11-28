module

public import Lean
public import PaperB.RamOwnerRetainedCertificate
public import PaperB.RamPairQuerySetup
public import PaperB.RamQuotientReader
public import PaperB.ExitActualContract
public import PaperB.LastExitIntervals

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-!
# Uniform `O(1)` Retained Quotient Lookup & Owner Code Factory (`PaperB.StaticLookup.RamOwnerUniformQuery`)

Closes M1 (`Lemma 5.2`): constructs a single uniform, owner-independent 16-register Word-RAM
query subroutine (`UniformOwnerFactory` / `uniformOwnerLookup`) operating exclusively on
retained index memory (`I.words`, `64` scratch words) without owner-specific code specialization
(`X.L`, `X.A`, `M`, `boardBase`, `dropKeys`, or `Q.limit = 6489` log words).
-/

namespace PaperB.StaticLookup.RamOwnerUniformQuery

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamLayoutStraight (Op)
open RamDataSliceAdapter (liftReg)
open RamWeightedSlices (outerLayout sliceWords)
open RamQuotientSeed (opsPhase seedPipeline seedPipeline_code)
open RamQuotientArena (Layout)
open RamOwnerRetention (Descriptors RetainedView Span lookupSpans)
open RamQuotientResident (Prepared)
open LabelledQuotient

section SymbolicLookup

/-- Owner-independent symbolic word for constants inside `RamPairQuerySetup.lookup`. -/
inductive SymWord (bits : Nat) where
  | lit (w : Word bits)
  | boardOff (k : Nat) (hk : k < 24)
  | dropKeys
  deriving DecidableEq

/-- Concrete evaluation of a `SymWord` at runtime `(boardBase, dropKeys)`. -/
def SymWord.eval {bits : Nat} (boardBase dropKeys : Nat)
    (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) : SymWord bits → Word bits
  | .lit w => w
  | .boardOff k hk => ⟨boardBase + k, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk boardBase) hb⟩
  | .dropKeys => ⟨dropKeys, hd⟩

/-- Symbolic straight-line op matching `RamLayoutStraight.Op bits`. -/
inductive SymOp (bits : Nat) where
  | constant (dst : Fin 15) (w : SymWord bits)
  | copy (dst src : Fin 15)
  | add (dst lhs rhs : Fin 15)
  | subtract (dst lhs rhs : Fin 15)
  | read (dst addr : Fin 15)
  | store (addr src : Fin 15)

def SymOp.eval {bits : Nat} (boardBase dropKeys : Nat)
    (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) : SymOp bits → Op bits
  | .constant d w => .constant d (w.eval boardBase dropKeys hb hd)
  | .copy d s => .copy d s
  | .add d x y => .add d x y
  | .subtract d x y => .subtract d x y
  | .read d a => .read d a
  | .store a v => .store a v

/-- Symbolic 16-register instruction matching `Instr bits 16`,
except `.imm` can tag `boardBase + k` (`k < 24`) or `dropKeys`. -/
inductive SymInstr (bits : Nat) where
  | fixed (op : Instr bits 16)
  | immBoard (d : Fin 16) (k : Nat) (hk : k < 24)
  | immDropKeys (d : Fin 16)

def SymInstr.eval {bits : Nat} (boardBase dropKeys : Nat)
    (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) : SymInstr bits → Instr bits 16
  | .fixed op => op
  | .immBoard d k hk => .imm d ⟨boardBase + k, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk boardBase) hb⟩
  | .immDropKeys d => .imm d ⟨dropKeys, hd⟩

def symEval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) :
    SymInstr bits → Instr bits (outerLayout bits inputCap workCap hi hw).registerCount :=
  SymInstr.eval boardBase dropKeys hb hd

def symRelocate {bits : Nat} (base : Nat) : SymInstr bits → SymInstr bits
  | .fixed op => .fixed (relocateInstr base op)
  | .immBoard d k hk => .immBoard d k hk
  | .immDropKeys d => .immDropKeys d

theorem symRelocate_eval {bits : Nat} (boardBase dropKeys : Nat)
    (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (base : Nat) (s : SymInstr bits) :
    (symRelocate base s).eval boardBase dropKeys hb hd =
      relocateInstr base (s.eval boardBase dropKeys hb hd) := by
  cases s with
  | fixed op => rfl
  | immBoard d k hk => rfl
  | immDropKeys d => rfl

def symReturnInstr {bits : Nat} (entry done : Nat) : SymInstr bits → SymInstr bits
  | .fixed .halt => .fixed (.goto done)
  | s => symRelocate entry s

theorem symReturnInstr_eval {bits : Nat} (boardBase dropKeys : Nat)
    (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (entry done : Nat) (s : SymInstr bits) :
    (symReturnInstr entry done s).eval boardBase dropKeys hb hd =
      match s.eval boardBase dropKeys hb hd with
      | .halt => .goto done
      | other => relocateInstr entry other := by
  cases s with
  | fixed op => cases op <;> rfl
  | immBoard d k hk => rfl
  | immDropKeys d => rfl

/-- Symbolic phase mirroring `RamProgram.FixedROM.Phase` without owner-specific constants. -/
structure SymPhase (bits : Nat) where
  code : Array (SymInstr bits)
  haltPC : Nat
  haltFits : haltPC < code.size
  haltAt : code[haltPC]? = some (.fixed .halt)

def symJoin {bits : Nat} (a b : Array (SymInstr bits)) (haltPC : Nat)
    (haltFits : haltPC < a.size) : Array (SymInstr bits) :=
  a.set haltPC (.fixed (.goto a.size)) ++ b.map (symRelocate a.size)

theorem symEval_relocate {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (base : Nat) (s : SymInstr bits) :
    symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd (symRelocate base s) =
      relocateInstr base (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd s) :=
  symRelocate_eval boardBase dropKeys hb hd base s

theorem symEval_returnInstr {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (entry done : Nat) (s : SymInstr bits) :
    symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd (symReturnInstr entry done s) =
      match symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd s with
      | .halt => .goto done
      | other => relocateInstr entry other := by
  cases s with
  | fixed op => cases op <;> rfl
  | immBoard d k hk => rfl
  | immDropKeys d => rfl

theorem symEval_fixed_halt {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) :
    symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd (.fixed .halt) = .halt := rfl

private theorem join_congr {bits : Nat} {L : Layout bits}
    {a₁ a₂ b₁ b₂ : Array (Instr bits L.registerCount)} {pc₁ pc₂ : Nat}
    {h₁ : pc₁ < a₁.size} {h₂ : pc₂ < a₂.size}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hpc : pc₁ = pc₂) :
    join a₁ b₁ pc₁ h₁ = join a₂ b₂ pc₂ h₂ := by
  subst ha; subst hb; subst hpc; rfl

theorem symJoin_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (a b : Array (SymInstr bits)) (haltPC : Nat) (haltFits : haltPC < a.size) :
    (symJoin a b haltPC haltFits).map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      join (L := outerLayout bits inputCap workCap hi hw)
        (a.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))
        (b.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))
        haltPC (by rw [Array.size_map]; exact haltFits) := by
  unfold symJoin join
  rw [Array.map_append, Array.map_set, Array.map_map]
  congr 1
  · simp only [symEval, SymInstr.eval]
    have hsz : a.size = (a.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)).size :=
      (Array.size_map).symm
    exact congrArg (fun x => (a.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)).set haltPC (.goto x) (by rw [Array.size_map]; exact haltFits)) hsz
  · apply Array.ext
    · simp
    · intro i hi1 hi2
      have hbi : i < b.size := by simpa using hi1
      simp only [Array.getElem_map, Function.comp_apply]
      rw [symEval_relocate]
      exact congrArg (fun n => relocateInstr n (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd (b[i]'hbi)))
        Array.size_map.symm

def SymPhase.link {bits : Nat} (a b : SymPhase bits) : SymPhase bits where
  code := symJoin a.code b.code a.haltPC a.haltFits
  haltPC := a.code.size + b.haltPC
  haltFits := by simp [symJoin]; have := b.haltFits; omega
  haltAt := by
    unfold symJoin
    rw [Array.getElem?_append_right (by simp)]
    simp [Array.getElem?_map, b.haltAt, symRelocate, relocateInstr]

theorem symLink_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (a b : SymPhase bits) (pa pb : Phase (outerLayout bits inputCap workCap hi hw))
    (ha : a.code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = pa.code)
    (hbEq : b.code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = pb.code)
    (hpcA : a.haltPC = pa.haltPC) (hpcB : b.haltPC = pb.haltPC) :
    (a.link b).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = (pa.link pb).code ∧
    (a.link b).haltPC = (pa.link pb).haltPC := by
  have hlen : a.code.size = pa.code.size := by
    have h := congrArg Array.size ha
    simpa [Array.size_map] using h
  constructor
  · change (symJoin a.code b.code a.haltPC a.haltFits).map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      join pa.code pb.code pa.haltPC pa.haltFits
    rw [symJoin_eval (hi := hi) (hw := hw)]
    exact join_congr ha hbEq hpcA
  · change a.code.size + b.haltPC = pa.code.size + pb.haltPC
    rw [hlen, hpcB]

def symOpToInstr {bits : Nat} : SymOp bits → SymInstr bits
  | .constant d (.lit w) => .fixed (.imm (liftReg d) w)
  | .constant d (.boardOff k hk) => .immBoard (liftReg d) k hk
  | .constant d .dropKeys => .immDropKeys (liftReg d)
  | .copy d s => .fixed (.mov (liftReg d) (liftReg s))
  | .add d x y => .fixed (.add (liftReg d) (liftReg x) (liftReg y))
  | .subtract d x y => .fixed (.sub (liftReg d) (liftReg x) (liftReg y))
  | .read d a => .fixed (.loadData (liftReg d) (liftReg a))
  | .store a v => .fixed (.storeData (liftReg a) (liftReg v))

theorem symOpToInstr_eval {bits : Nat} (boardBase dropKeys : Nat)
    (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) (op : SymOp bits) :
    (symOpToInstr op).eval boardBase dropKeys hb hd =
      match op.eval boardBase dropKeys hb hd with
      | .constant d w => .imm (liftReg d) w
      | .copy d s => .mov (liftReg d) (liftReg s)
      | .add d x y => .add (liftReg d) (liftReg x) (liftReg y)
      | .subtract d x y => .sub (liftReg d) (liftReg x) (liftReg y)
      | .read d a => .loadData (liftReg d) (liftReg a)
      | .store a v => .storeData (liftReg a) (liftReg v) := by
  rcases op with ⟨d, w⟩ | ⟨d, s⟩ | ⟨d, x, y⟩ | ⟨d, x, y⟩ | ⟨d, a⟩ | ⟨a, v⟩
  · cases w <;> rfl
  all_goals rfl

def SymPhase.ofOps {bits : Nat} (ops : List (SymOp bits)) : SymPhase bits where
  code := (ops.map symOpToInstr).toArray ++ #[.fixed .halt]
  haltPC := ops.length
  haltFits := by simp
  haltAt := by simp

theorem symOfOps_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (ops : List (SymOp bits)) :
    (SymPhase.ofOps ops).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (opsPhase (hi := hi) (hw := hw) (ops.map (SymOp.eval boardBase dropKeys hb hd))).code ∧
    (SymPhase.ofOps ops).haltPC =
      (opsPhase (hi := hi) (hw := hw) (ops.map (SymOp.eval boardBase dropKeys hb hd))).haltPC := by
  constructor
  · apply Array.ext
    · simp [SymPhase.ofOps, opsPhase, RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase,
        Phase.ofLast, size_embedProgram]
    · intro i hi1 hi2
      have hlen : i < ops.length + 1 := by simpa [SymPhase.ofOps, Array.size_append] using hi1
      have heq :
          ((SymPhase.ofOps ops).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[i]? =
            (opsPhase (hi := hi) (hw := hw) (ops.map (SymOp.eval boardBase dropKeys hb hd))).code[i]? := by
        rw [Array.getElem?_map]
        dsimp only [SymPhase.ofOps, opsPhase, RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase,
          Phase.ofLast]
        rw [getElem?_embedProgram]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlen) with hlt | heqI
        · rw [Array.getElem?_append_left (by simp [hlt]), List.getElem?_toArray,
            List.getElem?_toArray, List.getElem?_append_left (by simp [hlt]),
            List.getElem?_map, List.getElem?_map, List.getElem?_map]
          simp only [List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq]
          have h := symOpToInstr_eval boardBase dropKeys hb hd ops[i]
          dsimp only [symEval]
          rw [h]
          cases ops[i].eval boardBase dropKeys hb hd <;> rfl
        · subst heqI
          rw [Array.getElem?_append_right (by simp), List.getElem?_toArray,
            List.getElem?_toArray, List.getElem?_append_right (by simp)]
          have hs1 : (List.map symOpToInstr ops).toArray.size = ops.length := by simp
          have hs2 : (List.map Op.instr (List.map (SymOp.eval boardBase dropKeys hb hd) ops)).length = ops.length := by simp
          rw [hs1, hs2, Nat.sub_self]
          rfl
      rwa [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.some.injEq] at heq
  · simp [SymPhase.ofOps, opsPhase, RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase, Phase.ofLast]

private def toInstr16 {bits : Nat} {L : Layout bits} (h : L.registerCount = 16)
    (op : Instr bits L.registerCount) : Instr bits 16 := h ▸ op

private theorem symEval_toInstr16 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (op : Instr bits (outerLayout bits inputCap workCap hi hw).registerCount) :
    symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd (.fixed (toInstr16 rfl op)) = op := rfl

def SymPhase.ofPhase {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (p : Phase (outerLayout bits inputCap workCap hi hw)) : SymPhase bits where
  code := p.code.map (fun op => .fixed (toInstr16 rfl op))
  haltPC := p.haltPC
  haltFits := by rw [Array.size_map]; exact p.haltFits
  haltAt := by rw [Array.getElem?_map, p.haltAt]; rfl

theorem symOfPhase_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (p : Phase (outerLayout bits inputCap workCap hi hw)) :
    (SymPhase.ofPhase p).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = p.code ∧
    (SymPhase.ofPhase p).haltPC = p.haltPC := by
  refine ⟨?_, rfl⟩
  unfold SymPhase.ofPhase
  rw [Array.map_map]
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [Array.getElem_map]
    exact symEval_toInstr16 boardBase dropKeys hb hd p.code[i]

def SymPhase.branch {bits : Nat} (x y : Fin 16)
    (onTrue onFalse : Array (SymInstr bits)) : SymPhase bits where
  code := (#[.fixed (.branchLt x y 1 (1 + onTrue.size))] ++
    onTrue.map (symReturnInstr 1 (1 + onTrue.size + onFalse.size)) ++
    onFalse.map (symReturnInstr (1 + onTrue.size) (1 + onTrue.size + onFalse.size))) ++ #[.fixed .halt]
  haltPC := 1 + onTrue.size + onFalse.size
  haltFits := by simp [Array.size_append]; omega
  haltAt := by
    rw [Array.getElem?_append_right (by simp [Array.size_append]; omega)]
    have hlen : (#[SymInstr.fixed (.branchLt x y 1 (1 + onTrue.size))] ++
        onTrue.map (symReturnInstr 1 (1 + onTrue.size + onFalse.size)) ++
        onFalse.map (symReturnInstr (1 + onTrue.size) (1 + onTrue.size + onFalse.size))).size =
        1 + onTrue.size + onFalse.size := by
      simp [Array.size_append]; omega
    rw [hlen, Nat.sub_self]; rfl

private theorem compareBranch_code {bits : Nat} {M : Layout bits}
    (x y : Fin M.registerCount) (pt pf : Program M) :
    (Compare.branch x y pt pf).code =
      (([Instr.branchLt x y 1 (1 + pt.size)] ++
        (pt.toList.map (fun op : Instr bits M.registerCount => match op with | .halt => Instr.goto (1 + pt.size + pf.size) | other => relocateInstr 1 other) ++
         pf.toList.map (fun op : Instr bits M.registerCount => match op with | .halt => Instr.goto (1 + pt.size + pf.size) | other => relocateInstr (1 + pt.size) other))) ++ [Instr.halt]).toArray := rfl

private theorem compareBranch_haltPC {bits : Nat} {M : Layout bits}
    (x y : Fin M.registerCount) (pt pf : Program M) :
    (Compare.branch x y pt pf).haltPC =
      ([Instr.branchLt x y 1 (1 + pt.size)] ++
        (pt.toList.map (fun op : Instr bits M.registerCount => match op with | .halt => Instr.goto (1 + pt.size + pf.size) | other => relocateInstr 1 other) ++
         pf.toList.map (fun op : Instr bits M.registerCount => match op with | .halt => Instr.goto (1 + pt.size + pf.size) | other => relocateInstr (1 + pt.size) other))).length := rfl

private theorem compareNormalize_code {bits : Nat} {M : Layout bits} (p : Program M) :
    (Compare.normalize p).code =
      ((p.toList.map fun op : Instr bits M.registerCount => match op with | .halt => Instr.goto p.size | other => relocateInstr 0 other) ++ [Instr.halt]).toArray := rfl

private theorem compareNormalize_haltPC {bits : Nat} {M : Layout bits} (p : Program M) :
    (Compare.normalize p).haltPC =
      (p.toList.map fun op : Instr bits M.registerCount => match op with | .halt => Instr.goto p.size | other => relocateInstr 0 other).length := rfl

theorem symBranch_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (x y : Fin 16) (st sf : Array (SymInstr bits))
    (pt pf : Program (outerLayout bits inputCap workCap hi hw))
    (ht : st.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = pt)
    (hf : sf.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = pf) :
    (SymPhase.branch x y st sf).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Compare.branch x y pt pf).code ∧
    (SymPhase.branch x y st sf).haltPC = (Compare.branch x y pt pf).haltPC := by
  have hts : st.size = pt.size := by
    have h := congrArg Array.size ht; simpa [Array.size_map] using h
  have hfs : sf.size = pf.size := by
    have h := congrArg Array.size hf; simpa [Array.size_map] using h
  have hbrCode := compareBranch_code (M := outerLayout bits inputCap workCap hi hw) x y pt pf
  have hbrHalt := compareBranch_haltPC (M := outerLayout bits inputCap workCap hi hw) x y pt pf
  constructor
  · apply Array.ext
    · rw [Array.size_map]
      change (SymPhase.branch x y st sf).code.size = (Compare.branch (M := outerLayout bits inputCap workCap hi hw) x y pt pf).code.size
      rw [hbrCode]
      simp [SymPhase.branch, Array.size_append, hts, hfs]; omega
    · intro i hi1 hi2
      have heq :
          ((SymPhase.branch x y st sf).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[i]? =
            (Compare.branch (M := outerLayout bits inputCap workCap hi hw) x y pt pf).code[i]? := by
        rw [Array.getElem?_map, hbrCode]
        dsimp only [SymPhase.branch]
        by_cases h0 : i = 0
        · subst h0
          rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
            Array.getElem?_append_left (by simp [Array.size_append]; omega),
            Array.getElem?_append_left (by simp)]
          conv =>
            rhs
            rw [List.getElem?_toArray, List.getElem?_append_left (by simp),
              List.getElem?_append_left (by simp)]
          rw [hts]; rfl
        · by_cases h1 : i < 1 + st.size
          · have hj : i - 1 < st.size := by omega
            have hjp : i - 1 < pt.size := by omega
            have hsz0 : (#[SymInstr.fixed (Instr.branchLt (bits := bits) x y 1 (1 + st.size))]).size = 1 := rfl
            rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
              Array.getElem?_append_left (by simp [Array.size_append]; omega),
              Array.getElem?_append_right (by rw [hsz0]; omega),
              hsz0, Array.getElem?_map, Array.getElem?_eq_getElem hj]
            have hlenHead1 : ([Instr.branchLt (bits := bits) (registerCount := (outerLayout bits inputCap workCap hi hw).registerCount) x y 1 (1 + pt.size)]).length = 1 := rfl
            conv =>
              rhs
              rw [List.getElem?_toArray, List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by simp; omega),
                List.getElem?_append_left (by simp; omega),
                List.getElem?_map, Array.getElem?_toList, hlenHead1,
                Array.getElem?_eq_getElem hjp]
            have heqP := congrArg (fun a : Program (outerLayout bits inputCap workCap hi hw) => a[i - 1]?) ht
            simp only [Array.getElem?_map, Array.getElem?_eq_getElem hj,
              Array.getElem?_eq_getElem hjp] at heqP
            simp only [Option.map_some, Option.some.injEq] at heqP ⊢
            rw [symEval_returnInstr, heqP, hts, hfs]
            cases pt[i - 1] <;> rfl
          · by_cases h2 : i < 1 + st.size + sf.size
            · have hj : i - (1 + st.size) < sf.size := by omega
              have hjp : i - (1 + pt.size) < pf.size := by omega
              have hsz01 : (#[SymInstr.fixed (Instr.branchLt x y 1 (1 + st.size))] ++
                  st.map (symReturnInstr 1 (1 + st.size + sf.size))).size = 1 + st.size := by
                simp [Array.size_append]
              rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
                Array.getElem?_append_right (by rw [hsz01]; omega),
                hsz01, Array.getElem?_map, Array.getElem?_eq_getElem hj]
              have hlenHead : ([Instr.branchLt (bits := bits) (registerCount := (outerLayout bits inputCap workCap hi hw).registerCount) x y 1 (1 + pt.size)]).length = 1 := rfl
              have hlenPt : (pt.toList.map (fun op : Instr bits (outerLayout bits inputCap workCap hi hw).registerCount =>
                  match op with | .halt => Instr.goto (1 + pt.size + pf.size) | other => relocateInstr 1 other)).length = pt.size := by
                simp
              conv =>
                rhs
                rw [List.getElem?_toArray, List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega),
                  List.getElem?_append_right (by simp; omega),
                  List.getElem?_map, Array.getElem?_toList,
                  hlenHead]
                simp only [List.length_map, Array.length_toList]
                rw [show i - 1 - pt.size = i - (1 + pt.size) by omega,
                  Array.getElem?_eq_getElem hjp]
              have heqP := congrArg (fun a : Program (outerLayout bits inputCap workCap hi hw) => a[i - (1 + pt.size)]?) hf
              simp only [Array.getElem?_map, Array.getElem?_eq_getElem (by omega : i - (1 + pt.size) < sf.size),
                Array.getElem?_eq_getElem hjp] at heqP
              simp only [Option.map_some, Option.some.injEq] at heqP ⊢
              have heqS : symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd (sf[i - (1 + st.size)]'hj) =
                  pf[i - (1 + pt.size)]'hjp := by
                have hidx : i - (1 + st.size) = i - (1 + pt.size) := by rw [hts]
                rw [← heqP]
                exact congrArg (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)
                  (Option.some.inj (by rw [← Array.getElem?_eq_getElem hj, ← Array.getElem?_eq_getElem (by omega : i - (1 + pt.size) < sf.size), hidx]))
              rw [symEval_returnInstr, heqS]
              conv => lhs; rw [hts, hfs]
              cases pf[i - (1 + pt.size)] <;> rfl
            · have hiLast : i = 1 + st.size + sf.size := by
                have hsz : (SymPhase.branch x y st sf).code.size = 1 + st.size + sf.size + 1 := by
                  simp [SymPhase.branch, Array.size_append]; omega
                rw [Array.size_map] at hi1; omega
              subst hiLast
              have hsub1 : (#[SymInstr.fixed (Instr.branchLt x y 1 (1 + st.size))] ++
                    st.map (symReturnInstr 1 (1 + st.size + sf.size)) ++
                    sf.map (symReturnInstr (1 + st.size) (1 + st.size + sf.size))).size = 1 + st.size + sf.size := by
                simp [Array.size_append]; omega
              rw [Array.getElem?_append_right (by rw [hsub1]; exact Nat.le_refl _), hsub1, Nat.sub_self]
              conv =>
                rhs
                rw [List.getElem?_toArray, List.getElem?_append_right (by simp [hts, hfs]; omega)]
                simp only [List.length_append, List.length_cons, List.length_nil,
                  List.length_map, Array.length_toList, hts, hfs]
                rw [show 1 + pt.size + pf.size - (0 + 1 + (pt.size + pf.size)) = 0 by omega]
              exact congrArg some (symEval_fixed_halt boardBase dropKeys hb hd)
      rwa [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.some.injEq] at heq
  · change (SymPhase.branch x y st sf).haltPC = (Compare.branch (M := outerLayout bits inputCap workCap hi hw) x y pt pf).haltPC
    rw [hbrHalt]
    simp [SymPhase.branch, hts, hfs]; omega

def SymPhase.normalize {bits : Nat} (a : Array (SymInstr bits)) : SymPhase bits where
  code := a.map (symReturnInstr 0 a.size) ++ #[.fixed .halt]
  haltPC := a.size
  haltFits := by simp
  haltAt := by
    rw [Array.getElem?_append_right (by simp)]
    simp

theorem symNormalize_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (a : Array (SymInstr bits)) (p : Program (outerLayout bits inputCap workCap hi hw))
    (ha : a.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = p) :
    (SymPhase.normalize a).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Compare.normalize p).code ∧
    (SymPhase.normalize a).haltPC = (Compare.normalize p).haltPC := by
  have hlen : a.size = p.size := by
    have h := congrArg Array.size ha; simpa [Array.size_map] using h
  have hnormCode := compareNormalize_code p
  have hnormHalt := compareNormalize_haltPC p
  constructor
  · apply Array.ext
    · rw [hnormCode]; simp [SymPhase.normalize, hlen]
    · intro i hi1 hi2
      have heq :
          ((SymPhase.normalize a).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[i]? =
            (Compare.normalize p).code[i]? := by
        rw [Array.getElem?_map, hnormCode]
        dsimp only [SymPhase.normalize]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [SymPhase.normalize] using hi1)) with hlt | heqI
        · rw [Array.getElem?_append_left (by simp [hlt]), Array.getElem?_map,
            Array.getElem?_eq_getElem hlt, List.getElem?_toArray,
            List.getElem?_append_left (by simp; omega)]
          have heqP := congrArg (fun x : Program (outerLayout bits inputCap workCap hi hw) => x[i]?) ha
          simp only [Array.getElem?_map, Array.getElem?_eq_getElem hlt,
            Array.getElem?_eq_getElem (by omega : i < p.size)] at heqP
          rw [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : i < p.size)]
          simp only [Option.map_some, Option.some.injEq] at heqP ⊢
          rw [symEval_returnInstr, heqP, hlen]
          cases p[i] <;> rfl
        · subst heqI
          rw [Array.getElem?_append_right (by simp), List.getElem?_toArray,
            List.getElem?_toArray, List.getElem?_append_right (by simp; omega),
            Array.size_map, List.length_map, Array.length_toList, hlen, Nat.sub_self]
          exact congrArg some (symEval_fixed_halt boardBase dropKeys hb hd)
      rwa [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.some.injEq] at heq
  · rw [hnormHalt]; simp [SymPhase.normalize, hlen]

def SymPhase.pipeline {bits : Nat} : List (SymPhase bits) → SymPhase bits
  | [] => ⟨#[.fixed .halt], 0, by simp, rfl⟩
  | p :: ps => p.link (SymPhase.pipeline ps)

def SymPhase.seedPipeline {bits : Nat} : List (SymPhase bits) → SymPhase bits
  | [] => ⟨#[.fixed .halt], 0, by simp, rfl⟩
  | p :: ps => p.link (SymPhase.seedPipeline ps)

inductive PhaseListMatch {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) :
    List (SymPhase bits) → List (Phase (outerLayout bits inputCap workCap hi hw)) → Prop
  | nil : PhaseListMatch boardBase dropKeys hb hd [] []
  | cons {sa pa sps ps} :
      sa.code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = pa.code →
      sa.haltPC = pa.haltPC →
      PhaseListMatch boardBase dropKeys hb hd sps ps →
      PhaseListMatch boardBase dropKeys hb hd (sa :: sps) (pa :: ps)

theorem symPipeline_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) :
    ∀ {sps : List (SymPhase bits)} {ps : List (Phase (outerLayout bits inputCap workCap hi hw))},
      PhaseListMatch boardBase dropKeys hb hd sps ps →
      (SymPhase.pipeline sps).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = pipeline ps := by
  intro sps ps h
  induction h with
  | nil =>
    apply Array.ext
    · simp [SymPhase.pipeline, pipeline]
    · intro i hi1 hi2
      have h0 : i = 0 := by simp [SymPhase.pipeline] at hi1; omega
      subst h0
      rw [Array.getElem_map]
      exact symEval_fixed_halt boardBase dropKeys hb hd
  | @cons sa pa sps ps hcode hpc _ ih =>
    change (symJoin sa.code (SymPhase.pipeline sps).code sa.haltPC sa.haltFits).map _ =
      join pa.code (pipeline ps) pa.haltPC pa.haltFits
    rw [symJoin_eval (hi := hi) (hw := hw)]
    exact join_congr hcode ih hpc

theorem symSeedPipeline_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) :
    ∀ {sps : List (SymPhase bits)} {ps : List (Phase (outerLayout bits inputCap workCap hi hw))},
      PhaseListMatch boardBase dropKeys hb hd sps ps →
      (SymPhase.seedPipeline sps).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = (seedPipeline ps).code ∧
      (SymPhase.seedPipeline sps).haltPC = (seedPipeline ps).haltPC := by
  intro sps ps h
  induction h with
  | nil =>
    refine ⟨?_, rfl⟩
    apply Array.ext
    · simp [SymPhase.seedPipeline, seedPipeline, Phase.ofLast]
    · intro i hi1 hi2
      have h0 : i = 0 := by simp [SymPhase.seedPipeline] at hi1; omega
      subst h0
      rw [Array.getElem_map]
      exact symEval_fixed_halt boardBase dropKeys hb hd
  | @cons sa pa sps ps hcode hpc _ ih =>
    exact symLink_eval boardBase dropKeys hb hd _ _ _ _ hcode ih.1 hpc ih.2

private def toInstr15 {bits : Nat} {L : Layout bits} (h : L.registerCount = 15)
    (op : Instr bits L.registerCount) : Instr bits 15 := h ▸ op

private theorem toInstr15_relocate {bits i w : Nat} {hi : i ≤ 2 ^ bits} {hw : w ≤ 2 ^ bits}
    (off : Nat) (op : Instr bits (RamForestProgram.layout bits i w hi hw).registerCount) :
    toInstr15 rfl (relocateInstr off op) = relocateInstr off (toInstr15 rfl op) := by
  cases op <;> rfl

private theorem join15_eq {bits i1 w1 : Nat} {hi1 : i1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits}
    {a0 b0 : Array (Instr bits (RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _)).registerCount)}
    {a1 b1 : Array (Instr bits (RamForestProgram.layout bits i1 w1 hi1 hw1).registerCount)}
    {pc0 pc1 : Nat} {h0 : pc0 < a0.size} {h1 : pc1 < a1.size}
    (ha : a0.map (toInstr15 rfl) = a1.map (toInstr15 rfl))
    (hb : b0.map (toInstr15 rfl) = b1.map (toInstr15 rfl))
    (hpc : pc0 = pc1) :
    (join (L := RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _)) a0 b0 pc0 h0).map (toInstr15 rfl) =
      (join (L := RamForestProgram.layout bits i1 w1 hi1 hw1) a1 b1 pc1 h1).map (toInstr15 rfl) := by
  have hsa : a0.size = a1.size := by simpa [Array.size_map] using congrArg Array.size ha
  have hsb : b0.size = b1.size := by simpa [Array.size_map] using congrArg Array.size hb
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_map, Array.getElem?_map]
  by_cases hi : i < a0.size + b0.size
  · unfold join
    by_cases hleft : i < a0.size
    · have hleft1 : i < a1.size := by omega
      rw [Array.getElem?_append_left (by simp [hleft]), Array.getElem?_append_left (by simp [hleft1])]
      by_cases heqp : pc0 = i
      · have hpc1 : pc1 = i := by omega
        simp only [Array.getElem?_set, heqp, hpc1, ↓reduceIte, Option.map_some, Option.some.injEq]
        change toInstr15 rfl (Instr.goto a0.size) = toInstr15 rfl (Instr.goto a1.size)
        rw [hsa]
        rfl
      · have hne0 : pc0 ≠ i := heqp
        have hne1 : pc1 ≠ i := by omega
        simp only [Array.getElem?_set, hne0, hne1, ↓reduceIte]
        rw [← Array.getElem?_map, ← Array.getElem?_map, ha]
    · have hright0 : i - a0.size < b0.size := by omega
      have hright1 : i - a1.size < b1.size := by omega
      rw [Array.getElem?_append_right (by simp; omega), Array.getElem?_append_right (by simp; omega),
        Array.size_set, Array.size_set, Array.getElem?_map, Array.getElem?_map,
        Array.getElem?_eq_getElem hright0, Array.getElem?_eq_getElem hright1]
      simp only [Option.map_some, Option.some.injEq]
      have hg := congrArg (fun x : Array (Instr bits 15) => x[i - a0.size]?) hb
      have hb0 : b0[i - a0.size]? = some b0[i - a0.size] := Array.getElem?_eq_getElem hright0
      have hb1 : b1[i - a0.size]? = some b1[i - a1.size] := by
        rw [show i - a0.size = i - a1.size by omega]
        exact Array.getElem?_eq_getElem hright1
      rw [Array.getElem?_map, Array.getElem?_map, hb0, hb1] at hg
      simp only [Option.map_some, Option.some.injEq] at hg
      rw [toInstr15_relocate, toInstr15_relocate, hg, hsa]
  · have hn0 : (join (L := RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _)) a0 b0 pc0 h0).size ≤ i := by
      simp [join, Array.size_append, Array.size_set]; omega
    have hn1 : (join (L := RamForestProgram.layout bits i1 w1 hi1 hw1) a1 b1 pc1 h1).size ≤ i := by
      simp [join, Array.size_append, Array.size_set, ← hsa, ← hsb]; omega
    rw [Array.getElem?_eq_none hn0, Array.getElem?_eq_none hn1]
    rfl

private theorem link15_eq {bits i1 w1 : Nat} {hi1 : i1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits}
    {p0 q0 : Phase (RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _))}
    {p1 q1 : Phase (RamForestProgram.layout bits i1 w1 hi1 hw1)}
    (hp : p0.code.map (toInstr15 rfl) = p1.code.map (toInstr15 rfl) ∧ p0.haltPC = p1.haltPC)
    (hq : q0.code.map (toInstr15 rfl) = q1.code.map (toInstr15 rfl) ∧ q0.haltPC = q1.haltPC) :
    (p0.link q0).code.map (toInstr15 rfl) = (p1.link q1).code.map (toInstr15 rfl) ∧
    (p0.link q0).haltPC = (p1.link q1).haltPC :=
  ⟨join15_eq hp.1 hq.1 hp.2, by
    have hsa : p0.code.size = p1.code.size := by simpa [Array.size_map] using congrArg Array.size hp.1
    change p0.code.size + q0.haltPC = p1.code.size + q1.haltPC
    rw [hsa, hq.2]⟩

private inductive Phase15Match {bits i1 w1 : Nat} {hi1 : i1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits} :
    List (Phase (RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _))) →
    List (Phase (RamForestProgram.layout bits i1 w1 hi1 hw1)) → Prop
  | nil : Phase15Match [] []
  | cons {p0 p1 ps0 ps1} :
      p0.code.map (toInstr15 rfl) = p1.code.map (toInstr15 rfl) ∧ p0.haltPC = p1.haltPC →
      Phase15Match ps0 ps1 →
      Phase15Match (p0 :: ps0) (p1 :: ps1)

private theorem pipeline15_eq {bits i1 w1 : Nat} {hi1 : i1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits} :
    ∀ {ps0 : List (Phase (RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _)))}
      {ps1 : List (Phase (RamForestProgram.layout bits i1 w1 hi1 hw1))},
      Phase15Match ps0 ps1 →
      (pipeline ps0).map (toInstr15 rfl) = (pipeline ps1).map (toInstr15 rfl)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hp hps =>
      join15_eq hp.1 (pipeline15_eq hps) hp.2

private theorem eulerQuery_map15 {bits i1 w1 : Nat} {hi1 : i1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits}
    (wide : 1 < 2 ^ bits) :
    (RamEulerLCA.queryPhase (bits := bits) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) wide).code.map (toInstr15 rfl) =
      (RamEulerLCA.queryPhase (bits := bits) (inputCap := i1) (workCap := w1)
        (hi := hi1) (hw := hw1) wide).code.map (toInstr15 rfl) ∧
    (RamEulerLCA.queryPhase (bits := bits) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) wide).haltPC =
      (RamEulerLCA.queryPhase (bits := bits) (inputCap := i1) (workCap := w1)
        (hi := hi1) (hw := hw1) wide).haltPC :=
  ⟨rfl, rfl⟩

private theorem levelQuery_map15 {bits i1 w1 : Nat} {hi1 : i1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits}
    (wide : 11 < 2 ^ bits) :
    (RamLevelQuery.queryPhase (bits := bits) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) wide).code.map (toInstr15 rfl) =
      (RamLevelQuery.queryPhase (bits := bits) (inputCap := i1) (workCap := w1)
        (hi := hi1) (hw := hw1) wide).code.map (toInstr15 rfl) ∧
    (RamLevelQuery.queryPhase (bits := bits) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) wide).haltPC =
      (RamLevelQuery.queryPhase (bits := bits) (inputCap := i1) (workCap := w1)
        (hi := hi1) (hw := hw1) wide).haltPC :=
  ⟨rfl, rfl⟩

private theorem weightedQuery_map15 {bits i1 w1 : Nat} {hi1 : i1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits}
    (wide : 3 < 2 ^ bits) :
    (PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.query
      (bits := bits) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _) wide).code.map (toInstr15 rfl) =
      (PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.query
        (bits := bits) (inputCap := i1) (workCap := w1) (hi := hi1) (hw := hw1) wide).code.map (toInstr15 rfl) := by
  let p0 : Phase (RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _)) :=
    PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.setup wide
  let q0 : Phase (RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _)) :=
    RamEulerLCA.queryPhase (by omega)
  let t0 : Phase (RamForestProgram.layout bits 0 0 (Nat.zero_le _) (Nat.zero_le _)) :=
    PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.tail wide
  let p1 : Phase (RamForestProgram.layout bits i1 w1 hi1 hw1) :=
    PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.setup wide
  let q1 : Phase (RamForestProgram.layout bits i1 w1 hi1 hw1) :=
    RamEulerLCA.queryPhase (by omega)
  let t1 : Phase (RamForestProgram.layout bits i1 w1 hi1 hw1) :=
    PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.tail wide
  have hp : p0.code.map (toInstr15 rfl) = p1.code.map (toInstr15 rfl) ∧ p0.haltPC = p1.haltPC := ⟨rfl, rfl⟩
  have ht : t0.code.map (toInstr15 rfl) = t1.code.map (toInstr15 rfl) ∧ t0.haltPC = t1.haltPC := ⟨rfl, rfl⟩
  have hq0 : (q0.code.map (toInstr15 rfl)) = q1.code.map (toInstr15 rfl) ∧ q0.haltPC = q1.haltPC :=
    eulerQuery_map15 (i1 := i1) (w1 := w1) (hi1 := hi1) (hw1 := hw1) (by omega)
  exact pipeline15_eq (ps0 := [p0, q0, t0]) (ps1 := [p1, q1, t1]) (.cons hp (.cons hq0 (.cons ht .nil)))

private def symLiftCode {bits : Nat} (pin ptr : Word bits)
    (q : Array (Instr bits 15)) : Array (SymInstr bits) :=
  (RamDataSliceAdapter.liftCode pin ptr q).map .fixed

private theorem liftCode_eq_liftProgram {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {Lsub : Layout bits} (hSub : Lsub.registerCount = 15)
    (pin ptr : Word bits) (q : Program Lsub) :
    (RamDataSliceAdapter.liftCode pin ptr (q.map (toInstr15 hSub))).map
        (fun op : Instr bits 16 => (op : Instr bits (outerLayout bits inputCap workCap hi hw).registerCount)) =
      RamDataSliceAdapter.liftProgram hSub (rfl : (outerLayout bits inputCap workCap hi hw).registerCount = 15 + 1) pin ptr q := by
  rcases Lsub with ⟨rsub, iw, sw, if_, sf_⟩
  cases hSub
  have hq : q.map (toInstr15 rfl) = q := by
    apply Array.ext
    · simp
    · intro j hj1 hj2; rw [Array.getElem_map]; rfl
  rw [hq]
  apply Array.ext
  · rw [Array.size_map, RamDataSliceAdapter.liftCode_size]
    exact (RamDataSliceAdapter.liftProgram_size (regs := 15) rfl
      (rfl : (outerLayout bits inputCap workCap hi hw).registerCount = 15 + 1) pin ptr q).symm
  · intro i hi1 hi2
    rw [Array.getElem_map]
    rfl

private theorem symLiftCode_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (pin ptr : Word bits) (q0 : Array (Instr bits 15))
    {read scratch : RamWeightedSlices.Slot workCap}
    (q : Program (RamReadWindow.localLayout read scratch hw))
    (hq : q0 = q.map (toInstr15 rfl)) :
    (symLiftCode pin ptr q0).map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      RamReadWindow.code (hi := hi) (hw := hw) pin ptr q := by
  subst hq
  unfold symLiftCode RamReadWindow.code
  rw [Array.map_map]
  exact liftCode_eq_liftProgram (hi := hi) (hw := hw) rfl pin ptr q

private def symWeightedCode {bits : Nat} (wide : 28 < 2 ^ bits)
    (pin ptr : Word bits) : Array (SymInstr bits) :=
  symLiftCode pin ptr
    ((PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.query
      (bits := bits) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by omega)).code.map (toInstr15 rfl))

private def symLoadCallCode {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let one : SymWord bits := .lit ⟨1, Nat.lt_of_le_of_lt (by decide : 1 ≤ 28) wide⟩
  SymPhase.ofOps
    [.constant 1 one,
     .read 7 9, .add 9 9 1, .read 2 9, .add 9 9 1, .read 3 9, .add 9 9 1,
     .read 5 9, .add 9 9 1, .read 6 9, .add 9 9 1, .read 0 9, .add 9 9 1,
     .read 12 9, .add 9 9 1, .read 13 9, .add 9 9 1, .read 14 9]

private def symCallProgramCode {bits : Nat} (wide : 28 < 2 ^ bits)
    (pin ptr : Word bits) : Array (SymInstr bits) :=
  let prep := symLoadCallCode wide
  symJoin prep.code (symWeightedCode wide pin ptr) prep.haltPC prep.haltFits

private theorem symCallProgram_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (n : Nat) (S : RamWeightedSlices.Slot workCap)
    (room : RamWeightedWindow.retainedWords n ≤ S.words)
    (scratch : RamWeightedWindow.Scratch workCap) (pin ptr : Word bits) :
    (symCallProgramCode wide pin ptr).map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) S room scratch pin ptr := by
  unfold symCallProgramCode RamWeightedWindow.callProgram
  have hloadEval := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (ops := [
      .constant 1 (.lit ⟨1, Nat.lt_of_le_of_lt (by decide : 1 ≤ 28) wide⟩),
      .read 7 9, .add 9 9 1, .read 2 9, .add 9 9 1, .read 3 9, .add 9 9 1,
      .read 5 9, .add 9 9 1, .read 6 9, .add 9 9 1, .read 0 9, .add 9 9 1,
      .read 12 9, .add 9 9 1, .read 13 9, .add 9 9 1, .read 14 9])
  have hloadCode : (symLoadCallCode wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamWeightedWindow.loadCall (hi := hi) (hw := hw) (by omega)).code := hloadEval.1
  have hloadHalt : (symLoadCallCode wide).haltPC =
      (RamWeightedWindow.loadCall (hi := hi) (hw := hw) (by omega)).haltPC := hloadEval.2
  have hwin := symLiftCode_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd pin ptr
    ((PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.query
      (bits := bits) (inputCap := 0) (workCap := 0) (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by omega)).code.map (toInstr15 rfl))
    (read := RamWeightedWindow.retainedSlot S n room) (scratch := scratch.slot)
    (PaperB.StaticLookup.Reconstruction.UnionForest.RamMerge.WeightedQuery.query
      (bits := bits) (inputCap := (RamWeightedWindow.retainedSlot S n room).words) (workCap := scratch.slot.words)
      (hi := _) (hw := _) (by omega)).code
    (weightedQuery_map15 (by omega))
  change (symJoin (symLoadCallCode wide).code (symWeightedCode wide pin ptr) _ _).map _ =
    join (RamWeightedWindow.loadCall (hi := hi) (hw := hw) (by omega)).code
      (RamWeightedWindow.code (hi := hi) (hw := hw) (by omega) S room scratch pin ptr) _ _
  rw [symJoin_eval (hi := hi) (hw := hw)]
  exact join_congr hloadCode hwin hloadHalt

private def symLit {bits : Nat} (wide : 28 < 2 ^ bits) (k : Nat) (hk : k ≤ 28) : SymWord bits :=
  .lit ⟨k, Nat.lt_of_le_of_lt hk wide⟩

private def symSetupPhase {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let inputOps : List (SymOp bits) :=
    [.constant 10 (symLit wide 8 (by decide)), .read 10 10,
     .constant 1 (symLit wide 7 (by decide)), .read 1 1]
  let addressOps : List (SymOp bits) :=
    [.add 2 10 10, .add 3 2 2, .add 9 3 3, .add 14 9 3,
     .constant 12 (symLit wide 26 (by decide)), .add 14 14 12,
     .add 0 14 2, .constant 12 (symLit wide 1 (by decide)), .subtract 0 0 12,
     .add 2 9 10, .constant 12 (symLit wide 4 (by decide)), .add 2 2 12,
     .add 3 2 10, .constant 12 (symLit wide 14 (by decide)), .subtract 9 14 12, .add 1 1 9]
  let readOps : List (SymOp bits) :=
    [.read 13 1, .constant 10 (symLit wide 7 (by decide)), .subtract 13 13 10,
     .constant 10 (symLit wide 1 (by decide)), .add 1 1 10, .read 12 1,
     .constant 10 (symLit wide 6 (by decide)), .add 1 1 10, .read 9 1]
  (SymPhase.ofOps inputOps).link ((SymPhase.ofOps addressOps).link (SymPhase.ofOps readOps))

private def symPairKeyArgsSave {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    [.constant 10 (.boardOff 12 (by decide)), .store 10 6,
     .constant 10 (.boardOff 13 (by decide)), .store 10 7,
     .constant 10 (.boardOff 14 (by decide)), .store 10 11]

private def symPairLabels {bits : Nat} : SymPhase bits :=
  let ranks : List (SymOp bits) := [.add 1 4 6, .read 1 1, .add 10 4 7, .read 10 10]
  let chooseLater := SymPhase.branch (liftReg 1) (liftReg 10)
    (SymPhase.ofOps [.copy 10 7]).code (SymPhase.ofOps [.copy 10 6]).code
  let load : List (SymOp bits) := [.add 10 5 10, .read 10 10, .add 11 5 11, .read 11 11]
  (SymPhase.ofOps ranks).link (chooseLater.link (SymPhase.ofOps load))

private def symPairKeyArgsSaveLabel {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps [.constant 1 (.boardOff 15 (by decide)), .store 1 11]

private def symCandStash {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    [.constant 6 (.boardOff 0 (by decide)), .store 6 11,
     .constant 6 (.boardOff 1 (by decide)), .store 6 9,
     .constant 6 (.boardOff 2 (by decide)), .store 6 8]

private def symCandCommon {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.normalize (symLiftCode ⟨7, Nat.lt_of_le_of_lt (by decide : 7 ≤ 28) wide⟩
    ⟨20, Nat.lt_of_le_of_lt (by decide : 20 ≤ 28) wide⟩
    ((RamEulerLCA.queryPhase (bits := bits) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by omega)).code.map (toInstr15 rfl)))

private def symCandRestore {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    [.constant 6 (.boardOff 0 (by decide)), .read 3 6,
     .constant 6 (.boardOff 1 (by decide)), .read 13 6,
     .constant 6 (.boardOff 2 (by decide)), .read 8 6]

private def symCandChooseChild {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let depth := SymPhase.ofOps (bits := bits)
    [.add 14 0 0, .add 14 14 0, .add 14 8 14,
     .constant 7 (symLit wide 1 (by decide)), .add 14 14 7, .read 14 14, .add 14 14 7]
  let anc := SymPhase.normalize (symLiftCode ⟨7, Nat.lt_of_le_of_lt (by decide : 7 ≤ 28) wide⟩
    ⟨20, Nat.lt_of_le_of_lt (by decide : 20 ≤ 28) wide⟩
    ((RamLevelQuery.queryPhase (bits := bits) (inputCap := 0) (workCap := 0)
      (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by omega)).code.map (toInstr15 rfl)))
  let onChild := depth.link (anc.link (SymPhase.ofOps [.copy 0 3]))
  SymPhase.branch (liftReg 0) (liftReg 3) onChild.code (SymPhase.ofOps [.constant 0 (.lit 0)]).code

private def symCandidate {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.pipeline [symCandStash, symCandCommon wide, symCandRestore, symCandChooseChild wide]

private def symPairKeyArgsKeys {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.ofOps
    [.constant 1 (.boardOff 12 (by decide)), .read 2 1,
     .constant 1 (.boardOff 13 (by decide)), .read 3 1,
     .constant 1 (symLit wide 1 (by decide)), .add 2 2 1,
     .constant 8 (symLit wide 13 (by decide)),
     .read 4 8, .add 8 8 1, .read 5 8, .constant 8 (.lit 0)]

private def symPairKey {bits : Nat} : SymPhase bits :=
  let skip := SymPhase.ofOps (bits := bits) []
  let zero := SymPhase.ofOps (bits := bits) [.constant 0 (.lit 0)]
  let second (a b : Fin 15) := SymPhase.branch (liftReg b) (liftReg a) zero.code skip.code
  let retain (a b : Fin 15) := SymPhase.branch (liftReg a) (liftReg b) zero.code (second a b).code
  let loadOps : List (SymOp bits) := [.add 6 4 0, .read 6 6, .add 7 5 0, .read 7 7]
  let cmp := (SymPhase.ofOps loadOps).link ((retain 2 6).link (retain 3 7))
  SymPhase.branch (liftReg 8) (liftReg 0) cmp.code skip.code

private def symRecognize {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.pipeline
    [symPairKeyArgsSave,
     symPairLabels,
     symPairKeyArgsSaveLabel,
     symCandidate wide,
     symPairKeyArgsKeys wide,
     symPairKey]

private def symHitArgsSetup {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.ofOps
    [.constant 14 (.boardOff 23 (by decide)), .store 14 0, .copy 10 0,
     .constant 14 (.boardOff 15 (by decide)), .read 11 14,
     .constant 14 (.boardOff 12 (by decide)), .read 0 14,
     .constant 14 (.boardOff 13 (by decide)), .read 1 14,
     .constant 6 (symLit wide 1 (by decide)), .add 0 0 6, .add 1 1 6,
     .constant 14 (.boardOff 14 (by decide)), .read 2 14,
     .add 12 2 2, .add 12 12 2, .add 2 12 12,
     .constant 14 (symLit wide 13 (by decide)), .read 4 14,
     .constant 6 (symLit wide 2 (by decide)), .add 14 14 6, .read 7 14,
     .constant 6 (symLit wide 1 (by decide)), .add 14 14 6, .read 9 14,
     .add 14 14 6, .read 5 14, .add 14 14 6, .read 3 14,
     .add 14 14 6, .read 12 14, .add 2 12 2]

private def symHitArgsRecover {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps [.constant 4 (.boardOff 23 (by decide)), .read 4 4]

private def symTapeStore {bits : Nat} (k : Nat) (hk : k < 11) (r : Fin 15) : List (SymOp bits) :=
  [.constant 14 (.boardOff (12 + k) (by omega)), .store 14 r]

private def symTapeLoad {bits : Nat} (k : Nat) (hk : k < 11) (r : Fin 15) : List (SymOp bits) :=
  [.constant 14 (.boardOff (12 + k) (by omega)), .read r 14]

private def symTapeSave {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    (symTapeStore 0 (by decide) 10 ++ symTapeStore 1 (by decide) 11 ++
     symTapeStore 2 (by decide) 0 ++ symTapeStore 3 (by decide) 1 ++
     symTapeStore 4 (by decide) 2 ++ symTapeStore 5 (by decide) 3 ++
     symTapeStore 6 (by decide) 4 ++ symTapeStore 7 (by decide) 5)

private def symTapeSetup {bits : Nat} (side : Bool) (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.ofOps
    (symTapeLoad 0 (by decide) 10 ++
     [.add 10 10 10, .add 10 10 10, .constant 12 (symLit wide (if side then 2 else 1) (by cases side <;> decide)), .add 10 10 12] ++
     symTapeLoad 1 (by decide) 2 ++ symTapeLoad (if side then 3 else 2) (by cases side <;> decide) 3 ++
     symTapeLoad 6 (by decide) 4 ++ symTapeLoad 5 (by decide) 8 ++ symTapeLoad 7 (by decide) 9 ++
     symTapeLoad 4 (by decide) 13 ++ [.constant 5 (.lit 0)])

private def symTapeStashRight {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps (symTapeStore 8 (by decide) 9 ++ [.copy 0 8])

private def symTapeStashLeft {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    (symTapeStore 9 (by decide) 0 ++ symTapeStore 10 (by decide) 1 ++ symTapeLoad 8 (by decide) 0)

private def symTapeFinish {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    ([.copy 2 0, .copy 3 1] ++ symTapeLoad 9 (by decide) 0 ++ symTapeLoad 10 (by decide) 1)

private def symDropStart {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.ofOps
    [.constant 4 (.boardOff 0 (by decide)), .constant 1 (symLit wide 1 (by decide)),
     .store 4 10, .add 4 4 1, .store 4 11, .add 4 4 1,
     .store 4 9, .add 4 4 1, .store 4 7, .add 4 4 1,
     .add 2 10 10, .add 2 2 10, .add 2 2 7, .add 2 2 1, .read 2 2, .store 4 2]

private def symDropThreshold {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let pin : Word bits := ⟨4, Nat.lt_of_le_of_lt (by decide : 4 ≤ 28) wide⟩
  let ptr : Word bits := ⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩
  let query := SymPhase.normalize (symCallProgramCode wide pin ptr)
  let clear := SymPhase.ofOps (bits := bits) [.constant 0 (.lit 0)]
  let readCut := SymPhase.ofOps (bits := bits) [.constant 8 (.boardOff 4 (by decide)), .read 8 8]
  let compareCut := readCut.link (SymPhase.branch (liftReg 8) (liftReg 1) clear.code #[.fixed .halt])
  SymPhase.branch (liftReg 10) (liftReg 11) (query.link compareCut).code clear.code

private def symDropSaveMain {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.ofOps
    [.constant 4 (.boardOff 0 (by decide)), .constant 1 (symLit wide 5 (by decide)), .add 4 4 1, .store 4 0,
     .constant 1 (symLit wide 1 (by decide)), .add 4 4 1, .constant 8 (.lit 0), .store 4 8]

private def symDropSetupLeft {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.ofOps
    [.constant 4 (.boardOff 0 (by decide)), .read 10 4, .constant 1 (symLit wide 2 (by decide)), .add 4 4 1,
     .read 9 4, .constant 1 (symLit wide 1 (by decide)), .add 4 4 1, .read 7 4,
     .add 2 0 0, .add 2 2 0, .add 2 7 2, .read 11 2]

private def symDropSetupRight {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.ofOps
    [.constant 4 (.boardOff 0 (by decide)), .constant 1 (symLit wide 1 (by decide)), .add 4 4 1, .read 11 4,
     .add 4 4 1, .read 9 4, .constant 4 (.boardOff 0 (by decide)), .constant 1 (symLit wide 5 (by decide)), .add 4 4 1,
     .read 10 4, .constant 1 (symLit wide 1 (by decide)), .add 4 4 1, .store 4 0]

private def symDropController {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let call := symDropThreshold wide
  let residual := SymPhase.seedPipeline [symDropSetupLeft wide, call, symDropSetupRight wide, call]
  let resBranch := SymPhase.branch (liftReg 8) (liftReg 0) residual.code #[.fixed .halt]
  SymPhase.seedPipeline [symDropStart wide, call, symDropSaveMain wide, resBranch]

private def symDropPrepare {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.ofOps
    [.constant 1 (.boardOff 0 (by decide)), .read 11 1,
     .constant 10 (symLit wide 4 (by decide)), .add 10 10 1, .read 3 10,
     .constant 10 .dropKeys, .constant 14 (symLit wide 1 (by decide)), .read 4 10,
     .add 10 10 14, .read 5 10, .add 10 10 14, .read 6 10, .add 10 10 14, .read 7 10,
     .add 11 6 11, .read 2 11, .add 2 2 14,
     .constant 10 (symLit wide 5 (by decide)), .add 1 1 10, .constant 8 (.lit 0), .constant 9 (.lit 0)]

private def symApplyEdge {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let readEdge := SymPhase.ofOps (bits := bits)
    [.add 10 0 0, .add 10 10 0, .add 10 10 4, .read 10 10,
     .add 11 5 10, .read 11 11, .add 10 6 10, .read 10 10,
     .constant 14 (symLit wide 1 (by decide)), .add 10 10 14,
     .add 14 0 0, .add 14 14 14, .add 13 14 0, .add 13 7 13,
     .constant 12 (symLit wide 2 (by decide)), .add 13 13 12, .read 12 13,
     .constant 14 (symLit wide 1 (by decide)), .add 13 13 14, .read 13 13,
     .add 14 0 0, .add 14 14 14, .constant 0 (symLit wide 3 (by decide)), .add 14 14 0]
  let applySlot (key depth : Fin 15) : SymPhase bits :=
    let chooseSide := SymPhase.branch (liftReg key) (liftReg 2)
      (SymPhase.ofOps [.copy 8 14]).code (SymPhase.ofOps [.copy 9 14]).code
    SymPhase.branch (liftReg 3) (liftReg depth) #[.fixed .halt] chooseSide.code
  let bump := SymPhase.ofOps (bits := bits) [.constant 0 (symLit wide 1 (by decide)), .add 14 14 0]
  SymPhase.seedPipeline [readEdge, applySlot 11 12, bump, applySlot 10 13]

private def symDropCollect {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let edge := (SymPhase.ofOps (bits := bits) [.constant 14 (.lit 0)]).link
    (SymPhase.branch (liftReg 14) (liftReg 0) (symApplyEdge wide).code #[.fixed .halt])
  let adv := SymPhase.ofOps (bits := bits) [.read 0 1, .constant 14 (symLit wide 1 (by decide)), .add 1 1 14]
  SymPhase.seedPipeline [symDropPrepare wide, edge, adv, edge, adv, edge]

private def symDecodeDrops {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  (symDropController wide).link (symDropCollect wide)

private def symOccStore {bits : Nat} (k : Nat) (hk : k < 8) (r : Fin 15) : List (SymOp bits) :=
  [.constant 14 (.boardOff k (by omega)), .store 14 r]

private def symOccLoad {bits : Nat} (k : Nat) (hk : k < 8) (r : Fin 15) : List (SymOp bits) :=
  [.constant 14 (.boardOff k (by omega)), .read r 14]

private def symOccSave {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    (symOccStore 0 (by decide) 10 ++ symOccStore 1 (by decide) 11 ++ symOccStore 2 (by decide) 2 ++
     symOccStore 3 (by decide) 12 ++ symOccStore 4 (by decide) 8 ++ symOccStore 6 (by decide) 9)

private def symOccSetupUpper {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    (symOccStore 5 (by decide) 1 ++ symOccLoad 0 (by decide) 10 ++ symOccLoad 1 (by decide) 11 ++
     symOccLoad 4 (by decide) 8 ++ symOccLoad 6 (by decide) 9)

private def symOccFinish {bits : Nat} : SymPhase bits :=
  SymPhase.ofOps
    (symOccLoad 5 (by decide) 0 ++ symOccLoad 2 (by decide) 2 ++ symOccLoad 3 (by decide) 3 ++
     [.constant 4 (.lit 0)])

private def symExtrema {bits : Nat} (upper : Bool) (wide : 28 < 2 ^ bits)
    (pinNat : Nat) (hpin : pinNat ≤ 28) : SymPhase bits :=
  let pin : Word bits := ⟨pinNat, Nat.lt_of_le_of_lt hpin wide⟩
  let ptr : Word bits := ⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩
  let empty := SymPhase.ofOps (bits := bits) [if upper then .constant 1 (.lit 0) else .copy 1 8]
  SymPhase.branch (liftReg 10) (liftReg 11) (symCallProgramCode wide pin ptr) empty.code

private def symOccBase {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let one := symLit wide 1 (by decide)
  let loads : List (SymOp bits) :=
    [.constant 8 one, .subtract 5 3 8, .add 6 5 5, .add 6 6 5, .add 6 2 6,
     .read 5 6, .add 6 6 8, .read 7 6, .add 6 6 8, .read 8 6]
  let noOp := SymPhase.ofOps (bits := bits) []
  let copy (dst src : Fin 15) := SymPhase.ofOps (bits := bits) [.copy dst src]
  let minimum := SymPhase.branch (liftReg 7) (liftReg 0) (copy 0 7).code noOp.code
  let maximum := SymPhase.branch (liftReg 1) (liftReg 8) (copy 1 8).code noOp.code
  let joinSpan := minimum.link maximum
  let present := (SymPhase.ofOps loads).link (SymPhase.branch (liftReg 4) (liftReg 5) joinSpan.code noOp.code)
  SymPhase.branch (liftReg 4) (liftReg 3) present.code noOp.code

private def symOccurrenceRead {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.seedPipeline
    [symOccSave, symExtrema false wide 5 (by decide), symOccSetupUpper,
     symExtrema true wide 6 (by decide), symOccFinish, symOccBase wide]

private def symReadNative {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  let dropped : List (SymOp bits) := [.copy 11 0, .constant 12 (.lit 0)]
  let readFirst : List (SymOp bits) := [.add 6 4 2, .read 6 6]
  let terminal (w : Nat) (hw : w ≤ 28) : List (SymOp bits) :=
    [.add 11 2 2, .add 11 11 11, .constant 12 (symLit wide w hw), .add 11 11 12]
  let retained := (SymPhase.ofOps readFirst).link
    (SymPhase.branch (liftReg 6) (liftReg 3)
      (SymPhase.ofOps (terminal 2 (by decide))).code
      (SymPhase.ofOps (terminal 1 (by decide))).code)
  let targetSel := SymPhase.branch (liftReg 5) (liftReg 0) (SymPhase.ofOps dropped).code retained.code
  targetSel.link ((SymPhase.ofOps [.copy 2 13]).link (symOccurrenceRead wide))

private def symPairIntervals {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.pipeline
    [symTapeSave, symDecodeDrops wide, symTapeStashRight, symTapeSetup false wide,
     symReadNative wide, symTapeStashLeft, symTapeSetup true wide, symReadNative wide,
     symTapeFinish]

private def symHit {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  (symHitArgsSetup wide).link ((symPairIntervals wide).link symHitArgsRecover)

private def symSelectHit {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  SymPhase.branch (liftReg 5) (liftReg 0) (symHit wide).code (SymPhase.ofOps [.constant 4 (.lit 0)]).code

def symLookupPhase {bits : Nat} (wide : 28 < 2 ^ bits) : SymPhase bits :=
  (symSetupPhase wide).link
    (SymPhase.pipeline
      [symRecognize wide, SymPhase.ofOps [.constant 5 (.lit 0)], symSelectHit wide])

private theorem op_const_eq {bits a b : Nat} {ha : a < 2 ^ bits} {hb : b < 2 ^ bits}
    (r : Fin 15) (h : a = b) :
    (Op.constant r ⟨a, ha⟩ : Op bits) = Op.constant r ⟨b, hb⟩ :=
  congrArg (Op.constant r) (Fin.ext h)

private theorem symSetupPhase_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (P : RamPairQuerySetup.Pointers bits)
    (hcnt : P.count.val = 8) (htree : P.tree.val = 7) :
    (symSetupPhase wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairQuerySetup.phase (hi := hi) (hw := hw) wide P).code ∧
    (symSetupPhase wide).haltPC =
      (RamPairQuerySetup.phase (hi := hi) (hw := hw) wide P).haltPC := by
  have hP : P = ⟨⟨8, Nat.lt_of_le_of_lt (by decide : 8 ≤ 28) wide⟩,
      ⟨7, Nat.lt_of_le_of_lt (by decide : 7 ≤ 28) wide⟩⟩ := by
    cases P; congr 1 <;> exact Fin.ext ‹_›
  rw [hP]
  have h1 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 10 (symLit wide 8 (by decide)), .read 10 10,
      .constant 1 (symLit wide 7 (by decide)), .read 1 1]
  have h2 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.add 2 10 10, .add 3 2 2, .add 9 3 3, .add 14 9 3,
      .constant 12 (symLit wide 26 (by decide)), .add 14 14 12,
      .add 0 14 2, .constant 12 (symLit wide 1 (by decide)), .subtract 0 0 12,
      .add 2 9 10, .constant 12 (symLit wide 4 (by decide)), .add 2 2 12,
      .add 3 2 10, .constant 12 (symLit wide 14 (by decide)), .subtract 9 14 12, .add 1 1 9]
  have h3 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.read 13 1, .constant 10 (symLit wide 7 (by decide)), .subtract 13 13 10,
      .constant 10 (symLit wide 1 (by decide)), .add 1 1 10, .read 12 1,
      .constant 10 (symLit wide 6 (by decide)), .add 1 1 10, .read 9 1]
  exact symLink_eval boardBase dropKeys hb hd _ _ _ _ h1.1
    (symLink_eval boardBase dropKeys hb hd _ _ _ _ h2.1 h3.1 h2.2 h3.2).1
    h1.2 (symLink_eval boardBase dropKeys hb hd _ _ _ _ h2.1 h3.1 h2.2 h3.2).2

private theorem symPairLabels_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) :
    (symPairLabels (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairLabels.phase (bits := bits) (hi := hi) (hw := hw)).code ∧
    (symPairLabels (bits := bits)).haltPC =
      (RamPairLabels.phase (bits := bits) (hi := hi) (hw := hw)).haltPC := by
  have hr := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.add 1 4 6, .read 1 1, .add 10 4 7, .read 10 10]
  have hcT := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 10 7]
  have hcF := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 10 6]
  have hbr := symBranch_eval boardBase dropKeys hb hd (liftReg 1) (liftReg 10) _ _ _ _ hcT.1 hcF.1
  have hl := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.add 10 5 10, .read 10 10, .add 11 5 11, .read 11 11]
  exact symLink_eval boardBase dropKeys hb hd _ _ _ _ hr.1
    (symLink_eval boardBase dropKeys hb hd _ _ _ _ hbr.1 hl.1 hbr.2 hl.2).1
    hr.2 (symLink_eval boardBase dropKeys hb hd _ _ _ _ hbr.1 hl.1 hbr.2 hl.2).2

private theorem symEval_halt_singleton {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) :
    (#[SymInstr.fixed (.halt : Instr bits 16)]).map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (#[.halt] : Program (outerLayout bits inputCap workCap hi hw)) := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have h0 : i = 0 := by simp at hi1; omega
    subst h0
    rw [Array.getElem_map]
    exact symEval_fixed_halt boardBase dropKeys hb hd

private theorem symCandidate_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (word : workCap < 2 ^ bits)
    (L : RamPairCandidate.Layout bits workCap)
    (hB : L.board.base.val = boardBase) (hPin : L.pin.val = 7) (hPtr : L.ptr.val = 20) :
    (symCandidate wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairCandidate.phase (hi := hi) (hw := hw) L (by omega) word).code ∧
    (symCandidate wide).haltPC =
      (RamPairCandidate.phase (hi := hi) (hw := hw) L (by omega) word).haltPC := by
  have hPinW : L.pin = ⟨7, Nat.lt_of_le_of_lt (by decide : 7 ≤ 28) wide⟩ := Fin.ext hPin
  have hPtrW : L.ptr = ⟨20, Nat.lt_of_le_of_lt (by decide : 20 ≤ 28) wide⟩ := Fin.ext hPtr
  have hStash := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 6 (.boardOff 0 (by decide)), .store 6 11,
      .constant 6 (.boardOff 1 (by decide)), .store 6 9,
      .constant 6 (.boardOff 2 (by decide)), .store 6 8]
  have hStashRaw : (RamPairCandidateArgs.stash (hi := hi) (hw := hw) L.board word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 6 ⟨L.board.base.val, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 6 11,
         .constant 6 ⟨L.board.base.val + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 6 9,
         .constant 6 ⟨L.board.base.val + 2, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 6 8]).code := rfl
  have hBaseW : (⟨boardBase, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 24) boardBase) hb⟩ : Word bits) =
      L.board.base := Fin.ext hB.symm
  have hStashEq : (symCandStash (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairCandidateArgs.stash (hi := hi) (hw := hw) L.board word).code := by
    dsimp only [symCandStash]; rw [hStash.1, hStashRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, hBaseW, hB]
  have hCommonEval := symLiftCode_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    ⟨7, Nat.lt_of_le_of_lt (by decide : 7 ≤ 28) wide⟩ ⟨20, Nat.lt_of_le_of_lt (by decide : 20 ≤ 28) wide⟩ _
    (read := L.window) (scratch := L.board.scratch.slot)
    (RamEulerLCA.queryPhase (hi := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).inputFits)
      (hw := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).workFits) (by omega)).code
    (eulerQuery_map15 (by omega)).1
  have hCommonRawCode : (RamPairStaticWindow.common (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).code =
      (Compare.normalize (RamReadWindow.code (hi := hi) (hw := hw) L.pin L.ptr
        (RamEulerLCA.queryPhase (hi := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).inputFits)
          (hw := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).workFits) (by omega)).code)).code := rfl
  have hCommonRawHalt : (RamPairStaticWindow.common (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).haltPC =
      (Compare.normalize (RamReadWindow.code (hi := hi) (hw := hw) L.pin L.ptr
        (RamEulerLCA.queryPhase (hi := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).inputFits)
          (hw := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).workFits) (by omega)).code)).haltPC := rfl
  have hCommonNorm := symNormalize_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd _
    (RamReadWindow.code (hi := hi) (hw := hw) L.pin L.ptr
      (RamEulerLCA.queryPhase (hi := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).inputFits)
        (hw := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).workFits) (by omega)).code)
    (by rw [hPinW, hPtrW]; exact hCommonEval)
  have hCommon : (symCandCommon wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairStaticWindow.common (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).code ∧
      (symCandCommon wide).haltPC =
        (RamPairStaticWindow.common (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).haltPC :=
    ⟨by rw [hCommonRawCode]; exact hCommonNorm.1, by rw [hCommonRawHalt]; exact hCommonNorm.2⟩
  have hRestore := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 6 (.boardOff 0 (by decide)), .read 3 6,
      .constant 6 (.boardOff 1 (by decide)), .read 13 6,
      .constant 6 (.boardOff 2 (by decide)), .read 8 6]
  have hRestoreRaw : (RamPairCandidateArgs.restore (hi := hi) (hw := hw) L.board word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 6 ⟨L.board.base.val, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 3 6,
         .constant 6 ⟨L.board.base.val + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 13 6,
         .constant 6 ⟨L.board.base.val + 2, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 8 6]).code := rfl
  have hRestoreEq : (symCandRestore (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairCandidateArgs.restore (hi := hi) (hw := hw) L.board word).code := by
    dsimp only [symCandRestore]; rw [hRestore.1, hRestoreRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, hBaseW, hB]
  have hDepth := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.add 14 0 0, .add 14 14 0, .add 14 8 14,
      .constant 7 (symLit wide 1 (by decide)), .add 14 14 7, .read 14 14, .add 14 14 7]
  have hDepthRaw : (RamPairCandidateArgs.depth (hi := hi) (hw := hw) (by omega)).code =
      (opsPhase (hi := hi) (hw := hw)
        [.add 14 0 0, .add 14 14 0, .add 14 8 14, .constant 7 ⟨1, by omega⟩,
         .add 14 14 7, .read 14 14, .add 14 14 7]).code := rfl
  have hDepthEq : (SymPhase.ofOps (bits := bits)
      [.add 14 0 0, .add 14 14 0, .add 14 8 14,
       .constant 7 (symLit wide 1 (by decide)), .add 14 14 7, .read 14 14, .add 14 14 7]).code.map
        (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairCandidateArgs.depth (hi := hi) (hw := hw) (by omega)).code := by
    rw [hDepth.1, hDepthRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, symLit]
  have hAncEval := symLiftCode_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    ⟨7, Nat.lt_of_le_of_lt (by decide : 7 ≤ 28) wide⟩ ⟨20, Nat.lt_of_le_of_lt (by decide : 20 ≤ 28) wide⟩ _
    (read := L.window) (scratch := L.board.scratch.slot)
    (RamLevelQuery.queryPhase (hi := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).inputFits)
      (hw := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).workFits) (by omega)).code
    (levelQuery_map15 (by omega)).1
  have hAncRawCode : (RamPairStaticWindow.ancestor (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).code =
      (Compare.normalize (RamReadWindow.code (hi := hi) (hw := hw) L.pin L.ptr
        (RamLevelQuery.queryPhase (hi := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).inputFits)
          (hw := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).workFits) (by omega)).code)).code := rfl
  have hAncRawHalt : (RamPairStaticWindow.ancestor (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).haltPC =
      (Compare.normalize (RamReadWindow.code (hi := hi) (hw := hw) L.pin L.ptr
        (RamLevelQuery.queryPhase (hi := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).inputFits)
          (hw := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).workFits) (by omega)).code)).haltPC := rfl
  have hAncNorm := symNormalize_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd _
    (RamReadWindow.code (hi := hi) (hw := hw) L.pin L.ptr
      (RamLevelQuery.queryPhase (hi := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).inputFits)
        (hw := (RamReadWindow.localLayout L.window L.board.scratch.slot hw).workFits) (by omega)).code)
    (by rw [hPinW, hPtrW]; exact hAncEval)
  have hAnc : (symCandChooseChild wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) = _ ∧ True :=
    ⟨rfl, trivial⟩
  have hAncPair :
      (SymPhase.normalize (symLiftCode ⟨7, Nat.lt_of_le_of_lt (by decide : 7 ≤ 28) wide⟩
        ⟨20, Nat.lt_of_le_of_lt (by decide : 20 ≤ 28) wide⟩
        ((RamLevelQuery.queryPhase (bits := bits) (inputCap := 0) (workCap := 0)
          (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by omega)).code.map (toInstr15 rfl)))).code.map
        (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
        (RamPairStaticWindow.ancestor (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).code ∧
      (SymPhase.normalize (symLiftCode ⟨7, Nat.lt_of_le_of_lt (by decide : 7 ≤ 28) wide⟩
        ⟨20, Nat.lt_of_le_of_lt (by decide : 20 ≤ 28) wide⟩
        ((RamLevelQuery.queryPhase (bits := bits) (inputCap := 0) (workCap := 0)
          (hi := Nat.zero_le _) (hw := Nat.zero_le _) (by omega)).code.map (toInstr15 rfl)))).haltPC =
        (RamPairStaticWindow.ancestor (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).haltPC :=
    ⟨by rw [hAncRawCode]; exact hAncNorm.1, by rw [hAncRawHalt]; exact hAncNorm.2⟩
  clear hAnc
  have hCopy := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 0 3]
  have hOnChild := symLink_eval boardBase dropKeys hb hd _ _ _ _ hDepthEq
    (symLink_eval boardBase dropKeys hb hd _ _ _ _ hAncPair.1 hCopy.1 hAncPair.2 hCopy.2).1
    hDepth.2 (symLink_eval boardBase dropKeys hb hd _ _ _ _ hAncPair.1 hCopy.1 hAncPair.2 hCopy.2).2
  have hZero := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.constant 0 (.lit 0)]
  have hChoose := symBranch_eval boardBase dropKeys hb hd (liftReg 0) (liftReg 3) _ _ _ _ hOnChild.1 hZero.1
  have hPipe : (SymPhase.pipeline [symCandStash, symCandCommon wide, symCandRestore, symCandChooseChild wide]).code.map
      (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairCandidate.phase (hi := hi) (hw := hw) L (by omega) word).code := by
    have hTarget : (RamPairCandidate.phase (hi := hi) (hw := hw) L (by omega) word).code =
        pipeline [RamPairCandidateArgs.stash (hi := hi) (hw := hw) L.board word,
          RamPairStaticWindow.common (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr,
          RamPairCandidateArgs.restore (hi := hi) (hw := hw) L.board word,
          Compare.branch (liftReg 0) (liftReg 3)
            ((RamPairCandidateArgs.depth (hi := hi) (hw := hw) (by omega)).link
              ((RamPairStaticWindow.ancestor (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).link
                (opsPhase [.copy 0 3]))).code
            (opsPhase [.constant 0 0]).code] := rfl
    rw [hTarget]
    apply symPipeline_eval
    exact .cons hStashEq hStash.2 (.cons hCommon.1 hCommon.2 (.cons hRestoreEq hRestore.2 (.cons hChoose.1 hChoose.2 .nil)))
  refine ⟨hPipe, ?_⟩
  have s1 : (symCandStash (bits := bits)).code.size = (RamPairCandidateArgs.stash (hi := hi) (hw := hw) L.board word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hStashEq
  have s2 : (symCandCommon (bits := bits) wide).code.size =
      (RamPairStaticWindow.common (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).code.size := by
    simpa [Array.size_map] using congrArg Array.size hCommon.1
  have s3 : (symCandRestore (bits := bits)).code.size = (RamPairCandidateArgs.restore (hi := hi) (hw := hw) L.board word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hRestoreEq
  have s4 : (symCandChooseChild (bits := bits) wide).code.size =
      (Compare.branch (liftReg 0) (liftReg 3)
        ((RamPairCandidateArgs.depth (hi := hi) (hw := hw) (by omega)).link
          ((RamPairStaticWindow.ancestor (hi := hi) (hw := hw) (by omega) L.window L.board.scratch L.pin L.ptr).link
            (opsPhase [.copy 0 3]))).code
        (opsPhase [.constant 0 0]).code).code.size := by
    dsimp only [symCandChooseChild]
    simpa [Array.size_map, SymOp.eval, SymWord.eval] using congrArg Array.size hChoose.1
  dsimp only [symCandidate, SymPhase.pipeline, SymPhase.link]
  rw [s1, s2, s3, s4]
  rfl

private theorem symPairKey_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits) :
    (symPairKey (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairKey.phase (bits := bits) (hi := hi) (hw := hw)).code ∧
    (symPairKey (bits := bits)).haltPC =
      (RamPairKey.phase (bits := bits) (hi := hi) (hw := hw)).haltPC := by
  have hSkip := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) []
  have hZero := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.constant 0 (.lit 0)]
  have hSec2 := symBranch_eval boardBase dropKeys hb hd (liftReg 6) (liftReg 2) _ _ _ _ hZero.1 hSkip.1
  have hRet2 := symBranch_eval boardBase dropKeys hb hd (liftReg 2) (liftReg 6) _ _ _ _ hZero.1 hSec2.1
  have hSec3 := symBranch_eval boardBase dropKeys hb hd (liftReg 7) (liftReg 3) _ _ _ _ hZero.1 hSkip.1
  have hRet3 := symBranch_eval boardBase dropKeys hb hd (liftReg 3) (liftReg 7) _ _ _ _ hZero.1 hSec3.1
  have hLoad := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.add 6 4 0, .read 6 6, .add 7 5 0, .read 7 7]
  have hCmp := symLink_eval boardBase dropKeys hb hd _ _ _ _ hLoad.1
    (symLink_eval boardBase dropKeys hb hd _ _ _ _ hRet2.1 hRet3.1 hRet2.2 hRet3.2).1
    hLoad.2 (symLink_eval boardBase dropKeys hb hd _ _ _ _ hRet2.1 hRet3.1 hRet2.2 hRet3.2).2
  exact symBranch_eval boardBase dropKeys hb hd (liftReg 8) (liftReg 0) _ _ _ _ hCmp.1 hSkip.1

private theorem symRecognize_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (word : workCap < 2 ^ bits)
    (L : RamPairRecognize.Layout bits workCap)
    (hB : L.search.board.base.val = boardBase)
    (hT : L.tape.start = boardBase + 12)
    (hPin : L.search.pin.val = 7) (hPtr : L.search.ptr.val = 20) (hDesc : L.descriptor.val = 13) :
    (symRecognize wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairRecognize.phase (hi := hi) (hw := hw) L (by omega) word).code ∧
    (symRecognize wide).haltPC =
      (RamPairRecognize.phase (hi := hi) (hw := hw) L (by omega) word).haltPC := by
  have hSave := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 10 (.boardOff 12 (by decide)), .store 10 6,
      .constant 10 (.boardOff 13 (by decide)), .store 10 7,
      .constant 10 (.boardOff 14 (by decide)), .store 10 11]
  have hSaveRaw : (RamPairKeyArgs.save (hi := hi) (hw := hw) L.tape word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 10 ⟨L.tape.start + 0, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 10 6,
         .constant 10 ⟨L.tape.start + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 10 7,
         .constant 10 ⟨L.tape.start + 2, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 10 11]).code := rfl
  have hSaveEq : (symPairKeyArgsSave (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairKeyArgs.save (hi := hi) (hw := hw) L.tape word).code := by
    dsimp only [symPairKeyArgsSave]; rw [hSave.1, hSaveRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, hT]
  have hSaveLabel := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 1 (.boardOff 15 (by decide)), .store 1 11]
  have hSaveLabelRaw : (RamPairKeyArgs.saveLabel (hi := hi) (hw := hw) L.tape word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 1 ⟨L.tape.start + 3, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 1 11]).code := rfl
  have hSaveLabelEq : (symPairKeyArgsSaveLabel (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairKeyArgs.saveLabel (hi := hi) (hw := hw) L.tape word).code := by
    dsimp only [symPairKeyArgsSaveLabel]; rw [hSaveLabel.1, hSaveLabelRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, hT]
  have hKeys := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 1 (.boardOff 12 (by decide)), .read 2 1,
      .constant 1 (.boardOff 13 (by decide)), .read 3 1,
      .constant 1 (symLit wide 1 (by decide)), .add 2 2 1,
      .constant 8 (symLit wide 13 (by decide)),
      .read 4 8, .add 8 8 1, .read 5 8, .constant 8 (.lit 0)]
  have hKeysRaw : (RamPairKeyArgs.keys (hi := hi) (hw := hw) (by omega) L.tape word L.descriptor).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 1 ⟨L.tape.start + 0, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 2 1,
         .constant 1 ⟨L.tape.start + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 3 1,
         .constant 1 ⟨1, by omega⟩, .add 2 2 1, .constant 8 L.descriptor,
         .read 4 8, .add 8 8 1, .read 5 8, .constant 8 0]).code := rfl
  have hKeysEq : (symPairKeyArgsKeys (bits := bits) wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairKeyArgs.keys (hi := hi) (hw := hw) (by omega) L.tape word L.descriptor).code := by
    have hDescW : (⟨13, Nat.lt_of_le_of_lt (by decide : 13 ≤ 28) wide⟩ : Word bits) = L.descriptor := Fin.ext hDesc.symm
    dsimp only [symPairKeyArgsKeys]; rw [hKeys.1, hKeysRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, symLit, hT, hDescW]
  have hLabels := symPairLabels_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
  have hCand := symCandidate_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide word L.search hB hPin hPtr
  have hKey := symPairKey_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
  have hPipe : (symRecognize wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairRecognize.phase (hi := hi) (hw := hw) L (by omega) word).code := by
    have hTarget : (RamPairRecognize.phase (hi := hi) (hw := hw) L (by omega) word).code =
        pipeline [RamPairKeyArgs.save (hi := hi) (hw := hw) L.tape word,
          RamPairLabels.phase,
          RamPairKeyArgs.saveLabel (hi := hi) (hw := hw) L.tape word,
          RamPairCandidate.phase (hi := hi) (hw := hw) L.search (by omega) word,
          RamPairKeyArgs.keys (hi := hi) (hw := hw) (by omega) L.tape word L.descriptor,
          RamPairKey.phase] := rfl
    rw [hTarget]
    apply symPipeline_eval
    exact .cons hSaveEq hSave.2 (.cons hLabels.1 hLabels.2 (.cons hSaveLabelEq hSaveLabel.2
      (.cons hCand.1 hCand.2 (.cons hKeysEq hKeys.2 (.cons hKey.1 hKey.2 .nil)))))
  refine ⟨hPipe, ?_⟩
  have s1 : (symPairKeyArgsSave (bits := bits)).code.size = (RamPairKeyArgs.save (hi := hi) (hw := hw) L.tape word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hSaveEq
  have s2 : (symPairLabels (bits := bits)).code.size = (RamPairLabels.phase (hi := hi) (hw := hw)).code.size := by
    simpa [Array.size_map] using congrArg Array.size hLabels.1
  have s3 : (symPairKeyArgsSaveLabel (bits := bits)).code.size = (RamPairKeyArgs.saveLabel (hi := hi) (hw := hw) L.tape word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hSaveLabelEq
  have s4 : (symCandidate (bits := bits) wide).code.size =
      (RamPairCandidate.phase (hi := hi) (hw := hw) L.search (by omega) word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hCand.1
  have s5 : (symPairKeyArgsKeys (bits := bits) wide).code.size =
      (RamPairKeyArgs.keys (hi := hi) (hw := hw) (by omega) L.tape word L.descriptor).code.size := by
    simpa [Array.size_map] using congrArg Array.size hKeysEq
  have s6 : (symPairKey (bits := bits)).code.size = (RamPairKey.phase (bits := bits) (hi := hi) (hw := hw)).code.size := by
    simpa [Array.size_map] using congrArg Array.size hKey.1
  dsimp only [symRecognize, SymPhase.pipeline, SymPhase.link]
  rw [s1, s2, s3, s4, s5, s6]
  rfl

private theorem symDropThreshold_eval {bits inputCap workCap n : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits)
    (S : RamWeightedSlices.Slot workCap) (room : RamWeightedWindow.retainedWords n ≤ S.words)
    (scratch : RamWeightedWindow.Scratch workCap) (pin ptr cut : Word bits)
    (hPin : pin.val = 4) (hPtr : ptr.val = 21) (hCut : cut.val = boardBase + 4) :
    (symDropThreshold wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDropThreshold.phase (hi := hi) (hw := hw) (by omega) S room scratch pin ptr cut).code ∧
    (symDropThreshold wide).haltPC =
      (RamDropThreshold.phase (hi := hi) (hw := hw) (by omega) S room scratch pin ptr cut).haltPC := by
  have hPinW : (⟨4, Nat.lt_of_le_of_lt (by decide : 4 ≤ 28) wide⟩ : Word bits) = pin := Fin.ext hPin.symm
  have hPtrW : (⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩ : Word bits) = ptr := Fin.ext hPtr.symm
  have hCutW : (⟨boardBase + 4, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 24) boardBase) hb⟩ : Word bits) = cut :=
    Fin.ext hCut.symm
  have hCallRaw := symCallProgram_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide n S room scratch
    ⟨4, Nat.lt_of_le_of_lt (by decide : 4 ≤ 28) wide⟩ ⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩
  have hCall :
      (symCallProgramCode wide ⟨4, Nat.lt_of_le_of_lt (by decide : 4 ≤ 28) wide⟩
          ⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩).map
        (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) S room scratch pin ptr :=
    hCallRaw.trans (by rw [hPinW, hPtrW])
  have hNorm := symNormalize_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd _
    (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) S room scratch pin ptr) hCall
  have hClear := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.constant 0 (.lit 0)]
  have hReadCut := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 8 (.boardOff 4 (by decide)), .read 8 8]
  have hReadCutEq :
      (SymPhase.ofOps (bits := bits) [.constant 8 (.boardOff 4 (by decide)), .read 8 8]).code.map
          (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
        (opsPhase (hi := hi) (hw := hw) [.constant 8 cut, .read 8 8]).code := by
    rw [hReadCut.1]; congr 1; simp [SymOp.eval, SymWord.eval, hCutW]
  have hSkip := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) []
  have hSkipCode := symEval_halt_singleton (hi := hi) (hw := hw) boardBase dropKeys hb hd
  have hCutBr := symBranch_eval boardBase dropKeys hb hd (liftReg 8) (liftReg 1) _ _ _ _ hClear.1 hSkipCode
  have hCmpCut := symLink_eval boardBase dropKeys hb hd _ _ _ _ hReadCutEq hCutBr.1 hReadCut.2 hCutBr.2
  have hBody := symLink_eval boardBase dropKeys hb hd _ _ _ _ hNorm.1 hCmpCut.1 hNorm.2 hCmpCut.2
  have hBr := symBranch_eval boardBase dropKeys hb hd (liftReg 10) (liftReg 11) _ _ _ _ hBody.1 hClear.1
  have hBrCode :
      (symDropThreshold wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
        (Compare.branch (liftReg 10) (liftReg 11)
          ((Compare.normalize (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) S room scratch pin ptr)).link
            ((opsPhase (hi := hi) (hw := hw) [.constant 8 cut, .read 8 8]).link
              (Compare.branch (liftReg 8) (liftReg 1)
                (opsPhase (hi := hi) (hw := hw) [.constant 0 0]).code #[.halt]))).code
          (opsPhase (hi := hi) (hw := hw) [.constant 0 0]).code).code := by
    dsimp only [symDropThreshold]
    simpa [SymOp.eval, SymWord.eval] using hBr.1
  have hBrHalt :
      (symDropThreshold wide).haltPC =
        (Compare.branch (liftReg 10) (liftReg 11)
          ((Compare.normalize (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) S room scratch pin ptr)).link
            ((opsPhase (hi := hi) (hw := hw) [.constant 8 cut, .read 8 8]).link
              (Compare.branch (liftReg 8) (liftReg 1)
                (opsPhase (hi := hi) (hw := hw) [.constant 0 0]).code #[.halt]))).code
          (opsPhase (hi := hi) (hw := hw) [.constant 0 0]).code).haltPC := by
    dsimp only [symDropThreshold]
    simpa [SymOp.eval, SymWord.eval] using hBr.2
  have hTargetCode : (RamDropThreshold.phase (hi := hi) (hw := hw) (by omega) S room scratch pin ptr cut).code =
      (Compare.branch (liftReg 10) (liftReg 11)
        ((Compare.normalize (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) S room scratch pin ptr)).link
          ((opsPhase (hi := hi) (hw := hw) [.constant 8 cut, .read 8 8]).link
            (Compare.branch (liftReg 8) (liftReg 1)
              (opsPhase (hi := hi) (hw := hw) [.constant 0 0]).code #[.halt]))).code
        (opsPhase (hi := hi) (hw := hw) [.constant 0 0]).code).code := rfl
  have hTargetHalt : (RamDropThreshold.phase (hi := hi) (hw := hw) (by omega) S room scratch pin ptr cut).haltPC =
      (Compare.branch (liftReg 10) (liftReg 11)
        ((Compare.normalize (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) S room scratch pin ptr)).link
          ((opsPhase (hi := hi) (hw := hw) [.constant 8 cut, .read 8 8]).link
            (Compare.branch (liftReg 8) (liftReg 1)
              (opsPhase (hi := hi) (hw := hw) [.constant 0 0]).code #[.halt]))).code
        (opsPhase (hi := hi) (hw := hw) [.constant 0 0]).code).haltPC := rfl
  exact ⟨by rw [hTargetCode]; exact hBrCode, by rw [hTargetHalt]; exact hBrHalt⟩

private theorem symDropController_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (word : workCap < 2 ^ bits) {F : JumpForest}
    (L : RamDropControl.Layout bits workCap F) (pos : 0 < F.size)
    (hB : L.board.base.val = boardBase)
    (hPin : L.pin.val = 4) (hPtr : L.ptr.val = 21) :
    (symDropController wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDropControl.controller (hi := hi) (hw := hw) L pos (by omega) word).code ∧
    (symDropController wide).haltPC =
      (RamDropControl.controller (hi := hi) (hw := hw) L pos (by omega) word).haltPC := by
  have hBaseW : (⟨boardBase, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 24) boardBase) hb⟩ : Word bits) =
      L.board.base := Fin.ext hB.symm
  have hStart := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 4 (.boardOff 0 (by decide)), .constant 1 (symLit wide 1 (by decide)),
      .store 4 10, .add 4 4 1, .store 4 11, .add 4 4 1,
      .store 4 9, .add 4 4 1, .store 4 7, .add 4 4 1,
      .add 2 10 10, .add 2 2 10, .add 2 2 7, .add 2 2 1, .read 2 2, .store 4 2]
  have hStartRaw : (RamDropControl.start (hi := hi) (hw := hw) (by omega) L.board.base).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 4 L.board.base, .constant 1 ⟨1, by omega⟩,
         .store 4 10, .add 4 4 1, .store 4 11, .add 4 4 1,
         .store 4 9, .add 4 4 1, .store 4 7, .add 4 4 1,
         .add 2 10 10, .add 2 2 10, .add 2 2 7, .add 2 2 1, .read 2 2, .store 4 2]).code := rfl
  have hStartEq : (symDropStart wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDropControl.start (hi := hi) (hw := hw) (by omega) L.board.base).code := by
    dsimp only [symDropStart]; rw [hStart.1, hStartRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, symLit, hBaseW]
  have hThresh := symDropThreshold_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide
    L.window (by rw [L.windowSize]; exact RamWeightedWindow.retained_fits F.size pos) L.board.scratch L.pin L.ptr
    ⟨L.board.base.val + 4, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 12) _) L.board.fits) word⟩
    hPin hPtr (by simp [hB])
  have hSaveMain := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 4 (.boardOff 0 (by decide)), .constant 1 (symLit wide 5 (by decide)), .add 4 4 1, .store 4 0,
      .constant 1 (symLit wide 1 (by decide)), .add 4 4 1, .constant 8 (.lit 0), .store 4 8]
  have hSaveMainRaw : (RamDropControl.saveMain (hi := hi) (hw := hw) (by omega) L.board.base).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 4 L.board.base, .constant 1 ⟨5, by omega⟩, .add 4 4 1, .store 4 0,
         .constant 1 ⟨1, by omega⟩, .add 4 4 1, .constant 8 0, .store 4 8]).code := rfl
  have hSaveMainEq : (symDropSaveMain wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDropControl.saveMain (hi := hi) (hw := hw) (by omega) L.board.base).code := by
    dsimp only [symDropSaveMain]; rw [hSaveMain.1, hSaveMainRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, symLit, hBaseW]
  have hLeft := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 4 (.boardOff 0 (by decide)), .read 10 4, .constant 1 (symLit wide 2 (by decide)), .add 4 4 1,
      .read 9 4, .constant 1 (symLit wide 1 (by decide)), .add 4 4 1, .read 7 4,
      .add 2 0 0, .add 2 2 0, .add 2 7 2, .read 11 2]
  have hLeftRaw : (RamDropControl.setupLeft (hi := hi) (hw := hw) (by omega) L.board.base).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 4 L.board.base, .read 10 4, .constant 1 ⟨2, by omega⟩, .add 4 4 1,
         .read 9 4, .constant 1 ⟨1, by omega⟩, .add 4 4 1, .read 7 4,
         .add 2 0 0, .add 2 2 0, .add 2 7 2, .read 11 2]).code := rfl
  have hLeftEq : (symDropSetupLeft wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDropControl.setupLeft (hi := hi) (hw := hw) (by omega) L.board.base).code := by
    dsimp only [symDropSetupLeft]; rw [hLeft.1, hLeftRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, symLit, hBaseW]
  have hRight := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 4 (.boardOff 0 (by decide)), .constant 1 (symLit wide 1 (by decide)), .add 4 4 1, .read 11 4,
      .add 4 4 1, .read 9 4, .constant 4 (.boardOff 0 (by decide)), .constant 1 (symLit wide 5 (by decide)), .add 4 4 1,
      .read 10 4, .constant 1 (symLit wide 1 (by decide)), .add 4 4 1, .store 4 0]
  have hRightRaw : (RamDropControl.setupRight (hi := hi) (hw := hw) (by omega) L.board.base).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 4 L.board.base, .constant 1 ⟨1, by omega⟩, .add 4 4 1, .read 11 4,
         .add 4 4 1, .read 9 4, .constant 4 L.board.base, .constant 1 ⟨5, by omega⟩, .add 4 4 1,
         .read 10 4, .constant 1 ⟨1, by omega⟩, .add 4 4 1, .store 4 0]).code := rfl
  have hRightEq : (symDropSetupRight wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDropControl.setupRight (hi := hi) (hw := hw) (by omega) L.board.base).code := by
    dsimp only [symDropSetupRight]; rw [hRight.1, hRightRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, symLit, hBaseW]
  have hRes := symSeedPipeline_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (.cons hLeftEq hLeft.2 (.cons hThresh.1 hThresh.2 (.cons hRightEq hRight.2 (.cons hThresh.1 hThresh.2 .nil))))
  have hSkipCode := symEval_halt_singleton (hi := hi) (hw := hw) boardBase dropKeys hb hd
  have hResBr := symBranch_eval boardBase dropKeys hb hd (liftReg 8) (liftReg 0) _ _ _ _ hRes.1 hSkipCode
  let cut : Word bits := ⟨L.board.base.val + 4,
    Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 12) _) L.board.fits) word⟩
  let thresh := RamDropThreshold.phase (hi := hi) (hw := hw) (by omega) L.window
    (by rw [L.windowSize]; exact RamWeightedWindow.retained_fits F.size pos) L.board.scratch L.pin L.ptr cut
  let res : Phase (outerLayout bits inputCap workCap hi hw) := seedPipeline
    [RamDropControl.setupLeft (by omega) L.board.base, thresh,
     RamDropControl.setupRight (by omega) L.board.base, thresh]
  have hTargetCode : (RamDropControl.controller (hi := hi) (hw := hw) L pos (by omega) word).code =
      (seedPipeline [RamDropControl.start (by omega) L.board.base, thresh,
        RamDropControl.saveMain (by omega) L.board.base,
        Compare.branch (liftReg 8) (liftReg 0) res.code #[.halt]]).code := rfl
  have hTargetHalt : (RamDropControl.controller (hi := hi) (hw := hw) L pos (by omega) word).haltPC =
      (seedPipeline [RamDropControl.start (by omega) L.board.base, thresh,
        RamDropControl.saveMain (by omega) L.board.base,
        Compare.branch (liftReg 8) (liftReg 0) res.code #[.halt]]).haltPC := rfl
  have hCtrl := symSeedPipeline_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (.cons hStartEq hStart.2 (.cons hThresh.1 hThresh.2 (.cons hSaveMainEq hSaveMain.2 (.cons hResBr.1 hResBr.2 .nil))))
  exact ⟨by rw [hTargetCode]; exact hCtrl.1, by rw [hTargetHalt]; exact hCtrl.2⟩

private theorem symApplyEdge_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) :
    (symApplyEdge wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDropSlots.applyEdge (bits := bits) (hi := hi) (hw := hw) (by omega)).code ∧
    (symApplyEdge wide).haltPC =
      (RamDropSlots.applyEdge (bits := bits) (hi := hi) (hw := hw) (by omega)).haltPC := by
  have hRead := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.add 10 0 0, .add 10 10 0, .add 10 10 4, .read 10 10,
      .add 11 5 10, .read 11 11, .add 10 6 10, .read 10 10,
      .constant 14 (symLit wide 1 (by decide)), .add 10 10 14,
      .add 14 0 0, .add 14 14 14, .add 13 14 0, .add 13 7 13,
      .constant 12 (symLit wide 2 (by decide)), .add 13 13 12, .read 12 13,
      .constant 14 (symLit wide 1 (by decide)), .add 13 13 14, .read 13 13,
      .add 14 0 0, .add 14 14 14, .constant 0 (symLit wide 3 (by decide)), .add 14 14 0]
  have hSkipCode := symEval_halt_singleton (hi := hi) (hw := hw) boardBase dropKeys hb hd
  have hSet8 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 8 14]
  have hSet9 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 9 14]
  have hS11 := symBranch_eval boardBase dropKeys hb hd (liftReg 3) (liftReg 12) _ _ _ _ hSkipCode
    (symBranch_eval boardBase dropKeys hb hd (liftReg 11) (liftReg 2) _ _ _ _ hSet8.1 hSet9.1).1
  have hS10 := symBranch_eval boardBase dropKeys hb hd (liftReg 3) (liftReg 13) _ _ _ _ hSkipCode
    (symBranch_eval boardBase dropKeys hb hd (liftReg 10) (liftReg 2) _ _ _ _ hSet8.1 hSet9.1).1
  have hBump := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 0 (symLit wide 1 (by decide)), .add 14 14 0]
  exact symSeedPipeline_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (.cons hRead.1 hRead.2 (.cons hS11.1 hS11.2 (.cons hBump.1 hBump.2 (.cons hS10.1 hS10.2 .nil))))

private theorem symDropCollect_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (base dir : Word bits)
    (hBase : base.val = boardBase) (hDir : dir.val = dropKeys) :
    (symDropCollect wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDecodeDrops.collect (hi := hi) (hw := hw) (by omega) base dir).code ∧
    (symDropCollect wide).haltPC =
      (RamDecodeDrops.collect (hi := hi) (hw := hw) (by omega) base dir).haltPC := by
  have hPrep := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 1 (.boardOff 0 (by decide)), .read 11 1,
      .constant 10 (symLit wide 4 (by decide)), .add 10 10 1, .read 3 10,
      .constant 10 .dropKeys, .constant 14 (symLit wide 1 (by decide)), .read 4 10,
      .add 10 10 14, .read 5 10, .add 10 10 14, .read 6 10, .add 10 10 14, .read 7 10,
      .add 11 6 11, .read 2 11, .add 2 2 14,
      .constant 10 (symLit wide 5 (by decide)), .add 1 1 10, .constant 8 (.lit 0), .constant 9 (.lit 0)]
  have hPrepRaw : (RamDecodeDrops.prepare (hi := hi) (hw := hw) (by omega) base dir).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 1 base, .read 11 1,
         .constant 10 ⟨4, by omega⟩, .add 10 10 1, .read 3 10,
         .constant 10 dir, .constant 14 ⟨1, by omega⟩, .read 4 10,
         .add 10 10 14, .read 5 10, .add 10 10 14, .read 6 10, .add 10 10 14, .read 7 10,
         .add 11 6 11, .read 2 11, .add 2 2 14,
         .constant 10 ⟨5, by omega⟩, .add 1 1 10, .constant 8 0, .constant 9 0]).code := rfl
  have hPrepEq : (symDropPrepare wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDecodeDrops.prepare (hi := hi) (hw := hw) (by omega) base dir).code := by
    have hBaseW : (⟨boardBase, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 24) boardBase) hb⟩ : Word bits) =
        base := Fin.ext hBase.symm
    have hDirW : (⟨dropKeys, hd⟩ : Word bits) = dir := Fin.ext hDir.symm
    dsimp only [symDropPrepare]; rw [hPrep.1, hPrepRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, symLit, hBaseW, hDirW]
  have hZ14 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.constant 14 (.lit 0)]
  have hSkipCode := symEval_halt_singleton (hi := hi) (hw := hw) boardBase dropKeys hb hd
  have hApp := symApplyEdge_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide
  have hGuard := symLink_eval boardBase dropKeys hb hd _ _ _ _ hZ14.1
    (symBranch_eval boardBase dropKeys hb hd (liftReg 14) (liftReg 0) _ _ _ _ hApp.1 hSkipCode).1
    hZ14.2 (symBranch_eval boardBase dropKeys hb hd (liftReg 14) (liftReg 0) _ _ _ _ hApp.1 hSkipCode).2
  have hAdv := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.read 0 1, .constant 14 (symLit wide 1 (by decide)), .add 1 1 14]
  exact symSeedPipeline_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (.cons hPrepEq hPrep.2 (.cons hGuard.1 hGuard.2 (.cons hAdv.1 hAdv.2
      (.cons hGuard.1 hGuard.2 (.cons hAdv.1 hAdv.2 (.cons hGuard.1 hGuard.2 .nil))))))

private theorem symDecodeDrops_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (word : workCap < 2 ^ bits) {F : JumpForest}
    (L : RamDropControl.Layout bits workCap F) (dir : Word bits) (pos : 0 < F.size)
    (hB : L.board.base.val = boardBase)
    (hPin : L.pin.val = 4) (hPtr : L.ptr.val = 21) (hDir : dir.val = dropKeys) :
    (symDecodeDrops wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamDecodeDrops.decode (hi := hi) (hw := hw) L dir pos (by omega) word).code ∧
    (symDecodeDrops wide).haltPC =
      (RamDecodeDrops.decode (hi := hi) (hw := hw) L dir pos (by omega) word).haltPC := by
  have hCtrl := symDropController_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide word L pos hB hPin hPtr
  have hCol := symDropCollect_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide L.board.base dir hB hDir
  exact symLink_eval boardBase dropKeys hb hd _ _ _ _ hCtrl.1 hCol.1 hCtrl.2 hCol.2

private theorem symOccurrenceRead_eval {bits inputCap workCap n : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (word : workCap < 2 ^ bits)
    (L : Occurrence.RamRead.Layout n bits workCap)
    (hB : L.board.base.val = boardBase) (hLow : L.lowPin.val = 5) (hHigh : L.highPin.val = 6)
    (hPtr : L.scratchPtr.val = 21) :
    (symOccurrenceRead wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamRead.phase (hi := hi) (hw := hw) L (by omega) word).code ∧
    (symOccurrenceRead wide).haltPC =
      (Occurrence.RamRead.phase (hi := hi) (hw := hw) L (by omega) word).haltPC := by
  have hSave := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (symOccStore 0 (by decide) 10 ++ symOccStore 1 (by decide) 11 ++ symOccStore 2 (by decide) 2 ++
      symOccStore 3 (by decide) 12 ++ symOccStore 4 (by decide) 8 ++ symOccStore 6 (by decide) 9)
  have hSaveRaw : (Occurrence.RamBoard.save (hi := hi) (hw := hw) L.board word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.board.base.val + 0, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 14 10,
         .constant 14 ⟨L.board.base.val + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 14 11,
         .constant 14 ⟨L.board.base.val + 2, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 14 2,
         .constant 14 ⟨L.board.base.val + 3, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 14 12,
         .constant 14 ⟨L.board.base.val + 4, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 14 8,
         .constant 14 ⟨L.board.base.val + 6, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 14 9]).code := rfl
  have hSaveEq : (symOccSave (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamBoard.save (hi := hi) (hw := hw) L.board word).code := by
    dsimp only [symOccSave]; rw [hSave.1, hSaveRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symOccStore]
    simp [SymOp.eval, SymWord.eval, hB]
  have hSetup := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (symOccStore 5 (by decide) 1 ++ symOccLoad 0 (by decide) 10 ++ symOccLoad 1 (by decide) 11 ++
      symOccLoad 4 (by decide) 8 ++ symOccLoad 6 (by decide) 9)
  have hSetupRaw : (Occurrence.RamBoard.setupUpper (hi := hi) (hw := hw) L.board word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.board.base.val + 5, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .store 14 1,
         .constant 14 ⟨L.board.base.val + 0, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 10 14,
         .constant 14 ⟨L.board.base.val + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 11 14,
         .constant 14 ⟨L.board.base.val + 4, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 8 14,
         .constant 14 ⟨L.board.base.val + 6, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 9 14]).code := rfl
  have hSetupEq : (symOccSetupUpper (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamBoard.setupUpper (hi := hi) (hw := hw) L.board word).code := by
    dsimp only [symOccSetupUpper]; rw [hSetup.1, hSetupRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symOccStore, symOccLoad]
    simp [SymOp.eval, SymWord.eval, hB]
  have hFinish := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (symOccLoad 5 (by decide) 0 ++ symOccLoad 2 (by decide) 2 ++ symOccLoad 3 (by decide) 3 ++
      [.constant 4 (.lit 0)])
  have hFinishRaw : (Occurrence.RamBoard.finish (hi := hi) (hw := hw) L.board word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.board.base.val + 5, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 0 14,
         .constant 14 ⟨L.board.base.val + 2, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 2 14,
         .constant 14 ⟨L.board.base.val + 3, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.board.fits) word⟩, .read 3 14,
         .constant 4 0]).code := rfl
  have hFinishEq : (symOccFinish (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamBoard.finish (hi := hi) (hw := hw) L.board word).code := by
    dsimp only [symOccFinish]; rw [hFinish.1, hFinishRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symOccLoad]
    simp [SymOp.eval, SymWord.eval, hB]
  have hLowPinW : (⟨5, Nat.lt_of_le_of_lt (by decide : 5 ≤ 28) wide⟩ : Word bits) = L.lowPin := Fin.ext hLow.symm
  have hHighPinW : (⟨6, Nat.lt_of_le_of_lt (by decide : 6 ≤ 28) wide⟩ : Word bits) = L.highPin := Fin.ext hHigh.symm
  have hPtrW : (⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩ : Word bits) = L.scratchPtr := Fin.ext hPtr.symm
  have hCallLow := symCallProgram_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide (4 * n + 1)
    L.lower L.lowRoom L.board.scratch
    ⟨5, Nat.lt_of_le_of_lt (by decide : 5 ≤ 28) wide⟩ ⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩
  have hCallLow' :
      (symCallProgramCode wide ⟨5, Nat.lt_of_le_of_lt (by decide : 5 ≤ 28) wide⟩
          ⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩).map
        (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega)
        L.lower L.lowRoom L.board.scratch L.lowPin L.scratchPtr :=
    hCallLow.trans (by rw [hLowPinW, hPtrW])
  have hEmptyLow := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 1 8]
  have hExLowRaw := symBranch_eval boardBase dropKeys hb hd (liftReg 10) (liftReg 11) _ _ _ _ hCallLow' hEmptyLow.1
  have hExLow : (symExtrema false wide 5 (by decide)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Compare.branch (liftReg 10) (liftReg 11)
        (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) L.lower L.lowRoom L.board.scratch L.lowPin L.scratchPtr)
        (opsPhase (hi := hi) (hw := hw) [.copy 1 8]).code).code ∧
      (symExtrema false wide 5 (by decide)).haltPC =
      (Compare.branch (liftReg 10) (liftReg 11)
        (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) L.lower L.lowRoom L.board.scratch L.lowPin L.scratchPtr)
        (opsPhase (hi := hi) (hw := hw) [.copy 1 8]).code).haltPC := by
    simpa [symExtrema, SymOp.eval, SymWord.eval] using hExLowRaw
  have hCallHigh := symCallProgram_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide (4 * n + 1)
    L.upper L.highRoom L.board.scratch
    ⟨6, Nat.lt_of_le_of_lt (by decide : 6 ≤ 28) wide⟩ ⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩
  have hCallHigh' :
      (symCallProgramCode wide ⟨6, Nat.lt_of_le_of_lt (by decide : 6 ≤ 28) wide⟩
          ⟨21, Nat.lt_of_le_of_lt (by decide : 21 ≤ 28) wide⟩).map
        (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega)
        L.upper L.highRoom L.board.scratch L.highPin L.scratchPtr :=
    hCallHigh.trans (by rw [hHighPinW, hPtrW])
  have hEmptyHigh := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.constant 1 (.lit 0)]
  have hExHighRaw := symBranch_eval boardBase dropKeys hb hd (liftReg 10) (liftReg 11) _ _ _ _ hCallHigh' hEmptyHigh.1
  have hExHigh : (symExtrema true wide 6 (by decide)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Compare.branch (liftReg 10) (liftReg 11)
        (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) L.upper L.highRoom L.board.scratch L.highPin L.scratchPtr)
        (opsPhase (hi := hi) (hw := hw) [.constant 1 0]).code).code ∧
      (symExtrema true wide 6 (by decide)).haltPC =
      (Compare.branch (liftReg 10) (liftReg 11)
        (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) L.upper L.highRoom L.board.scratch L.highPin L.scratchPtr)
        (opsPhase (hi := hi) (hw := hw) [.constant 1 0]).code).haltPC := by
    simpa [symExtrema, SymOp.eval, SymWord.eval] using hExHighRaw
  have hBaseLoads := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 8 (symLit wide 1 (by decide)), .subtract 5 3 8, .add 6 5 5, .add 6 6 5, .add 6 2 6,
      .read 5 6, .add 6 6 8, .read 7 6, .add 6 6 8, .read 8 6]
  have hSkip := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) []
  have hC0 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 0 7]
  have hC1 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 1 8]
  have hMin := symBranch_eval boardBase dropKeys hb hd (liftReg 7) (liftReg 0) _ _ _ _ hC0.1 hSkip.1
  have hMax := symBranch_eval boardBase dropKeys hb hd (liftReg 1) (liftReg 8) _ _ _ _ hC1.1 hSkip.1
  have hJoin := symLink_eval boardBase dropKeys hb hd _ _ _ _ hMin.1 hMax.1 hMin.2 hMax.2
  have hPres := symLink_eval boardBase dropKeys hb hd _ _ _ _ hBaseLoads.1
    (symBranch_eval boardBase dropKeys hb hd (liftReg 4) (liftReg 5) _ _ _ _ hJoin.1 hSkip.1).1
    hBaseLoads.2 (symBranch_eval boardBase dropKeys hb hd (liftReg 4) (liftReg 5) _ _ _ _ hJoin.1 hSkip.1).2
  have hBaseRaw := symBranch_eval boardBase dropKeys hb hd (liftReg 4) (liftReg 3) _ _ _ _ hPres.1 hSkip.1
  have hBase : (symOccBase wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Compare.branch (liftReg 4) (liftReg 3)
        ((opsPhase (hi := hi) (hw := hw) [.constant 8 ⟨1, by omega⟩, .subtract 5 3 8, .add 6 5 5, .add 6 6 5, .add 6 2 6,
            .read 5 6, .add 6 6 8, .read 7 6, .add 6 6 8, .read 8 6]).link
          (Compare.branch (liftReg 4) (liftReg 5)
            ((Compare.branch (liftReg 7) (liftReg 0) (opsPhase (hi := hi) (hw := hw) [.copy 0 7]).code (opsPhase (hi := hi) (hw := hw) []).code).link
              (Compare.branch (liftReg 1) (liftReg 8) (opsPhase (hi := hi) (hw := hw) [.copy 1 8]).code (opsPhase (hi := hi) (hw := hw) []).code)).code
            (opsPhase (hi := hi) (hw := hw) []).code)).code
        (opsPhase (hi := hi) (hw := hw) []).code).code ∧
      (symOccBase wide).haltPC =
      (Compare.branch (liftReg 4) (liftReg 3)
        ((opsPhase (hi := hi) (hw := hw) [.constant 8 ⟨1, by omega⟩, .subtract 5 3 8, .add 6 5 5, .add 6 6 5, .add 6 2 6,
            .read 5 6, .add 6 6 8, .read 7 6, .add 6 6 8, .read 8 6]).link
          (Compare.branch (liftReg 4) (liftReg 5)
            ((Compare.branch (liftReg 7) (liftReg 0) (opsPhase (hi := hi) (hw := hw) [.copy 0 7]).code (opsPhase (hi := hi) (hw := hw) []).code).link
              (Compare.branch (liftReg 1) (liftReg 8) (opsPhase (hi := hi) (hw := hw) [.copy 1 8]).code (opsPhase (hi := hi) (hw := hw) []).code)).code
            (opsPhase (hi := hi) (hw := hw) []).code)).code
        (opsPhase (hi := hi) (hw := hw) []).code).haltPC := by
    simpa [symOccBase, SymOp.eval, SymWord.eval, symLit] using hBaseRaw
  have hPipe : (symOccurrenceRead wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamRead.phase (hi := hi) (hw := hw) L (by omega) word).code := by
    have hTarget : (Occurrence.RamRead.phase (hi := hi) (hw := hw) L (by omega) word).code =
        pipeline [Occurrence.RamBoard.save L.board word,
          Compare.branch (liftReg 10) (liftReg 11)
            (RamWeightedWindow.callProgram (by omega) L.lower L.lowRoom L.board.scratch L.lowPin L.scratchPtr)
            (opsPhase [.copy 1 8]).code,
          Occurrence.RamBoard.setupUpper L.board word,
          Compare.branch (liftReg 10) (liftReg 11)
            (RamWeightedWindow.callProgram (by omega) L.upper L.highRoom L.board.scratch L.highPin L.scratchPtr)
            (opsPhase [.constant 1 0]).code,
          Occurrence.RamBoard.finish L.board word,
          Compare.branch (liftReg 4) (liftReg 3)
            ((opsPhase [.constant 8 ⟨1, by omega⟩, .subtract 5 3 8, .add 6 5 5, .add 6 6 5, .add 6 2 6,
                .read 5 6, .add 6 6 8, .read 7 6, .add 6 6 8, .read 8 6]).link
              (Compare.branch (liftReg 4) (liftReg 5)
                ((Compare.branch (liftReg 7) (liftReg 0) (opsPhase [.copy 0 7]).code (opsPhase []).code).link
                  (Compare.branch (liftReg 1) (liftReg 8) (opsPhase [.copy 1 8]).code (opsPhase []).code)).code
                (opsPhase []).code)).code
            (opsPhase []).code] := rfl
    rw [hTarget]
    have hEqPipe : (symOccurrenceRead wide).code = (SymPhase.pipeline
        [symOccSave, symExtrema false wide 5 (by decide), symOccSetupUpper,
         symExtrema true wide 6 (by decide), symOccFinish, symOccBase wide]).code := rfl
    rw [hEqPipe]
    apply symPipeline_eval
    exact .cons hSaveEq hSave.2 (.cons hExLow.1 hExLow.2 (.cons hSetupEq hSetup.2
      (.cons hExHigh.1 hExHigh.2 (.cons hFinishEq hFinish.2 (.cons hBase.1 hBase.2 .nil)))))
  refine ⟨hPipe, ?_⟩
  have s1 : (symOccSave (bits := bits)).code.size = (Occurrence.RamBoard.save (hi := hi) (hw := hw) L.board word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hSaveEq
  have s2 : (symExtrema (bits := bits) false wide 5 (by decide)).code.size =
      (Compare.branch (liftReg 10) (liftReg 11)
        (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) L.lower L.lowRoom L.board.scratch L.lowPin L.scratchPtr)
        (opsPhase (hi := hi) (hw := hw) [.copy 1 8]).code).code.size := by
    simpa [Array.size_map] using congrArg Array.size hExLow.1
  have s3 : (symOccSetupUpper (bits := bits)).code.size = (Occurrence.RamBoard.setupUpper (hi := hi) (hw := hw) L.board word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hSetupEq
  have s4 : (symExtrema (bits := bits) true wide 6 (by decide)).code.size =
      (Compare.branch (liftReg 10) (liftReg 11)
        (RamWeightedWindow.callProgram (hi := hi) (hw := hw) (by omega) L.upper L.highRoom L.board.scratch L.highPin L.scratchPtr)
        (opsPhase (hi := hi) (hw := hw) [.constant 1 0]).code).code.size := by
    simpa [Array.size_map] using congrArg Array.size hExHigh.1
  have s5 : (symOccFinish (bits := bits)).code.size = (Occurrence.RamBoard.finish (hi := hi) (hw := hw) L.board word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hFinishEq
  have s6 : (symOccBase (bits := bits) wide).code.size =
      (Compare.branch (liftReg 4) (liftReg 3)
        ((opsPhase (hi := hi) (hw := hw) [.constant 8 ⟨1, by omega⟩, .subtract 5 3 8, .add 6 5 5, .add 6 6 5, .add 6 2 6,
            .read 5 6, .add 6 6 8, .read 7 6, .add 6 6 8, .read 8 6]).link
          (Compare.branch (liftReg 4) (liftReg 5)
            ((Compare.branch (liftReg 7) (liftReg 0) (opsPhase (hi := hi) (hw := hw) [.copy 0 7]).code (opsPhase (hi := hi) (hw := hw) []).code).link
              (Compare.branch (liftReg 1) (liftReg 8) (opsPhase (hi := hi) (hw := hw) [.copy 1 8]).code (opsPhase (hi := hi) (hw := hw) []).code)).code
            (opsPhase (hi := hi) (hw := hw) []).code)).code
        (opsPhase (hi := hi) (hw := hw) []).code).code.size := by
    simpa [Array.size_map] using congrArg Array.size hBase.1
  dsimp only [symOccurrenceRead, SymPhase.seedPipeline, SymPhase.link]
  rw [s1, s2, s3, s4, s5, s6]
  rfl

private theorem symReadNative_eval {bits inputCap workCap n : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (word : workCap < 2 ^ bits)
    (L : Occurrence.RamRead.Layout n bits workCap)
    (hB : L.board.base.val = boardBase) (hLow : L.lowPin.val = 5) (hHigh : L.highPin.val = 6)
    (hPtr : L.scratchPtr.val = 21) :
    (symReadNative wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamRead.native (hi := hi) (hw := hw) L (by omega) word).code ∧
    (symReadNative wide).haltPC =
      (Occurrence.RamRead.native (hi := hi) (hw := hw) L (by omega) word).haltPC := by
  have hDrop := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 11 0, .constant 12 (.lit 0)]
  have hRF := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.add 6 4 2, .read 6 6]
  have hT2 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.add 11 2 2, .add 11 11 11, .constant 12 (symLit wide 2 (by decide)), .add 11 11 12]
  have hT1 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.add 11 2 2, .add 11 11 11, .constant 12 (symLit wide 1 (by decide)), .add 11 11 12]
  have hRet := symLink_eval boardBase dropKeys hb hd _ _ _ _ hRF.1
    (symBranch_eval boardBase dropKeys hb hd (liftReg 6) (liftReg 3) _ _ _ _ hT2.1 hT1.1).1
    hRF.2 (symBranch_eval boardBase dropKeys hb hd (liftReg 6) (liftReg 3) _ _ _ _ hT2.1 hT1.1).2
  have hSel := symBranch_eval boardBase dropKeys hb hd (liftReg 5) (liftReg 0) _ _ _ _ hDrop.1 hRet.1
  have hCpy := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.copy 2 13]
  have hOcc := symOccurrenceRead_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide word L hB hLow hHigh hPtr
  exact symLink_eval boardBase dropKeys hb hd _ _ _ _ hSel.1
    (symLink_eval boardBase dropKeys hb hd _ _ _ _ hCpy.1 hOcc.1 hCpy.2 hOcc.2).1
    hSel.2 (symLink_eval boardBase dropKeys hb hd _ _ _ _ hCpy.1 hOcc.1 hCpy.2 hOcc.2).2

private theorem symPairIntervals_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (word : workCap < 2 ^ bits) {F : JumpForest}
    (L : Occurrence.RamPair.Layout F bits workCap) (pos : 0 < F.size)
    (hB : L.reads.board.base.val = boardBase)
    (hT : L.tape.start = boardBase + 12)
    (hDropPin : L.drops.pin.val = 4) (hDropPtr : L.drops.ptr.val = 21) (hDir : L.dropKeys.val = dropKeys)
    (hLow : L.reads.lowPin.val = 5) (hHigh : L.reads.highPin.val = 6) (hReadPtr : L.reads.scratchPtr.val = 21) :
    (symPairIntervals wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamPair.phase (hi := hi) (hw := hw) L pos (by omega) word).code ∧
    (symPairIntervals wide).haltPC =
      (Occurrence.RamPair.phase (hi := hi) (hw := hw) L pos (by omega) word).haltPC := by
  have hSave := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (symTapeStore 0 (by decide) 10 ++ symTapeStore 1 (by decide) 11 ++
      symTapeStore 2 (by decide) 0 ++ symTapeStore 3 (by decide) 1 ++
      symTapeStore 4 (by decide) 2 ++ symTapeStore 5 (by decide) 3 ++
      symTapeStore 6 (by decide) 4 ++ symTapeStore 7 (by decide) 5)
  have hSaveRaw : (Occurrence.RamPairTape.save (hi := hi) (hw := hw) L.tape word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.tape.start + 0, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 10,
         .constant 14 ⟨L.tape.start + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 11,
         .constant 14 ⟨L.tape.start + 2, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 0,
         .constant 14 ⟨L.tape.start + 3, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 1,
         .constant 14 ⟨L.tape.start + 4, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 2,
         .constant 14 ⟨L.tape.start + 5, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 3,
         .constant 14 ⟨L.tape.start + 6, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 4,
         .constant 14 ⟨L.tape.start + 7, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 5]).code := rfl
  have hSaveEq : (symTapeSave (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamPairTape.save (hi := hi) (hw := hw) L.tape word).code := by
    dsimp only [symTapeSave]; rw [hSave.1, hSaveRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symTapeStore]
    simp [SymOp.eval, SymWord.eval, hT, Nat.add_assoc]
  have hDrops := symDecodeDrops_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide word L.drops L.dropKeys pos
    (by rw [L.sameBoard, hB]) hDropPin hDropPtr hDir
  have hStashR := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (symTapeStore 8 (by decide) 9 ++ [.copy 0 8])
  have hStashRRaw : (Occurrence.RamPairTape.stashRight (hi := hi) (hw := hw) L.tape word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.tape.start + 8, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 9,
         .copy 0 8]).code := rfl
  have hStashREq : (symTapeStashRight (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamPairTape.stashRight (hi := hi) (hw := hw) L.tape word).code := by
    dsimp only [symTapeStashRight]; rw [hStashR.1, hStashRRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symTapeStore]
    simp [SymOp.eval, SymWord.eval, hT, Nat.add_assoc]
  have hSetupF := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (symTapeLoad 0 (by decide) 10 ++
      [.add 10 10 10, .add 10 10 10, .constant 12 (symLit wide (if false then 2 else 1) (by decide)), .add 10 10 12] ++
      symTapeLoad 1 (by decide) 2 ++ symTapeLoad (if false then 3 else 2) (by decide) 3 ++
      symTapeLoad 6 (by decide) 4 ++ symTapeLoad 5 (by decide) 8 ++ symTapeLoad 7 (by decide) 9 ++
      symTapeLoad 4 (by decide) 13 ++ [.constant 5 (.lit 0)])
  have hSetupFRaw : (Occurrence.RamPairTape.setup (hi := hi) (hw := hw) false (by omega) L.tape word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.tape.start + 0, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 10 14,
         .add 10 10 10, .add 10 10 10, .constant 12 ⟨1, by omega⟩, .add 10 10 12,
         .constant 14 ⟨L.tape.start + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 2 14,
         .constant 14 ⟨L.tape.start + 2, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 3 14,
         .constant 14 ⟨L.tape.start + 6, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 4 14,
         .constant 14 ⟨L.tape.start + 5, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 8 14,
         .constant 14 ⟨L.tape.start + 7, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 9 14,
         .constant 14 ⟨L.tape.start + 4, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 13 14,
         .constant 5 0]).code := rfl
  have hSetupFEq : (symTapeSetup false wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamPairTape.setup (hi := hi) (hw := hw) false (by omega) L.tape word).code := by
    dsimp only [symTapeSetup]; rw [hSetupF.1, hSetupFRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symTapeLoad]
    simp [SymOp.eval, SymWord.eval, symLit, hT, Nat.add_assoc]
  have hSetupT := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (symTapeLoad 0 (by decide) 10 ++
      [.add 10 10 10, .add 10 10 10, .constant 12 (symLit wide (if true then 2 else 1) (by decide)), .add 10 10 12] ++
      symTapeLoad 1 (by decide) 2 ++ symTapeLoad (if true then 3 else 2) (by decide) 3 ++
      symTapeLoad 6 (by decide) 4 ++ symTapeLoad 5 (by decide) 8 ++ symTapeLoad 7 (by decide) 9 ++
      symTapeLoad 4 (by decide) 13 ++ [.constant 5 (.lit 0)])
  have hSetupTRaw : (Occurrence.RamPairTape.setup (hi := hi) (hw := hw) true (by omega) L.tape word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.tape.start + 0, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 10 14,
         .add 10 10 10, .add 10 10 10, .constant 12 ⟨2, by omega⟩, .add 10 10 12,
         .constant 14 ⟨L.tape.start + 1, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 2 14,
         .constant 14 ⟨L.tape.start + 3, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 3 14,
         .constant 14 ⟨L.tape.start + 6, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 4 14,
         .constant 14 ⟨L.tape.start + 5, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 8 14,
         .constant 14 ⟨L.tape.start + 7, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 9 14,
         .constant 14 ⟨L.tape.start + 4, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 13 14,
         .constant 5 0]).code := rfl
  have hSetupTEq : (symTapeSetup true wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamPairTape.setup (hi := hi) (hw := hw) true (by omega) L.tape word).code := by
    dsimp only [symTapeSetup]; rw [hSetupT.1, hSetupTRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symTapeLoad]
    simp [SymOp.eval, SymWord.eval, symLit, hT, Nat.add_assoc]
  have hStashL := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) (symTapeStore 9 (by decide) 0 ++ symTapeStore 10 (by decide) 1 ++ symTapeLoad 8 (by decide) 0)
  have hStashLRaw : (Occurrence.RamPairTape.stashLeft (hi := hi) (hw := hw) L.tape word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.tape.start + 9, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 0,
         .constant 14 ⟨L.tape.start + 10, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .store 14 1,
         .constant 14 ⟨L.tape.start + 8, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 0 14]).code := rfl
  have hStashLEq : (symTapeStashLeft (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamPairTape.stashLeft (hi := hi) (hw := hw) L.tape word).code := by
    dsimp only [symTapeStashLeft]; rw [hStashL.1, hStashLRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symTapeStore, symTapeLoad]
    simp [SymOp.eval, SymWord.eval, hT, Nat.add_assoc]
  have hFinish := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) ([.copy 2 0, .copy 3 1] ++ symTapeLoad 9 (by decide) 0 ++ symTapeLoad 10 (by decide) 1)
  have hFinishRaw : (Occurrence.RamPairTape.finish (hi := hi) (hw := hw) L.tape word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.copy 2 0, .copy 3 1,
         .constant 14 ⟨L.tape.start + 9, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 0 14,
         .constant 14 ⟨L.tape.start + 10, Nat.lt_trans (Nat.lt_of_lt_of_le (by omega) L.tape.fits) word⟩, .read 1 14]).code := rfl
  have hFinishEq : (symTapeFinish (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamPairTape.finish (hi := hi) (hw := hw) L.tape word).code := by
    dsimp only [symTapeFinish]; rw [hFinish.1, hFinishRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    dsimp only [symTapeLoad]
    simp [SymOp.eval, SymWord.eval, hT, Nat.add_assoc]
  have hNative := symReadNative_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide word L.reads hB hLow hHigh hReadPtr
  have hPipe : (symPairIntervals wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (Occurrence.RamPair.phase (hi := hi) (hw := hw) L pos (by omega) word).code := by
    have hTarget : (Occurrence.RamPair.phase (hi := hi) (hw := hw) L pos (by omega) word).code =
        pipeline [Occurrence.RamPairTape.save L.tape word,
          RamDecodeDrops.decode L.drops L.dropKeys pos (by omega) word,
          Occurrence.RamPairTape.stashRight L.tape word,
          Occurrence.RamPairTape.setup false (by omega) L.tape word,
          Occurrence.RamRead.native L.reads (by omega) word,
          Occurrence.RamPairTape.stashLeft L.tape word,
          Occurrence.RamPairTape.setup true (by omega) L.tape word,
          Occurrence.RamRead.native L.reads (by omega) word,
          Occurrence.RamPairTape.finish L.tape word] := rfl
    rw [hTarget]
    apply symPipeline_eval
    exact .cons hSaveEq hSave.2 (.cons hDrops.1 hDrops.2 (.cons hStashREq hStashR.2
      (.cons hSetupFEq hSetupF.2 (.cons hNative.1 hNative.2 (.cons hStashLEq hStashL.2
        (.cons hSetupTEq hSetupT.2 (.cons hNative.1 hNative.2 (.cons hFinishEq hFinish.2 .nil))))))))
  refine ⟨hPipe, ?_⟩
  have s1 : (symTapeSave (bits := bits)).code.size = (Occurrence.RamPairTape.save (hi := hi) (hw := hw) L.tape word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hSaveEq
  have s2 : (symDecodeDrops (bits := bits) wide).code.size =
      (RamDecodeDrops.decode (hi := hi) (hw := hw) L.drops L.dropKeys pos (by omega) word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hDrops.1
  have s3 : (symTapeStashRight (bits := bits)).code.size = (Occurrence.RamPairTape.stashRight (hi := hi) (hw := hw) L.tape word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hStashREq
  have s4 : (symTapeSetup (bits := bits) false wide).code.size =
      (Occurrence.RamPairTape.setup (hi := hi) (hw := hw) false (by omega) L.tape word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hSetupFEq
  have s5 : (symReadNative (bits := bits) wide).code.size =
      (Occurrence.RamRead.native (hi := hi) (hw := hw) L.reads (by omega) word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hNative.1
  have s6 : (symTapeStashLeft (bits := bits)).code.size = (Occurrence.RamPairTape.stashLeft (hi := hi) (hw := hw) L.tape word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hStashLEq
  have s7 : (symTapeSetup (bits := bits) true wide).code.size =
      (Occurrence.RamPairTape.setup (hi := hi) (hw := hw) true (by omega) L.tape word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hSetupTEq
  have s8 : (symReadNative (bits := bits) wide).code.size =
      (Occurrence.RamRead.native (hi := hi) (hw := hw) L.reads (by omega) word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hNative.1
  have s9 : (symTapeFinish (bits := bits)).code.size = (Occurrence.RamPairTape.finish (hi := hi) (hw := hw) L.tape word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hFinishEq
  dsimp only [symPairIntervals, SymPhase.pipeline, SymPhase.link]
  rw [s1, s2, s3, s4, s5, s6, s7, s9]
  rfl

private theorem tape_cast_start {bits cap : Nat} {b1 b2 : RamDropControl.Board bits cap}
    (h : b1 = b2) (t : Occurrence.RamPairTape.Tape b1) :
    (h ▸ t).start = t.start := by
  cases h; rfl

theorem symLookupPhase_eval {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (wide : 28 < 2 ^ bits) (word : workCap < 2 ^ bits) {F : JumpForest}
    (L : RamQuotientReader.Layout F bits workCap) (P : RamPairQuerySetup.Pointers bits)
    (pos : 0 < F.size)
    (hcnt : P.count.val = 8) (htree : P.tree.val = 7)
    (hB : L.recognition.search.board.base.val = boardBase)
    (hRecTape : L.recognition.tape.start = boardBase + 12)
    (hReadTape : L.read.tape.start = boardBase + 12)
    (hPin : L.recognition.search.pin.val = 7) (hPtr : L.recognition.search.ptr.val = 20)
    (hDesc : L.recognition.descriptor.val = 13)
    (hDropPin : L.read.drops.pin.val = 4) (hDropPtr : L.read.drops.ptr.val = 21)
    (hDir : L.read.dropKeys.val = dropKeys)
    (hLow : L.read.reads.lowPin.val = 5) (hHigh : L.read.reads.highPin.val = 6)
    (hReadPtr : L.read.reads.scratchPtr.val = 21) :
    (symLookupPhase wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamPairQuerySetup.lookup (hi := hi) (hw := hw) L P pos wide word).code ∧
    (symLookupPhase wide).haltPC =
      (RamPairQuerySetup.lookup (hi := hi) (hw := hw) L P pos wide word).haltPC := by
  have hSetup := symSetupPhase_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide P hcnt htree
  have hRec := symRecognize_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide word
    L.recognition hB hRecTape hPin hPtr hDesc
  have hHitSetup := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 14 (.boardOff 23 (by decide)), .store 14 0, .copy 10 0,
      .constant 14 (.boardOff 15 (by decide)), .read 11 14,
      .constant 14 (.boardOff 12 (by decide)), .read 0 14,
      .constant 14 (.boardOff 13 (by decide)), .read 1 14,
      .constant 6 (symLit wide 1 (by decide)), .add 0 0 6, .add 1 1 6,
      .constant 14 (.boardOff 14 (by decide)), .read 2 14,
      .add 12 2 2, .add 12 12 2, .add 2 12 12,
      .constant 14 (symLit wide 13 (by decide)), .read 4 14,
      .constant 6 (symLit wide 2 (by decide)), .add 14 14 6, .read 7 14,
      .constant 6 (symLit wide 1 (by decide)), .add 14 14 6, .read 9 14,
      .add 14 14 6, .read 5 14, .add 14 14 6, .read 3 14,
      .add 14 14 6, .read 12 14, .add 2 12 2]
  let castTape := L.sameBoard ▸ L.read.tape
  have hCastStart : castTape.start = boardBase + 12 := (tape_cast_start L.sameBoard L.read.tape).trans hReadTape
  have hHitSetupRaw : (RamQuotientHitArgs.setup (hi := hi) (hw := hw) (by omega) castTape L.scratch word
      L.recognition.descriptor).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 14 ⟨L.recognition.search.board.base.val + 23,
            Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 23 < 24) _) L.scratch.fits) word⟩,
         .store 14 0, .copy 10 0,
         .constant 14 ⟨castTape.start + 3,
            Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 11) _) castTape.fits) word⟩, .read 11 14,
         .constant 14 ⟨castTape.start + 0,
            Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 11) _) castTape.fits) word⟩, .read 0 14,
         .constant 14 ⟨castTape.start + 1,
            Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 11) _) castTape.fits) word⟩, .read 1 14,
         .constant 6 ⟨1, by omega⟩, .add 0 0 6, .add 1 1 6,
         .constant 14 ⟨castTape.start + 2,
            Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 11) _) castTape.fits) word⟩, .read 2 14,
         .add 12 2 2, .add 12 12 2, .add 2 12 12,
         .constant 14 L.recognition.descriptor, .read 4 14,
         .constant 6 ⟨2, by omega⟩, .add 14 14 6, .read 7 14,
         .constant 6 ⟨1, by omega⟩, .add 14 14 6, .read 9 14,
         .add 14 14 6, .read 5 14, .add 14 14 6, .read 3 14,
         .add 14 14 6, .read 12 14, .add 2 12 2]).code := rfl
  have hHitSetupEq : (symHitArgsSetup wide).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamQuotientHitArgs.setup (hi := hi) (hw := hw) (by omega) castTape L.scratch word
        L.recognition.descriptor).code := by
    have h13 : (⟨13, Nat.lt_of_le_of_lt (by decide : 13 ≤ 28) wide⟩ : Word bits) =
        L.recognition.descriptor := Fin.ext hDesc.symm
    dsimp only [symHitArgsSetup]; rw [hHitSetup.1, hHitSetupRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, symLit, hB, hCastStart, h13, Nat.add_assoc]
  have hPairInt := symPairIntervals_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd wide word L.read pos
    (by rw [L.sameBoard, hB]) hReadTape hDropPin hDropPtr hDir hLow hHigh hReadPtr
  have hHitRec := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd
    (bits := bits) [.constant 4 (.boardOff 23 (by decide)), .read 4 4]
  have hHitRecRaw : (RamQuotientHitArgs.recover (hi := hi) (hw := hw) L.scratch word).code =
      (opsPhase (hi := hi) (hw := hw)
        [.constant 4 ⟨L.recognition.search.board.base.val + 23,
          Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 23 < 24) _) L.scratch.fits) word⟩, .read 4 4]).code := rfl
  have hHitRecEq : (symHitArgsRecover (bits := bits)).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamQuotientHitArgs.recover (hi := hi) (hw := hw) L.scratch word).code := by
    dsimp only [symHitArgsRecover]; rw [hHitRec.1, hHitRecRaw]
    apply congrArg (fun l => (opsPhase (hi := hi) (hw := hw) l).code)
    simp [SymOp.eval, SymWord.eval, hB]
  have hHit := symLink_eval boardBase dropKeys hb hd _ _ _ _ hHitSetupEq
    (symLink_eval boardBase dropKeys hb hd _ _ _ _ hPairInt.1 hHitRecEq hPairInt.2 hHitRec.2).1
    hHitSetup.2 (symLink_eval boardBase dropKeys hb hd _ _ _ _ hPairInt.1 hHitRecEq hPairInt.2 hHitRec.2).2
  have hMiss := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.constant 4 (.lit 0)]
  have hSelHit := symBranch_eval boardBase dropKeys hb hd (liftReg 5) (liftReg 0) _ _ _ _ hHit.1 hMiss.1
  have hZ5 := symOfOps_eval (hi := hi) (hw := hw) boardBase dropKeys hb hd (bits := bits) [.constant 5 (.lit 0)]
  have hReaderCode : (SymPhase.pipeline [symRecognize wide, SymPhase.ofOps [.constant 5 (.lit 0)], symSelectHit wide]).code.map
      (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd) =
      (RamQuotientReader.phase (hi := hi) (hw := hw) L pos (by omega) word).code := by
    have hTarget : (RamQuotientReader.phase (hi := hi) (hw := hw) L pos (by omega) word).code =
        pipeline [RamPairRecognize.phase L.recognition (by omega) word,
          opsPhase [.constant 5 0],
          Compare.branch (liftReg 5) (liftReg 0)
            ((RamQuotientHitArgs.setup (by omega) castTape L.scratch word L.recognition.descriptor).link
              ((Occurrence.RamPair.phase L.read pos (by omega) word).link
                (RamQuotientHitArgs.recover L.scratch word))).code
            (opsPhase [.constant 4 0]).code] := rfl
    rw [hTarget]
    apply symPipeline_eval
    exact .cons hRec.1 hRec.2 (.cons hZ5.1 hZ5.2 (.cons hSelHit.1 hSelHit.2 .nil))
  have s1 : (symRecognize (bits := bits) wide).code.size =
      (RamPairRecognize.phase (hi := hi) (hw := hw) L.recognition (by omega) word).code.size := by
    simpa [Array.size_map] using congrArg Array.size hRec.1
  have s2 : (SymPhase.ofOps (bits := bits) [.constant 5 (.lit 0)]).code.size =
      (opsPhase (hi := hi) (hw := hw) [.constant 5 0]).code.size := by
    simpa [Array.size_map, SymOp.eval, SymWord.eval] using congrArg Array.size hZ5.1
  have s3 : (symSelectHit (bits := bits) wide).code.size =
      (Compare.branch (liftReg 5) (liftReg 0)
        ((RamQuotientHitArgs.setup (hi := hi) (hw := hw) (by omega) castTape L.scratch word L.recognition.descriptor).link
          ((Occurrence.RamPair.phase L.read pos (by omega) word).link
            (RamQuotientHitArgs.recover L.scratch word))).code
        (opsPhase (hi := hi) (hw := hw) [.constant 4 0]).code).code.size := by
    dsimp only [symSelectHit, symHit]
    simpa [Array.size_map, SymOp.eval, SymWord.eval] using congrArg Array.size hSelHit.1
  have hReaderHalt : (SymPhase.pipeline [symRecognize wide, SymPhase.ofOps [.constant 5 (.lit 0)], symSelectHit wide]).haltPC =
      (RamQuotientReader.phase (hi := hi) (hw := hw) L pos (by omega) word).haltPC := by
    dsimp only [SymPhase.pipeline, SymPhase.link]
    rw [s1, s2, s3]
    rfl
  exact symLink_eval boardBase dropKeys hb hd _ _ _ _ hSetup.1 hReaderCode hSetup.2 hReaderHalt

end SymbolicLookup

/-! ### Board-Only Store Safety (`SymBoardSafe`) for M1 Uniform VM -/

section BoardSafe

open PaperB.RamDataSliceAdapter (liftCode liftCode_size liftCode_at liftCode_exit
  liftInstrAt scratchReg liftReg_ne_scratch)

def BoardStateFrame {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase : Nat) (s0 s : State (outerLayout bits inputCap workCap hi hw)) : Prop :=
  ∀ j, j < boardBase ∨ boardBase + 24 ≤ j → s.data[j]? = s0.data[j]?

theorem BoardStateFrame.refl {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase : Nat) (s : State (outerLayout bits inputCap workCap hi hw)) :
    BoardStateFrame boardBase s s :=
  fun _ _ => rfl

theorem BoardStateFrame.trans {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {boardBase : Nat} {s0 s1 s2 : State (outerLayout bits inputCap workCap hi hw)}
    (h12 : BoardStateFrame boardBase s1 s2) (h01 : BoardStateFrame boardBase s0 s1) :
    BoardStateFrame boardBase s0 s2 :=
  fun j hj => (h12 j hj).trans (h01 j hj)

private theorem advance_eq_some {bits : Nat} {L : Layout bits} {code : Program L}
    {u t : State L} {p : Nat} (h : advance code u p = some (.next t)) :
    p < code.size ∧ t = { u with pc := p } := by
  unfold advance at h
  split at h
  · next hp => exact ⟨hp, Transition.next.inj (Option.some.inj h).symm⟩
  · cases h

private theorem step_preserves_frame_nonstore {bits : Nat} {L : Layout bits}
    {code : Program L} {input : Input L} {s t : State L} {boardBase : Nat}
    (hStep : step code input s = some (.next t))
    (hNotStore : ∀ a v, code[s.pc]? ≠ some (.storeData a v)) :
    ∀ j, j < boardBase ∨ boardBase + 24 ≤ j → t.data[j]? = s.data[j]? := by
  intro j _
  cases hAt : code[s.pc]? with
  | none => simp [step, hAt] at hStep
  | some ins =>
      cases ins with
      | imm d w =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep; obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | mov d x =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep; obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | add d x y =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep; obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | sub d x y =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep; obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | band d x y =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep; obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | shr1 d x =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep; obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | loadInput d a =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep
          cases hRd : input.words[(readReg s a).val]? <;> simp [hRd] at hStep
          obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | loadData d a =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep
          cases hRd : s.data[(readReg s a).val]? <;> simp [hRd] at hStep
          obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | storeData a v => exact absurd hAt (hNotStore a v)
      | branchLt x y tf ff =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep; obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | goto d =>
          simp only [step, Bind.bind, Option.bind, hAt] at hStep; obtain ⟨_, rfl⟩ := advance_eq_some hStep; rfl
      | halt => simp [step, Bind.bind, Option.bind, hAt] at hStep

private theorem step_preserves_frame_store {bits : Nat} {L : Layout bits}
    {code : Program L} {input : Input L} {s t : State L} {boardBase : Nat}
    (hStep : step code input s = some (.next t))
    (hStore : ∀ a v, code[s.pc]? = some (.storeData a v) →
      boardBase ≤ (readReg s a).val ∧ (readReg s a).val < boardBase + 24) :
    ∀ j, j < boardBase ∨ boardBase + 24 ≤ j → t.data[j]? = s.data[j]? := by
  cases hAt : code[s.pc]? with
  | none => intro j _; simp [step, Bind.bind, Option.bind, hAt] at hStep
  | some ins =>
      cases ins with
      | storeData a v =>
          intro j hj
          have hRng := hStore a v hAt
          simp only [step, Bind.bind, Option.bind, hAt] at hStep
          by_cases hi : (readReg s a).val < s.data.size
          · rw [dite_eq_left hi] at hStep
            obtain ⟨_, rfl⟩ := advance_eq_some hStep
            rw [Array.getElem?_set]; split <;> first | omega | rfl
          · rw [dite_eq_right hi] at hStep; cases hStep
      | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _ | loadInput _ _ | loadData _ _ | branchLt _ _ _ _ | goto _ | halt =>
          exact step_preserves_frame_nonstore hStep (by intro a v h; rw [hAt] at h; cases h)

def symJumpsOk {bits : Nat} (hi : Nat) : SymInstr bits → Prop
  | .fixed (.branchLt _ _ t f) => t < hi ∧ f < hi
  | .fixed (.goto d) => d < hi
  | _ => True

private theorem symJumpsOk_mono {bits : Nat} {hi₁ hi₂ : Nat} (hle : hi₁ ≤ hi₂) {s : SymInstr bits}
    (h : symJumpsOk hi₁ s) : symJumpsOk hi₂ s := by
  cases s with
  | fixed op => cases op <;> simp only [symJumpsOk] at h ⊢ <;> omega
  | immBoard _ _ _ => trivial
  | immDropKeys _ => trivial

private def JumpsInBounds {bits : Nat} {L : Layout bits} (code : Program L) : Prop :=
  ∀ i (_hi : i < code.size), match code[i] with
    | .branchLt _ _ t f => t < code.size ∧ f < code.size
    | .goto d => d < code.size
    | _ => True

private theorem nonhalt_pc_lt {bits : Nat} {L : Layout bits}
    {code : Program L} {input : Input L} {s t : State L}
    (hJumps : JumpsInBounds code)
    (hs : s.pc < code.size)
    (hLast : code[code.size - 1]? = some .halt)
    (hst : step code input s = some (.next t)) :
    t.pc < code.size := by
  have hJu := hJumps s.pc hs
  have hNeLast : s.pc ≠ code.size - 1 := by
    intro heq
    have hf : code[s.pc]? = some .halt := by rw [heq]; exact hLast
    simp [step, Bind.bind, Option.bind, hf] at hst
  cases hAt : code[s.pc] with
  | loadInput _ addr =>
      simp only [step, Bind.bind, Option.bind, Array.getElem?_eq_getElem hs, hAt] at hst
      cases hRd : input.words[(readReg s addr).val]? <;> simp [hRd] at hst
      obtain ⟨_, rfl⟩ := advance_eq_some hst; omega
  | loadData _ addr =>
      simp only [step, Bind.bind, Option.bind, Array.getElem?_eq_getElem hs, hAt] at hst
      cases hRd : s.data[(readReg s addr).val]? <;> simp [hRd] at hst
      obtain ⟨_, rfl⟩ := advance_eq_some hst; omega
  | storeData addr _ =>
      simp only [step, Bind.bind, Option.bind, Array.getElem?_eq_getElem hs, hAt] at hst
      by_cases hi : (readReg s addr).val < s.data.size
      · rw [dite_eq_left hi] at hst; obtain ⟨_, rfl⟩ := advance_eq_some hst; omega
      · rw [dite_eq_right hi] at hst; cases hst
  | branchLt _ _ ltPC gePC =>
      simp only [step, Bind.bind, Option.bind, Array.getElem?_eq_getElem hs, hAt] at hst
      simp only [hAt] at hJu
      obtain ⟨_, rfl⟩ := advance_eq_some hst
      cases PaperB.WordOps.ltb _ _ <;> simp <;> omega
  | goto d =>
      simp only [step, Bind.bind, Option.bind, Array.getElem?_eq_getElem hs, hAt] at hst
      simp only [hAt] at hJu
      obtain ⟨_, rfl⟩ := advance_eq_some hst; exact hJu
  | halt =>
      simp only [step, Bind.bind, Option.bind, Array.getElem?_eq_getElem hs, hAt] at hst
      cases hst
  | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _ =>
      simp only [step, Bind.bind, Option.bind, Array.getElem?_eq_getElem hs, hAt] at hst
      obtain ⟨_, rfl⟩ := advance_eq_some hst; omega

private theorem step_relocated_back {bits : Nat} {L : Layout bits}
    {prog B : Program L} (off : Nat)
    (hJumpsB : JumpsInBounds B)
    (hLastB : B[B.size - 1]? = some .halt)
    (input : Input L) {uB t : State L} (huBLt : uB.pc < B.size)
    (hNeHalt : B[uB.pc] ≠ .halt)
    (hFetchProg : prog[off + uB.pc]? = some (relocateInstr off B[uB.pc]))
    (hut : step prog input (relocateStatePC off uB) = some (.next t)) :
    ∃ tB : State L, step B input uB = some (.next tB) ∧ t = relocateStatePC off tB := by
  have hNeLast : uB.pc ≠ B.size - 1 := by
    intro heq
    have hf : B[uB.pc]? = some .halt := by rw [heq]; exact hLastB
    rw [Array.getElem?_eq_getElem huBLt] at hf
    exact hNeHalt (Option.some.inj hf)
  have hFetchB : B[uB.pc]? = some B[uB.pc] := Array.getElem?_eq_getElem huBLt
  have hJu := hJumpsB uB.pc huBLt
  have hSuccLt : uB.pc + 1 < B.size := by omega
  cases hIns : B[uB.pc] with
  | loadInput d addr =>
      simp only [hIns, relocateInstr, step, Bind.bind, Option.bind, relocateStatePC, hFetchProg, hFetchB] at hut ⊢
      cases hRd : input.words[(readReg { uB with pc := off + uB.pc } addr).val]? with
      | none => rw [hRd] at hut; cases hut
      | some val =>
          rw [hRd] at hut
          obtain ⟨_, rfl⟩ := advance_eq_some hut
          have hRd' : input.words[(readReg uB addr).val]? = some val := hRd
          refine ⟨{ writeReg uB d val with pc := uB.pc + 1 }, ?_, ?_⟩
          · simp [hRd', advance, hSuccLt]
          · simp [Nat.add_assoc]; exact ⟨rfl, rfl⟩
  | loadData d addr =>
      simp only [hIns, relocateInstr, step, Bind.bind, Option.bind, relocateStatePC, hFetchProg, hFetchB] at hut ⊢
      cases hRd : uB.data[(readReg { uB with pc := off + uB.pc } addr).val]? with
      | none => rw [hRd] at hut; cases hut
      | some val =>
          rw [hRd] at hut
          obtain ⟨_, rfl⟩ := advance_eq_some hut
          have hRd' : uB.data[(readReg uB addr).val]? = some val := hRd
          refine ⟨{ writeReg uB d val with pc := uB.pc + 1 }, ?_, ?_⟩
          · simp [hRd', advance, hSuccLt]
          · simp [Nat.add_assoc]; exact ⟨rfl, rfl⟩
  | storeData a v =>
      simp only [hIns, relocateInstr, step, Bind.bind, Option.bind, relocateStatePC, hFetchProg, hFetchB] at hut ⊢
      by_cases hi : (readReg uB a).val < uB.data.size
      · have hi' : (readReg { uB with pc := off + uB.pc } a).val < uB.data.size := hi
        simp only [hi', ↓reduceDIte] at hut
        obtain ⟨_, rfl⟩ := advance_eq_some hut
        let tBStore : State L := {
          regs := uB.regs
          data := uB.data.set (readReg uB a).val (readReg uB v) hi
          pc := uB.pc + 1
          regs_size := uB.regs_size
          data_size := by simp [uB.data_size]
        }
        refine ⟨tBStore, ?_, ?_⟩
        · simp [tBStore, advance, hSuccLt, hi]
        · simp only [tBStore, Nat.add_assoc]; rfl
      · have hi' : ¬ (readReg { uB with pc := off + uB.pc } a).val < uB.data.size := hi
        simp only [hi', ↓reduceDIte] at hut; cases hut
  | branchLt x y ltPC gePC =>
      simp only [hIns, relocateInstr, step, Bind.bind, Option.bind, relocateStatePC, hFetchProg, hFetchB] at hut ⊢
      simp only [hIns] at hJu
      obtain ⟨_, rfl⟩ := advance_eq_some hut
      by_cases hCmp : PaperB.WordOps.ltb (readReg uB x) (readReg uB y)
      · have hCmp' : PaperB.WordOps.ltb (readReg { uB with pc := off + uB.pc } x) (readReg { uB with pc := off + uB.pc } y) = true := hCmp
        simp only [hCmp', ↓reduceIte]
        refine ⟨{ uB with pc := ltPC }, ?_, ?_⟩
        · simp [hCmp, advance, hJu.1]
        · rfl
      · have hCmp' : PaperB.WordOps.ltb (readReg { uB with pc := off + uB.pc } x) (readReg { uB with pc := off + uB.pc } y) = false :=
          Bool.eq_false_iff.mpr hCmp
        have hCmp'' : PaperB.WordOps.ltb (readReg uB x) (readReg uB y) = false := hCmp'
        simp only [hCmp', Bool.false_eq_true, ↓reduceIte]
        refine ⟨{ uB with pc := gePC }, ?_, ?_⟩
        · simp [hCmp'', Bool.false_eq_true, advance, hJu.2]
        · rfl
  | goto d =>
      simp only [hIns, relocateInstr, step, Bind.bind, Option.bind, relocateStatePC, hFetchProg, hFetchB] at hut ⊢
      simp only [hIns] at hJu
      obtain ⟨_, rfl⟩ := advance_eq_some hut
      refine ⟨{ uB with pc := d }, ?_, ?_⟩
      · simp [advance, hJu]
      · rfl
  | halt => exact absurd hIns hNeHalt
  | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _ =>
      simp only [hIns, relocateInstr, step, Bind.bind, Option.bind, relocateStatePC, hFetchProg, hFetchB] at hut ⊢
      obtain ⟨_, htEq⟩ := advance_eq_some hut
      let tB : State L := { t with pc := uB.pc + 1 }
      refine ⟨tB, ?_, ?_⟩
      · simp only [tB, htEq, advance, hSuccLt, ↓reduceIte, readReg, writeReg]
      · simp [tB, htEq, Nat.add_assoc]

def SymBoardSafe {bits : Nat} (c : Array (SymInstr bits)) : Prop :=
  0 < c.size ∧
  c[c.size - 1]? = some (.fixed .halt) ∧
  (∀ i (_hi : i < c.size), symJumpsOk c.size c[i]) ∧
  (∀ {inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {boardBase dropKeys : Nat} (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (_hBoardLo : 22 ≤ boardBase) (_hBoardHi : boardBase + 24 ≤ workCap)
    (input : Input (outerLayout bits inputCap workCap hi hw))
    (s0 : State (outerLayout bits inputCap workCap hi hw))
    (_h20 : (s0.data[20]?).map Fin.val = some (boardBase + 8))
    (_h21 : (s0.data[21]?).map Fin.val = some (boardBase + 8))
    (_hs0pc : s0.pc = 0)
    (k : Nat) (t : State (outerLayout bits inputCap workCap hi hw)),
    Steps (c.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)) input k s0 t →
    t.pc < c.size ∧ BoardStateFrame boardBase s0 t ∧
    (∀ a v, (c.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[t.pc]? = some (.storeData a v) →
      boardBase ≤ (reg t a).val ∧ (reg t a).val < boardBase + 24))

private theorem symBoardSafe_haltSingleton {bits : Nat} :
    SymBoardSafe (#[.fixed (.halt : Instr bits 16)]) := by
  refine ⟨by simp, rfl, ?_, fun hb hd _ _ input s0 _ _ hs0pc k t hst => ?_⟩
  · intro i hi
    have h0 : i = 0 := by simp at hi; omega
    subst h0; simp [symJumpsOk]
  cases hst with
  | zero =>
      refine ⟨by simp [hs0pc], BoardStateFrame.refl _ _, fun a v h => ?_⟩
      simp [hs0pc, symEval_fixed_halt] at h
  | cons h1 _ =>
      simp [step, Bind.bind, Option.bind, hs0pc, symEval_fixed_halt] at h1

private theorem steps_split_last {bits : Nat} {L : Layout bits}
    {code : Program L} {input : Input L} {k : Nat} {s0 t : State L}
    (hst : Steps code input (k + 1) s0 t) :
    ∃ u, Steps code input k s0 u ∧ step code input u = some (.next t) := by
  induction k generalizing s0 with
  | zero =>
      cases hst with | cons h1 hrest => cases hrest; exact ⟨s0, .zero s0, h1⟩
  | succ m ihm =>
      cases hst with | cons h1 hrest =>
        obtain ⟨u, hu, hlast⟩ := ihm hrest
        exact ⟨u, .cons h1 hu, hlast⟩

private theorem eval_jumps_ok {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    {c : Array (SymInstr bits)} (hJ : ∀ i (_hi : i < c.size), symJumpsOk c.size c[i]) :
    JumpsInBounds (L := outerLayout bits inputCap workCap hi hw)
      (c.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)) := by
  intro i hi'
  have hiC : i < c.size := by simpa using hi'
  rw [Array.getElem_map]
  simp only [Array.size_map]
  have hj := hJ i hiC
  cases hci : c[i] with
  | fixed op =>
      simp only [hci, symJumpsOk] at hj
      cases op <;> simp only [symEval, SymInstr.eval] at hj ⊢ <;> first | exact hj | trivial
  | immBoard d k hk => simp [symEval, SymInstr.eval]
  | immDropKeys d => simp [symEval, SymInstr.eval]

private theorem step_join_left {bits : Nat} {L : Layout bits}
    {A B : Program L} {haltPC : Nat} {hFits : haltPC < A.size}
    (hJumpsA : JumpsInBounds A)
    (hLastA : A[A.size - 1]? = some .halt)
    (input : Input L) {u t : State L} (huLt : u.pc < A.size) (hNeHaltPC : u.pc ≠ haltPC)
    (hut : step (join A B haltPC hFits) input u = some (.next t)) :
    step A input u = some (.next t) := by
  have hFetchEq : (join A B haltPC hFits)[u.pc]? = A[u.pc]? := by
    unfold join
    rw [Array.getElem?_append_left (by simp [Array.size_set, huLt]),
      Array.getElem?_set_ne hFits (Ne.symm hNeHaltPC)]
  have hAdv : ∀ s' p, p < A.size → advance (join A B haltPC hFits) s' p = some (.next t) →
      advance A s' p = some (.next t) := by
    intro s' p hp h
    obtain ⟨_, rfl⟩ := advance_eq_some h
    simp [advance, hp]
  have hJu := hJumpsA u.pc huLt
  have hNeLast : u.pc ≠ A.size - 1 := by
    intro heq
    have hF : (join A B haltPC hFits)[u.pc]? = some .halt := by rw [hFetchEq, heq]; exact hLastA
    simp [step, Bind.bind, Option.bind, hF] at hut
  have hSuccLt : u.pc + 1 < A.size := by omega
  have hFetchA : A[u.pc]? = some A[u.pc] := Array.getElem?_eq_getElem huLt
  have hFetchJ : (join A B haltPC hFits)[u.pc]? = some A[u.pc] := hFetchEq.trans hFetchA
  cases hIns : A[u.pc] with
  | loadInput _ addr =>
      simp only [step, Bind.bind, Option.bind, hFetchJ, hFetchA, hIns] at hut ⊢
      cases hRd : input.words[(readReg u addr).val]? <;> simp only [hRd] at hut ⊢
      · cases hut
      · exact hAdv _ _ hSuccLt hut
  | loadData _ addr =>
      simp only [step, Bind.bind, Option.bind, hFetchJ, hFetchA, hIns] at hut ⊢
      cases hRd : u.data[(readReg u addr).val]? <;> simp only [hRd] at hut ⊢
      · cases hut
      · exact hAdv _ _ hSuccLt hut
  | storeData a _ =>
      simp only [step, Bind.bind, Option.bind, hFetchJ, hFetchA, hIns] at hut ⊢
      by_cases hi : (readReg u a).val < u.data.size
      · simp only [hi, ↓reduceDIte] at hut ⊢; exact hAdv _ _ hSuccLt hut
      · simp only [hi, ↓reduceDIte] at hut; cases hut
  | branchLt x y _ _ =>
      simp only [step, Bind.bind, Option.bind, hFetchJ, hFetchA, hIns] at hut ⊢
      simp only [hIns] at hJu
      apply hAdv _ _ _ hut
      cases PaperB.WordOps.ltb (readReg u x) (readReg u y) <;> simp [hJu.1, hJu.2]
  | goto d =>
      simp only [step, Bind.bind, Option.bind, hFetchJ, hFetchA, hIns] at hut ⊢
      simp only [hIns] at hJu
      exact hAdv _ _ hJu hut
  | halt =>
      simp only [step, Bind.bind, Option.bind, hFetchJ, hIns] at hut; cases hut
  | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _ =>
      simp only [step, Bind.bind, Option.bind, hFetchJ, hFetchA, hIns] at hut ⊢
      exact hAdv _ _ hSuccLt hut

private theorem symBoardSafe_join {bits : Nat} {a b : Array (SymInstr bits)} {haltPC : Nat}
    (hFits : haltPC < a.size) (ha : SymBoardSafe a) (hb : SymBoardSafe b)
    (hAtHalt : a[haltPC]? = some (.fixed .halt)) :
    SymBoardSafe (symJoin a b haltPC hFits) := by
  have hLast : (symJoin a b haltPC hFits)[(symJoin a b haltPC hFits).size - 1]? = some (.fixed .halt) := by
    have hsz : (symJoin a b haltPC hFits).size = a.size + b.size := by simp [symJoin]
    rw [hsz]
    have hge : a.size ≤ a.size + b.size - 1 := by have := hb.1; omega
    unfold symJoin
    rw [Array.getElem?_append_right (by simpa using hge)]
    have hsub : a.size + b.size - 1 - (a.set haltPC (.fixed (.goto a.size)) hFits).size = b.size - 1 := by
      rw [Array.size_set]; omega
    rw [hsub, Array.getElem?_map, hb.2.1]; rfl
  refine ⟨by simp [symJoin]; have := ha.1; have := hb.1; omega, hLast, ?_, ?_⟩
  · intro i hi
    have hsz : (symJoin a b haltPC hFits).size = a.size + b.size := by simp [symJoin]
    have hGetElemOf : ∀ {x : SymInstr bits}, (symJoin a b haltPC hFits)[i]? = some x → (symJoin a b haltPC hFits)[i]'hi = x :=
      fun hx => Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hx)
    rw [hsz]
    by_cases hia : i < a.size
    · by_cases heq : haltPC = i
      · subst heq
        rw [hGetElemOf (by unfold symJoin; rw [Array.getElem?_append_left (by simp [hia]), Array.getElem?_set_self])]
        simp only [symJumpsOk]; have := hb.1; omega
      · rw [hGetElemOf (by
          unfold symJoin
          rw [Array.getElem?_append_left (by simp [hia]), Array.getElem?_set_ne hFits heq,
            Array.getElem?_eq_getElem hia])]
        exact symJumpsOk_mono (Nat.le_add_right _ _) (ha.2.2.1 i hia)
    · have hib : i - a.size < b.size := by simp [symJoin] at hi; omega
      have hjb := hb.2.2.1 (i - a.size) hib
      cases hbi : b[i - a.size] with
      | fixed op =>
          rw [hGetElemOf (by
            unfold symJoin
            rw [Array.getElem?_append_right (by simp; omega), Array.size_set, Array.getElem?_map,
              Array.getElem?_eq_getElem hib, hbi]; rfl)]
          rw [hbi] at hjb; cases op <;> simp only [symRelocate, relocateInstr, symJumpsOk] at hjb ⊢ <;> omega
      | immBoard d k hk =>
          rw [hGetElemOf (by
            unfold symJoin
            rw [Array.getElem?_append_right (by simp; omega), Array.size_set, Array.getElem?_map,
              Array.getElem?_eq_getElem hib, hbi]; rfl)]
          simp [symRelocate, symJumpsOk]
      | immDropKeys d =>
          rw [hGetElemOf (by
            unfold symJoin
            rw [Array.getElem?_append_right (by simp; omega), Array.size_set, Array.getElem?_map,
              Array.getElem?_eq_getElem hib, hbi]; rfl)]
          simp [symRelocate, symJumpsOk]
  · intro inputCap workCap hi hw boardBase dropKeys hb' hd hBoardLo hBoardHi input s0 h20 h21 hs0pc k t hst
    have hCodeEq : (symJoin a b haltPC hFits).map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb' hd) =
        join (L := outerLayout bits inputCap workCap hi hw)
          (a.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb' hd))
          (b.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb' hd))
          haltPC (by rw [Array.size_map]; exact hFits) :=
      symJoin_eval (hi := hi) (hw := hw) boardBase dropKeys hb' hd a b haltPC hFits
    rw [hCodeEq] at hst ⊢
    let A : Program (outerLayout bits inputCap workCap hi hw) :=
      a.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb' hd)
    let B : Program (outerLayout bits inputCap workCap hi hw) :=
      b.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb' hd)
    have hJumpsA : JumpsInBounds A :=
      eval_jumps_ok (inputCap := inputCap) (workCap := workCap) (hi := hi) (hw := hw) boardBase dropKeys hb' hd ha.2.2.1
    have hLastA : A[A.size - 1]? = some .halt := by
      simp only [A, Array.size_map, Array.getElem?_map, ha.2.1]; rfl
    have hJumpsB : JumpsInBounds B :=
      eval_jumps_ok (inputCap := inputCap) (workCap := workCap) (hi := hi) (hw := hw) boardBase dropKeys hb' hd hb.2.2.1
    have hLastB : B[B.size - 1]? = some .halt := by
      simp only [B, Array.size_map, Array.getElem?_map, hb.2.1]; rfl
    have hJoinSz : (symJoin a b haltPC hFits).size = A.size + B.size := by
      simp [symJoin, A, B]
    have hInv : (t.pc < A.size ∧ ∃ kA, Steps A input kA s0 t) ∨
        (A.size ≤ t.pc ∧ t.pc < A.size + B.size ∧
          ∃ m0 : State (outerLayout bits inputCap workCap hi hw),
            (∃ kA, Steps A input kA s0 m0) ∧ m0.pc = haltPC ∧
            ∃ (m : State (outerLayout bits inputCap workCap hi hw)) (tB : State (outerLayout bits inputCap workCap hi hw)) (kB : Nat),
              m.pc = 0 ∧ m.data = m0.data ∧ m.regs = m0.regs ∧
              Steps B input kB m tB ∧ t = relocateStatePC A.size tB) := by
      induction k generalizing t with
      | zero =>
          cases hst
          have hApos : 0 < A.size := by simpa [A] using ha.1
          exact Or.inl ⟨by omega, 0, .zero s0⟩
      | succ k ih =>
          obtain ⟨u, hsu, hut⟩ := steps_split_last hst
          rcases ih u hsu with ⟨huLt, kA, hAu⟩ | ⟨huGe, huTop, m0, hm0, hm0pc, m, uB, kB, hmpc, hmdata, hmregs, hBu, huEq⟩
          · have hFetchU : (join A B haltPC (by rw [Array.size_map]; exact hFits))[u.pc]? =
                if u.pc = haltPC then some (.goto A.size) else A[u.pc]? := by
              unfold join
              rw [Array.getElem?_append_left (by simp [huLt])]
              by_cases heq : u.pc = haltPC
              · subst heq; simp
              · rw [Array.getElem?_set]; simp [Ne.symm heq, heq]
            by_cases hAtHalt : u.pc = haltPC
            · simp only [step, Bind.bind, Option.bind] at hut
              rw [hAtHalt] at hFetchU hut
              simp only [↓reduceIte] at hFetchU
              rw [hFetchU] at hut
              obtain ⟨_, rfl⟩ := advance_eq_some hut
              let mNew : State (outerLayout bits inputCap workCap hi hw) := { u with pc := 0 }
              have hBPos : 0 < B.size := by simpa [B] using hb.1
              exact Or.inr ⟨Nat.le_refl _, by dsimp only; omega,
                u, ⟨kA, hAu⟩, hAtHalt, mNew, mNew, 0, rfl, rfl, rfl, .zero mNew, rfl⟩
            · simp only [hAtHalt, ↓reduceIte] at hFetchU
              have hStepA : step A input u = some (.next t) :=
                step_join_left hJumpsA hLastA input huLt hAtHalt hut
              have htLt : t.pc < A.size := nonhalt_pc_lt hJumpsA huLt hLastA hStepA
              exact Or.inl ⟨htLt, kA + 1, hAu.append (.cons hStepA (.zero t))⟩
          · have huBLt : uB.pc < B.size := by rw [huEq] at huTop; simp [relocateStatePC] at huTop; omega
            have hFetchJoin : (join A B haltPC (by rw [Array.size_map]; exact hFits))[A.size + uB.pc]? =
                some (relocateInstr A.size B[uB.pc]) := by
              unfold join
              rw [Array.getElem?_append_right (by simp)]
              have hsetSz : (A.set haltPC (.goto A.size) (by rw [Array.size_map]; exact hFits)).size = A.size :=
                Array.size_set _
              rw [hsetSz, Nat.add_sub_cancel_left, Array.getElem?_map,
                Array.getElem?_eq_getElem huBLt]; rfl
            have hNeHalt : B[uB.pc] ≠ .halt := by
              intro hH
              rw [huEq] at hut
              have hF := hFetchJoin; rw [hH] at hF
              simp only [step, Bind.bind, Option.bind, relocateStatePC] at hut
              rw [hF] at hut
              cases hut
            rw [huEq] at hut
            obtain ⟨tB, htStep, htEq⟩ := step_relocated_back A.size hJumpsB hLastB
              input huBLt hNeHalt hFetchJoin hut
            have htBLt : tB.pc < B.size := nonhalt_pc_lt hJumpsB huBLt hLastB htStep
            exact Or.inr ⟨by rw [htEq]; simp [relocateStatePC], by rw [htEq]; simp [relocateStatePC]; omega,
              m0, hm0, hm0pc, m, tB, kB + 1, hmpc, hmdata, hmregs,
              hBu.append (.cons htStep (.zero tB)), htEq⟩
    rcases hInv with ⟨htLt, kA, hAt⟩ | ⟨htGe, htTop, m0, ⟨kA, hm0⟩, hm0pc, m, tB, kB, hmpc, hmdata, hmregs, hBt, htEq⟩
    · obtain ⟨_, hFrame, hSt⟩ := ha.2.2.2 hb' hd hBoardLo hBoardHi input s0 h20 h21 hs0pc kA t hAt
      refine ⟨by rw [hJoinSz]; simp only [A, B, Array.size_map] at htLt ⊢; omega, hFrame, ?_⟩
      intro a' v hFetch
      unfold join at hFetch
      rw [Array.getElem?_append_left (by simp only [Array.size_set]; exact htLt)] at hFetch
      by_cases heq : haltPC = t.pc
      · subst heq; rw [Array.getElem?_set_self] at hFetch; cases hFetch
      · rw [Array.getElem?_set_ne (by rw [Array.size_map]; exact hFits) heq] at hFetch
        exact hSt a' v hFetch
    · obtain ⟨_, hFrameA, _⟩ := ha.2.2.2 hb' hd hBoardLo hBoardHi input s0 h20 h21 hs0pc kA m0 hm0
      have hmFrame : BoardStateFrame boardBase s0 m := by
        intro j hj; rw [hmdata]; exact hFrameA j hj
      have hm20 : (m.data[20]?).map Fin.val = some (boardBase + 8) := by
        rw [← h20]; exact congrArg (Option.map Fin.val) (hmFrame 20 (Or.inl (by omega)))
      have hm21 : (m.data[21]?).map Fin.val = some (boardBase + 8) := by
        rw [← h21]; exact congrArg (Option.map Fin.val) (hmFrame 21 (Or.inl (by omega)))
      obtain ⟨htBLt, hFrameB, hStB⟩ := hb.2.2.2 hb' hd hBoardLo hBoardHi input m hm20 hm21 hmpc kB tB hBt
      refine ⟨by rw [hJoinSz]; simp only [A, B, Array.size_map] at htTop ⊢; exact htTop, ?_, ?_⟩
      · intro j hj; rw [htEq]; exact (hFrameB j hj).trans (hmFrame j hj)
      · intro a' v hFetch
        unfold join at hFetch
        rw [Array.getElem?_append_right (by simp only [Array.size_set]; exact htGe)] at hFetch
        have hsetSz : (A.set haltPC (.goto A.size) (by rw [Array.size_map]; exact hFits)).size = A.size :=
          Array.size_set _
        rw [hsetSz, htEq, relocateStatePC, Nat.add_sub_cancel_left, Array.getElem?_map] at hFetch
        cases hBtFetch : B[tB.pc]? with
        | none => rw [hBtFetch] at hFetch; cases hFetch
        | some ins =>
            rw [hBtFetch] at hFetch
            simp only [Option.map_some, Option.some.injEq] at hFetch
            have hEqSt : ins = .storeData a' v := by
              cases ins with
              | storeData a1 v1 =>
                  simp [relocateInstr] at hFetch
                  rcases hFetch with ⟨rfl, rfl⟩; rfl
              | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _
              | loadInput _ _ | loadData _ _ | branchLt _ _ _ _ | goto _ | halt =>
                  simp [relocateInstr] at hFetch
            subst hEqSt
            have hRng := hStB a' v hBtFetch
            unfold reg readReg at hRng ⊢
            simp only [htEq, relocateStatePC]
            exact hRng

private theorem symBoardSafe_link {bits : Nat} {a b : SymPhase bits}
    (ha : SymBoardSafe a.code) (hb : SymBoardSafe b.code) :
    SymBoardSafe (a.link b).code :=
  symBoardSafe_join a.haltFits ha hb a.haltAt

private theorem steps_returnSlice {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {boardBase dropKeys : Nat} (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (hBoardLo : 22 ≤ boardBase) (hBoardHi : boardBase + 24 ≤ workCap)
    {prog : Program (outerLayout bits inputCap workCap hi hw)}
    {c : Array (SymInstr bits)} (hc : SymBoardSafe c)
    (entry done : Nat) (_hDoneLt : done < prog.size) (hDoneHalt : prog[done]? = some .halt)
    (hEntryDone : entry + c.size ≤ done)
    (hSlice : ∀ i (hi : i < c.size), prog[entry + i]? =
      some ((symReturnInstr entry done c[i]).eval boardBase dropKeys hb hd))
    (input : Input (outerLayout bits inputCap workCap hi hw))
    {s : State (outerLayout bits inputCap workCap hi hw)}
    (hspc : s.pc = entry)
    (h20 : (s.data[20]?).map Fin.val = some (boardBase + 8))
    (h21 : (s.data[21]?).map Fin.val = some (boardBase + 8))
    {k : Nat} {t : State (outerLayout bits inputCap workCap hi hw)}
    (hst : Steps prog input k s t) :
    (t.pc = done ∧ BoardStateFrame boardBase s t) ∨
    (t.pc < entry + c.size ∧
      ∃ (kC : Nat) (tC : State (outerLayout bits inputCap workCap hi hw)),
        Steps (c.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)) input kC
          { s with pc := 0 } tC ∧
        t = relocateStatePC entry tC ∧
        BoardStateFrame boardBase s t ∧
        (∀ a v, prog[t.pc]? = some (.storeData a v) →
          boardBase ≤ (reg t a).val ∧ (reg t a).val < boardBase + 24)) := by
  let C : Program (outerLayout bits inputCap workCap hi hw) :=
    c.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)
  have hJumpsC : JumpsInBounds C :=
    eval_jumps_ok (inputCap := inputCap) (workCap := workCap) (hi := hi) (hw := hw)
      boardBase dropKeys hb hd hc.2.2.1
  have hLastC : C[C.size - 1]? = some .halt := by
    simp only [C, Array.size_map, Array.getElem?_map, hc.2.1]; rfl
  let sC0 : State (outerLayout bits inputCap workCap hi hw) := { s with pc := 0 }
  induction k generalizing t with
  | zero =>
      cases hst
      have hcPos : 0 < c.size := hc.1
      have hFr : BoardStateFrame boardBase s s := BoardStateFrame.refl _ _
      have hRel : s = relocateStatePC entry sC0 := by
        rcases s with ⟨sp, sr, sd, srs, sds⟩; simp only at hspc; subst hspc; rfl
      refine Or.inr ⟨by omega, 0, sC0, .zero sC0, hRel, hFr, ?_⟩
      intro a v hFetch
      rw [hspc] at hFetch
      have h0Sl := hSlice 0 hcPos
      rw [Nat.add_zero, hFetch] at h0Sl
      have hc0 := Option.some.inj h0Sl.symm
      cases hIns0 : c[0] with
      | fixed op =>
          rw [hIns0] at hc0
          cases op with
          | storeData a' v' =>
              simp only [symReturnInstr, SymInstr.eval] at hc0
              have hC0 : C[0]? = some (.storeData a' v') := by
                dsimp only [C]
                rw [Array.getElem?_map, Array.getElem?_eq_getElem hcPos, hIns0]
                rfl
              have hRng0 := (hc.2.2.2 hb hd hBoardLo hBoardHi input sC0 h20 h21 rfl 0 sC0 (.zero sC0)).2.2 a' v' hC0
              rcases hc0 with ⟨rfl, rfl⟩
              exact hRng0
          | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _
          | loadInput _ _ | loadData _ _ | branchLt _ _ _ _ | goto _ | halt =>
              simp only [symReturnInstr, SymInstr.eval] at hc0
              cases hc0
      | immBoard _ _ _ => rw [hIns0] at hc0; simp only [symReturnInstr, SymInstr.eval] at hc0; cases hc0
      | immDropKeys _ => rw [hIns0] at hc0; simp only [symReturnInstr, SymInstr.eval] at hc0; cases hc0
  | succ k ih =>
      obtain ⟨u, hsu, hut⟩ := steps_split_last hst
      rcases ih hsu with ⟨hudone, _⟩ | ⟨huLt, kC, uC, hCu, huEq, hFrU, _⟩
      · rw [← hudone] at hDoneHalt
        simp [step, Bind.bind, Option.bind, hDoneHalt] at hut
      · have huCLt : uC.pc < c.size := by
          clear huEq hut ih hsu
          induction kC generalizing uC with
          | zero => cases hCu; exact hc.1
          | succ m ihm =>
              obtain ⟨vC, hvC, hvt⟩ := steps_split_last hCu
              have hvt' : step C input vC = some (.next uC) := hvt
              have := nonhalt_pc_lt hJumpsC (by simpa [C] using ihm vC hvC) hLastC hvt'
              simpa [C] using this
        have hSlU := hSlice uC.pc huCLt
        have huCLt' : uC.pc < C.size := by simpa [C] using huCLt
        rw [huEq] at hut
        have hAtHalt : c[uC.pc] = .fixed .halt → t.pc = done ∧ BoardStateFrame boardBase s t := by
          intro hH
          have hP := hSlU; rw [hH] at hP
          simp only [symReturnInstr, SymInstr.eval, step, Bind.bind, Option.bind, relocateStatePC, hP] at hut
          obtain ⟨_, rfl⟩ := advance_eq_some hut
          exact ⟨rfl, fun j hj => by rw [huEq] at hFrU; exact hFrU j hj⟩
        by_cases hIsHalt : c[uC.pc] = .fixed .halt
        · exact Or.inl (hAtHalt hIsHalt)
        · have hNeHaltC : C[uC.pc] ≠ .halt := by
            intro hH
            have hGet : C[uC.pc] = c[uC.pc].eval boardBase dropKeys hb hd := by
              dsimp only [C]; rw [Array.getElem_map]; rfl
            rw [hH] at hGet
            cases hci : c[uC.pc] with
            | fixed op =>
                rw [hci] at hGet
                cases op with
                | halt => exact hIsHalt hci
                | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _
                | loadInput _ _ | loadData _ _ | storeData _ _ | branchLt _ _ _ _ | goto _ =>
                    simp [SymInstr.eval] at hGet
            | immBoard _ _ _ => rw [hci] at hGet; simp [SymInstr.eval] at hGet
            | immDropKeys _ => rw [hci] at hGet; simp [SymInstr.eval] at hGet
          have hFetchRel : prog[entry + uC.pc]? = some (relocateInstr entry C[uC.pc]) := by
            rw [hSlU]
            have hGet : C[uC.pc] = symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd c[uC.pc] := by
              dsimp only [C]; rw [Array.getElem_map]
            rw [hGet]
            congr 1
            change symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd (symReturnInstr entry done c[uC.pc]) = _
            rw [symEval_returnInstr]
            have hNe' : symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd c[uC.pc] ≠ .halt := by
              rw [← hGet]; exact hNeHaltC
            cases hEv : symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd c[uC.pc] with
            | halt => exact absurd hEv hNe'
            | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _
            | loadInput _ _ | loadData _ _ | storeData _ _ | branchLt _ _ _ _ | goto _ => rfl
          obtain ⟨tC, htStep, htEq⟩ := step_relocated_back entry hJumpsC hLastC
            input huCLt' hNeHaltC hFetchRel hut
          have hCt : Steps C input (kC + 1) sC0 tC := hCu.append (.cons htStep (.zero tC))
          obtain ⟨htCLt, hFrC, hStC⟩ := hc.2.2.2 hb hd hBoardLo hBoardHi input sC0 h20 h21 rfl (kC + 1) tC hCt
          have hFrT : BoardStateFrame boardBase s t := by
            intro j hj; rw [htEq]; exact hFrC j hj
          refine Or.inr ⟨by rw [htEq]; simp [relocateStatePC]; omega, kC + 1, tC, hCt, htEq, hFrT, ?_⟩
          intro a v hFetchT
          rw [htEq, relocateStatePC] at hFetchT
          have hSlT := hSlice tC.pc htCLt
          rw [hFetchT] at hSlT
          have hEqIns := Option.some.inj hSlT.symm
          have hCtFetch : C[tC.pc]? = some (.storeData a v) := by
            dsimp only [C]
            rw [Array.getElem?_map, Array.getElem?_eq_getElem htCLt, Option.map_some]
            congr 1
            have hEv : symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd
                (symReturnInstr entry done c[tC.pc]) = .storeData a v := hEqIns
            rw [symEval_returnInstr] at hEv
            cases hS : symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd c[tC.pc] with
            | storeData a1 v1 =>
                rw [hS] at hEv
                simp only [relocateInstr] at hEv
                exact hEv
            | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _
            | loadInput _ _ | loadData _ _ | branchLt _ _ _ _ | goto _ | halt =>
                rw [hS] at hEv; simp only [relocateInstr] at hEv; cases hEv
          have hRng := hStC a v hCtFetch
          unfold reg readReg at hRng ⊢
          simp only [htEq, relocateStatePC]
          exact hRng

private theorem symReturnInstr_jumpsOk {bits : Nat} (entry done bound total : Nat)
    (hBound : entry + bound ≤ total) (hDone : done < total)
    {s : SymInstr bits} (hs : symJumpsOk bound s) :
    symJumpsOk total (symReturnInstr entry done s) := by
  cases s with
  | fixed op => cases op <;> simp only [symJumpsOk] at hs <;> simp only [symReturnInstr, symRelocate, relocateInstr, symJumpsOk] <;> omega
  | immBoard _ _ _ => simp [symReturnInstr, symRelocate, symJumpsOk]
  | immDropKeys _ => simp [symReturnInstr, symRelocate, symJumpsOk]

private theorem symBoardSafe_normalize {bits : Nat} {a : Array (SymInstr bits)}
    (ha : SymBoardSafe a) : SymBoardSafe (SymPhase.normalize a).code := by
  have hSz : (SymPhase.normalize a).code.size = a.size + 1 := by
    simp [SymPhase.normalize]
  have hLast : (SymPhase.normalize a).code[(SymPhase.normalize a).code.size - 1]? = some (.fixed .halt) := by
    rw [hSz, Nat.add_sub_cancel]; exact (SymPhase.normalize a).haltAt
  refine ⟨by rw [hSz]; omega, hLast, ?_, ?_⟩
  · intro i hi
    rw [hSz] at hi ⊢
    by_cases hia : i < a.size
    · have hGet : (SymPhase.normalize a).code[i]? = some (symReturnInstr 0 a.size a[i]) := by
        dsimp only [SymPhase.normalize]
        rw [Array.getElem?_append_left (by simp [hia]), Array.getElem?_map,
          Array.getElem?_eq_getElem hia]; rfl
      rw [Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans hGet)]
      exact symReturnInstr_jumpsOk 0 a.size a.size (a.size + 1) (by omega) (by omega) (ha.2.2.1 i hia)
    · have heq : i = a.size := by omega
      subst heq
      have hGet : (SymPhase.normalize a).code[a.size]? = some (.fixed .halt) := by
        dsimp only [SymPhase.normalize]
        rw [Array.getElem?_append_right (by simp), Array.size_map, Nat.sub_self]; rfl
      rw [Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans hGet)]; simp [symJumpsOk]
  · intro inputCap workCap hi hw boardBase dropKeys hb hd hBoardLo hBoardHi input s0 h20 h21 hs0pc k t hst
    have hDoneHalt : ((SymPhase.normalize a).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[a.size]? = some .halt := by
      rw [Array.getElem?_map]
      exact congrArg (Option.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)) (SymPhase.normalize a).haltAt
    have hSl : ∀ i (hiA : i < a.size),
        ((SymPhase.normalize a).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[0 + i]? =
          some ((symReturnInstr 0 a.size a[i]).eval boardBase dropKeys hb hd) := by
      intro i hiA
      rw [Nat.zero_add, Array.getElem?_map]
      dsimp only [SymPhase.normalize]
      rw [Array.getElem?_append_left (by simp [hiA]), Array.getElem?_map,
        Array.getElem?_eq_getElem hiA]; rfl
    rcases steps_returnSlice hb hd hBoardLo hBoardHi ha 0 a.size (by simp [hSz]) hDoneHalt (by omega) hSl
        input hs0pc h20 h21 hst with ⟨htdone, hFr⟩ | ⟨htLt, _, _, _, _, hFr, hSt⟩
    · refine ⟨by rw [htdone, hSz]; omega, hFr, fun a' v hFetch => ?_⟩
      rw [htdone, hDoneHalt] at hFetch; cases hFetch
    · refine ⟨by rw [hSz]; omega, hFr, hSt⟩

private theorem symBoardSafe_branch {bits : Nat} (x y : Fin 16)
    {st sf : Array (SymInstr bits)} (ht : SymBoardSafe st) (hf : SymBoardSafe sf) :
    SymBoardSafe (SymPhase.branch x y st sf).code := by
  let done := 1 + st.size + sf.size
  have hSz : (SymPhase.branch x y st sf).code.size = done + 1 := by
    simp [SymPhase.branch, done, Array.size_append]; omega
  have hLast : (SymPhase.branch x y st sf).code[(SymPhase.branch x y st sf).code.size - 1]? = some (.fixed .halt) := by
    rw [hSz, Nat.add_sub_cancel]; exact (SymPhase.branch x y st sf).haltAt
  refine ⟨by rw [hSz]; omega, hLast, ?_, ?_⟩
  · intro i hi
    have hiOrig : i < (SymPhase.branch x y st sf).code.size := hi
    rw [hSz] at hi ⊢
    by_cases h0 : i = 0
    · subst h0
      have hGet : (SymPhase.branch x y st sf).code[0]? = some (.fixed (.branchLt x y 1 (1 + st.size))) := by
        dsimp only [SymPhase.branch]
        rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
          Array.getElem?_append_left (by simp [Array.size_append]; omega),
          Array.getElem?_append_left (by simp)]; rfl
      rw [Option.some.inj ((Array.getElem?_eq_getElem hiOrig).symm.trans hGet)]
      simp only [symJumpsOk]; have := ht.1; have := hf.1; omega
    · by_cases hiT : i < 1 + st.size
      · have hGet : (SymPhase.branch x y st sf).code[i]? = some (symReturnInstr 1 done st[i - 1]) := by
          dsimp only [SymPhase.branch]
          rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
            Array.getElem?_append_left (by simp [Array.size_append]; omega),
            Array.getElem?_append_right (by simp; omega),
            Array.size_singleton, Array.getElem?_map, Array.getElem?_eq_getElem (by omega)]; rfl
        rw [Option.some.inj ((Array.getElem?_eq_getElem hiOrig).symm.trans hGet)]
        exact symReturnInstr_jumpsOk 1 done st.size (done + 1) (by omega) (by omega) (ht.2.2.1 (i - 1) (by omega))
      · by_cases hiF : i < done
        · have hGet : (SymPhase.branch x y st sf).code[i]? = some (symReturnInstr (1 + st.size) done sf[i - (1 + st.size)]) := by
            dsimp only [SymPhase.branch]
            rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
              Array.getElem?_append_right (by simp [Array.size_append]; omega),
              Array.size_append, Array.size_singleton, Array.size_map,
              Array.getElem?_map, Array.getElem?_eq_getElem (by omega)]; rfl
          rw [Option.some.inj ((Array.getElem?_eq_getElem hiOrig).symm.trans hGet)]
          exact symReturnInstr_jumpsOk (1 + st.size) done sf.size (done + 1) (by omega) (by omega)
            (hf.2.2.1 (i - (1 + st.size)) (by omega))
        · have heq : i = done := by omega
          subst heq
          have hGet : (SymPhase.branch x y st sf).code[done]? = some (.fixed .halt) := by
            dsimp only [SymPhase.branch]
            rw [Array.getElem?_append_right (by simp [Array.size_append]; omega)]
            have hPre : (#[SymInstr.fixed (.branchLt x y 1 (1 + st.size))] ++
                st.map (symReturnInstr 1 done) ++ sf.map (symReturnInstr (1 + st.size) done)).size = done := by
              simp [done, Array.size_append]; omega
            dsimp only [done] at hPre ⊢
            rw [hPre, Nat.sub_self]; rfl
          rw [Option.some.inj ((Array.getElem?_eq_getElem hiOrig).symm.trans hGet)]; simp [symJumpsOk]
  · intro inputCap workCap hi hw boardBase dropKeys hb hd hBoardLo hBoardHi input s0 h20 h21 hs0pc k t hst
    let prog := (SymPhase.branch x y st sf).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)
    have hDoneHalt : prog[done]? = some .halt := by
      dsimp only [prog]; rw [Array.getElem?_map]
      exact congrArg (Option.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)) (SymPhase.branch x y st sf).haltAt
    have hDoneLt : done < prog.size := by dsimp only [prog]; simp [Array.size_map, hSz]
    have hFetch0 : prog[0]? = some (.branchLt x y 1 (1 + st.size)) := by
      dsimp only [prog]
      rw [Array.getElem?_map]
      have hB0 : (SymPhase.branch x y st sf).code[0]? = some (.fixed (.branchLt x y 1 (1 + st.size))) := by
        dsimp only [SymPhase.branch]
        rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
          Array.getElem?_append_left (by simp [Array.size_append]; omega),
          Array.getElem?_append_left (by simp)]; rfl
      rw [hB0]; rfl
    cases k with
    | zero =>
        cases hst
        refine ⟨by rw [hs0pc, hSz]; omega, BoardStateFrame.refl _ _, fun a v hFetch => ?_⟩
        rw [hs0pc] at hFetch
        have hFetch0' : ((SymPhase.branch x y st sf).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[0]? =
            some (.branchLt x y 1 (1 + st.size)) := hFetch0
        rw [hFetch0'] at hFetch; cases hFetch
    | succ k' =>
        cases hst with | cons hStep0 hRest =>
        have hFetch0' : ((SymPhase.branch x y st sf).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[0]? =
            some (.branchLt x y 1 (1 + st.size)) := hFetch0
        simp only [step, Bind.bind, Option.bind, hs0pc, hFetch0'] at hStep0
        obtain ⟨_, rfl⟩ := advance_eq_some hStep0
        by_cases hCmp : PaperB.WordOps.ltb (readReg s0 x) (readReg s0 y)
        · simp only [hCmp, ↓reduceIte] at hRest
          change Steps prog input k' { s0 with pc := 1 } t at hRest
          have hSlT : ∀ i (hiT : i < st.size), prog[1 + i]? =
              some ((symReturnInstr 1 done st[i]).eval boardBase dropKeys hb hd) := by
            intro i hiT
            simp only [prog, Array.getElem?_map, SymPhase.branch]
            rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
              Array.getElem?_append_left (by simp [Array.size_append]; omega),
              Array.getElem?_append_right (by simp)]
            simp only [Array.size_singleton, Nat.add_sub_cancel_left, Array.getElem?_map,
              Array.getElem?_eq_getElem hiT]; rfl
          rcases steps_returnSlice hb hd hBoardLo hBoardHi ht 1 done hDoneLt hDoneHalt (by dsimp only [done]; omega)
              hSlT input (s := { s0 with pc := 1 }) rfl h20 h21 hRest with ⟨htdone, hFr⟩ | ⟨htLt, _, _, _, _, hFr, hSt⟩
          · refine ⟨by rw [htdone, hSz]; omega, hFr, fun a v hFetch => ?_⟩
            rw [htdone] at hFetch
            have hDH' : prog[done]? = some .halt := hDoneHalt
            dsimp only [prog] at hDH'
            rw [hDH'] at hFetch; cases hFetch
          · exact ⟨by rw [hSz]; omega, hFr, hSt⟩
        · have hCmp' : PaperB.WordOps.ltb (readReg s0 x) (readReg s0 y) = false := Bool.eq_false_iff.mpr hCmp
          simp only [hCmp', Bool.false_eq_true, ↓reduceIte] at hRest
          change Steps prog input k' { s0 with pc := 1 + st.size } t at hRest
          have hSlF : ∀ i (hiF : i < sf.size), prog[(1 + st.size) + i]? =
              some ((symReturnInstr (1 + st.size) done sf[i]).eval boardBase dropKeys hb hd) := by
            intro i hiF
            simp only [prog, Array.getElem?_map, SymPhase.branch]
            rw [Array.getElem?_append_left (by simp [Array.size_append]; omega),
              Array.getElem?_append_right (by simp [Array.size_append])]
            simp only [Array.size_append, Array.size_singleton, Array.size_map,
              show 1 + st.size + i - (1 + st.size) = i by omega,
              Array.getElem?_map, Array.getElem?_eq_getElem hiF]; rfl
          rcases steps_returnSlice hb hd hBoardLo hBoardHi hf (1 + st.size) done hDoneLt hDoneHalt (by dsimp only [done]; omega)
              hSlF input (s := { s0 with pc := 1 + st.size }) rfl h20 h21 hRest with ⟨htdone, hFr⟩ | ⟨htLt, _, _, _, _, hFr, hSt⟩
          · refine ⟨by rw [htdone, hSz]; omega, hFr, fun a v hFetch => ?_⟩
            rw [htdone] at hFetch
            have hDH' : prog[done]? = some .halt := hDoneHalt
            dsimp only [prog] at hDH'
            rw [hDH'] at hFetch; cases hFetch
          · exact ⟨by rw [hSz]; omega, hFr, hSt⟩

private theorem symBoardSafe_pipeline {bits : Nat} :
    ∀ (ps : List (SymPhase bits)),
      (∀ p ∈ ps, SymBoardSafe p.code) →
      SymBoardSafe (SymPhase.pipeline ps).code
  | [], _ => symBoardSafe_haltSingleton
  | p :: ps, h =>
      symBoardSafe_link (h p List.mem_cons_self)
        (symBoardSafe_pipeline ps (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem symBoardSafe_seedPipeline {bits : Nat} :
    ∀ (ps : List (SymPhase bits)),
      (∀ p ∈ ps, SymBoardSafe p.code) →
      SymBoardSafe (SymPhase.seedPipeline ps).code
  | [], _ => symBoardSafe_haltSingleton
  | p :: ps, h =>
      symBoardSafe_link (h p List.mem_cons_self)
        (symBoardSafe_seedPipeline ps (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-! #### Straight-Line `SymPhase.ofOps` Checker -/

private inductive AbsSymVal
  | top | lit (v : Nat) | boardOff (lo hi : Nat)
  deriving DecidableEq

private def stepAbsSymOp {bits : Nat} (env : Fin 15 → AbsSymVal) : SymOp bits → Bool × (Fin 15 → AbsSymVal)
  | .constant d (.lit w) => (true, fun r => if r = d then .lit w.val else env r)
  | .constant d (.boardOff k _) => (k < 24, fun r => if r = d then .boardOff k k else env r)
  | .constant d .dropKeys => (true, fun r => if r = d then .top else env r)
  | .copy d s => (true, fun r => if r = d then env s else env r)
  | .add d x y =>
      let res := match env x, env y with
        | .lit a, .lit b => if a + b ≤ 28 then .lit (a + b) else .top
        | .boardOff l h, .lit b => if h + b < 24 then .boardOff (l + b) (h + b) else .top
        | .lit a, .boardOff l h => if a + h < 24 then .boardOff (a + l) (a + h) else .top
        | _, _ => .top
      (true, fun r => if r = d then res else env r)
  | .subtract d _ _ => (true, fun r => if r = d then .top else env r)
  | .read d _ => (true, fun r => if r = d then .top else env r)
  | .store a _ =>
      let ok := match env a with | .boardOff _ hi => hi < 24 | _ => false
      (ok, env)

private def checkSymOpsAux {bits : Nat} (env : Fin 15 → AbsSymVal) : List (SymOp bits) → Bool
  | [] => true
  | op :: ops =>
      let (ok, env') := stepAbsSymOp env op
      ok && checkSymOpsAux env' ops

private def checkSymOps {bits : Nat} (ops : List (SymOp bits)) : Bool :=
  checkSymOpsAux (fun _ => .top) ops

private def SatAbsSym {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (boardBase : Nat) (s : State (outerLayout bits inputCap workCap hi hw))
    (env : Fin 15 → AbsSymVal) : Prop :=
  ∀ r : Fin 15, match env r with
    | .top => True
    | .lit v => (reg s (liftReg r)).val = v
    | .boardOff lo hi => boardBase + lo ≤ (reg s (liftReg r)).val ∧ (reg s (liftReg r)).val ≤ boardBase + hi

private theorem satAbsSym_step {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (wide : 28 < 2 ^ bits)
    (boardBase dropKeys : Nat) (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    (input : Input (outerLayout bits inputCap workCap hi hw))
    {s t : State (outerLayout bits inputCap workCap hi hw)}
    (env : Fin 15 → AbsSymVal) (hSat : SatAbsSym boardBase s env)
    (op : SymOp bits)
    (hStep : step #[((symOpToInstr op).eval boardBase dropKeys hb hd), .halt] input { s with pc := 0 } = some (.next t)) :
    SatAbsSym boardBase t (stepAbsSymOp env op).2 := by
  have hLiftRegEq : ∀ (a b : Fin 15), liftReg a = liftReg b → a = b :=
    fun a b h => Fin.ext (by simpa [liftReg] using congrArg Fin.val h)
  cases op with
  | constant d w =>
      cases w with
      | lit w =>
          simp only [step, Bind.bind, Option.bind] at hStep
          obtain ⟨_, rfl⟩ := advance_eq_some hStep
          intro r; by_cases hr : r = d <;> simp only [stepAbsSymOp, hr, ↓reduceIte]
          · simp [reg, readReg, writeReg]
          · have hne : (liftReg d).val ≠ (liftReg r).val := fun h => hr (hLiftRegEq d r (Fin.ext h)).symm
            have hrSat := hSat r
            cases hEr : env r <;> simp only [hEr] at hrSat ⊢
            · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
            · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
      | boardOff k hk =>
          simp only [step, Bind.bind, Option.bind] at hStep
          obtain ⟨_, rfl⟩ := advance_eq_some hStep
          intro r; by_cases hr : r = d <;> simp only [stepAbsSymOp, hr, ↓reduceIte]
          · simp [reg, readReg, writeReg]
          · have hne : (liftReg d).val ≠ (liftReg r).val := fun h => hr (hLiftRegEq d r (Fin.ext h)).symm
            have hrSat := hSat r
            cases hEr : env r <;> simp only [hEr] at hrSat ⊢
            · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
            · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
      | dropKeys =>
          simp only [step, Bind.bind, Option.bind] at hStep
          obtain ⟨_, rfl⟩ := advance_eq_some hStep
          intro r; by_cases hr : r = d
          · simp [stepAbsSymOp, hr]
          · simp only [stepAbsSymOp, hr, ↓reduceIte]
            have hne : (liftReg d).val ≠ (liftReg r).val := fun h => hr (hLiftRegEq d r (Fin.ext h)).symm
            have hrSat := hSat r
            cases hEr : env r <;> simp only [hEr] at hrSat ⊢
            · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
            · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
  | copy d s' =>
      simp only [step, Bind.bind, Option.bind] at hStep
      obtain ⟨_, rfl⟩ := advance_eq_some hStep
      intro r; by_cases hr : r = d <;> simp only [stepAbsSymOp, hr, ↓reduceIte]
      · have hsSat := hSat s'
        cases hEs : env s' <;> simp only [hEs] at hsSat ⊢
        · simp only [reg, readReg, writeReg, Array.getElem_set_self]; exact hsSat
        · simp only [reg, readReg, writeReg, Array.getElem_set_self]; exact hsSat
      · have hne : (liftReg d).val ≠ (liftReg r).val := fun h => hr (hLiftRegEq d r (Fin.ext h)).symm
        have hrSat := hSat r
        cases hEr : env r <;> simp only [hEr] at hrSat ⊢
        · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
        · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
  | add d x y =>
      simp only [step, Bind.bind, Option.bind] at hStep
      obtain ⟨_, rfl⟩ := advance_eq_some hStep
      intro r; by_cases hr : r = d <;> simp only [stepAbsSymOp, hr, ↓reduceIte]
      · have hx := hSat x; have hy := hSat y
        cases hex : env x <;> cases hey : env y <;> simp only [hex, hey] at hx hy ⊢
        · rename_i a b; by_cases hle : a + b ≤ 28
          · simp only [hle, ↓reduceIte, reg, readReg, writeReg, Array.getElem_set_self, PaperB.WordOps.add_val]
            unfold reg readReg at hx hy
            rw [hx, hy, Nat.mod_eq_of_lt (by omega)]
          · simp [hle]
        · rename_i a lo hi'; by_cases hlt : a + hi' < 24
          · simp only [hlt, ↓reduceIte, reg, readReg, writeReg, Array.getElem_set_self, PaperB.WordOps.add_val]
            unfold reg readReg at hx hy
            have hyLo := hy.1; have hyHi := hy.2
            rw [hx, Nat.mod_eq_of_lt (by omega)]
            omega
          · simp [hlt]
        · rename_i lo hi' b; by_cases hlt : hi' + b < 24
          · simp only [hlt, ↓reduceIte, reg, readReg, writeReg, Array.getElem_set_self, PaperB.WordOps.add_val]
            unfold reg readReg at hx hy
            have hxLo := hx.1; have hxHi := hx.2
            rw [hy, Nat.mod_eq_of_lt (by omega)]
            omega
          · simp [hlt]
        all_goals simp
      · have hne : (liftReg d).val ≠ (liftReg r).val := fun h => hr (hLiftRegEq d r (Fin.ext h)).symm
        have hrSat := hSat r
        cases hEr : env r <;> simp only [hEr] at hrSat ⊢
        · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
        · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
  | subtract d x y =>
      simp only [step, Bind.bind, Option.bind] at hStep
      obtain ⟨_, rfl⟩ := advance_eq_some hStep
      intro r; by_cases hr : r = d
      · simp [stepAbsSymOp, hr]
      · simp only [stepAbsSymOp, hr, ↓reduceIte]
        have hne : (liftReg d).val ≠ (liftReg r).val := fun h => hr (hLiftRegEq d r (Fin.ext h)).symm
        have hrSat := hSat r
        cases hEr : env r <;> simp only [hEr] at hrSat ⊢
        · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
        · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
  | read d a =>
      have h0 : (#[(symOpToInstr (.read d a)).eval boardBase dropKeys hb hd, .halt] :
          Program (outerLayout bits inputCap workCap hi hw))[0]? =
          some (.loadData (liftReg d) (liftReg a)) := rfl
      simp only [step, Bind.bind, Option.bind, h0] at hStep
      cases hrd : s.data[(readReg { s with pc := 0 } (liftReg a)).val]? with
      | none => rw [hrd] at hStep; cases hStep
      | some w =>
          rw [hrd] at hStep
          obtain ⟨_, rfl⟩ := advance_eq_some hStep
          intro r; by_cases hr : r = d
          · simp [stepAbsSymOp, hr]
          · simp only [stepAbsSymOp, hr, ↓reduceIte]
            have hne : (liftReg d).val ≠ (liftReg r).val := fun h => hr (hLiftRegEq d r (Fin.ext h)).symm
            have hrSat := hSat r
            cases hEr : env r <;> simp only [hEr] at hrSat ⊢
            · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
            · simp only [reg, readReg, writeReg]; rw [Array.getElem_set_ne _ _ hne]; exact hrSat
  | store a v =>
      have h0 : (#[(symOpToInstr (.store a v)).eval boardBase dropKeys hb hd, .halt] :
          Program (outerLayout bits inputCap workCap hi hw))[0]? =
          some (.storeData (liftReg a) (liftReg v)) := rfl
      simp only [step, Bind.bind, Option.bind, h0] at hStep
      by_cases hi : (readReg { s with pc := 0 } (liftReg a)).val < s.data.size
      · rw [dite_eq_left hi] at hStep
        obtain ⟨_, rfl⟩ := advance_eq_some hStep
        exact hSat
      · rw [dite_eq_right hi] at hStep; cases hStep

private def envAt {bits : Nat} (ops : List (SymOp bits)) (n : Nat) : Fin 15 → AbsSymVal :=
  (ops.take n).foldl (fun env op => (stepAbsSymOp env op).2) (fun _ => .top)

private theorem checkSymOpsAux_prefix {bits : Nat} :
    ∀ (ops : List (SymOp bits)) (env : Fin 15 → AbsSymVal) (i : Nat) (_hi : i < ops.length),
      checkSymOpsAux env ops = true →
      (stepAbsSymOp (ops.take i |>.foldl (fun e op => (stepAbsSymOp e op).2) env) ops[i]).1 = true
  | [], _, i, hi, _ => by simp at hi
  | _ :: _, _, 0, _, h => by simp [checkSymOpsAux] at h; exact h.1
  | _ :: rest, _, i + 1, hi, h => by
      simp [checkSymOpsAux] at h
      simpa [List.take_succ_cons, List.foldl_cons] using checkSymOpsAux_prefix rest _ i (by simpa using hi) h.2

private theorem symBoardSafe_ofOps {bits : Nat} (wide : 28 < 2 ^ bits) (ops : List (SymOp bits))
    (hOk : checkSymOps ops = true) :
    SymBoardSafe (SymPhase.ofOps ops).code := by
  have hSz : (SymPhase.ofOps ops).code.size = ops.length + 1 := by
    simp [SymPhase.ofOps]
  have hLast : (SymPhase.ofOps ops).code[(SymPhase.ofOps ops).code.size - 1]? = some (.fixed .halt) := by
    rw [hSz, Nat.add_sub_cancel]; exact (SymPhase.ofOps ops).haltAt
  refine ⟨by rw [hSz]; omega, hLast, ?_, ?_⟩
  · intro i hi
    rw [hSz] at hi
    by_cases hio : i < ops.length
    · have hGet : (SymPhase.ofOps ops).code[i]? = some (symOpToInstr ops[i]) := by
        dsimp only [SymPhase.ofOps]
        rw [Array.getElem?_append_left (by simp [hio]), List.getElem?_toArray, List.getElem?_map,
          List.getElem?_eq_getElem hio]; rfl
      rw [Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans hGet)]
      cases hop : ops[i] with
      | constant _ w => cases w <;> simp [symOpToInstr, symJumpsOk]
      | _ => simp [symOpToInstr, symJumpsOk]
    · have heq : i = ops.length := by omega
      subst heq
      have hGet : (SymPhase.ofOps ops).code[ops.length]? = some (.fixed .halt) := by
        dsimp only [SymPhase.ofOps]
        rw [Array.getElem?_append_right (by simp), List.size_toArray, List.length_map, Nat.sub_self]; rfl
      rw [Option.some.inj ((Array.getElem?_eq_getElem (by rw [hSz]; omega)).symm.trans hGet)]; simp [symJumpsOk]
  · intro inputCap workCap hi hw boardBase dropKeys hb hd _ _ input s0 _ _ hs0pc k t hst
    let C := (SymPhase.ofOps ops).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)
    have hInv : ∀ (k : Nat) (t : State (outerLayout bits inputCap workCap hi hw)),
        Steps C input k s0 t →
        t.pc ≤ ops.length ∧ BoardStateFrame boardBase s0 t ∧ SatAbsSym boardBase t (envAt ops t.pc) := by
      intro k
      induction k with
      | zero =>
          intro t hst
          cases hst
          refine ⟨by omega, BoardStateFrame.refl _ _, ?_⟩
          rw [hs0pc]
          intro r; simp [envAt]
      | succ k ih =>
          intro t hst
          obtain ⟨u, hsu, hut⟩ := steps_split_last hst
          obtain ⟨huLe, hFrU, hSatU⟩ := ih u hsu
          by_cases huEq : u.pc = ops.length
          · have hHalt : C[u.pc]? = some .halt := by
              rw [huEq]; dsimp only [C]; rw [Array.getElem?_map]
              exact congrArg (Option.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)) (SymPhase.ofOps ops).haltAt
            simp [step, Bind.bind, Option.bind, hHalt] at hut
          · have huLt : u.pc < ops.length := by omega
            have hFetchU : C[u.pc]? = some ((symOpToInstr ops[u.pc]).eval boardBase dropKeys hb hd) := by
              simp only [C, Array.getElem?_map, SymPhase.ofOps]
              rw [Array.getElem?_append_left (by simp [huLt]), List.getElem?_toArray, List.getElem?_map,
                List.getElem?_eq_getElem huLt]; rfl
            have hSuccLt : u.pc + 1 < C.size := by simp [C, hSz]; omega
            have htPcData : t.pc = u.pc + 1 ∧ BoardStateFrame boardBase u t ∧
                ∃ s1 : State (outerLayout bits inputCap workCap hi hw),
                  step (#[((symOpToInstr ops[u.pc]).eval boardBase dropKeys hb hd), .halt] :
                    Program (outerLayout bits inputCap workCap hi hw)) input { u with pc := 0 } = some (.next s1) ∧
                  t.data = s1.data ∧ t.regs = s1.regs := by
              cases hop : ops[u.pc] with
              | constant d w =>
                  rw [hop] at hFetchU
                  cases w <;> simp only [symOpToInstr, SymInstr.eval, step, Bind.bind, Option.bind, hFetchU] at hut ⊢ <;>
                    obtain ⟨_, htEq⟩ := advance_eq_some hut <;>
                    exact ⟨congrArg State.pc htEq, fun j _ => by rw [htEq]; rfl, { t with pc := 1 },
                      by simp [htEq, advance]; rfl, rfl, rfl⟩
              | copy _ _ =>
                  rw [hop] at hFetchU
                  simp only [symOpToInstr, SymInstr.eval, step, Bind.bind, Option.bind, hFetchU] at hut ⊢
                  obtain ⟨_, htEq⟩ := advance_eq_some hut
                  exact ⟨congrArg State.pc htEq, fun j _ => by rw [htEq]; rfl, { t with pc := 1 },
                    by simp [htEq, advance]; rfl, rfl, rfl⟩
              | add _ _ _ =>
                  rw [hop] at hFetchU
                  simp only [symOpToInstr, SymInstr.eval, step, Bind.bind, Option.bind, hFetchU] at hut ⊢
                  obtain ⟨_, htEq⟩ := advance_eq_some hut
                  exact ⟨congrArg State.pc htEq, fun j _ => by rw [htEq]; rfl, { t with pc := 1 },
                    by simp [htEq, advance]; rfl, rfl, rfl⟩
              | subtract _ _ _ =>
                  rw [hop] at hFetchU
                  simp only [symOpToInstr, SymInstr.eval, step, Bind.bind, Option.bind, hFetchU] at hut ⊢
                  obtain ⟨_, htEq⟩ := advance_eq_some hut
                  exact ⟨congrArg State.pc htEq, fun j _ => by rw [htEq]; rfl, { t with pc := 1 },
                    by simp [htEq, advance]; rfl, rfl, rfl⟩
              | read d addr =>
                  rw [hop] at hFetchU
                  simp only [symOpToInstr, SymInstr.eval, step, Bind.bind, Option.bind, hFetchU] at hut
                  cases hrd : u.data[(readReg u (liftReg addr)).val]? with
                  | none => rw [hrd] at hut; cases hut
                  | some val =>
                      rw [hrd] at hut
                      obtain ⟨_, htEq⟩ := advance_eq_some hut
                      refine ⟨congrArg State.pc htEq, fun j _ => by rw [htEq]; rfl, { t with pc := 1 }, ?_, rfl, rfl⟩
                      let dstR : Fin (outerLayout bits inputCap workCap hi hw).registerCount := liftReg d
                      let addrR : Fin (outerLayout bits inputCap workCap hi hw).registerCount := liftReg addr
                      change step (#[.loadData dstR addrR, .halt] : Program (outerLayout bits inputCap workCap hi hw))
                          input { u with pc := 0 } = some (.next { t with pc := 1 })
                      have h0 : (#[.loadData dstR addrR, .halt] : Program (outerLayout bits inputCap workCap hi hw))[0]? =
                          some (.loadData dstR addrR) := rfl
                      have hrd' : u.data[(readReg { u with pc := 0 } addrR).val]? = some val := hrd
                      simp only [step, Bind.bind, Option.bind, h0]
                      rw [hrd']
                      simp only [htEq, advance, dstR]
                      rfl
              | store a v =>
                  have hCheck := checkSymOpsAux_prefix ops (fun _ => .top) u.pc huLt hOk
                  rw [hop] at hCheck hFetchU
                  have hSatA := hSatU a
                  change (stepAbsSymOp (envAt ops u.pc) (.store a v)).1 = true at hCheck
                  cases hEnvA : envAt ops u.pc a <;> simp [stepAbsSymOp, hEnvA] at hCheck
                  rename_i lo hiA
                  rw [hEnvA] at hSatA
                  have hRngA : boardBase ≤ (readReg u (liftReg a)).val ∧ (readReg u (liftReg a)).val < boardBase + 24 := by
                    change boardBase + lo ≤ (reg u (liftReg a)).val ∧ (reg u (liftReg a)).val ≤ boardBase + hiA at hSatA
                    unfold reg at hSatA; omega
                  simp only [symOpToInstr, SymInstr.eval, step, Bind.bind, Option.bind, hFetchU] at hut
                  by_cases hIn : (readReg u (liftReg a)).val < u.data.size
                  · rw [dite_eq_left hIn] at hut
                    obtain ⟨_, rfl⟩ := advance_eq_some hut
                    let aR : Fin (outerLayout bits inputCap workCap hi hw).registerCount := liftReg a
                    let vR : Fin (outerLayout bits inputCap workCap hi hw).registerCount := liftReg v
                    have hIn' : (readReg u aR).val < u.data.size := hIn
                    let s1Store : State (outerLayout bits inputCap workCap hi hw) := {
                      regs := u.regs
                      data := u.data.set (readReg u aR).val (readReg u vR) hIn'
                      pc := 1
                      regs_size := u.regs_size
                      data_size := by simp [u.data_size]
                    }
                    refine ⟨rfl, ?_, s1Store, ?_, rfl, rfl⟩
                    · intro j hj
                      rw [Array.getElem?_set]; split <;> first | omega | rfl
                    · change step (#[.storeData aR vR, .halt] : Program (outerLayout bits inputCap workCap hi hw))
                          input { u with pc := 0 } = some (.next s1Store)
                      have h0 : (#[.storeData aR vR, .halt] : Program (outerLayout bits inputCap workCap hi hw))[0]? =
                          some (.storeData aR vR) := rfl
                      have hIn0 : (readReg { u with pc := 0 } aR).val < u.data.size := hIn
                      simp only [s1Store, step, Bind.bind, Option.bind, h0, hIn0, ↓reduceDIte, advance]
                      simp [readReg]
                  · rw [dite_eq_right hIn] at hut; cases hut
            obtain ⟨htpc, hFrUt, s1, hStep1, htdata, htregs⟩ := htPcData
            have hSatNext := satAbsSym_step wide boardBase dropKeys hb hd input (envAt ops u.pc) hSatU ops[u.pc] hStep1
            have hEnvSucc : envAt ops t.pc = (stepAbsSymOp (envAt ops u.pc) ops[u.pc]).2 := by
              rw [htpc]; simp only [envAt, List.take_succ_eq_append_getElem huLt, List.foldl_append, List.foldl_cons, List.foldl_nil]
            refine ⟨by omega, hFrUt.trans hFrU, ?_⟩
            rw [hEnvSucc]
            intro r
            have := hSatNext r
            cases hEr : (stepAbsSymOp (envAt ops u.pc) ops[u.pc]).2 r <;> simp only [hEr] at this ⊢ <;>
              simpa [reg, readReg, htregs] using this
    obtain ⟨htLe, hFr, hSat⟩ := hInv k t hst
    refine ⟨by rw [hSz]; omega, hFr, ?_⟩
    intro a v hFetch
    by_cases htEq : t.pc = ops.length
    · rw [htEq] at hFetch
      have hH : ((SymPhase.ofOps ops).code.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd))[ops.length]? = some .halt := by
        rw [Array.getElem?_map]
        exact congrArg (Option.map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)) (SymPhase.ofOps ops).haltAt
      rw [hH] at hFetch; cases hFetch
    · have htLt : t.pc < ops.length := by omega
      have hFetchT : C[t.pc]? = some ((symOpToInstr ops[t.pc]).eval boardBase dropKeys hb hd) := by
        simp only [C, Array.getElem?_map, SymPhase.ofOps]
        rw [Array.getElem?_append_left (by simp [htLt]), List.getElem?_toArray, List.getElem?_map,
          List.getElem?_eq_getElem htLt]; rfl
      rw [hFetch] at hFetchT
      have hEqIns := Option.some.inj hFetchT.symm
      cases hop : ops[t.pc] with
      | constant _ w => cases w <;> simp [hop, symOpToInstr, SymInstr.eval] at hEqIns
      | copy _ _ => simp [hop, symOpToInstr, SymInstr.eval] at hEqIns
      | add _ _ _ => simp [hop, symOpToInstr, SymInstr.eval] at hEqIns
      | subtract _ _ _ => simp [hop, symOpToInstr, SymInstr.eval] at hEqIns
      | read _ _ => simp [hop, symOpToInstr, SymInstr.eval] at hEqIns
      | store a' v' =>
          simp only [hop, symOpToInstr, SymInstr.eval] at hEqIns
          have hCheck := checkSymOpsAux_prefix ops (fun _ => .top) t.pc htLt hOk
          rw [hop] at hCheck
          have hSatA := hSat a'
          change (stepAbsSymOp (envAt ops t.pc) (.store a' v')).1 = true at hCheck
          cases hEnvA : envAt ops t.pc a' <;> simp [stepAbsSymOp, hEnvA] at hCheck
          rename_i lo hiA
          rw [hEnvA] at hSatA
          have hEqR : liftReg a' = a := (Instr.storeData.inj hEqIns).1
          rw [← hEqR]
          change boardBase + lo ≤ (reg t (liftReg a')).val ∧ (reg t (liftReg a')).val ≤ boardBase + hiA at hSatA
          omega

private theorem checkSymOpsAux_noStore {bits : Nat} :
    ∀ (ops : List (SymOp bits)) (env : Fin 15 → AbsSymVal),
      (∀ op ∈ ops, match op with | .store _ _ => False | _ => True) →
      checkSymOpsAux env ops = true
  | [], _, _ => rfl
  | op :: rest, env, h => by
      have hop := h op List.mem_cons_self
      have hrest : ∀ o ∈ rest, match o with | .store _ _ => False | _ => True :=
        fun o ho => h o (List.mem_cons_of_mem _ ho)
      have h1 : (stepAbsSymOp env op).1 = true := by
        cases op with
        | constant d w => cases w <;> simp [stepAbsSymOp, *] <;> exact ‹_›
        | store _ _ => cases hop
        | _ => rfl
      simp [checkSymOpsAux, h1, checkSymOpsAux_noStore rest _ hrest]

private theorem symBoardSafe_ofOps_noStore {bits : Nat} (wide : 28 < 2 ^ bits) (ops : List (SymOp bits))
    (h : ∀ op ∈ ops, match op with | .store _ _ => False | _ => True) :
    SymBoardSafe (SymPhase.ofOps ops).code :=
  symBoardSafe_ofOps wide ops (checkSymOpsAux_noStore ops _ h)

/-! #### `NoStoreJumps15` & `SafeSeg15` for `symLiftCode` -/

private def isStore15 {bits : Nat} : Instr bits 15 → Bool
  | .storeData _ _ => true
  | _ => false

private def isStoreAt15 {bits : Nat} (a : Array (Instr bits 15)) (i : Nat) : Bool :=
  match a[i]? with
  | some (.storeData _ _) => true
  | _ => false

private def isImmLt4At15 {bits : Nat} (a : Array (Instr bits 15)) (i : Nat) (r : Fin 15) : Prop :=
  ∃ w : Machine.Word bits, a[i]? = some (.imm r w) ∧ w.val < 4

private def jumpsInBounds15 {bits : Nat} (base hi : Nat) : Instr bits 15 → Prop
  | .branchLt _ _ t f => base ≤ t ∧ t ≤ hi ∧ base ≤ f ∧ f ≤ hi
  | .goto d => base ≤ d ∧ d ≤ hi
  | _ => True

private def noJumpTo15 {bits : Nat} (target : Nat) : Instr bits 15 → Prop
  | .branchLt _ _ t f => t ≠ target ∧ f ≠ target
  | .goto d => d ≠ target
  | _ => True

private structure NoStoreJumps15 {bits : Nat} (base hi : Nat) (a : Array (Instr bits 15)) : Prop where
  no_store : ∀ i, ∀ _h : i < a.size, isStore15 a[i] = false
  jumps_ok : ∀ i, ∀ _h : i < a.size, jumpsInBounds15 base hi a[i]

private theorem nsj_empty {bits : Nat} (base hi : Nat) :
    NoStoreJumps15 base hi (#[] : Array (Instr bits 15)) :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

private theorem nsj_append {bits : Nat} (base hi : Nat) {a b : Array (Instr bits 15)}
    (ha : NoStoreJumps15 base hi a) (hb : NoStoreJumps15 base hi b) :
    NoStoreJumps15 base hi (a ++ b) := by
  refine ⟨?_, ?_⟩
  · intro i h
    by_cases hia : i < a.size
    · rw [Array.getElem_append_left hia]; exact ha.no_store i hia
    · rw [Array.getElem_append_right (Nat.le_of_not_lt hia)]
      exact hb.no_store (i - a.size) (by simp [Array.size_append] at h; omega)
  · intro i h
    by_cases hia : i < a.size
    · rw [Array.getElem_append_left hia]; exact ha.jumps_ok i hia
    · rw [Array.getElem_append_right (Nat.le_of_not_lt hia)]
      exact hb.jumps_ok (i - a.size) (by simp [Array.size_append] at h; omega)

private theorem nsj_set_goto {bits : Nat} (base hi : Nat) {a : Array (Instr bits 15)}
    (ha : NoStoreJumps15 base hi a) (idx dst : Nat) (hidx : idx < a.size)
    (hdst : base ≤ dst ∧ dst ≤ hi) :
    NoStoreJumps15 base hi (a.set idx (.goto dst) hidx) := by
  refine ⟨?_, ?_⟩
  · intro i h
    by_cases heq : idx = i
    · subst heq; rw [Array.getElem_set_self]; rfl
    · rw [Array.getElem_set_ne hidx (by simpa using h) heq]; exact ha.no_store i (by simpa using h)
  · intro i h
    by_cases heq : idx = i
    · subst heq; rw [Array.getElem_set_self]; exact hdst
    · rw [Array.getElem_set_ne hidx (by simpa using h) heq]; exact ha.jumps_ok i (by simpa using h)

private theorem nsj_map_relocate {bits : Nat} (base hi off bIn hiIn : Nat) {a : Array (Instr bits 15)}
    (ha : NoStoreJumps15 bIn hiIn a) (hleB : base ≤ bIn + off) (hleH : hiIn + off ≤ hi) :
    NoStoreJumps15 base hi (a.map (relocateInstr off)) := by
  refine ⟨?_, ?_⟩
  · intro i h
    rw [Array.getElem_map]
    have hi' : i < a.size := by simpa using h
    have := ha.no_store i hi'
    cases h0 : a[i] <;> simp [h0, relocateInstr, isStore15] at this ⊢
  · intro i h
    rw [Array.getElem_map]
    have hi' : i < a.size := by simpa using h
    have hjb := ha.jumps_ok i hi'
    cases h0 : a[i] <;> simp only [h0, relocateInstr, jumpsInBounds15] at hjb ⊢ <;> omega

private theorem nsj_list_toArray {bits : Nat} (base hi : Nat) (l : List (Instr bits 15))
    (h1 : ∀ x ∈ l, isStore15 x = false) (h2 : ∀ x ∈ l, jumpsInBounds15 base hi x) :
    NoStoreJumps15 base hi l.toArray :=
  ⟨fun _ h => h1 _ (List.getElem_mem h), fun _ h => h2 _ (List.getElem_mem h)⟩

private theorem nsj_of_list {bits : Nat} (base hi : Nat) (a : Array (Instr bits 15))
    (h1 : ∀ x ∈ a.toList, isStore15 x = false) (h2 : ∀ x ∈ a.toList, jumpsInBounds15 base hi x) :
    NoStoreJumps15 base hi a :=
  ⟨fun _ h => h1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem h)),
   fun _ h => h2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem h))⟩

private theorem nsj_toList {bits : Nat} (base hi : Nat) {a : Array (Instr bits 15)}
    (ha : NoStoreJumps15 base hi a) :
    (∀ x ∈ a.toList, isStore15 x = false) ∧ (∀ x ∈ a.toList, jumpsInBounds15 base hi x) :=
  ⟨fun _ hy => by obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hy; exact ha.no_store i (by simpa using hi'),
   fun _ hy => by obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hy; exact ha.jumps_ok i (by simpa using hi')⟩

private theorem nsj_list_nil {bits : Nat} (base hi : Nat) :
    (∀ x ∈ ([] : List (Instr bits 15)), isStore15 x = false) ∧
    (∀ x ∈ ([] : List (Instr bits 15)), jumpsInBounds15 base hi x) :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem nsj_list_cons {bits : Nat} (base hi : Nat) {x : Instr bits 15} {xs : List (Instr bits 15)}
    (hx1 : isStore15 x = false) (hx2 : jumpsInBounds15 base hi x)
    (hxs : (∀ y ∈ xs, isStore15 y = false) ∧ (∀ y ∈ xs, jumpsInBounds15 base hi y)) :
    (∀ y ∈ x :: xs, isStore15 y = false) ∧ (∀ y ∈ x :: xs, jumpsInBounds15 base hi y) :=
  ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl | h <;> first | exact hx1 | exact hxs.1 y h,
   fun y hy => by rcases List.mem_cons.mp hy with rfl | h <;> first | exact hx2 | exact hxs.2 y h⟩

private theorem nsj_list_append {bits : Nat} (base hi : Nat) {l₁ l₂ : List (Instr bits 15)}
    (h1 : (∀ y ∈ l₁, isStore15 y = false) ∧ (∀ y ∈ l₁, jumpsInBounds15 base hi y))
    (h2 : (∀ y ∈ l₂, isStore15 y = false) ∧ (∀ y ∈ l₂, jumpsInBounds15 base hi y)) :
    (∀ y ∈ l₁ ++ l₂, isStore15 y = false) ∧ (∀ y ∈ l₁ ++ l₂, jumpsInBounds15 base hi y) :=
  ⟨fun y hy => by rcases List.mem_append.mp hy with h | h <;> first | exact h1.1 y h | exact h2.1 y h,
   fun y hy => by rcases List.mem_append.mp hy with h | h <;> first | exact h1.2 y h | exact h2.2 y h⟩

private theorem nsj_list_map_relocate {bits : Nat} (base hi off bIn hiIn : Nat) {l : List (Instr bits 15)}
    (hl : (∀ y ∈ l, isStore15 y = false) ∧ (∀ y ∈ l, jumpsInBounds15 bIn hiIn y))
    (hleB : base ≤ bIn + off) (hleH : hiIn + off ≤ hi) :
    (∀ y ∈ l.map (relocateInstr off), isStore15 y = false) ∧
    (∀ y ∈ l.map (relocateInstr off), jumpsInBounds15 base hi y) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have := hl.1 z hz; cases z <;> simp [relocateInstr, isStore15] at this ⊢
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hjb := hl.2 z hz; cases z <;> simp only [relocateInstr, jumpsInBounds15] at hjb ⊢ <;> omega

private theorem nsj_list_map_halt {bits : Nat} (base hi off done bIn hiIn : Nat) {l : List (Instr bits 15)}
    (hl : (∀ y ∈ l, isStore15 y = false) ∧ (∀ y ∈ l, jumpsInBounds15 bIn hiIn y))
    (hleB : base ≤ bIn + off) (hleH : hiIn + off ≤ hi)
    (hdB : base ≤ done) (hdH : done ≤ hi) :
    (∀ y ∈ l.map (PaperB.RamForestProgram.Sweep.mapHaltToGoto off done), isStore15 y = false) ∧
    (∀ y ∈ l.map (PaperB.RamForestProgram.Sweep.mapHaltToGoto off done), jumpsInBounds15 base hi y) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have := hl.1 z hz; cases z <;> simp [PaperB.RamForestProgram.Sweep.mapHaltToGoto, relocateInstr, isStore15] at this ⊢
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hjb := hl.2 z hz
    cases z <;> simp only [PaperB.RamForestProgram.Sweep.mapHaltToGoto, relocateInstr, jumpsInBounds15] at hjb ⊢ <;> omega

private theorem nsj_list_weaken {bits : Nat} (base hi bIn hiIn : Nat) {l : List (Instr bits 15)}
    (hl : (∀ y ∈ l, isStore15 y = false) ∧ (∀ y ∈ l, jumpsInBounds15 bIn hiIn y))
    (hleB : base ≤ bIn) (hleH : hiIn ≤ hi) :
    (∀ y ∈ l, isStore15 y = false) ∧ (∀ y ∈ l, jumpsInBounds15 base hi y) :=
  ⟨hl.1, fun y hy => by
    have hjb := hl.2 y hy
    cases h0 : y <;> simp only [h0, jumpsInBounds15] at hjb ⊢ <;> omega⟩

private structure SafeSeg15 {bits : Nat} (base : Nat) (a : Array (Instr bits 15)) : Prop where
  head_not_store : isStoreAt15 a 0 = false
  store_imm : ∀ i r v, a[i]? = some (.storeData r v) → 0 < i ∧ isImmLt4At15 a (i - 1) r
  jumps_ok : ∀ i, ∀ _h : i < a.size, jumpsInBounds15 base (base + a.size) a[i]
  no_jump_store : ∀ j, ∀ _h : j < a.size, isStoreAt15 a j = true →
    ∀ i, ∀ _hi : i < a.size, noJumpTo15 (base + j) a[i]

private theorem safeSeg_empty {bits : Nat} (base : Nat) :
    SafeSeg15 base (#[] : Array (Instr bits 15)) :=
  ⟨rfl, fun _ _ _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩

private theorem safeSeg_append {bits : Nat} (base : Nat) {a b : Array (Instr bits 15)}
    (ha : SafeSeg15 base a) (hb : SafeSeg15 (base + a.size) b) :
    SafeSeg15 base (a ++ b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [isStoreAt15]
    by_cases h0 : 0 < a.size
    · rw [Array.getElem?_append_left h0]; exact ha.head_not_store
    · rw [Array.getElem?_append_right (Nat.le_of_not_lt h0), Nat.zero_sub]; exact hb.head_not_store
  · intro i r v h
    by_cases hi : i < a.size
    · rw [Array.getElem?_append_left hi] at h
      obtain ⟨hpos, w, hw, hlt⟩ := ha.store_imm i r v h
      refine ⟨hpos, w, ?_, hlt⟩
      rw [Array.getElem?_append_left (by omega)]; exact hw
    · have hge : a.size ≤ i := Nat.le_of_not_lt hi
      rw [Array.getElem?_append_right hge] at h
      obtain ⟨hpos, w, hw, hlt⟩ := hb.store_imm (i - a.size) r v h
      refine ⟨by omega, w, ?_, hlt⟩
      have hge1 : a.size ≤ i - 1 := by omega
      rw [Array.getElem?_append_right hge1, show i - 1 - a.size = i - a.size - 1 by omega]
      exact hw
  · intro i hi
    have hsz : base + (a ++ b).size = (base + a.size) + b.size := by simp [Array.size_append, Nat.add_assoc]
    by_cases hia : i < a.size
    · rw [Array.getElem_append_left hia]
      have hjb := ha.jumps_ok i hia
      cases he : a[i] <;> simp only [jumpsInBounds15, he] at hjb ⊢ <;> omega
    · rw [Array.getElem_append_right (Nat.le_of_not_lt hia)]
      have hib : i - a.size < b.size := by simp [Array.size_append] at hi; omega
      have hjb := hb.jumps_ok (i - a.size) hib
      cases he : b[i - a.size] <;> simp only [jumpsInBounds15, he] at hjb ⊢ <;> omega
  · intro j hj hst i hi
    by_cases hja : j < a.size
    · have hstA : isStoreAt15 a j = true := by
        simpa [isStoreAt15, Array.getElem?_append_left hja] using hst
      by_cases hia : i < a.size
      · rw [Array.getElem_append_left hia]
        exact ha.no_jump_store j hja hstA i hia
      · rw [Array.getElem_append_right (Nat.le_of_not_lt hia)]
        have hib : i - a.size < b.size := by simp [Array.size_append] at hi; omega
        have hjb := hb.jumps_ok (i - a.size) hib
        cases he : b[i - a.size] <;> simp only [jumpsInBounds15, noJumpTo15, he] at hjb ⊢ <;> omega
    · have hgej : a.size ≤ j := Nat.le_of_not_lt hja
      have hjb : j - a.size < b.size := by simp [Array.size_append] at hj; omega
      have hstB : isStoreAt15 b (j - a.size) = true := by
        simpa [isStoreAt15, Array.getElem?_append_right hgej] using hst
      have hpos : 0 < j - a.size := by
        by_cases hz : j - a.size = 0
        · rw [hz] at hstB
          have hns := hb.head_not_store
          rw [hstB] at hns
          cases hns
        · omega
      have hEq : base + j = (base + a.size) + (j - a.size) := by omega
      rw [hEq]
      by_cases hia : i < a.size
      · rw [Array.getElem_append_left hia]
        have hjaOk := ha.jumps_ok i hia
        cases he : a[i] <;> simp only [jumpsInBounds15, noJumpTo15, he] at hjaOk ⊢ <;> omega
      · rw [Array.getElem_append_right (Nat.le_of_not_lt hia)]
        have hib : i - a.size < b.size := by simp [Array.size_append] at hi; omega
        exact hb.no_jump_store (j - a.size) hjb hstB (i - a.size) hib

private theorem safeSeg_map_relocate {bits : Nat} (base off : Nat) {a : Array (Instr bits 15)}
    (ha : SafeSeg15 base a) : SafeSeg15 (base + off) (a.map (relocateInstr off)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [isStoreAt15, Array.getElem?_map]
    have := ha.head_not_store; simp only [isStoreAt15] at this
    cases h : a[0]? <;> simp [h] at this ⊢; cases ‹Instr bits 15› <;> simp_all [relocateInstr]
  · intro i r v h
    rw [Array.getElem?_map] at h
    cases ha0 : a[i]? with
    | none => simp [ha0] at h
    | some ins =>
        rw [ha0] at h; simp only [Option.map_some, Option.some.injEq] at h
        cases ins <;> simp [relocateInstr] at h
        case storeData r' v' =>
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hpos, w, hw, hlt⟩ := ha.store_imm i r' v' ha0
          refine ⟨hpos, w, ?_, hlt⟩
          rw [Array.getElem?_map, hw]; rfl
  · intro i hi
    rw [Array.getElem_map]
    have hi' : i < a.size := by simpa using hi
    have hjb := ha.jumps_ok i hi'
    have hsz : (a.map (relocateInstr off)).size = a.size := Array.size_map
    rw [hsz]
    cases he : a[i] <;> simp only [relocateInstr, jumpsInBounds15, he] at hjb ⊢ <;> omega
  · intro j hj hst i hi
    have hj' : j < a.size := by simpa using hj
    have hi' : i < a.size := by simpa using hi
    have hst' : isStoreAt15 a j = true := by
      simp only [isStoreAt15, Array.getElem?_map] at hst
      cases h : a[j]? with
      | none => simp [h] at hst
      | some ins => rw [h] at hst; cases ins <;> simp [relocateInstr, isStoreAt15, h] at hst ⊢
    have hnj := ha.no_jump_store j hj' hst' i hi'
    rw [Array.getElem_map]
    cases he : a[i] <;> simp only [relocateInstr, noJumpTo15, he] at hnj ⊢ <;> omega

private theorem safeSeg_set_goto {bits : Nat} (base : Nat) {a : Array (Instr bits 15)}
    (ha : SafeSeg15 base a) (idx dst : Nat) (hidx : idx < a.size)
    (hdst : base ≤ dst ∧ dst ≤ base + a.size)
    (hNotStoreNext : isStoreAt15 a (idx + 1) = false)
    (hNoJumpStore : ∀ j, ∀ _h : j < a.size, isStoreAt15 a j = true → dst ≠ base + j) :
    SafeSeg15 base (a.set idx (.goto dst) hidx) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h0 : idx = 0
    · subst h0; simp [isStoreAt15, Array.getElem?_set_self hidx]
    · simp only [isStoreAt15]
      rw [Array.getElem?_set_ne hidx h0]
      exact ha.head_not_store
  · intro i r v h
    by_cases heq : idx = i
    · subst heq; rw [Array.getElem?_set_self hidx] at h; simp at h
    · rw [Array.getElem?_set_ne hidx heq] at h
      obtain ⟨hpos, w, hw, hlt⟩ := ha.store_imm i r v h
      refine ⟨hpos, w, ?_, hlt⟩
      have hne1 : idx ≠ i - 1 := by
        intro hEq1
        have : idx + 1 = i := by omega
        subst this
        have : isStoreAt15 a (idx + 1) = true := by simp [isStoreAt15, h]
        rw [hNotStoreNext] at this; simp at this
      rw [Array.getElem?_set_ne hidx hne1]; exact hw
  · intro i hi
    rw [Array.size_set]
    by_cases heq : idx = i
    · subst heq; rw [Array.getElem_set_self]; exact hdst
    · rw [Array.getElem_set_ne hidx (by simpa using hi) heq]; exact ha.jumps_ok i (by simpa using hi)
  · intro j hj hst i hi
    have hj' : j < a.size := by simpa using hj
    have hst' : isStoreAt15 a j = true := by
      by_cases heq : idx = j
      · subst heq; simp [isStoreAt15, Array.getElem?_set_self hidx] at hst
      · simpa [isStoreAt15, Array.getElem?_set_ne hidx heq] using hst
    by_cases heq : idx = i
    · subst heq; rw [Array.getElem_set_self]; exact hNoJumpStore j hj' hst'
    · rw [Array.getElem_set_ne hidx (by simpa using hi) heq]; exact ha.no_jump_store j hj' hst' i (by simpa using hi)

private theorem safeSeg_of_noStoreJumps {bits : Nat} (base : Nat) {a : Array (Instr bits 15)}
    (h : NoStoreJumps15 base (base + a.size) a) : SafeSeg15 base a := by
  refine ⟨?_, ?_, h.jumps_ok, ?_⟩
  · simp only [isStoreAt15]
    by_cases h0 : 0 < a.size
    · rw [Array.getElem?_eq_getElem h0]
      have hn := h.no_store 0 h0
      cases hEq : a[0] <;> simp [hEq, isStore15] at hn ⊢
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h0)]
  · intro i r v hFetch
    exfalso
    have hi : i < a.size := match Nat.lt_or_ge i a.size with
      | .inl hlt => hlt
      | .inr hge => by rw [Array.getElem?_eq_none hge] at hFetch; cases hFetch
    rw [Array.getElem?_eq_getElem hi] at hFetch
    have hn := h.no_store i hi
    rw [Option.some.inj hFetch] at hn
    simp [isStore15] at hn
  · intro j hj hst
    exfalso
    have hn := h.no_store j hj
    simp only [isStoreAt15, Array.getElem?_eq_getElem hj] at hst
    cases hEq : a[j] <;> simp [hEq, isStore15] at hst hn

private theorem safeSeg_of_list {bits : Nat} (base : Nat) (l : List (Instr bits 15))
    (h0 : isStoreAt15 l.toArray 0 = false)
    (h1 : ∀ i, ∀ _h : i < l.length, ∀ r v, l.toArray[i]? = some (.storeData r v) → 0 < i ∧ isImmLt4At15 l.toArray (i - 1) r)
    (h2 : ∀ i, ∀ h : i < l.length, jumpsInBounds15 base (base + l.length) l.toArray[i])
    (h3 : ∀ j, ∀ _hj : j < l.length, isStoreAt15 l.toArray j = true →
      ∀ i, ∀ hi : i < l.length, noJumpTo15 (base + j) l.toArray[i]) :
    SafeSeg15 base l.toArray :=
  ⟨h0, fun i r v h =>
    have hi : i < l.length := match Nat.lt_or_ge i l.length with
      | .inl hlt => hlt
      | .inr hge => by
          have : l.toArray[i]? = none := Array.getElem?_eq_none (by simpa using hge)
          rw [this] at h; cases h
    h1 i hi r v h,
   fun i hi => h2 i (by simpa using hi),
   fun j hj hst i hi => h3 j (by simpa using hj) hst i (by simpa using hi)⟩

private theorem forall_zero {P : Nat → Prop} : ∀ i < 0, P i := fun _ h => False.elim (Nat.not_lt_zero _ h)
private theorem forall_succ {n : Nat} {P : Nat → Prop} (hn : P n) (hPrev : ∀ i < n, P i) :
    ∀ i < n + 1, P i := fun i hi => if heq : i = n then heq ▸ hn else hPrev i (by omega)

private theorem map_toInstr15_id {bits iw sw : Nat}
    {if_ : iw ≤ 2 ^ bits} {sf_ : sw ≤ 2 ^ bits}
    (q : Program (RamForestProgram.layout bits iw sw if_ sf_)) :
    q.map (toInstr15 (L := RamForestProgram.layout bits iw sw if_ sf_) rfl) = q := by
  apply Array.ext
  · simp
  · intro i hi1 hi2; rw [Array.getElem_map]; rfl

private theorem liftInstrAt_jumpsOk {bits : Nat} (pin ptr : Word bits) (q : Array (Instr bits 15))
    (hJ : ∀ i (_hi : i < q.size), jumpsInBounds15 0 (0 + q.size) q[i])
    {k off : Nat} (hk : k < q.size) (hoff : off < 4) :
    symJumpsOk (4 * q.size + 1) (.fixed (liftInstrAt pin ptr (4 * q.size) k q[k] off)) := by
  have hj := hJ k hk
  rcases hOff : off with _ | _ | _ | _ | n
  · cases hqk : q[k] <;> simp only [hqk, jumpsInBounds15] at hj <;>
      simp [liftInstrAt, symJumpsOk] <;> omega
  · cases hqk : q[k] <;> simp [liftInstrAt, symJumpsOk] <;> omega
  · cases hqk : q[k] <;> simp [liftInstrAt, symJumpsOk]
  · cases hqk : q[k] <;> simp [liftInstrAt, symJumpsOk]
  · omega

private theorem liftInstrAt_store_iff {bits : Nat} {pin ptr : Word bits} {exitPC k off : Nat}
    {ins : Instr bits 15} {a v : Fin 16} (hoff : off < 4) :
    liftInstrAt pin ptr exitPC k ins off = .storeData a v ↔
      off = 3 ∧ ∃ a0 v0, ins = .storeData a0 v0 ∧ a = scratchReg ∧ v = liftReg v0 := by
  constructor
  · intro h
    rcases hOff : off with _ | _ | _ | _ | n
    · subst hOff; cases ins <;> simp [liftInstrAt] at h
    · subst hOff; cases ins <;> simp [liftInstrAt] at h
    · subst hOff; cases ins <;> simp [liftInstrAt] at h
    · subst hOff; cases ins with
      | storeData a0 v0 =>
          simp [liftInstrAt] at h
          exact ⟨rfl, a0, v0, rfl, h.1.symm, h.2.symm⟩
      | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _
      | loadInput _ _ | loadData _ _ | branchLt _ _ _ _ | goto _ | halt =>
          simp [liftInstrAt] at h
    · omega
  · rintro ⟨rfl, a0, v0, rfl, rfl, rfl⟩; rfl

private theorem liftInstrAt_step_pc {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (pin ptr : Word bits) (exitPC k off : Nat) (instr : Instr bits 15)
    {C : Program (outerLayout bits inputCap workCap hi hw)}
    {input : Input (outerLayout bits inputCap workCap hi hw)}
    {u t : State (outerLayout bits inputCap workCap hi hw)}
    (hoff : off < 4) (huEq : u.pc = 4 * k + off)
    (hFetch : C[u.pc]? = some ((liftInstrAt pin ptr exitPC k instr off :
      Instr bits (outerLayout bits inputCap workCap hi hw).registerCount)))
    (hut : step C input u = some (.next t)) :
    (off = 0 ∧ (t.pc = 4 * k + 1 ∨
      (∃ x y d l, instr = .branchLt x y d l ∧ (t.pc = 4 * d ∨ t.pc = 4 * l)) ∨
      (∃ d, instr = .goto d ∧ t.pc = 4 * d) ∨
      (instr = .halt ∧ t.pc = exitPC))) ∨
    (off = 1 ∧ (t.pc = 4 * k + 2 ∨ t.pc = 4 * (k + 1))) ∨
    (off = 2 ∧ t.pc = 4 * k + 3) ∨
    (off = 3 ∧ t.pc = 4 * (k + 1) ∧
      ((∃ d a, instr = .loadInput d a) ∨ (∃ d a, instr = .loadData d a) ∨
       (∃ a v, instr = .storeData a v))) := by
  have hOff4 : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 := by omega
  rcases hOff4 with rfl | rfl | rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    cases instr <;> simp only [step, Bind.bind, Option.bind, hFetch, liftInstrAt] at hut
    all_goals (try (obtain ⟨_, rfl⟩ := advance_eq_some hut; left; simp only [huEq]; done))
    · obtain ⟨_, rfl⟩ := advance_eq_some hut
      right; left; refine ⟨_, _, _, _, rfl, ?_⟩; split <;> simp
    · obtain ⟨_, rfl⟩ := advance_eq_some hut
      right; right; left; exact ⟨_, rfl, rfl⟩
    · obtain ⟨_, rfl⟩ := advance_eq_some hut
      right; right; right; exact ⟨rfl, rfl⟩
  · right; left; refine ⟨rfl, ?_⟩
    cases instr <;> simp only [step, Bind.bind, Option.bind, hFetch, liftInstrAt] at hut
    all_goals (try (obtain ⟨_, rfl⟩ := advance_eq_some hut; exact Or.inr rfl))
    all_goals (try cases hut)
    · cases hrd : u.data[(readReg u scratchReg).val]? <;> simp [hrd] at hut
      obtain ⟨_, rfl⟩ := advance_eq_some hut; exact Or.inl (by simp only [huEq])
    · cases hrd : u.data[(readReg u scratchReg).val]? <;> simp [hrd] at hut
      obtain ⟨_, rfl⟩ := advance_eq_some hut; exact Or.inl (by simp only [huEq])
    · cases hrd : u.data[(readReg u scratchReg).val]? <;> simp [hrd] at hut
      obtain ⟨_, rfl⟩ := advance_eq_some hut; exact Or.inl (by simp only [huEq])
  · right; right; left; refine ⟨rfl, ?_⟩
    cases instr <;> simp only [step, Bind.bind, Option.bind, hFetch, liftInstrAt] at hut
    all_goals (try cases hut)
    · obtain ⟨_, rfl⟩ := advance_eq_some hut; simp only [huEq]
    · obtain ⟨_, rfl⟩ := advance_eq_some hut; simp only [huEq]
    · obtain ⟨_, rfl⟩ := advance_eq_some hut; simp only [huEq]
  · right; right; right; refine ⟨rfl, ?_⟩
    cases instr <;> simp only [step, Bind.bind, Option.bind, hFetch, liftInstrAt] at hut
    all_goals (try cases hut)
    · cases hrd : u.data[(readReg u scratchReg).val]? <;> simp [hrd] at hut
      obtain ⟨_, rfl⟩ := advance_eq_some hut; exact ⟨by simp only [huEq]; omega, Or.inl ⟨_, _, rfl⟩⟩
    · cases hrd : u.data[(readReg u scratchReg).val]? <;> simp [hrd] at hut
      obtain ⟨_, rfl⟩ := advance_eq_some hut; exact ⟨by simp only [huEq]; omega, Or.inr (Or.inl ⟨_, _, rfl⟩)⟩
    · by_cases hin : (readReg u scratchReg).val < u.data.size
      · simp only [hin, ↓reduceDIte] at hut
        obtain ⟨_, rfl⟩ := advance_eq_some hut
        exact ⟨by simp only [huEq]; omega, Or.inr (Or.inr ⟨_, _, rfl⟩)⟩
      · simp only [hin, ↓reduceDIte] at hut; cases hut

private theorem symBoardSafe_liftSafeSeg {bits : Nat} (pin ptr : Word bits)
    (hPtr : ptr.val = 20 ∨ ptr.val = 21)
    {q : Array (Instr bits 15)} (hSafe : SafeSeg15 0 q) :
    SymBoardSafe (symLiftCode pin ptr q) := by
  have hSz : (symLiftCode pin ptr q).size = 4 * q.size + 1 := by
    simp [symLiftCode, liftCode_size]
  have hLast : (symLiftCode pin ptr q)[(symLiftCode pin ptr q).size - 1]? = some (.fixed .halt) := by
    rw [hSz, Nat.add_sub_cancel]
    simp only [symLiftCode, Array.getElem?_map, liftCode_exit]; rfl
  have hJumps : ∀ i (_hi : i < (symLiftCode pin ptr q).size),
      symJumpsOk (symLiftCode pin ptr q).size (symLiftCode pin ptr q)[i] := by
    intro i hi
    rw [hSz] at hi ⊢
    by_cases hEnd : i = 4 * q.size
    · subst hEnd
      have hAt : (symLiftCode pin ptr q)[4 * q.size]? = some (.fixed .halt) := by
        simp only [symLiftCode, Array.getElem?_map, liftCode_exit]; rfl
      rw [Option.some.inj ((Array.getElem?_eq_getElem (by rw [hSz]; omega)).symm.trans hAt)]
      simp [symJumpsOk]
    · have hiLt : i < 4 * q.size := by omega
      let k := i / 4
      let off := i % 4
      have hk : k < q.size := Nat.div_lt_of_lt_mul hiLt
      have hoff : off < 4 := Nat.mod_lt _ (by decide)
      have hiEq : 4 * k + off = i := Nat.div_add_mod i 4
      have hAt : (symLiftCode pin ptr q)[i]? =
          some (.fixed (liftInstrAt pin ptr (4 * q.size) k q[k] off)) := by
        rw [← hiEq]
        simp only [symLiftCode, Array.getElem?_map, liftCode_at pin ptr q hk hoff]; rfl
      rw [Option.some.inj ((Array.getElem?_eq_getElem (by rw [hSz]; omega)).symm.trans hAt)]
      exact liftInstrAt_jumpsOk pin ptr q hSafe.jumps_ok hk hoff
  refine ⟨by rw [hSz]; omega, hLast, hJumps, ?_⟩
  intro inputCap workCap hi hw boardBase dropKeys hb hd hBoardLo hBoardHi input s0 h20 h21 hs0pc m t hst
  let C : Program (outerLayout bits inputCap workCap hi hw) :=
    (symLiftCode pin ptr q).map (symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd)
  have hJumpsC : JumpsInBounds C :=
    eval_jumps_ok (inputCap := inputCap) (workCap := workCap) (hi := hi) (hw := hw) boardBase dropKeys hb hd hJumps
  have hLastC : C[C.size - 1]? = some .halt := by
    simp only [C, Array.size_map, Array.getElem?_map, hLast]; rfl
  have hFetchC : ∀ {k off : Nat} (hk : k < q.size) (hoff : off < 4),
      C[4 * k + off]? = some ((liftInstrAt pin ptr (4 * q.size) k q[k] off :
        Instr bits (outerLayout bits inputCap workCap hi hw).registerCount)) := by
    intro k off hk hoff
    simp only [C, symLiftCode, Array.getElem?_map, liftCode_at pin ptr q hk hoff]; rfl
  have hFetchExit : C[4 * q.size]? = some .halt := by
    simp only [C, symLiftCode, Array.getElem?_map, liftCode_exit]; rfl
  have hInv : ∀ (m : Nat) (u : State (outerLayout bits inputCap workCap hi hw)),
      Steps C input m s0 u →
      u.pc < 4 * q.size + 1 ∧
      BoardStateFrame boardBase s0 u ∧
      (∀ k r w, k < q.size → q[k]? = some (.imm r w) → w.val < 4 →
        u.pc = 4 * k + 1 → (reg u (liftReg r)).val < 4) ∧
      (∀ k a v, k < q.size → q[k]? = some (.storeData a v) →
        (u.pc = 4 * k → (reg u (liftReg a)).val < 4) ∧
        (u.pc = 4 * k + 1 → (reg u (liftReg a)).val < 4 ∧ (reg u scratchReg).val = ptr.val) ∧
        (u.pc = 4 * k + 2 → (reg u (liftReg a)).val < 4 ∧
          (reg u scratchReg).val = boardBase + 8) ∧
        (u.pc = 4 * k + 3 → boardBase ≤ (reg u scratchReg).val ∧ (reg u scratchReg).val < boardBase + 24)) := by
    intro m
    induction m with
    | zero =>
        intro u hsu
        cases hsu
        refine ⟨by rw [hs0pc]; omega, BoardStateFrame.refl _ _, ?_, ?_⟩
        · intro k r w _ _ _ hpc; rw [hs0pc] at hpc; omega
        · intro k a v _ hq
          refine ⟨fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_⟩
          · have hk0 : k = 0 := by rw [hs0pc] at hpc; omega
            subst hk0
            have hSt0 : isStoreAt15 q 0 = true := by simp [isStoreAt15, hq]
            have hns := hSafe.head_not_store; rw [hSt0] at hns; cases hns
          · rw [hs0pc] at hpc; omega
          · rw [hs0pc] at hpc; omega
          · rw [hs0pc] at hpc; omega
    | succ m ih =>
        intro t hst
        obtain ⟨u, hsu, hut⟩ := steps_split_last hst
        obtain ⟨huLt, hFrU, hImmU, hStU⟩ := ih u hsu
        have hNeExit : u.pc ≠ 4 * q.size := by
          intro hEq
          simp [step, Bind.bind, Option.bind, hEq, hFetchExit] at hut
        have huLt4 : u.pc < 4 * q.size := by omega
        obtain ⟨k, off, hoff, huEq⟩ : ∃ k off, off < 4 ∧ u.pc = 4 * k + off :=
          ⟨u.pc / 4, u.pc % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod u.pc 4).symm⟩
        have hk : k < q.size := by omega
        have hFetchU : C[u.pc]? = some ((liftInstrAt pin ptr (4 * q.size) k q[k] off :
            Instr bits (outerLayout bits inputCap workCap hi hw).registerCount)) := by
          rw [huEq]; exact hFetchC hk hoff
        have htPcLt : t.pc < 4 * q.size + 1 := by
          have hCLt : u.pc < C.size := by simp [C, hSz]; omega
          have := nonhalt_pc_lt hJumpsC hCLt hLastC hut
          simpa [C, hSz] using this
        have hFrT : BoardStateFrame boardBase s0 t := by
          have hStoreU : ∀ a v, C[u.pc]? = some (.storeData a v) →
              boardBase ≤ (readReg u a).val ∧ (readReg u a).val < boardBase + 24 := by
            intro a v hF
            rw [hFetchU] at hF
            have hEq := Option.some.inj hF
            obtain ⟨hOff3, a0, v0, hqk, rfl, _⟩ := (liftInstrAt_store_iff hoff).mp hEq
            have hSt := (hStU k a0 v0 hk (by rw [Array.getElem?_eq_getElem hk, hqk])).2.2.2 (by rw [huEq, hOff3])
            exact hSt
          exact fun j hj => ((step_preserves_frame_store hut hStoreU) j hj).trans (hFrU j hj)
        have hScratchNe : ∀ (r : Fin 15),
            (scratchReg (regs := 15) : Fin (outerLayout bits inputCap workCap hi hw).registerCount).val ≠
            (liftReg (regs := 15) r : Fin (outerLayout bits inputCap workCap hi hw).registerCount).val := by
          intro r hEq
          exact (liftReg_ne_scratch r) (Fin.ext hEq).symm
        refine ⟨htPcLt, hFrT, ?_, ?_⟩
        · -- Imm invariant at t.pc = 4 * k' + 1
          intro k' r' w' hk' hqk' hw' htEq
          have hStepAt : k = k' ∧ off = 0 := by
            rcases liftInstrAt_step_pc pin ptr (4 * q.size) k off q[k] hoff huEq hFetchU hut with
              ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3, _⟩
            · rcases h0 with h | ⟨_, _, d, l, _, h⟩ | ⟨d, _, h⟩ | ⟨_, h⟩ <;> omega
            · rcases h1 with h | h <;> omega
            · omega
            · omega
          rcases hStepAt with ⟨rfl, rfl⟩
          have hqk'' : q[k] = .imm r' w' := Option.some.inj ((Array.getElem?_eq_getElem hk').symm.trans hqk')
          simp only [step, Bind.bind, Option.bind, hFetchU, hqk'', liftInstrAt] at hut
          obtain ⟨_, rfl⟩ := advance_eq_some hut
          simpa [reg, readReg, writeReg] using hw'
        · -- Store invariant
          intro k' a' v' hk' hqk'
          have hStoreInfo := hSafe.store_imm k' a' v' hqk'
          have hk'Pos : 0 < k' := hStoreInfo.1
          obtain ⟨wImm, hPrevImm, hwImmLt⟩ := hStoreInfo.2
          have hNoJump : ∀ i (hi : i < q.size), noJumpTo15 k' q[i] := by
            simpa using hSafe.no_jump_store k' hk' (by simp [isStoreAt15, hqk'])
          have hqk'' : q[k'] = .storeData a' v' := Option.some.inj ((Array.getElem?_eq_getElem hk').symm.trans hqk')
          refine ⟨fun ht0 => ?_, fun ht1 => ?_, fun ht2 => ?_, fun ht3 => ?_⟩
          · -- t.pc = 4 * k'
            have hFromPrev : k + 1 = k' ∧ off = 1 := by
              have hNJ := hNoJump k hk
              rcases liftInstrAt_step_pc pin ptr (4 * q.size) k off q[k] hoff huEq hFetchU hut with
                ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3, hLoad⟩
              · rcases h0 with h | ⟨_, _, d, l, hq, h⟩ | ⟨d, hq, h⟩ | ⟨_, h⟩
                · omega
                · rw [hq] at hNJ; simp only [noJumpTo15] at hNJ; omega
                · rw [hq] at hNJ; simp only [noJumpTo15] at hNJ; omega
                · omega
              · rcases h1 with h | h
                · omega
                · exact ⟨by omega, rfl⟩
              · omega
              · have hKe : k = k' - 1 := by omega
                rw [← hKe, Array.getElem?_eq_getElem hk] at hPrevImm
                rcases hLoad with ⟨_, _, hq⟩ | ⟨_, _, hq⟩ | ⟨_, _, hq⟩ <;>
                  (rw [hq] at hPrevImm; cases hPrevImm)
            have hKe : k = k' - 1 := by omega
            have hOff1 : off = 1 := hFromPrev.2
            subst hOff1
            have hPrevU := hImmU k a' wImm hk (by rw [hKe]; exact hPrevImm) hwImmLt (by omega)
            have hRegsEq : t.regs = u.regs := by
              have hP : q[k]? = some (.imm a' wImm) := by rw [hKe]; exact hPrevImm
              have hPk : q[k] = .imm a' wImm := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hP)
              simp only [step, Bind.bind, Option.bind, hFetchU, hPk, liftInstrAt] at hut
              obtain ⟨_, rfl⟩ := advance_eq_some hut; rfl
            simpa [reg, readReg, hRegsEq] using hPrevU
          · -- t.pc = 4 * k' + 1
            have hStep0 : k = k' ∧ off = 0 := by
              rcases liftInstrAt_step_pc pin ptr (4 * q.size) k off q[k] hoff huEq hFetchU hut with
                ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3, _⟩
              · rcases h0 with h | ⟨_, _, d, l, _, h⟩ | ⟨d, _, h⟩ | ⟨_, h⟩ <;> omega
              · rcases h1 with h | h <;> omega
              · omega
              · omega
            rcases hStep0 with ⟨rfl, rfl⟩
            have hRegU := (hStU k a' v' hk hqk').1 huEq
            simp only [step, Bind.bind, Option.bind, hFetchU, hqk'', liftInstrAt] at hut
            obtain ⟨_, rfl⟩ := advance_eq_some hut
            refine ⟨?_, by simp [reg, readReg, writeReg]⟩
            unfold reg readReg at hRegU ⊢
            simp only [writeReg]; rw [Array.getElem_set_ne _ _ (hScratchNe a')]; exact hRegU
          · -- t.pc = 4 * k' + 2
            have hStep1 : k = k' ∧ off = 1 := by
              rcases liftInstrAt_step_pc pin ptr (4 * q.size) k off q[k] hoff huEq hFetchU hut with
                ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3, _⟩
              · rcases h0 with h | ⟨_, _, d, l, _, h⟩ | ⟨d, _, h⟩ | ⟨_, h⟩ <;> omega
              · rcases h1 with h | h
                · exact ⟨by omega, rfl⟩
                · omega
              · omega
              · omega
            rcases hStep1 with ⟨rfl, rfl⟩
            obtain ⟨hRegU, hPtrU⟩ := (hStU k a' v' hk hqk').2.1 huEq
            simp only [step, Bind.bind, Option.bind, hFetchU, hqk'', liftInstrAt] at hut
            cases hrd : u.data[(readReg u scratchReg).val]? with
            | none => rw [hrd] at hut; cases hut
            | some wPtr =>
                rw [hrd] at hut
                obtain ⟨_, rfl⟩ := advance_eq_some hut
                have hPtrVal : (readReg u scratchReg).val = ptr.val := hPtrU
                rw [hPtrVal] at hrd
                have hFramePtr : u.data[ptr.val]? = s0.data[ptr.val]? := by
                  rcases hPtr with h20' | h21'
                  · rw [h20']; exact hFrU _ (Or.inl (by omega))
                  · rw [h21']; exact hFrU _ (Or.inl (by omega))
                rw [hFramePtr] at hrd
                have hwPtr : wPtr.val = boardBase + 8 := by
                  rcases hPtr with h20' | h21'
                  · rw [h20'] at hrd
                    simp only [Option.map_eq_some_iff] at h20
                    obtain ⟨w0, hw0, hw0v⟩ := h20; rw [hw0] at hrd; cases hrd; exact hw0v
                  · rw [h21'] at hrd
                    simp only [Option.map_eq_some_iff] at h21
                    obtain ⟨w0, hw0, hw0v⟩ := h21; rw [hw0] at hrd; cases hrd; exact hw0v
                refine ⟨?_, ?_⟩
                · unfold reg readReg at hRegU ⊢
                  simp only [writeReg]; rw [Array.getElem_set_ne _ _ (hScratchNe a')]; exact hRegU
                · simpa [reg, readReg, writeReg] using hwPtr
          · -- t.pc = 4 * k' + 3
            have hStep2 : k = k' ∧ off = 2 := by
              rcases liftInstrAt_step_pc pin ptr (4 * q.size) k off q[k] hoff huEq hFetchU hut with
                ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3, _⟩
              · rcases h0 with h | ⟨_, _, d, l, _, h⟩ | ⟨d, _, h⟩ | ⟨_, h⟩ <;> omega
              · rcases h1 with h | h <;> omega
              · exact ⟨by omega, rfl⟩
              · omega
            rcases hStep2 with ⟨rfl, rfl⟩
            obtain ⟨hRegU, hScrU⟩ := (hStU k a' v' hk hqk').2.2.1 huEq
            simp only [step, Bind.bind, Option.bind, hFetchU, hqk'', liftInstrAt] at hut
            obtain ⟨_, rfl⟩ := advance_eq_some hut
            simp only [reg, readReg, writeReg, Array.getElem_set_self, PaperB.WordOps.add_val]
            unfold reg readReg at hRegU hScrU
            rw [hScrU, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨htLt, hFr, _, hSt⟩ := hInv m t hst
  refine ⟨by rw [hSz]; exact htLt, hFr, ?_⟩
  intro a v hFetch
  by_cases hEnd : t.pc = 4 * q.size
  · rw [hEnd, hFetchExit] at hFetch; cases hFetch
  · have htLt4 : t.pc < 4 * q.size := by omega
    obtain ⟨k, off, hoff, htEq⟩ : ∃ k off, off < 4 ∧ t.pc = 4 * k + off :=
      ⟨t.pc / 4, t.pc % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod t.pc 4).symm⟩
    have hk : k < q.size := by omega
    rw [htEq, hFetchC hk hoff] at hFetch
    obtain ⟨rfl, a0, v0, hqk, rfl, _⟩ := (liftInstrAt_store_iff hoff).mp (Option.some.inj hFetch)
    exact (hSt k a0 v0 hk (by rw [Array.getElem?_eq_getElem hk, hqk])).2.2.2 htEq

private theorem symBoardSafe_liftNoStore {bits : Nat} (pin ptr : Word bits)
    (hPtr : ptr.val = 20 ∨ ptr.val = 21)
    {q : Array (Instr bits 15)} (hNSJ : NoStoreJumps15 0 q.size q) :
    SymBoardSafe (symLiftCode pin ptr q) :=
  symBoardSafe_liftSafeSeg pin ptr hPtr (safeSeg_of_noStoreJumps 0 (by simpa using hNSJ))

private theorem forall_mem_nil {α : Type _} (P : α → Prop) :
    ∀ x ∈ ([] : List α), P x := fun _ h => False.elim (List.not_mem_nil h)

private theorem forall_mem_cons {α : Type _} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ (x :: xs), P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h'
  · exact hx
  · exact hxs y h'

private def zipIdxFrom {α : Type _} (k : Nat) : List α → List (Nat × α)
  | [] => []
  | x :: xs => (k, x) :: zipIdxFrom (k + 1) xs

private theorem getElem_mem_zipIdxFrom {α : Type _} :
    ∀ (l : List α) (k i : Nat) (hi : i < l.length), (k + i, l[i]) ∈ zipIdxFrom k l
  | _ :: xs, k, 0, _ => by simp [zipIdxFrom]
  | _ :: xs, k, i + 1, hi => by
      have h' := getElem_mem_zipIdxFrom xs (k + 1) i (Nat.lt_of_succ_lt_succ hi)
      rw [show k + (i + 1) = (k + 1) + i by omega]
      exact List.mem_cons_of_mem _ h'

private theorem array_eq_toArray_of_toList {α : Type _} {a : Array α} {l : List α}
    (h : a.toList = l) : a = l.toArray := by
  cases a; cases h; rfl

private theorem isImmLt4_of_eq {bits : Nat} {l : List (Instr bits 15)} {idx : Nat}
    {r0 : Fin 15} {w : Word bits}
    (hGet : l.toArray[idx]? = some (.imm r0 w)) (hw : w.val < 4) :
    isImmLt4At15 l.toArray idx r0 := ⟨w, hGet, hw⟩

private theorem word_mk_lt_4 {bits k : Nat} {hk : k < 2 ^ bits} (h : k < 4) :
    (⟨k, hk⟩ : Word bits).val < 4 := h

private theorem word_zero_lt_4 {bits : Nat} : (0 : Word bits).val < 4 :=
  Nat.lt_of_le_of_lt (Nat.mod_le 0 _) (by decide)

private theorem storeData_absurd_of_isStoreFalse {bits : Nat} {a : Array (Instr bits 15)}
    (p : Nat × Instr bits 15) (hf : isStore15 p.2 = false) :
    ∀ r v, p.2 = .storeData r v → 0 < p.1 ∧ isImmLt4At15 a (p.1 - 1) r := by
  intro r v h; rw [h] at hf; cases hf

private theorem storeIdx_absurd_of_isStoreFalse {bits : Nat} (p : Nat × Instr bits 15)
    (l : List (Instr bits 15)) (hf : isStore15 p.2 = false) :
    (∃ r v, p.2 = .storeData r v) → ∀ y ∈ l, noJumpTo15 p.1 y := by
  rintro ⟨r, v, h⟩; rw [h] at hf; cases hf

private theorem nsj_of_toList_eq {bits : Nat} {a : Array (Instr bits 15)} {l : List (Instr bits 15)}
    (hl : a.toList = l) (h1 : ∀ x ∈ l, isStore15 x = false)
    (h2 : ∀ x ∈ l, jumpsInBounds15 0 l.length x) :
    NoStoreJumps15 0 a.size a := by
  have hSz : a.size = l.length := by rw [← Array.length_toList, hl]
  rw [hSz]
  exact nsj_of_list 0 l.length a (fun x hx => h1 x (hl ▸ hx)) (fun x hx => h2 x (hl ▸ hx))

private theorem safeSeg_of_zipIdx {bits : Nat} (l : List (Instr bits 15))
    (h0 : isStoreAt15 l.toArray 0 = false)
    (h1 : ∀ p ∈ zipIdxFrom 0 l, ∀ r v, p.2 = .storeData r v →
      0 < p.1 ∧ isImmLt4At15 l.toArray (p.1 - 1) r)
    (h2 : ∀ x ∈ l, jumpsInBounds15 0 l.length x)
    (h3 : ∀ p ∈ zipIdxFrom 0 l, (∃ r v, p.2 = .storeData r v) →
      ∀ y ∈ l, noJumpTo15 p.1 y) :
    SafeSeg15 0 l.toArray := by
  refine safeSeg_of_list 0 l h0 (fun i hi r v hget => ?_)
    (fun i hi => by simpa using h2 l[i] (List.getElem_mem hi))
    (fun j hj hst i hi => ?_)
  · have hlt : i < l.length := hi
    have hmem : (i, l[i]) ∈ zipIdxFrom 0 l := by
      simpa using getElem_mem_zipIdxFrom l 0 i hlt
    have hsome : l.toArray[i]? = some l[i] := by
      rw [Array.getElem?_eq_getElem (by simpa using hlt)]; rfl
    rw [hsome] at hget
    exact h1 (i, l[i]) hmem r v (Option.some.inj hget)
  · have hmem : (j, l[j]) ∈ zipIdxFrom 0 l := by
      simpa using getElem_mem_zipIdxFrom l 0 j hj
    have hArrGet : l.toArray[j]? = some l[j] := by
      rw [Array.getElem?_eq_getElem (by simpa using hj)]; rfl
    have hst' : ∃ r v, l[j] = .storeData r v := by
      rw [isStoreAt15, hArrGet] at hst
      cases hlj : l[j] <;> simp [hlj] at hst
      exact ⟨_, _, rfl⟩
    simpa using h3 (j, l[j]) hmem hst' l[i] (List.getElem_mem hi)

private theorem safeSeg_of_toList_eq {bits : Nat} {a : Array (Instr bits 15)} {l : List (Instr bits 15)}
    (hl : a.toList = l) (hSafe : SafeSeg15 0 l.toArray) : SafeSeg15 0 a := by
  have hArr : a = l.toArray := array_eq_toArray_of_toList hl
  rwa [hArr]

private theorem nat_add_congr {a a' b b' : Nat} (ha : a = a') (hb : b = b') : a + b = a' + b' := by
  subst ha hb; rfl
private theorem nat_sub_congr {a a' b b' : Nat} (ha : a = a') (hb : b = b') : a - b = a' - b' := by
  subst ha hb; rfl
private theorem nat_mul_congr {a a' b b' : Nat} (ha : a = a') (hb : b = b') : a * b = a' * b' := by
  subst ha hb; rfl
private theorem array_size_of_toList {α : Type _} {a : Array α} {l : List α}
    (h : a.toList = l) : a.size = l.length := by
  rw [← Array.length_toList, h]
private theorem goto_congr {bits regs : Nat} {a b : Nat} (h : a = b) :
    (Instr.goto a : Instr bits regs) = .goto b := congrArg Instr.goto h
private theorem branchLt_congr {bits regs : Nat} (x y : Fin regs) {a a' b b' : Nat}
    (ha : a = a') (hb : b = b') :
    (Instr.branchLt x y a b : Instr bits regs) = .branchLt x y a' b' := by
  subst ha hb; rfl
private theorem toList_append_congr {α : Type _} {a b : Array α} {la lb l : List α}
    (ha : a.toList = la) (hb : b.toList = lb) (hc : la ++ lb = l) :
    (a ++ b).toList = l := by
  rw [Array.toList_append, ha, hb, hc]
private theorem toList_map_congr {α β : Type _} {f : α → β} {a : Array α} {la : List α} {lb : List β}
    (ha : a.toList = la) (hm : la.map f = lb) :
    (a.map f).toList = lb := by
  rw [Array.toList_map, ha, hm]
private theorem toList_set_congr {α : Type _} {a : Array α} {i n : Nat} {v w : α} {h : i < a.size}
    {la lb : List α} (ha : a.toList = la) (hi : i = n) (hv : v = w) (hs : la.set n w = lb) :
    (a.set i v h).toList = lb := by
  rw [Array.toList_set, ha, hi, hv, hs]
private theorem list_append_cons_congr {α : Type _} (x : α) (xs ys zs : List α)
    (h : xs ++ ys = zs) : (x :: xs) ++ ys = x :: zs := by simp [h]
private theorem list_map_cons_congr {α β : Type _} (f : α → β) (x : α) (xs : List α) (y : β) (ys : List β)
    (hy : f x = y) (hys : xs.map f = ys) : (x :: xs).map f = y :: ys := by simp [hy, hys]
private theorem list_set_zero_congr {α : Type _} (x : α) (xs : List α) (v : α) :
    (x :: xs).set 0 v = v :: xs := rfl
private theorem list_set_succ_congr {α : Type _} (x : α) (xs : List α) (n : Nat) (v : α) (ys : List α)
    (h : xs.set n v = ys) : (x :: xs).set (n + 1) v = x :: ys := by simp [h]
private theorem toList_list_cons {α : Type _} (x y : α) (xs ys : List α)
    (hx : x = y) (hxs : xs = ys) : x :: xs = y :: ys := by simp [hx, hxs]
private theorem list_append_congr {α : Type _} (a b c d r : List α)
    (ha : a = c) (hb : b = d) (hc : c ++ d = r) : a ++ b = r := by rw [ha, hb, hc]
private theorem list_map_congr {α β : Type _} (f : α → β) (a c : List α) (r : List β)
    (ha : a = c) (hm : c.map f = r) : a.map f = r := by rw [ha, hm]

section Norm15
open Lean Meta Elab Tactic

private meta def mkCons (ty x xs : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) ty x xs

private meta def mkNil (ty : Expr) : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) ty

private meta def mkRefl0 (ty a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty a

private meta def mkListAppendProof (elemTy : Expr) (xs ys : List Expr) (ysExpr : Expr) :
    Expr × List Expr × Expr × Expr :=
  match xs with
  | [] =>
      let pf := mkApp2 (mkConst ``List.nil_append [Level.zero]) elemTy ysExpr
      (ysExpr, ys, ysExpr, pf)
  | x :: rest =>
      let restE := rest.foldr (mkCons elemTy) (mkNil elemTy)
      let (_, zs, zsE, hRest) := mkListAppendProof elemTy rest ys ysExpr
      let consZs := mkCons elemTy x zsE
      let pf := mkAppN (mkConst ``list_append_cons_congr [Level.zero]) #[elemTy, x, restE, ysExpr, zsE, hRest]
      (consZs, x :: zs, consZs, pf)

private meta def mkListSetProof (elemTy : Expr) (xs : List Expr) (idx : Nat) (v : Expr) :
    List Expr × Expr × Expr :=
  match xs, idx with
  | [], _ =>
      let nilE := mkNil elemTy
      let lhs := mkApp4 (mkConst ``List.set [Level.zero]) elemTy nilE (mkNatLit idx) v
      ([], nilE, mkRefl0 (mkApp (mkConst ``List [Level.zero]) elemTy) lhs)
  | x :: rest, 0 =>
      let restE := rest.foldr (mkCons elemTy) (mkNil elemTy)
      let resE := mkCons elemTy v restE
      let pf := mkAppN (mkConst ``list_set_zero_congr [Level.zero]) #[elemTy, x, restE, v]
      (v :: rest, resE, pf)
  | x :: rest, n + 1 =>
      let (ys, ysE, hRest) := mkListSetProof elemTy rest n v
      let restE := rest.foldr (mkCons elemTy) (mkNil elemTy)
      let resE := mkCons elemTy x ysE
      let pf := mkAppN (mkConst ``list_set_succ_congr [Level.zero]) #[elemTy, x, restE, mkNatLit n, v, ysE, hRest]
      (x :: ys, resE, pf)

mutual
private meta partial def evalNatWithProof (e : Expr) : MetaM (Nat × Expr) := do
  let e ← whnfCore e
  if let some n := e.rawNatLit? then
    return (n, mkRefl0 (mkConst ``Nat) e)
  match_expr e with
  | Nat.add a b =>
      let (na, ha) ← evalNatWithProof a
      let (nb, hb) ← evalNatWithProof b
      let n := na + nb
      let natTy := mkConst ``Nat
      let nLit := mkNatLit n
      let mid := mkApp2 (mkConst ``Nat.add) (mkNatLit na) (mkNatLit nb)
      let eq1 := mkAppN (mkConst ``nat_add_congr) #[a, mkNatLit na, b, mkNatLit nb, ha, hb]
      let pf := mkAppN (mkConst ``Eq.trans [Level.succ Level.zero]) #[natTy, e, mid, nLit, eq1, mkRefl0 natTy nLit]
      return (n, pf)
  | Nat.sub a b =>
      let (na, ha) ← evalNatWithProof a
      let (nb, hb) ← evalNatWithProof b
      let n := na - nb
      let natTy := mkConst ``Nat
      let nLit := mkNatLit n
      let mid := mkApp2 (mkConst ``Nat.sub) (mkNatLit na) (mkNatLit nb)
      let eq1 := mkAppN (mkConst ``nat_sub_congr) #[a, mkNatLit na, b, mkNatLit nb, ha, hb]
      let pf := mkAppN (mkConst ``Eq.trans [Level.succ Level.zero]) #[natTy, e, mid, nLit, eq1, mkRefl0 natTy nLit]
      return (n, pf)
  | Nat.mul a b =>
      let (na, ha) ← evalNatWithProof a
      let (nb, hb) ← evalNatWithProof b
      let n := na * nb
      let natTy := mkConst ``Nat
      let nLit := mkNatLit n
      let mid := mkApp2 (mkConst ``Nat.mul) (mkNatLit na) (mkNatLit nb)
      let eq1 := mkAppN (mkConst ``nat_mul_congr) #[a, mkNatLit na, b, mkNatLit nb, ha, hb]
      let pf := mkAppN (mkConst ``Eq.trans [Level.succ Level.zero]) #[natTy, e, mid, nLit, eq1, mkRefl0 natTy nLit]
      return (n, pf)
  | Array.size _ a =>
      let (la, lE, ha, elemTy) ← evalArrWithProof a
      let natTy := mkConst ``Nat
      let nLit := mkNatLit la.length
      let mid := mkApp2 (mkConst ``List.length [Level.zero]) elemTy lE
      let eq1 := mkAppN (mkConst ``array_size_of_toList [Level.zero]) #[elemTy, a, lE, ha]
      let pf := mkAppN (mkConst ``Eq.trans [Level.succ Level.zero]) #[natTy, e, mid, nLit, eq1, mkRefl0 natTy nLit]
      return (la.length, pf)
  | List.length α xs =>
      let (la, lE, ha, _) ← evalListWithProof xs
      let natTy := mkConst ``Nat
      let nLit := mkNatLit la.length
      let lenFn := mkApp (mkConst ``List.length [Level.zero]) α
      let eq1 := mkAppN (mkConst ``congrArg [Level.succ Level.zero, Level.succ Level.zero])
        #[mkApp (mkConst ``List [Level.zero]) α, natTy, xs, lE, lenFn, ha]
      let mid := mkApp lenFn lE
      let pf := mkAppN (mkConst ``Eq.trans [Level.succ Level.zero]) #[natTy, e, mid, nLit, eq1, mkRefl0 natTy nLit]
      return (la.length, pf)
  | _ =>
      if let some e' ← unfoldDefinition? e then
        evalNatWithProof e'
      else
        let e' ← withTransparency .all (whnf e)
        if let some n := e'.rawNatLit? then
          return (n, mkRefl0 (mkConst ``Nat) (mkNatLit n))
        throwError "evalNatWithProof stuck on {← ppExpr e}"

private meta partial def evalInstrWithProof (e : Expr) : MetaM (Expr × Expr) := do
  let e ← whnfCore e
  match_expr e with
  | Instr.goto bits regs target =>
      let (n, hn) ← evalNatWithProof target
      let nLit := mkNatLit n
      let e' := mkApp3 (mkConst ``Instr.goto) bits regs nLit
      let pf := mkApp5 (mkConst ``goto_congr) bits regs target nLit hn
      return (e', pf)
  | Instr.branchLt bits regs x y a b =>
      let (na, ha) ← evalNatWithProof a
      let (nb, hb) ← evalNatWithProof b
      let e' := mkAppN (mkConst ``Instr.branchLt) #[bits, regs, x, y, mkNatLit na, mkNatLit nb]
      let pf := mkAppN (mkConst ``branchLt_congr) #[bits, regs, x, y, a, mkNatLit na, b, mkNatLit nb, ha, hb]
      return (e', pf)
  | _ =>
      if e.isApp && e.getAppFn.constName?.any (fun n => n.toString.startsWith "PaperB.RamProgram.Instr.") then
        return (e, ← mkEqRefl e)
      if let some e' ← unfoldDefinition? e then
        evalInstrWithProof e'
      else
        return (e, ← mkEqRefl e)

private meta partial def mkListMapProof (α β f : Expr) (xs : List Expr) : MetaM (List Expr × Expr × Expr) := do
  match xs with
  | [] =>
      let nilB := mkNil β
      let pf := mkApp3 (mkConst ``List.map_nil [Level.zero, Level.zero]) α β f
      return ([], nilB, pf)
  | x :: rest =>
      let (ys, ysExpr, hRest) ← mkListMapProof α β f rest
      let (y, hy) ← evalInstrWithProof (mkApp f x)
      let restE := rest.foldr (mkCons α) (mkNil α)
      let consY := mkCons β y ysExpr
      let pf := mkAppN (mkConst ``list_map_cons_congr [Level.zero, Level.zero]) #[α, β, f, x, restE, y, ysExpr, hy, hRest]
      return (y :: ys, consY, pf)

private meta partial def evalListWithProof (e : Expr) : MetaM (List Expr × Expr × Expr × Expr) := do
  let e ← whnfCore e
  if let .proj `Array 0 inner := e then
    return ← evalArrWithProof inner
  match_expr e with
  | List.nil α =>
      return ([], e, mkRefl0 (mkApp (mkConst ``List [Level.zero]) α) e, α)
  | List.cons α x xs =>
      let (x', hx) ← evalInstrWithProof x
      let (rest, restE, hRest, _) ← evalListWithProof xs
      let resE := mkCons α x' restE
      let pf := mkAppN (mkConst ``toList_list_cons [Level.zero]) #[α, x, x', xs, restE, hx, hRest]
      return (x' :: rest, resE, pf, α)
  | List.append α xs ys =>
      let (la, laE, ha, _) ← evalListWithProof xs
      let (lb, lbE, hb, _) ← evalListWithProof ys
      let (_, l, lE, hc) := mkListAppendProof α la lb lbE
      let pf := mkAppN (mkConst ``list_append_congr [Level.zero]) #[α, xs, ys, laE, lbE, lE, ha, hb, hc]
      return (l, lE, pf, α)
  | List.map α β f xs =>
      let (la, laE, ha, _) ← evalListWithProof xs
      let (lb, lbE, hm) ← mkListMapProof α β f la
      let pf := mkAppN (mkConst ``list_map_congr [Level.zero, Level.zero]) #[α, β, f, xs, laE, lbE, ha, hm]
      return (lb, lbE, pf, β)
  | _ =>
      if let some e' ← unfoldDefinition? e then
        evalListWithProof e'
      else
        throwError "evalListWithProof stuck on {← ppExpr e}"

private meta partial def evalArrWithProof (e : Expr) : MetaM (List Expr × Expr × Expr × Expr) := do
  let e ← whnfCore e
  match_expr e with
  | Array.mk _ xs => evalListWithProof xs
  | List.toArray _ xs => evalListWithProof xs
  | Array.emptyWithCapacity α _ =>
      let nilE := mkNil α
      return ([], nilE, mkRefl0 (mkApp (mkConst ``List [Level.zero]) α) nilE, α)
  | Array.append α a b =>
      let (la, laE, ha, _) ← evalArrWithProof a
      let (lb, lbE, hb, _) ← evalArrWithProof b
      let (_, l, lE, hc) := mkListAppendProof α la lb lbE
      let pf := mkAppN (mkConst ``toList_append_congr [Level.zero]) #[α, a, b, laE, lbE, lE, ha, hb, hc]
      return (l, lE, pf, α)
  | Array.map α β f a =>
      let (la, laE, ha, _) ← evalArrWithProof a
      let (lb, lbE, hm) ← mkListMapProof α β f la
      let pf := mkAppN (mkConst ``toList_map_congr [Level.zero, Level.zero]) #[α, β, f, a, laE, lbE, ha, hm]
      return (lb, lbE, pf, β)
  | Array.set α a i v h =>
      let (la, laE, ha, _) ← evalArrWithProof a
      let (n, hi) ← evalNatWithProof i
      let (v', hv) ← evalInstrWithProof v
      let (lb, lbE, hs) := mkListSetProof α la n v'
      let pf := mkAppN (mkConst ``toList_set_congr [Level.zero]) #[α, a, i, mkNatLit n, v, v', h, laE, lbE, ha, hi, hv, hs]
      return (lb, lbE, pf, α)
  | _ =>
      if let some e' ← unfoldDefinition? e then
        evalArrWithProof e'
      else
        throwError "evalArrWithProof stuck on {← ppExpr e}"
end

private meta def mkForallMem (α predE : Expr) (xs : List Expr) (mkElemProof : Expr → MetaM Expr) :
    MetaM Expr := do
  let rec go : List Expr → MetaM (Expr × Expr)
    | [] =>
        return (mkNil α, mkApp2 (mkConst ``forall_mem_nil [Level.zero]) α predE)
    | x :: rest => do
        let (restE, hRest) ← go rest
        let hx ← mkElemProof x
        let pf := mkAppN (mkConst ``forall_mem_cons [Level.zero]) #[α, predE, x, restE, hx, hRest]
        return (mkCons α x restE, pf)
  let (_, pf) ← go xs
  return pf

private meta def mkDecideTrue (propExpr : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) propExpr)
  return mkApp3 (mkConst ``of_decide_eq_true) propExpr inst (mkRefl0 (mkConst ``Bool) (mkConst ``true))

private meta def mkJumpsInBounds15Proof (bitsExpr : Expr) (lo hi : Nat) (x : Expr) :
    MetaM Expr := do
  match_expr x with
  | Instr.branchLt _ _ _ _ a b =>
      let leLoA ← mkAppM ``Nat.zero_le #[a]
      let leAHi ← mkDecideTrue (← mkAppM ``LE.le #[a, mkNatLit hi])
      let leLoB ← mkAppM ``Nat.zero_le #[b]
      let leBHi ← mkDecideTrue (← mkAppM ``LE.le #[b, mkNatLit hi])
      let p3 ← mkAppM ``And.intro #[leLoB, leBHi]
      let p2 ← mkAppM ``And.intro #[leAHi, p3]
      mkAppM ``And.intro #[leLoA, p2]
  | Instr.goto _ _ d =>
      let leLoD ← mkAppM ``Nat.zero_le #[d]
      let leDHi ← mkDecideTrue (← mkAppM ``LE.le #[d, mkNatLit hi])
      mkAppM ``And.intro #[leLoD, leDHi]
  | _ =>
      let target := mkAppN (mkConst ``jumpsInBounds15) #[bitsExpr, mkNatLit lo, mkNatLit hi, x]
      mkExpectedTypeHint (mkConst ``True.intro) target

private meta def mkNoJumpTo15Proof (bitsExpr : Expr) (target : Nat) (y : Expr) : MetaM Expr := do
  match_expr y with
  | Instr.branchLt _ _ _ _ a b =>
      let neA ← mkDecideTrue (mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Nat) a (mkNatLit target)))
      let neB ← mkDecideTrue (mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Nat) b (mkNatLit target)))
      mkAppM ``And.intro #[neA, neB]
  | Instr.goto _ _ d =>
      mkDecideTrue (mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Nat) d (mkNatLit target)))
  | _ =>
      let goal := mkAppN (mkConst ``noJumpTo15) #[bitsExpr, mkNatLit target, y]
      mkExpectedTypeHint (mkConst ``True.intro) goal

local elab "prove_nsj15" : tactic => withMainContext do
  let goal ← getMainTarget
  match_expr goal with
  | NoStoreJumps15 bitsExpr _ _ q =>
      let (elems, lE, hToList, elemTy) ← evalArrWithProof q
      let n := elems.length
      let predNoStore ← withLocalDeclD `x elemTy fun x =>
        mkLambdaFVars #[x] (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool)
          (mkApp2 (mkConst ``isStore15) bitsExpr x) (mkConst ``false))
      let hNoStoreList ← mkForallMem elemTy predNoStore elems fun _ =>
        pure (mkRefl0 (mkConst ``Bool) (mkConst ``false))
      let predJumps ← withLocalDeclD `x elemTy fun x =>
        mkLambdaFVars #[x] (mkAppN (mkConst ``jumpsInBounds15) #[bitsExpr, mkNatLit 0, mkNatLit n, x])
      let hJumpsList ← mkForallMem elemTy predJumps elems (mkJumpsInBounds15Proof bitsExpr 0 n)
      let pf := mkAppN (mkConst ``nsj_of_toList_eq) #[bitsExpr, q, lE, hToList, hNoStoreList, hJumpsList]
      closeMainGoal `prove_nsj15 pf
  | _ => throwError "prove_nsj15 expected NoStoreJumps15 goal"

private meta partial def solveZipForall (g : MVarId) (items : List (Nat × Expr))
    (mkItemProof : MVarId → Nat → Expr → MetaM (Option Expr)) : MetaM (List MVarId) := do
  match items with
  | [] =>
      let _ ← g.apply (mkConst ``forall_mem_nil [Level.zero])
      return []
  | (idx, x) :: rest =>
      let subGoals ← g.apply (mkConst ``forall_mem_cons [Level.zero])
      match subGoals with
      | [gHead, gTail] =>
          if let some pfHead ← mkItemProof gHead idx x then
            gHead.assign pfHead
            solveZipForall gTail rest mkItemProof
          else
            let tailGoals ← solveZipForall gTail rest mkItemProof
            return gHead :: tailGoals
      | _ => throwError "solveZipForall unexpected subgoals"

local elab "prove_safe15" : tactic => withMainContext do
  let goal ← getMainTarget
  match_expr goal with
  | SafeSeg15 bitsExpr _ q =>
      let (elems, lE, hToList, elemTy) ← evalArrWithProof q
      let n := elems.length
      let arrE ← mkAppM ``List.toArray #[lE]
      let mg ← getMainGoal
      let safeGoals ← mg.apply (mkAppN (mkConst ``safeSeg_of_toList_eq) #[bitsExpr, q, lE, hToList])
      let [gSafe] := safeGoals | throwError "prove_safe15 unexpected wrapper goals"
      let subGoals ← gSafe.apply (mkApp2 (mkConst ``safeSeg_of_zipIdx) bitsExpr lE)
      let [g0, g1, g2, g3] := subGoals | throwError "prove_safe15 unexpected safeSeg_of_zipIdx goals"
      -- g0: isStoreAt15 l.toArray 0 = false
      g0.assign (mkRefl0 (mkConst ``Bool) (mkConst ``false))
      -- g2: ∀ x ∈ l, jumpsInBounds15 0 l.length x
      let predJumps ← withLocalDeclD `x elemTy fun x =>
        mkLambdaFVars #[x] (mkAppN (mkConst ``jumpsInBounds15) #[bitsExpr, mkNatLit 0, mkNatLit n, x])
      let h2 ← mkForallMem elemTy predJumps elems (mkJumpsInBounds15Proof bitsExpr 0 n)
      g2.assign h2
      -- g1 & g3
      let zipped := elems.zipIdx.map fun (x, i) => (i, x)
      let storeGoals ← solveZipForall g1 zipped fun _ idx x => do
        match_expr x with
        | Instr.storeData _ _ _ _ => return none
        | _ =>
            let pExpr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) elemTy (mkNatLit idx) x
            let hf := mkRefl0 (mkConst ``Bool) (mkConst ``false)
            return some (mkAppN (mkConst ``storeData_absurd_of_isStoreFalse) #[bitsExpr, arrE, pExpr, hf])
      let predNoJump := fun (j : Nat) => withLocalDeclD `y elemTy fun y =>
        mkLambdaFVars #[y] (mkAppN (mkConst ``noJumpTo15) #[bitsExpr, mkNatLit j, y])
      let rem3 ← solveZipForall g3 zipped fun gHead idx x => do
        match_expr x with
        | Instr.storeData _ _ _ _ =>
            let hAllY ← mkForallMem elemTy (← predNoJump idx) elems (mkNoJumpTo15Proof bitsExpr idx)
            let dom ← whnf (← gHead.getType)
            let pf ← withLocalDeclD `h dom.bindingDomain! fun h => mkLambdaFVars #[h] hAllY
            return some pf
        | _ =>
            let pExpr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) elemTy (mkNatLit idx) x
            let hf := mkRefl0 (mkConst ``Bool) (mkConst ``false)
            return some (mkAppN (mkConst ``storeIdx_absurd_of_isStoreFalse) #[bitsExpr, pExpr, lE, hf])
      let mut leftovers := rem3
      for sg in storeGoals do
        setGoals [sg]
        evalTactic (← `(tactic| (rintro r v h; cases h; refine ⟨by try dsimp only; exact Nat.zero_lt_succ _, isImmLt4_of_eq rfl (by first | exact word_zero_lt_4 | exact word_mk_lt_4 (by decide))⟩)))
        leftovers := leftovers ++ (← getGoals)
      setGoals leftovers
  | _ => throwError "prove_safe15 expected SafeSeg15 goal"

/-! #### Proof of `symLookupPhase_boardSafe` -/

private theorem symLoadCallCode_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symLoadCallCode wide).code :=
  symBoardSafe_ofOps wide _ rfl

private theorem symWeightedCode_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits)
    (pin ptr : Word bits) (hPtr : ptr.val = 20 ∨ ptr.val = 21) :
    SymBoardSafe (symWeightedCode wide pin ptr) := by
  unfold symWeightedCode
  refine symBoardSafe_liftSafeSeg pin ptr hPtr ?_
  rw [map_toInstr15_id]
  prove_safe15

private theorem symCallProgramCode_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits)
    (pin ptr : Word bits) (hPtr : ptr.val = 20 ∨ ptr.val = 21) :
    SymBoardSafe (symCallProgramCode wide pin ptr) := by
  let prep := symLoadCallCode wide
  exact symBoardSafe_join prep.haltFits (symLoadCallCode_boardSafe wide)
    (symWeightedCode_boardSafe wide pin ptr hPtr) prep.haltAt

private theorem symSetupPhase_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symSetupPhase wide).code :=
  symBoardSafe_link (symBoardSafe_ofOps wide _ rfl)
    (symBoardSafe_link (symBoardSafe_ofOps wide _ rfl) (symBoardSafe_ofOps wide _ rfl))

private theorem symPairLabels_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symPairLabels (bits := bits)).code :=
  symBoardSafe_link (symBoardSafe_ofOps wide _ rfl)
    (symBoardSafe_link
      (symBoardSafe_branch (liftReg 1) (liftReg 10)
        (symBoardSafe_ofOps wide _ rfl) (symBoardSafe_ofOps wide _ rfl))
      (symBoardSafe_ofOps wide _ rfl))

private theorem symCandCommon_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symCandCommon wide).code := by
  unfold symCandCommon
  refine symBoardSafe_normalize (symBoardSafe_liftSafeSeg _ _ (Or.inl rfl) ?_)
  rw [map_toInstr15_id]
  prove_safe15

private theorem symCandChooseChild_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symCandChooseChild wide).code := by
  unfold symCandChooseChild
  refine symBoardSafe_branch (liftReg 0) (liftReg 3) ?_ (symBoardSafe_ofOps wide _ rfl)
  refine symBoardSafe_link (symBoardSafe_ofOps wide _ rfl)
    (symBoardSafe_link ?_ (symBoardSafe_ofOps wide _ rfl))
  refine symBoardSafe_normalize (symBoardSafe_liftNoStore _ _ (Or.inl rfl) ?_)
  rw [map_toInstr15_id]
  prove_nsj15

private theorem symCandidate_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symCandidate wide).code := by
  refine symBoardSafe_pipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symCandCommon_boardSafe wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symCandChooseChild_boardSafe wide
  cases hp

private theorem symPairKey_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symPairKey (bits := bits)).code := by
  unfold symPairKey
  have hSkip : SymBoardSafe (SymPhase.ofOps (bits := bits) []).code := symBoardSafe_ofOps wide _ rfl
  have hZero : SymBoardSafe (SymPhase.ofOps (bits := bits) [.constant 0 (.lit 0)]).code :=
    symBoardSafe_ofOps wide _ rfl
  have hRetain : ∀ (a b : Fin 15),
      SymBoardSafe (SymPhase.branch (liftReg a) (liftReg b)
        (SymPhase.ofOps (bits := bits) [.constant 0 (.lit 0)]).code
        (SymPhase.branch (liftReg b) (liftReg a)
          (SymPhase.ofOps (bits := bits) [.constant 0 (.lit 0)]).code
          (SymPhase.ofOps (bits := bits) []).code).code).code :=
    fun a b => symBoardSafe_branch _ _ hZero (symBoardSafe_branch _ _ hZero hSkip)
  exact symBoardSafe_branch _ _
    (symBoardSafe_link (symBoardSafe_ofOps wide _ rfl) (symBoardSafe_link (hRetain 2 6) (hRetain 3 7)))
    hSkip

private theorem symRecognize_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symRecognize wide).code := by
  refine symBoardSafe_pipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symPairLabels_boardSafe wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symCandidate_boardSafe wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symPairKey_boardSafe wide
  cases hp

private theorem symDropThreshold_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symDropThreshold wide).code := by
  unfold symDropThreshold
  exact symBoardSafe_branch _ _
    (symBoardSafe_link
      (symBoardSafe_normalize (symCallProgramCode_boardSafe wide _ _ (Or.inr rfl)))
      (symBoardSafe_link (symBoardSafe_ofOps wide _ rfl)
        (symBoardSafe_branch _ _ (symBoardSafe_ofOps wide _ rfl) symBoardSafe_haltSingleton)))
    (symBoardSafe_ofOps wide _ rfl)

private theorem symDropController_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symDropController wide).code := by
  unfold symDropController
  have hRes : SymBoardSafe
      (SymPhase.seedPipeline [symDropSetupLeft wide, symDropThreshold wide, symDropSetupRight wide, symDropThreshold wide]).code := by
    refine symBoardSafe_seedPipeline _ fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symBoardSafe_ofOps wide _ rfl
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symDropThreshold_boardSafe wide
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symBoardSafe_ofOps wide _ rfl
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symDropThreshold_boardSafe wide
    cases hp
  refine symBoardSafe_seedPipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symDropThreshold_boardSafe wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_branch _ _ hRes symBoardSafe_haltSingleton
  cases hp

private theorem symApplyEdge_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symApplyEdge wide).code := by
  unfold symApplyEdge
  have hSlot : ∀ (key depth : Fin 15),
      SymBoardSafe (SymPhase.branch (liftReg 3) (liftReg depth) #[.fixed .halt]
        (SymPhase.branch (liftReg key) (liftReg 2)
          (SymPhase.ofOps (bits := bits) [.copy 8 14]).code
          (SymPhase.ofOps (bits := bits) [.copy 9 14]).code).code).code :=
    fun _ _ => symBoardSafe_branch _ _ symBoardSafe_haltSingleton
      (symBoardSafe_branch _ _ (symBoardSafe_ofOps wide _ rfl) (symBoardSafe_ofOps wide _ rfl))
  refine symBoardSafe_seedPipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hSlot 11 12
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hSlot 10 13
  cases hp

private theorem symDropCollect_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symDropCollect wide).code := by
  unfold symDropCollect
  have hEdge : SymBoardSafe
      ((SymPhase.ofOps (bits := bits) [.constant 14 (.lit 0)]).link
        (SymPhase.branch (liftReg 14) (liftReg 0) (symApplyEdge wide).code #[.fixed .halt])).code :=
    symBoardSafe_link (symBoardSafe_ofOps wide _ rfl)
      (symBoardSafe_branch _ _ (symApplyEdge_boardSafe wide) symBoardSafe_haltSingleton)
  have hAdv : SymBoardSafe
      (SymPhase.ofOps (bits := bits) [.read 0 1, .constant 14 (symLit wide 1 (by decide)), .add 1 1 14]).code :=
    symBoardSafe_ofOps wide _ rfl
  refine symBoardSafe_seedPipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hEdge
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hAdv
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hEdge
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hAdv
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hEdge
  cases hp

private theorem symExtrema_boardSafe {bits : Nat} (upper : Bool) (wide : 28 < 2 ^ bits)
    (pinNat : Nat) (hpin : pinNat ≤ 28) :
    SymBoardSafe (symExtrema upper wide pinNat hpin).code := by
  unfold symExtrema
  refine symBoardSafe_branch _ _ (symCallProgramCode_boardSafe wide _ _ (Or.inr rfl)) ?_
  cases upper <;> exact symBoardSafe_ofOps wide _ rfl

private theorem symOccBase_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symOccBase wide).code := by
  unfold symOccBase
  have hNoOp : SymBoardSafe (SymPhase.ofOps (bits := bits) []).code := symBoardSafe_ofOps wide _ rfl
  have hCopy : ∀ dst src : Fin 15, SymBoardSafe (SymPhase.ofOps (bits := bits) [.copy dst src]).code :=
    fun _ _ => symBoardSafe_ofOps wide _ rfl
  exact symBoardSafe_branch _ _
    (symBoardSafe_link (symBoardSafe_ofOps wide _ rfl)
      (symBoardSafe_branch _ _
        (symBoardSafe_link
          (symBoardSafe_branch _ _ (hCopy 0 7) hNoOp)
          (symBoardSafe_branch _ _ (hCopy 1 8) hNoOp))
        hNoOp))
    hNoOp

private theorem symOccurrenceRead_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symOccurrenceRead wide).code := by
  refine symBoardSafe_seedPipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symExtrema_boardSafe false wide 5 (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symExtrema_boardSafe true wide 6 (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symOccBase_boardSafe wide
  cases hp

private theorem symReadNative_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symReadNative wide).code := by
  unfold symReadNative
  exact symBoardSafe_link
    (symBoardSafe_branch _ _ (symBoardSafe_ofOps wide _ rfl)
      (symBoardSafe_link (symBoardSafe_ofOps wide _ rfl)
        (symBoardSafe_branch _ _ (symBoardSafe_ofOps wide _ rfl) (symBoardSafe_ofOps wide _ rfl))))
    (symBoardSafe_link (symBoardSafe_ofOps wide _ rfl) (symOccurrenceRead_boardSafe wide))

private theorem symPairIntervals_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symPairIntervals wide).code := by
  refine symBoardSafe_pipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_link (symDropController_boardSafe wide) (symDropCollect_boardSafe wide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symReadNative_boardSafe wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symReadNative_boardSafe wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  cases hp

theorem symLookupPhase_boardSafe {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymBoardSafe (symLookupPhase wide).code := by
  refine symBoardSafe_link (symSetupPhase_boardSafe wide) (symBoardSafe_pipeline _ fun p hp => ?_)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symRecognize_boardSafe wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symBoardSafe_ofOps wide _ rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · unfold symSelectHit symHit symHitArgsSetup symHitArgsRecover
    exact symBoardSafe_branch _ _
      (symBoardSafe_link (symBoardSafe_ofOps wide _ rfl)
        (symBoardSafe_link (symPairIntervals_boardSafe wide) (symBoardSafe_ofOps wide _ rfl)))
      (symBoardSafe_ofOps wide _ rfl)
  cases hp

end Norm15

end BoardSafe

section NoLoadInput

def SymInstrNoLoadInput {bits : Nat} : SymInstr bits → Prop
  | .fixed (.loadInput _ _) => False
  | _ => True

def SymNoLoadInput {bits : Nat} (c : Array (SymInstr bits)) : Prop :=
  ∀ i (_hi : i < c.size), SymInstrNoLoadInput c[i]

private theorem symInstrNoLoadInput_relocate {bits : Nat} (base : Nat) {x : SymInstr bits}
    (hx : SymInstrNoLoadInput x) : SymInstrNoLoadInput (symRelocate base x) := by
  cases x with
  | fixed op => cases op <;> simp [SymInstrNoLoadInput, symRelocate, relocateInstr] at hx ⊢
  | immBoard _ _ _ => trivial
  | immDropKeys _ => trivial

private theorem symInstrNoLoadInput_return {bits : Nat} (entry done : Nat) {x : SymInstr bits}
    (hx : SymInstrNoLoadInput x) : SymInstrNoLoadInput (symReturnInstr entry done x) := by
  cases x with
  | fixed op =>
      cases op with
      | halt => simp [SymInstrNoLoadInput, symReturnInstr]
      | _ => exact symInstrNoLoadInput_relocate entry hx
  | immBoard _ _ _ => trivial
  | immDropKeys _ => trivial

private theorem symNoLoadInput_haltSingleton {bits : Nat} :
    SymNoLoadInput (#[.fixed (.halt : Instr bits 16)]) := by
  intro i hi; simp only [Array.size_singleton] at hi
  have : i = 0 := by omega
  subst i; trivial

private theorem symNoLoadInput_ofOps {bits : Nat} (ops : List (SymOp bits)) :
    SymNoLoadInput (SymPhase.ofOps ops).code := by
  intro i hi
  dsimp only [SymPhase.ofOps] at hi ⊢
  simp only [Array.size_append, List.size_toArray, List.length_map, List.length_singleton] at hi
  by_cases hLt : i < ops.length
  · rw [Array.getElem_append_left (by simp [hLt])]
    simp only [List.getElem_toArray, List.getElem_map]
    cases ops[i] with
    | constant _ w => cases w <;> trivial
    | copy _ _ | add _ _ _ | subtract _ _ _ | read _ _ | store _ _ => trivial
  · have hEq : i = ops.length := by omega
    subst hEq
    rw [Array.getElem_append_right (by simp)]
    simp [SymInstrNoLoadInput]

private theorem symNoLoadInput_join {bits : Nat} {a b : Array (SymInstr bits)}
    {haltPC : Nat} {hFits : haltPC < a.size}
    (ha : SymNoLoadInput a) (hb : SymNoLoadInput b) :
    SymNoLoadInput (symJoin a b haltPC hFits) := by
  intro i hi
  simp only [symJoin, Array.size_append, Array.size_set, Array.size_map] at hi ⊢
  by_cases hLeft : i < a.size
  · rw [Array.getElem_append_left (by simp [hLeft]), Array.getElem_set]
    split
    · trivial
    · exact ha i hLeft
  · rw [Array.getElem_append_right (by simp; omega), Array.getElem_map]
    exact symInstrNoLoadInput_relocate a.size (hb _ (by simp at hi ⊢; omega))

private theorem symNoLoadInput_link {bits : Nat} {a b : SymPhase bits}
    (ha : SymNoLoadInput a.code) (hb : SymNoLoadInput b.code) :
    SymNoLoadInput (a.link b).code :=
  symNoLoadInput_join ha hb

private theorem symNoLoadInput_normalize {bits : Nat} {a : Array (SymInstr bits)}
    (ha : SymNoLoadInput a) : SymNoLoadInput (SymPhase.normalize a).code := by
  intro i hi
  simp only [SymPhase.normalize, Array.size_append, Array.size_map, Array.size_singleton] at hi ⊢
  by_cases hLt : i < a.size
  · rw [Array.getElem_append_left (by simp [hLt]), Array.getElem_map]
    exact symInstrNoLoadInput_return 0 a.size (ha i hLt)
  · rw [Array.getElem_append_right (by simp; omega)]
    simp [SymInstrNoLoadInput]

private theorem symNoLoadInput_branch {bits : Nat} (x y : Fin 16)
    {onTrue onFalse : Array (SymInstr bits)}
    (ht : SymNoLoadInput onTrue) (hf : SymNoLoadInput onFalse) :
    SymNoLoadInput (SymPhase.branch x y onTrue onFalse).code := by
  intro i hi
  dsimp only [SymPhase.branch] at hi ⊢
  simp only [Array.size_append, Array.size_singleton, Array.size_map] at hi
  by_cases hLast : i = 1 + onTrue.size + onFalse.size
  · subst hLast
    rw [Array.getElem_append_right (by simp [Array.size_append]; omega)]
    simp [SymInstrNoLoadInput]
  · rw [Array.getElem_append_left (by simp [Array.size_append]; omega)]
    by_cases hFalse : 1 + onTrue.size ≤ i
    · rw [Array.getElem_append_right (by simp [Array.size_append]; omega), Array.getElem_map]
      exact symInstrNoLoadInput_return _ _ (hf _ (by simp [Array.size_append]; omega))
    · rw [Array.getElem_append_left (by simp [Array.size_append]; omega)]
      by_cases hZero : i = 0
      · subst hZero
        rw [Array.getElem_append_left (by simp)]
        trivial
      · rw [Array.getElem_append_right (by simp; omega), Array.getElem_map]
        exact symInstrNoLoadInput_return _ _ (ht _ (by simp; omega))

private theorem symNoLoadInput_pipeline {bits : Nat} :
    ∀ (ps : List (SymPhase bits)),
      (∀ p ∈ ps, SymNoLoadInput p.code) → SymNoLoadInput (SymPhase.pipeline ps).code
  | [], _ => symNoLoadInput_haltSingleton
  | p :: ps, h => symNoLoadInput_link (h p (List.mem_cons_self ..))
      (symNoLoadInput_pipeline ps (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem symNoLoadInput_seedPipeline {bits : Nat} :
    ∀ (ps : List (SymPhase bits)),
      (∀ p ∈ ps, SymNoLoadInput p.code) → SymNoLoadInput (SymPhase.seedPipeline ps).code
  | [], _ => symNoLoadInput_haltSingleton
  | p :: ps, h => symNoLoadInput_link (h p (List.mem_cons_self ..))
      (symNoLoadInput_seedPipeline ps (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem symNoLoadInput_liftCode {bits : Nat} (pin ptr : Word bits)
    (q : Array (Instr bits 15)) : SymNoLoadInput (symLiftCode pin ptr q) := by
  intro i hi
  have hSz : (symLiftCode pin ptr q).size = 4 * q.size + 1 := by
    simp [symLiftCode, PaperB.RamDataSliceAdapter.liftCode_size]
  rw [hSz] at hi
  by_cases hEnd : i = 4 * q.size
  · subst hEnd
    have hAt : (symLiftCode pin ptr q)[4 * q.size]? = some (.fixed .halt) := by
      simp only [symLiftCode, Array.getElem?_map, PaperB.RamDataSliceAdapter.liftCode_exit]; rfl
    rw [Option.some.inj ((Array.getElem?_eq_getElem (by rw [hSz]; omega)).symm.trans hAt)]
    trivial
  · have hiLt : i < 4 * q.size := by omega
    have hk : i / 4 < q.size := Nat.div_lt_of_lt_mul hiLt
    have hoff : i % 4 < 4 := Nat.mod_lt _ (by decide)
    have hAt : (symLiftCode pin ptr q)[i]? =
        some (.fixed (PaperB.RamDataSliceAdapter.liftInstrAt pin ptr (4 * q.size) (i / 4) q[i / 4] (i % 4))) := by
      have hLift := PaperB.RamDataSliceAdapter.liftCode_at pin ptr q hk hoff
      rw [Nat.div_add_mod i 4] at hLift
      simp only [symLiftCode, Array.getElem?_map, hLift]
      rfl
    rw [Option.some.inj ((Array.getElem?_eq_getElem (by rw [hSz]; omega)).symm.trans hAt)]
    rcases hOff : i % 4 with _ | _ | _ | _ | n
    · cases q[i / 4] <;> simp [SymInstrNoLoadInput, PaperB.RamDataSliceAdapter.liftInstrAt]
    · cases q[i / 4] <;> simp [SymInstrNoLoadInput, PaperB.RamDataSliceAdapter.liftInstrAt]
    · cases q[i / 4] <;> simp [SymInstrNoLoadInput, PaperB.RamDataSliceAdapter.liftInstrAt]
    · cases q[i / 4] <;> simp [SymInstrNoLoadInput, PaperB.RamDataSliceAdapter.liftInstrAt]
    · omega

private theorem symNoLoadInput_callProgram {bits : Nat} (wide : 28 < 2 ^ bits)
    (pin ptr : Word bits) : SymNoLoadInput (symCallProgramCode wide pin ptr) :=
  symNoLoadInput_join (symNoLoadInput_ofOps _) (symNoLoadInput_liftCode _ _ _)

private theorem symRecognize_noLoadInput {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymNoLoadInput (symRecognize wide).code := by
  refine symNoLoadInput_pipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_ofOps _
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_link (symNoLoadInput_ofOps _)
      (symNoLoadInput_link (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_ofOps _))
        (symNoLoadInput_ofOps _))
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_ofOps _
  rcases List.mem_cons.mp hp with rfl | hp
  · refine symNoLoadInput_pipeline _ fun q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_normalize (symNoLoadInput_liftCode _ _ _)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_branch _ _
        (symNoLoadInput_link (symNoLoadInput_ofOps _)
          (symNoLoadInput_link (symNoLoadInput_normalize (symNoLoadInput_liftCode _ _ _)) (symNoLoadInput_ofOps _)))
        (symNoLoadInput_ofOps _)
    cases hq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_ofOps _
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_branch _ _
      (symNoLoadInput_link (symNoLoadInput_ofOps _)
        (symNoLoadInput_link
          (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_ofOps _)))
          (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_ofOps _)))))
      (symNoLoadInput_ofOps _)
  cases hp

private theorem symDropThreshold_noLoadInput {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymNoLoadInput (symDropThreshold wide).code :=
  symNoLoadInput_branch _ _
    (symNoLoadInput_link (symNoLoadInput_normalize (symNoLoadInput_callProgram wide _ _))
      (symNoLoadInput_link (symNoLoadInput_ofOps _)
        (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) symNoLoadInput_haltSingleton)))
    (symNoLoadInput_ofOps _)

private theorem symDropController_noLoadInput {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymNoLoadInput (symDropController wide).code := by
  have hRes : SymNoLoadInput
      (SymPhase.seedPipeline [symDropSetupLeft wide, symDropThreshold wide, symDropSetupRight wide, symDropThreshold wide]).code := by
    refine symNoLoadInput_seedPipeline _ fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symDropThreshold_noLoadInput wide
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symDropThreshold_noLoadInput wide
    cases hp
  refine symNoLoadInput_seedPipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_ofOps _
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symDropThreshold_noLoadInput wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_ofOps _
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_branch _ _ hRes symNoLoadInput_haltSingleton
  cases hp

private theorem symApplyEdge_noLoadInput {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymNoLoadInput (symApplyEdge wide).code := by
  have hSlot : ∀ (key depth : Fin 15),
      SymNoLoadInput (SymPhase.branch (liftReg 3) (liftReg depth) #[.fixed .halt]
        (SymPhase.branch (liftReg key) (liftReg 2)
          (SymPhase.ofOps (bits := bits) [.copy 8 14]).code
          (SymPhase.ofOps (bits := bits) [.copy 9 14]).code).code).code :=
    fun _ _ => symNoLoadInput_branch _ _ symNoLoadInput_haltSingleton
      (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_ofOps _))
  refine symNoLoadInput_seedPipeline _ fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_ofOps _
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hSlot 11 12
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_ofOps _
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hSlot 10 13
  cases hp

private theorem symReadNative_noLoadInput {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymNoLoadInput (symReadNative wide).code := by
  have hExtrema : ∀ (upper : Bool) (pinNat : Nat) (hpin : pinNat ≤ 28),
      SymNoLoadInput (symExtrema upper wide pinNat hpin).code := by
    intro upper pinNat hpin
    refine symNoLoadInput_branch _ _ (symNoLoadInput_callProgram wide _ _) ?_
    cases upper <;> exact symNoLoadInput_ofOps _
  have hOcc : SymNoLoadInput (symOccurrenceRead wide).code := by
    refine symNoLoadInput_seedPipeline _ fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hExtrema false 5 (by decide)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hExtrema true 6 (by decide)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hp with rfl | hp
    · exact symNoLoadInput_branch _ _
        (symNoLoadInput_link (symNoLoadInput_ofOps _)
          (symNoLoadInput_branch _ _
            (symNoLoadInput_link
              (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_ofOps _))
              (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_ofOps _)))
            (symNoLoadInput_ofOps _)))
        (symNoLoadInput_ofOps _)
    cases hp
  exact symNoLoadInput_link
    (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _)
      (symNoLoadInput_link (symNoLoadInput_ofOps _)
        (symNoLoadInput_branch _ _ (symNoLoadInput_ofOps _) (symNoLoadInput_ofOps _))))
    (symNoLoadInput_link (symNoLoadInput_ofOps _) hOcc)

theorem symLookupPhase_noLoadInput {bits : Nat} (wide : 28 < 2 ^ bits) :
    SymNoLoadInput (symLookupPhase wide).code := by
  refine symNoLoadInput_link
    (symNoLoadInput_link (symNoLoadInput_ofOps _) (symNoLoadInput_link (symNoLoadInput_ofOps _) (symNoLoadInput_ofOps _)))
    (symNoLoadInput_pipeline _ fun p hp => ?_)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symRecognize_noLoadInput wide
  rcases List.mem_cons.mp hp with rfl | hp
  · exact symNoLoadInput_ofOps _
  rcases List.mem_cons.mp hp with rfl | hp
  · unfold symSelectHit symHit symHitArgsSetup symHitArgsRecover
    refine symNoLoadInput_branch _ _
      (symNoLoadInput_link (symNoLoadInput_ofOps _)
        (symNoLoadInput_link ?_ (symNoLoadInput_ofOps _)))
      (symNoLoadInput_ofOps _)
    refine symNoLoadInput_pipeline _ fun q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hq with rfl | hq
    · refine symNoLoadInput_link (symDropController_noLoadInput wide) ?_
      refine symNoLoadInput_seedPipeline _ fun r hr => ?_
      rcases List.mem_cons.mp hr with rfl | hr
      · exact symNoLoadInput_ofOps _
      rcases List.mem_cons.mp hr with rfl | hr
      · exact symNoLoadInput_link (symNoLoadInput_ofOps _)
          (symNoLoadInput_branch _ _ (symApplyEdge_noLoadInput wide) symNoLoadInput_haltSingleton)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact symNoLoadInput_ofOps _
      rcases List.mem_cons.mp hr with rfl | hr
      · exact symNoLoadInput_link (symNoLoadInput_ofOps _)
          (symNoLoadInput_branch _ _ (symApplyEdge_noLoadInput wide) symNoLoadInput_haltSingleton)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact symNoLoadInput_ofOps _
      rcases List.mem_cons.mp hr with rfl | hr
      · exact symNoLoadInput_link (symNoLoadInput_ofOps _)
          (symNoLoadInput_branch _ _ (symApplyEdge_noLoadInput wide) symNoLoadInput_haltSingleton)
      cases hr
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symReadNative_noLoadInput wide
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_ofOps _
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symReadNative_noLoadInput wide
    rcases List.mem_cons.mp hq with rfl | hq
    · exact symNoLoadInput_ofOps _
    cases hq
  cases hp

end NoLoadInput

end PaperB.StaticLookup.RamOwnerUniformQuery
