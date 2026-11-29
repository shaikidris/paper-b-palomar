module
public import V14GlobalTagsFront
import Lean
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace PaperB.RamV14GlobalTags
open RamProgram RamProgram.FixedROM RamDagReach
open RamV14TaggedRedirect
open RamV14GlobalRedirect (defaultTmp)
private theorem join_count {bits : Nat} {L : Layout bits}
    (a b : Program L) (pc : Nat) (fit : pc < a.size) :
    (join a b pc fit).size = a.size + b.size := by
  simp [join]

open Lean Elab Tactic in
local elab "count_kahn_phases" : tactic => do
  let schema := `PaperB.RamDagReach
  let setup := (Name.num `_private.PaperB.RamDagReachSetup 0) ++ schema
  let kahn := (Name.num `_private.PaperB.RamDagReachKahn 0) ++ schema
  let facts := #[ (setup,"initPhase_size"), (setup,"countInDegPhase_size"),
    (setup,"seedQueuePhase_size"), (setup,"kahnBfsPhase_size"),
    (kahn,"initMarkedPhase_size"), (kahn,"reachSweepPhase_size"),
    (kahn,"compactReachPhase_size"), (kahn,"zeroDenseInDegPhase_size"),
    (kahn,"countDenseInDegPhase_size"), (kahn,"denseInStartPrefixPhase_size"),
    (kahn,"scatterDenseInSrcPhase_size") ]
  let rules ← facts.mapM fun (owner, name) => do
    let f := mkIdent (Name.str owner name)
    let term ← `(term| @$f 21 0 0 (Nat.zero_le (2 ^ 21)) (Nat.zero_le (2 ^ 21)))
    `(Lean.Parser.Tactic.simpLemma| $term:term)
  evalTactic (← `(tactic| simp only [$rules,*]))

private theorem pipeline_count {bits : Nat} {L : Layout bits} (ps : List (Phase L)) :
    (pipeline ps).size = (ps.map (fun p => p.code.size)).sum + 1 := by
  induction ps with
  | nil => rfl
  | cons head tail ih =>
    rw [pipeline, join_count, ih]
    simp [Nat.add_assoc]

private theorem kahnLength : (dagReachKahnProgram (hi := Nat.zero_le _) (hw := Nat.zero_le _)
    (by decide : 5 ≤ 2 ^ 21)).size = 215 := by
  unfold dagReachKahnProgram
  rw [pipeline_count]
  unfold dagReachKahnPhases
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  count_kahn_phases
  decide

private theorem tagStrideSize {bits : Nat} (tmp : Fin 16 → Fin 16) (code : Array (Instr bits 16)) :
    (taggedStride tmp code).size = 3 * code.size + 1 := by
  simp only [taggedStride, Array.size_map, RamV14RedirectTemplate.template_size]

private theorem sizeCombiner {α β : Type} {a : Array α} {b : Array β}
    (eq : a.size = 3 * b.size + 1) (sz : b.size = 215) : a.size = 646 :=
  eq.trans (congrArg (fun size => 3 * size + 1) sz)

private theorem tagged2a_eq : tagged2a =
    taggedStride defaultTmp (dagReachKahnProgram (hi := Nat.zero_le _) (hw := Nat.zero_le _)
      (by decide : 5 ≤ 2 ^ 21)) := rfl

private theorem tagged2aExpanded_size :
    (taggedStride defaultTmp (dagReachKahnProgram (hi := Nat.zero_le _) (hw := Nat.zero_le _)
      (by decide : 5 ≤ 2 ^ 21))).size = 646 :=
  sizeCombiner (tagStrideSize _ _) kahnLength

theorem tagged2a_size : tagged2a.size = 646 :=
  (congrArg Array.size tagged2a_eq).trans tagged2aExpanded_size

end PaperB.RamV14GlobalTags
