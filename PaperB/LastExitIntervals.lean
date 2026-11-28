module

public import PaperB.LastExitPaper
public import PaperB.ExitLCABridge

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace PaperB

open Digraph LabelledQuotient
open Digraph.ExitLCABridge (DFSIndex AllReach)
open ExitSummary (endpointsInside)

variable {g : Digraph} {r d : Fin g.vertexCount} {rank : Fin g.vertexCount → Nat}
variable {p : Fin g.vertexCount → Fin g.vertexCount}
variable (progress : ∀ u v, g.HasArc u v → rank u < rank v)
variable (injective : ∀ ⦃u v⦄, rank u = rank v → u = v)
variable (spec : ParentSpec g r p) (hd : g.InitiallyReachable r d)

local notation "Q" => finiteSiblingQuotient progress injective spec hd
local notation "block" => (siblingBlockSystem progress injective spec hd).block
local notation "key" => encodeSiblingBlockKey g r d p
local notation "ix" => fun x => key (block x)

/-- Under the certified preorder index, the proper-loss branch of the
last-exit test uses containment of the two extreme-tail rank intervals. -/
theorem LastExitTestBranches.properLoss_rankIntervals
    {B : CutPair Q} {a b t : SiblingVertex g r d} {F : Fin g.vertexCount → Prop}
    (branches : LastExitTestBranches progress injective spec hd B a b F)
    (left : B.fst = ix a) (right : B.snd = ix b)
    (otherLeft : block t ≠ block a) (otherRight : block t ≠ block b)
    (loss : (Q).ProperLoss B (ix t)) (I : DFSIndex g r) :
    let xs := lemma22ExitTails Q B B.fst (ix t)
    let ys := lemma22ExitTails Q B B.snd (ix t)
    (g.SurvivingPath F r t.val ↔
      endpointsInside (I.rank a.val).val (I.tout a.val) (I.record xs) = false ∨
      endpointsInside (I.rank b.val).val (I.tout b.val) (I.record ys) = false) := by
  intro xs ys
  have leftMember : B.Mem B.fst := Or.inl rfl
  have rightMember : B.Mem B.snd := Or.inr rfl
  have reachLeft : AllReach r xs := by
    intro x hx
    have tail := mem_lemma22ExitTails.mp hx
    rw [left] at tail leftMember
    exact (lemma22_exitTail_provenance progress injective spec hd B leftMember loss.2 tail).2
  have reachRight : AllReach r ys := by
    intro x hx
    have tail := mem_lemma22ExitTails.mp hx
    rw [right] at tail rightMember
    exact (lemma22_exitTail_provenance progress injective spec hd B rightMember loss.2 tail).2
  obtain ⟨_, _, lo, hi, _, _, commonLeft, commonRight, survives, _⟩ :=
    (branches.2.2.2.2 t otherLeft otherRight).2.2 loss
  rw [survives, ← commonLeft a.val, ← commonRight b.val]
  change (¬ g.CommonDominator r xs a.val ∨ ¬ g.CommonDominator r ys b.val) ↔ _
  rw [← I.endpointsInside_record_iff reachLeft a.val,
    ← I.endpointsInside_record_iff reachRight b.val]
  simp only [Bool.not_eq_true]

/-- Lemma 2.2 with both original failure IDs routed to their quotient
endpoints and with the v1.4 interval test on the proper-loss branch. -/
theorem last_exit_test_rankIntervals {a b : Fin g.vertexCount}
    (acyclic : g.IsAcyclic)
    (ha : g.InitiallyReachable r a) (hb : g.InitiallyReachable r b)
    (hab : ¬ Ancestor p a b) (hba : ¬ Ancestor p b a)
    (I : DFSIndex g r) :
    let F := fun x : Fin g.vertexCount => x = a ∨ x = b
    ∃ (d : Fin g.vertexCount) (hd : g.InitiallyReachable r d),
      (∀ c, (g.Dominates r c a ∧ g.Dominates r c b) ↔ g.Dominates r c d) ∧
      let localQuotient := finiteSiblingQuotient progress injective spec hd
      let chooseBlock := (siblingBlockSystem progress injective spec hd).block
      let label := fun z : SiblingVertex g r d => encodeSiblingBlockKey g r d p (chooseBlock z)
      ∃ (A C : SiblingVertex g r d) (B : CutPair localQuotient),
        ((A.val = a ∧ C.val = b) ∨ (A.val = b ∧ C.val = a)) ∧
        B.fst = label A ∧ B.snd = label C ∧
        LastExitTestBranches progress injective spec hd B A C F ∧
        ∀ t : SiblingVertex g r d, chooseBlock t ≠ chooseBlock A → chooseBlock t ≠ chooseBlock C →
          localQuotient.ProperLoss B (label t) →
          (g.SurvivingPath F r t.val ↔
            endpointsInside (I.rank A.val).val (I.tout A.val)
              (I.record (lemma22ExitTails localQuotient B B.fst (label t))) = false ∨
            endpointsInside (I.rank C.val).val (I.tout C.val)
              (I.record (lemma22ExitTails localQuotient B B.snd (label t))) = false) := by
  obtain ⟨d, hd, common, A, C, B, order, left, right, branches⟩ :=
    (last_exit_test acyclic progress injective spec hab hba).2.2.2.2 ha hb
  exact ⟨d, hd, common, A, C, B, order, left, right, branches,
    fun _ otherLeft otherRight loss =>
      LastExitTestBranches.properLoss_rankIntervals progress injective spec hd branches left right
        otherLeft otherRight loss I⟩

end PaperB
