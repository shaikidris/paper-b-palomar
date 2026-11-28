module

public import PaperB.ExitActualInputsBuild
public import PaperB.StaticOccurrenceTree

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Occurrence

open PaperB.LabelledQuotient
open PaperB.ForestHead (Vertex)
open PaperB.ExitActualContract
open PaperB.ExitMap
open PaperB.ExitMap.JumpMapRoute.StoredExit
open PaperB.ExitMap.CheckedFold (Stored)
open PaperB.ExitMap.Retention (TagsFit)
open PaperB.Machine (Word)

def realParent {N : Nat} (id : Nat) : Option (Fin N) :=
  if h : 0 < id ∧ id < N then some ⟨id, h.2⟩ else none

namespace DecodedRows

variable {bits : Nat} {mem : Array (Word bits)} {R : Region bits mem.size}
variable {F : JumpForest} {tags : TagsFit bits} {ref : Nat → Stored} {live : Nat → Prop}
variable (ok : DecodedOccupied mem R F ref tags live) (all : ∀ u, u < F.size → live u)

include ok all in
theorem parent_exact (c : Fin F.size) :
    (recordAt mem R tags c.val).parent = F.parentOf c.val := by
  rw [ok.record_exact c.val (all c.val c.isLt), ok.parent_eq c.val (all c.val c.isLt)]

/-- Use the parent ID and the two coordinates directly from one stored
exit-summary row. Parent ID zero attaches to the artificial root. -/
def forest (unique : ∀ {c : Fin F.size}, 0 < F.parentOf c.val →
    ∀ {j k s : Fin 2},
      (Two.get (recordAt mem R tags c.val).parentMap j).slot = some s →
      (Two.get (recordAt mem R tags c.val).parentMap k).slot = some s → j = k) :
    Forest F.size where
  parent c := realParent (recordAt mem R tags c.val).parent
  maps c := (recordAt mem R tags c.val).parentMap
  earlier := by
    intro a c h
    change realParent (recordAt mem R tags c.val).parent = some a at h
    rw [parent_exact ok all] at h
    unfold realParent at h
    split at h
    · next hp =>
      have eq := congrArg Fin.val (Option.some.inj h)
      obtain ⟨_, inv⟩ := ok.valid.exists_forestInvariant
      have hc : 0 < c.val := by
        by_cases hz : c.val = 0
        · rw [hz, inv.root_parent] at hp
          exact False.elim (Nat.not_lt_zero _ hp.1)
        · omega
      rw [← eq]
      exact (inv.nodes c.val c.isLt).pos_parent_lt hc
    · cases h
  copy_unique := by
    intro c a j k s h
    change realParent (recordAt mem R tags c.val).parent = some a at h
    rw [parent_exact ok all] at h
    unfold realParent at h
    split at h
    · rename_i hp
      exact unique hp.1
    · cases h

end DecodedRows

namespace ActualBuiltBank

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : PaperB.ForestDictionary.Rows H} {data : Array (Vertex H)}
variable {size_data : data.size = H.vertexCount} {rank : Vertex H → Nat}
variable {large : 3 ≤ H.vertexCount}
variable {r : PaperB.OrderedReaderResult p data size_data rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {bits endpoints : Nat}
variable (B : ActualBuiltBank H p data size_data rank large r entryRank rankArc flat bits endpoints)

local notation "G" => buildProperLossForest H rank
local notation "J" => B.bundle.F
local notation "R" => actualBankRegion r.out.tables.next B.hLayout B.bank
local notation "cell" => recordAt B.bank.mem R B.wFit.tags

private theorem key_nonzero {c : Fin (J).size} {cut : CutPair H}
    (key : (G).nodeKey? (B.bundle.E.image c) = some cut) : 0 < c.val := by
  by_cases atRoot : c.val = 0
  · have eq : c = ⟨0, by simpa only [← atRoot] using c.isLt⟩ := Fin.ext atRoot
    rw [eq, B.bundle.E.root_eq, buildProperLossForest_nodeKey?_root] at key
    cases key
  · omega

private theorem real_keys_of_parent {c : Fin (J).size} (nonzero : 0 < (J).parentOf c.val) :
    ∃ child parent : CutPair H, (G).nodeKey? (B.bundle.E.image c) = some child ∧
      (G).nodeKey? ((G).parent (B.bundle.E.image c)) = some parent := by
  obtain ⟨_, inv⟩ := B.decoded.valid.exists_forestInvariant
  have not_root (v : Fin (J).size) (positive : 0 < v.val) :
      (G).nodeKey? (B.bundle.E.image v) ≠ none := by
    intro no
    have proj : B.bundle.E.image v = (G).rootNode :=
      buildProperLossForest_nodeKey?_inj H rank
        (no.trans (buildProperLossForest_nodeKey?_root H rank).symm)
    have eq : v = ⟨0, inv.size_pos⟩ :=
      B.bundle.E.injective (proj.trans (B.bundle.E.root_eq inv.size_pos).symm)
    exact (Nat.ne_of_gt positive) (congrArg Fin.val eq)
  have parentReal := not_root (B.bundle.up c) (by rw [B.bundle.hUp]; exact nonzero)
  rw [B.bundle.E.parent_eq] at parentReal
  have selfPos : 0 < c.val := by
    by_cases hz : c.val = 0
    · rw [hz, inv.root_parent] at nonzero
      omega
    · omega
  obtain ⟨child, hc⟩ := Option.ne_none_iff_exists'.mp (not_root c selfPos)
  obtain ⟨parent, hp⟩ := Option.ne_none_iff_exists'.mp parentReal
  exact ⟨child, parent, hc, hp⟩

/-- The packed bank and the model use the same map on each real edge.
The identity maps stored in seed rows are never interpreted as edges. -/
private theorem covered {c : Fin (J).size} (nonzero : 0 < (J).parentOf c.val) :
    ∃ i, (cell c.val).parentMap = B.model.wantMap i := by
  obtain ⟨child, parent, hc, hp⟩ := real_keys_of_parent B nonzero
  obtain ⟨i, edge⟩ := actualModel_driverCoverage B.bundle entryRank rankArc flat hc hp
  have hchild : B.model.child i = child := by
    have h := B.model.childKey i
    rw [B.model_eq] at h ⊢
    change (G).nodeKey? ((actualModel B.bundle entryRank rankArc flat).edgeNode i) = _ at h
    rw [edge, hc] at h
    exact (Option.some.inj h).symm
  have read := B.edges.parentMap i True.intro
  rw [hchild, B.slot_key_eq hc] at read
  exact ⟨i, (congrArg Stored.parentMap (B.decoded.record_exact _ (B.all_live _ c.isLt))).trans read⟩

def occurrenceForest : Forest (J).size :=
  DecodedRows.forest B.decoded B.all_live (by
    intro c nonzero j k s left right
    obtain ⟨i, same⟩ := covered B nonzero
    rw [same] at left right
    exact B.model.pack_copy_unique i _ _ left right)

private def row (cut : CutPair H) : Fin (J).size :=
  if fit : B.slotOf cut < (J).size then ⟨B.slotOf cut, fit⟩
  else ⟨0, B.bundle.hRoot.choose⟩

private theorem row_key {c : Fin (J).size} {cut : CutPair H}
    (key : (G).nodeKey? (B.bundle.E.image c) = some cut) :
    row B cut = c := by
  unfold row
  rw [dite_eq_left (by rw [B.slot_key_eq key]; exact c.isLt)]
  exact Fin.ext (B.slot_key_eq key)

private theorem child_physical (i : Fin (PaperB.Exit.OrderedReaderResult.exitTransferDrivers r).size) :
    ∃ c : Fin (J).size, (G).nodeKey? (B.bundle.E.image c) = some (B.model.child i) := by
  have h := B.model.childKey i
  rw [B.model_eq] at h
  obtain ⟨c, hc⟩ := B.bundle.hSurj ((actualModel B.bundle entryRank rankArc flat).edgeNode i)
  refine ⟨c, ?_⟩
  rw [hc]
  exact h.trans (congrArg some (congrArg (fun W => W.child i) B.model_eq.symm))

private theorem parent_physical (i : Fin (PaperB.Exit.OrderedReaderResult.exitTransferDrivers r).size) :
    ∃ a : Fin (J).size, (G).nodeKey? (B.bundle.E.image a) = some (B.model.parent i) := by
  have h := B.model.parentKey i
  rw [B.model_eq] at h
  obtain ⟨a, ha⟩ := B.bundle.hSurj
    ((G).parent ((actualModel B.bundle entryRank rankArc flat).edgeNode i))
  refine ⟨a, ?_⟩
  rw [ha]
  exact h.trans (congrArg some (congrArg (fun W => W.parent i) B.model_eq.symm))

/-- Every edge used by the existing sweep route is read at its actual child
row, with both parent row and coordinate labels preserved. -/
def occurrenceRows :
    MapRows B.model (occurrenceForest B) where
  row := row B
  parents i := by
    obtain ⟨c, hc⟩ := child_physical B i
    obtain ⟨a, ha⟩ := parent_physical B i
    change realParent (cell (row B (B.model.child i)).val).parent =
      some (row B (B.model.parent i))
    rw [row_key B hc, row_key B ha]
    have raw := B.edges.parent i True.intro
    rw [B.slot_key_eq hc, B.slot_key_eq ha] at raw
    rw [B.decoded.record_exact _ (B.all_live _ c.isLt), raw]
    unfold realParent
    rw [dite_eq_left ⟨key_nonzero B ha, a.isLt⟩]
  maps i := by
    obtain ⟨c, hc⟩ := child_physical B i
    change (cell (row B (B.model.child i)).val).parentMap = B.model.wantMap i
    rw [row_key B hc, B.decoded.record_exact _ (B.all_live _ c.isLt)]
    have raw := B.edges.parentMap i True.intro
    rw [B.slot_key_eq hc] at raw
    exact raw

end ActualBuiltBank
end PaperB.StaticLookup.Occurrence
