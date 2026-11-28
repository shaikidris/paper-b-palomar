module

public import PaperB.OccurrenceEndpointRoute
public import PaperB.RamOccurrenceInputs

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Occurrence.ActualBuiltBank

open LabelledQuotient
open ForestHead (Vertex)
open ExitActualContract
open BuiltExit
open ExitMap
open ExitMap.JumpMapRoute.StoredExit
open RamCanonicalDrops (Numbering)
open _root_.EX24.PreStep (boundedJumpParent)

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

/-- The decoder uses the numbering already supplied by the actual forest
sweep. No numbering is computed by the query. -/
noncomputable def numbering : Numbering H rank (J) B.decoded.valid where
  image := B.bundle.E.image
  injective := B.bundle.E.injective
  onto := B.bundle.hSurj
  positive := B.bundle.hRoot.choose
  root := B.bundle.hRoot.choose_spec
  parent c := by
    have eq : boundedJumpParent B.decoded.valid c = B.bundle.up c :=
      Fin.ext (B.bundle.hUp c).symm
    rw [eq, B.bundle.E.parent_eq]
  depth c := by
    have depth := B.bundle.E.depth_eq c
    change (readRecordWords _ r.out.tables.mem c.val).1.depth = _ at depth
    rw [(readRecordWords_spec B.bundle.G.layout c.isLt).1] at depth
    exact depth

theorem occurrence_row_eq {c : Fin (J).size} {cut : CutPair H}
    (key : (G).nodeKey? ((numbering B).image c) = some cut) :
    (occurrenceRows B).row cut = c := by
  have found := B.slot_key_eq key
  change (if fit : B.slotOf cut < (J).size then ⟨B.slotOf cut, fit⟩
    else ⟨0, B.bundle.hRoot.choose⟩) = c
  rw [dite_eq_left (by rw [found]; exact c.isLt)]
  exact Fin.ext found

theorem canonicalRows : CanonicalRows (numbering B) (occurrenceRows B) where
  parent i := by
    have read := (occurrenceRows B).parents i
    change realParent (cell _).parent = some ((occurrenceRows B).row (B.model.parent i)) at read
    rw [DecodedRows.parent_exact B.decoded B.all_live] at read
    unfold realParent at read
    split at read
    · exact Fin.ext (congrArg Fin.val (Option.some.inj read))
    · cases read
  childKey i := by
    have h := B.model.childKey i
    rw [B.model_eq] at h
    obtain ⟨c, hc⟩ := B.bundle.hSurj ((actualModel B.bundle entryRank rankArc flat).edgeNode i)
    have key : (G).nodeKey? ((numbering B).image c) = some (B.model.child i) := by
      rw [B.model_eq]
      change (G).nodeKey? (B.bundle.E.image c) = _
      rw [hc]
      exact h
    rw [occurrence_row_eq B key]
    exact key
  parentKey i := by
    have h := B.model.parentKey i
    rw [B.model_eq] at h
    obtain ⟨a, ha⟩ := B.bundle.hSurj
      ((G).parent ((actualModel B.bundle entryRank rankArc flat).edgeNode i))
    have key : (G).nodeKey? ((numbering B).image a) = some (B.model.parent i) := by
      rw [B.model_eq]
      change (G).nodeKey? (B.bundle.E.image a) = _
      rw [ha]
      exact h
    rw [occurrence_row_eq B key]
    exact key
  first cut := by rw [B.model_eq]; rfl
  second cut := by rw [B.model_eq]; rfl


/-- Recover the occurrence path and reference interval from the actual
packed rows and the decoder's word. The route is a proof witness. The
reader never enumerates the pair edges along it. -/
theorem decoded_fromPacked {a c : Fin (J).size} {A C : CutPair H}
    {y : Vertex H} (j : Fin 2)
    (startKey : (G).nodeKey? ((numbering B).image a) = some A)
    (endKey : (G).nodeKey? ((numbering B).image c) = some C)
    (target : (numbering B).image c = (G).label y)
    (ancestor : IsForestAncestor (boundedJumpParent B.decoded.valid) a c)
    {word : Nat} (decoded : RamDecodeDrops.Result (numbering B) (B.model.endpoint A j) a c word) :
    if word = 0 then
      ∃ k w, B.model.endpoint C k = B.model.endpoint A j ∧
        Path (occurrenceForest B) (.endpoint a j) (.endpoint c k) w ∧
        Two.get (B.model.ref A y) j = w.join (Two.get (B.model.wantBase y) k)
    else
      ∃ e k w, (Site.drop e k).id.val = word ∧
        Path (occurrenceForest B) (.endpoint a j) (.drop e k) w ∧
        Two.get (B.model.ref A y) j = w := by
  let W := actualModel B.bundle entryRank rankArc flat
  have hm : B.model = W := B.model_eq
  have ownerEq : W.owner y = W.forest.nodeKey? (W.forest.label y) := hm ▸ B.owner_eq y
  have owner : B.model.owner y = some C := by
    rw [hm, ownerEq]
    exact target ▸ endKey
  have facts : RouteForestFacts W.forest := RouteForestFacts.of_build rankArc B.bundle.distinctRanks flat
  have live : RoutePathEdgeLive W (fun _ => True) ((numbering B).image a) y :=
    RoutePathEdgeLive.of_driverCoverage
      (fun _ {_ _} hk hp => actualModel_driverCoverage B.bundle entryRank rankArc flat hk hp)
      (fun _ _ _ => True.intro)
  have relation : IsForestAncestor (G).parent ((numbering B).image a) ((G).label y) :=
    target ▸ CanonicalRows.image_ancestor (D := numbering B) ancestor
  obtain ⟨route⟩ := BuiltExit.Route.nonempty_of_forestAncestor facts ownerEq startKey relation live
  have modelRoute : BuiltExit.Route B.model (fun _ => True) y A := hm.symm ▸ route
  have startRow := occurrence_row_eq B startKey
  have endRow := occurrence_row_eq B endKey
  have start : (G).nodeKey? ((numbering B).image ((occurrenceRows B).row A)) = some A := by
    rw [startRow]; exact startKey
  have finish : (G).nodeKey? ((numbering B).image ((occurrenceRows B).row C)) = some C := by
    rw [endRow]; exact endKey
  have result : RamDecodeDrops.Result (numbering B) (B.model.endpoint A j)
      ((occurrenceRows B).row A) ((occurrenceRows B).row C) word := by
    rw [startRow, endRow]
    exact decoded
  have exactInterval := (canonicalRows B).decoded_endpoint rankArc flat modelRoute owner j start finish result
  rw [startRow, endRow] at exactInterval
  exact exactInterval

end PaperB.StaticLookup.Occurrence.ActualBuiltBank
