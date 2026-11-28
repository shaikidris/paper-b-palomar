module

public import PaperB.Dom

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB

namespace AvoidPath

private theorem widenEdges {V : Type} {old new : V → V → Prop} {failed : V → Prop}
    {u v : V} (path : AvoidPath old failed u v)
    (edge : ∀ a b, old a b → new a b) : AvoidPath new failed u v := by
  induction path with
  | refl u alive => exact .refl u alive
  | step u w v alive arc _ ih => exact .step u w v alive (edge u w arc) ih

private theorem avoiding_of_missing_prefix {V : Type} {edge : V → V → Prop}
    {failed : V → Prop} {u v d : V} (path : AvoidPath edge failed u v)
    (noPrefix : ¬ AvoidPath edge failed u d) : AvoidPath edge (· = d) u v := by
  induction path with
  | refl u alive =>
    exact .refl u (fun eq => noPrefix (eq ▸ AvoidPath.refl u alive))
  | step u w v alive arc _ ih =>
    exact .step u w v (fun eq => noPrefix (eq ▸ AvoidPath.refl u alive)) arc
      (ih (fun hit => noPrefix (.step u w d alive arc hit)))

private theorem avoiding_of_missing_suffix {V : Type} {edge : V → V → Prop}
    {failed : V → Prop} {u v d : V} (path : AvoidPath edge failed u v)
    (noSuffix : ¬ AvoidPath edge failed d v) : AvoidPath edge (· = d) u v := by
  induction path with
  | refl u alive =>
    exact .refl u (fun eq => noSuffix (by rw [← eq]; exact .refl u alive))
  | step u w v alive arc rest ih =>
    exact .step u w v
      (fun eq => noSuffix (by rw [← eq]; exact .step u w v alive arc rest)) arc (ih noSuffix)

private theorem rank_le {V : Type} {edge : V → V → Prop} {failed : V → Prop}
    {u v : V} (path : AvoidPath edge failed u v) (rank : V → Nat)
    (progress : ∀ a b, edge a b → rank a ≤ rank b) : rank u ≤ rank v := by
  induction path with
  | refl _ _ => exact Nat.le_refl _
  | step a b _ _ arc _ ih => exact Nat.le_trans (progress a b arc) ih

private theorem avoiding_of_rank {V : Type} {edge : V → V → Prop}
    {failed : V → Prop} {u v d : V} (path : AvoidPath edge failed u v) (rank : V → Nat)
    (progress : ∀ a b, edge a b → rank a ≤ rank b) (above : rank v < rank d) :
    AvoidPath edge (· = d) u v := by
  induction path with
  | refl u _ => exact .refl u (fun eq => by subst u; exact (Nat.lt_irrefl _) above)
  | step a b _ _ arc rest ih =>
    have lt : rank a < rank d :=
      Nat.lt_of_le_of_lt (Nat.le_trans (progress a b arc) (rank_le rest rank progress)) above
    exact .step a b _ (fun eq => by subst a; exact (Nat.lt_irrefl _) lt) arc (ih above)

end AvoidPath

namespace Digraph

/-- A retained occurrence keeps its original source and destination.
Filtering also discards rows of unreachable vertices. -/
def KeptArc (g : Digraph) (r u v : Fin g.vertexCount) : Prop :=
  g.HasArc u v ∧ g.InitiallyReachable r u ∧ ¬ g.Dominates r v u

/-- The reachable flowgraph is reducible when removing the retreat arcs
admits a topological ordering. The arc predicate includes the original
vertex IDs, so this definition also applies with unreachable vertices. -/
def IsReducibleFrom (g : Digraph) (r : Fin g.vertexCount) : Prop :=
  ∃ rank : Fin g.vertexCount → Nat, ∀ u v, g.KeptArc r u v → rank u < rank v

private theorem lift_to_kept {g : Digraph} {r u t : Fin g.vertexCount}
    {failed : Fin g.vertexCount → Prop} (path : g.SurvivingPath failed u t)
    (prefixPath : AvoidPath (g.KeptArc r) failed r u) :
    AvoidPath (g.KeptArc r) failed r t := by
  induction path with
  | refl _ _ => exact prefixPath
  | step a b _ alive arc rest ih =>
    by_cases d : g.Dominates r b a
    · apply ih
      by_cases reach : AvoidPath (g.KeptArc r) failed r b
      · exact reach
      · exact False.elim (d ((AvoidPath.avoiding_of_missing_prefix prefixPath reach).widenEdges
          (fun _ _ e => e.1)))
    · have retained := initiallyReachable_of_survivingPath
        (prefixPath.widenEdges (fun _ _ e => e.1))
      have tail : AvoidPath (g.KeptArc r) failed b b := .refl b rest.source_alive
      exact ih (prefixPath.trans (.step a b b alive ⟨arc, retained, d⟩ tail))

/-- Removing every retreat arc and discarding unreachable rows preserves
reachability under every failure predicate. The proof redirects each retreat
step to an already reachable prefix vertex. -/
theorem keptPath_iff (g : Digraph) (r t : Fin g.vertexCount)
    (failed : Fin g.vertexCount → Prop) :
    AvoidPath (g.KeptArc r) failed r t ↔ g.SurvivingPath failed r t := by
  constructor
  · intro path
    exact path.widenEdges (fun _ _ arc => arc.1)
  · intro path
    exact lift_to_kept path (.refl r path.source_alive)

theorem reducible_of_acyclic {g : Digraph} (r : Fin g.vertexCount)
    (acyc : g.IsAcyclic) : g.IsReducibleFrom r := by
  obtain ⟨rank, step⟩ := acyc
  exact ⟨rank, fun u v arc => step u v arc.1⟩

/-- Filter adjacency lists without merging parallel occurrences or
renumbering vertices. -/
def filterArcs (g : Digraph) (keep : Fin g.vertexCount → Fin g.vertexCount → Bool) : Digraph where
  vertexCount := g.vertexCount
  adj := Array.ofFn fun u => (g.outArcs u).filter (keep u)
  adj_size := Array.size_ofFn

@[simp] theorem filterArcs_outArcs (g : Digraph)
    (keep : Fin g.vertexCount → Fin g.vertexCount → Bool) (u : Fin g.vertexCount) :
    (g.filterArcs keep).outArcs u = (g.outArcs u).filter (keep u) := by
  cases u
  simp only [filterArcs, outArcs, Array.getElem_ofFn]

theorem filterArcs_hasArc_iff (g : Digraph)
    (keep : Fin g.vertexCount → Fin g.vertexCount → Bool) (u v : Fin g.vertexCount) :
    (g.filterArcs keep).HasArc u v ↔ g.HasArc u v ∧ keep u v = true := by
  change v ∈ (g.filterArcs keep).outArcs u ↔ v ∈ g.outArcs u ∧ keep u v = true
  rw [filterArcs_outArcs]
  exact List.mem_filter

theorem filterArcs_occurrences (g : Digraph)
    (keep : Fin g.vertexCount → Fin g.vertexCount → Bool) (u : Fin g.vertexCount) :
    List.Sublist ((g.filterArcs keep).outArcs u) (g.outArcs u) := by
  rw [filterArcs_outArcs]
  exact List.filter_sublist

private theorem maskedLength_le {V : Type} {n : Nat} (rows : Fin n → List V)
    (keep : Fin n → V → Bool) :
    listLengthSum (List.ofFn fun i => (rows i).filter (keep i)) ≤
      listLengthSum (List.ofFn rows) := by
  induction n with
  | zero => simp [listLengthSum]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [listLengthSum]
    exact Nat.add_le_add (List.length_filter_le _ _) (ih (fun i => rows i.succ) (fun i => keep i.succ))

theorem filterArcs_arcCount_le (g : Digraph)
    (keep : Fin g.vertexCount → Fin g.vertexCount → Bool) :
    (g.filterArcs keep).arcCount ≤ g.arcCount := by
  have array : Array.ofFn g.outArcs = g.adj := by
    apply Array.ext
    · rw [Array.size_ofFn, g.adj_size]
    · intro i h1 h2
      rw [Array.getElem_ofFn]
      rfl
  have rows : (List.ofFn g.outArcs) = g.adj.toList := by
    rw [← Array.toList_ofFn, array]
  unfold arcCount
  change listLengthSum (Array.ofFn (fun u => (g.outArcs u).filter (keep u))).toList ≤
    listLengthSum g.adj.toList
  rw [Array.toList_ofFn, ← rows]
  exact maskedLength_le g.outArcs keep

theorem filterArcs_survivingPath_iff (g : Digraph) (r t : Fin g.vertexCount)
    (keep : Fin g.vertexCount → Fin g.vertexCount → Bool)
    (correct : ∀ u v, g.HasArc u v → (keep u v = true ↔
      g.InitiallyReachable r u ∧ ¬ g.Dominates r v u))
    (failed : Fin g.vertexCount → Prop) :
    (g.filterArcs keep).SurvivingPath failed r t ↔ g.SurvivingPath failed r t := by
  have exactEdges : ∀ u v : Fin g.vertexCount, (g.filterArcs keep).HasArc u v ↔ g.KeptArc r u v := by
    intro u v
    rw [filterArcs_hasArc_iff]
    constructor
    · rintro ⟨arc, yes⟩
      exact ⟨arc, (correct u v arc).mp yes⟩
    · rintro ⟨arc, yes⟩
      exact ⟨arc, (correct u v arc).mpr yes⟩
  exact ⟨fun p => (keptPath_iff g r t failed).mp (p.widenEdges (fun u v => (exactEdges u v).mp)),
    fun p => ((keptPath_iff g r t failed).mpr p).widenEdges (fun u v => (exactEdges u v).mpr)⟩

/-- The rooted tree returned by a graph traversal, with its edge and
depth certificates. These facts do not require reducibility. -/
structure RootedSearchTree (g : Digraph) (r : Fin g.vertexCount) where
  edge : Fin g.vertexCount → Fin g.vertexCount → Prop
  depth : Fin g.vertexCount → Nat
  original : ∀ u v, edge u v → g.HasArc u v
  reachableTail : ∀ u v, edge u v → g.InitiallyReachable r u
  depthStep : ∀ u v, edge u v → depth u < depth v
  rootPath : ∀ u, g.InitiallyReachable r u → AvoidPath edge (fun _ => False) r u

namespace RootedSearchTree

variable {g : Digraph} {r : Fin g.vertexCount}

/-- Inclusive tree ancestry. An arc from `u` to one of its ancestors
is removed, including a self-loop. -/
def Ancestor (T : RootedSearchTree g r) (v u : Fin g.vertexCount) : Prop :=
  AvoidPath T.edge (fun _ => False) v u

theorem treeArcs_kept (T : RootedSearchTree g r) {u v : Fin g.vertexCount}
    (treeArc : T.edge u v) : g.KeptArc r u v := by
  have reachable := T.reachableTail u v treeArc
  refine ⟨T.original u v treeArc, reachable, fun dom => dom ?_⟩
  exact ((T.rootPath u reachable).avoiding_of_rank T.depth
    (fun a b e => Nat.le_of_lt (T.depthStep a b e)) (T.depthStep u v treeArc)).widenEdges
    T.original

/-- Every retreat arc points to a tree ancestor because the tree supplies
a source path to the tail. -/
theorem ancestor_of_dominates (T : RootedSearchTree g r) {u v : Fin g.vertexCount}
    (reach : g.InitiallyReachable r u) (dom : g.Dominates r v u) : T.Ancestor v u := by
  by_cases back : T.Ancestor v u
  · exact back
  · exact False.elim (dom (((T.rootPath u reach).avoiding_of_missing_suffix back).widenEdges T.original))

/-- On reducible input, any arc to a tree ancestor must retreat. If it
survived, it would close a cycle with the retained tree path. -/
theorem dominates_iff_ancestor (T : RootedSearchTree g r) (red : g.IsReducibleFrom r)
    {u v : Fin g.vertexCount} (reach : g.InitiallyReachable r u) (arc : g.HasArc u v) :
    g.Dominates r v u ↔ T.Ancestor v u := by
  refine ⟨T.ancestor_of_dominates reach, fun back => ?_⟩
  by_cases dom : g.Dominates r v u
  · exact dom
  · obtain ⟨rank, progress⟩ := red
    have earlier := progress u v ⟨arc, reach, dom⟩
    have later := AvoidPath.rank_le back rank
      (fun _ _ e => Nat.le_of_lt (progress _ _ (T.treeArcs_kept e)))
    exact False.elim ((Nat.not_lt_of_ge later) earlier)

end RootedSearchTree

/-- An implementation may use DFS ancestor tests to choose arcs. Once
those tests match tree ancestry, the filtered adjacency lists form a DAG
and preserve all failed-vertex queries on the original IDs. -/
theorem reduce_with_search_tree {g : Digraph} {r : Fin g.vertexCount}
    (T : RootedSearchTree g r) (red : g.IsReducibleFrom r)
    (keep : Fin g.vertexCount → Fin g.vertexCount → Bool)
    (correct : ∀ u v, g.HasArc u v → (keep u v = true ↔
      g.InitiallyReachable r u ∧ ¬ T.Ancestor v u)) :
    (g.filterArcs keep).IsAcyclic ∧
      ∀ failed t, (g.filterArcs keep).SurvivingPath failed r t ↔ g.SurvivingPath failed r t := by
  have matchKeep (u v : Fin g.vertexCount) (arc : g.HasArc u v) :
      keep u v = true ↔ g.InitiallyReachable r u ∧ ¬ g.Dominates r v u := by
    rw [correct u v arc]
    constructor
    · rintro ⟨reach, noBack⟩
      exact ⟨reach, fun dom => noBack ((T.dominates_iff_ancestor red reach arc).mp dom)⟩
    · rintro ⟨reach, noDom⟩
      exact ⟨reach, fun back => noDom ((T.dominates_iff_ancestor red reach arc).mpr back)⟩
  refine ⟨?_, fun failed t => filterArcs_survivingPath_iff g r t keep matchKeep failed⟩
  obtain ⟨rank, progress⟩ := red
  refine ⟨rank, fun u v a => ?_⟩
  obtain ⟨arc, yes⟩ := (filterArcs_hasArc_iff g keep u v).mp a
  exact progress u v ⟨arc, (matchKeep u v arc).mp yes⟩

/-- The same filtering preserves the ordinary dominators, because
dominance is precisely disconnection under a single vertex failure. -/
theorem reduce_with_search_tree_dominates {g : Digraph} {r : Fin g.vertexCount}
    (T : RootedSearchTree g r) (red : g.IsReducibleFrom r)
    (keep : Fin g.vertexCount → Fin g.vertexCount → Bool)
    (correct : ∀ u v, g.HasArc u v → (keep u v = true ↔
      g.InitiallyReachable r u ∧ ¬ T.Ancestor v u)) (d t : Fin g.vertexCount) :
    (g.filterArcs keep).Dominates r d t ↔ g.Dominates r d t :=
  not_congr ((reduce_with_search_tree T red keep correct).2 (· = d) t)

end Digraph

end PaperB
