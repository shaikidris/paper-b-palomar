module

public import PaperB.StaticEulerColumns

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-!
Scatter addresses for the Euler tour. The already computed preorder,
exclusive subtree stop and depth determine both command positions.
-/

namespace PaperB.StaticLookup

open LabelledQuotient
open ForestLayout (Command bucketChildLists dfsTrace eventVertices)

def enterOffset {N : Nat} (root : Fin N) (parent : Fin N → Fin N) (depth : Fin N → Nat)
    (v : Fin N) : Nat :=
  2 * entry root parent depth v - depth v

def returnOffset {N : Nat} (root : Fin N) (parent : Fin N → Fin N) (depth : Fin N → Nat)
    (v : Fin N) : Nat :=
  2 * (entry root parent depth v + (dfsSubtree root parent depth v).length) - depth v - 1

/-- Both scatter addresses read back the right command. The depth
subtractions are exact, including for the final root return. -/
theorem treeEvents_offsets {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) (v : Fin N) :
    let word := treeEvents root parent depth root
    let ent := enterOffset root parent depth v
    let ret := returnOffset root parent depth v
    ∃ inEnt : ent < word.length, ∃ inRet : ret < word.length,
      word[ent]'inEnt = .enter v ∧ word[ret]'inRet = .exit v ∧
      depth v ≤ 2 * entry root parent depth v ∧
      depth v + 1 ≤ 2 * (entry root parent depth v + (dfsSubtree root parent depth v).length) := by
  intro word ent ret
  let g := bucketChildLists root parent
  let nodes := dfsSubtree root parent depth
  have descend (u c : Fin N) (child : c ∈ g.get u) : depth c = depth u + 1 := by
    change c ∈ (bucketChildLists root parent).get u at child
    rw [ForestLayout.bucketChildLists_get] at child
    obtain ⟨nonroot, eq⟩ := (mem_bucketChildren_iff root parent u c).mp child
    rw [← eq]
    exact tree.depth_step c nonroot
  obtain ⟨p, q, splice, balanced⟩ := ForestLayout.dfsTrace_balanced_split g nodes
    (treeNodes_eq_orderedChildren tree) depth descend v root (mem_dfsPreorder tree v)
  change word = p ++ treeEvents root parent depth v ++ q at splice
  have entries (u : Fin N) : eventVertices (treeEvents root parent depth u) = nodes u :=
    ForestLayout.dfsTrace_entries g nodes (treeNodes_eq_orderedChildren tree) u
  have preorder : dfsPreorder root parent depth =
      eventVertices p ++ nodes v ++ eventVertices q := by
    have eq : eventVertices (treeEvents root parent depth root) =
        eventVertices (p ++ treeEvents root parent depth v ++ q) := congrArg eventVertices splice
    change nodes root = eventVertices p ++ nodes v ++ eventVertices q
    simpa only [ForestLayout.eventVertices_append, entries] using eq
  have count := entry_eq_length_of_dfsPreorder_split tree preorder
  rw [← count, tree.depth_root, Nat.add_zero] at balanced
  have enterEq : ent = p.length := by unfold ent enterOffset; omega
  let b := Command.enter v :: (bucketChildren root parent v).flatMap (treeEvents root parent depth)
  have childShape : treeEvents root parent depth v = b ++ [.exit v] := treeEvents_unfold tree v
  have lengthChild : b.length + 1 = 2 * (nodes v).length := by
    have eq := (treeEvents_exact tree v).1
    rw [childShape, List.length_append, List.length_singleton] at eq
    exact eq
  have returnEq : ret = (p ++ b).length := by
    unfold ret returnOffset
    rw [List.length_append]
    change b.length + 1 = 2 * (dfsSubtree root parent depth v).length at lengthChild
    omega
  have enterShape : ∃ s, word = p ++ .enter v :: s := by
    rw [splice, childShape]
    exact ⟨(bucketChildren root parent v).flatMap (treeEvents root parent depth) ++ [.exit v] ++ q, by
      simp [b, List.append_assoc]⟩
  have returnShape : word = (p ++ b) ++ .exit v :: q := by simp [splice, childShape, List.append_assoc]
  obtain ⟨s, firstShape⟩ := enterShape
  have inEnt : ent < word.length := by rw [enterEq, firstShape, List.length_append, List.length_cons]; omega
  have inRet : ret < word.length := by
    have len : word.length = (p ++ b).length + (q.length + 1) :=
      (congrArg List.length returnShape).trans (List.length_append.trans
        (congrArg ((p ++ b).length + ·) List.length_cons))
    rw [returnEq, len]
    omega
  refine ⟨inEnt, inRet, List.getElem_of_append firstShape enterEq.symm,
    List.getElem_of_append returnShape returnEq.symm, by omega, ?_⟩
  change b.length + 1 = 2 * (dfsSubtree root parent depth v).length at lengthChild
  omega

theorem buildEulerColumns_first {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (v : Fin N) : ((buildEulerColumns tree).first v).val = enterOffset root parent depth v := by
  obtain ⟨fit, _, hit, _, _, _⟩ := treeEvents_offsets tree v
  exact buildEulerColumns_first_of_enter tree v _ fit hit

/-- Use the constructor's packed preorder and stop fields to compute the
two Euler destinations of each vertex. -/
def eventOffset {N : Nat} (root : Fin N) (parent : Fin N → Fin N) (depth : Fin N → Nat) :
    Command N → Nat
  | .enter v => enterOffset root parent depth v
  | .exit v => returnOffset root parent depth v

theorem eventOffset_readback {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) (c : Command N) :
    ∃ h : eventOffset root parent depth c < (treeEvents root parent depth root).length,
      (treeEvents root parent depth root)[eventOffset root parent depth c]'h = c := by
  cases c with
  | enter v =>
    obtain ⟨h, _, first, _, _, _⟩ := treeEvents_offsets tree v
    exact ⟨h, first⟩
  | exit v =>
    obtain ⟨_, h, _, last, _, _⟩ := treeEvents_offsets tree v
    exact ⟨h, last⟩

/-- Every command scatters to a distinct position, and the command read
from any position scatters back to that position. -/
theorem eventOffset_of_event {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (i : Nat) (fit : i < (treeEvents root parent depth root).length) :
    eventOffset root parent depth ((treeEvents root parent depth root)[i]'fit) = i := by
  obtain ⟨bound, read⟩ := eventOffset_readback tree ((treeEvents root parent depth root)[i]'fit)
  have unique : (treeEvents root parent depth root).Nodup := (treeEvents_exact tree root).2.2
  exact List.Nodup.eq_of_getElem_eq unique bound fit read

theorem eventOffset_injective {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth) :
    Function.Injective (eventOffset root parent depth) := by
  intro a b eq
  obtain ⟨ha, left⟩ := eventOffset_readback tree a
  obtain ⟨hb, right⟩ := eventOffset_readback tree b
  have same : (⟨eventOffset root parent depth a, ha⟩ : Fin (treeEvents root parent depth root).length) =
      ⟨eventOffset root parent depth b, hb⟩ := Fin.ext eq
  exact left.symm.trans ((congrArg (fun i : Fin (treeEvents root parent depth root).length =>
    (treeEvents root parent depth root)[i.val]) same).trans right)

end PaperB.StaticLookup
