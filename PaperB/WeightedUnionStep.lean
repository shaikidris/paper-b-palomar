module

public import PaperB.WeightedUnionForest

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction.UnionForest

/-- The union-find representative carries one root ID for a separate
reconstruction tree. A merge writes two parent cells and one label. -/
structure MergeState (n m : Nat) where
  forest : Forest n
  treeRoot : Vector (Fin m) n
  treeParent : Vector (Fin m) m
  edgeLabel : Vector (Fin n) m

variable {n m : Nat}

def MergeState.component (s : MergeState n m) (x : Fin n) : Fin n := (s.forest.find x).1
def MergeState.getRoot (s : MergeState n m) (x : Fin n) : Fin m := s.treeRoot[x.val]'x.isLt
def MergeState.top (s : MergeState n m) (x : Fin n) : Fin m := s.getRoot (s.component x)
def MergeState.link (s : MergeState n m) (x : Fin m) : Fin m := s.treeParent[x.val]'x.isLt
def MergeState.label (s : MergeState n m) (x : Fin m) : Fin n := s.edgeLabel[x.val]'x.isLt

/-- The arrays begin at their singleton values. -/
def MergeState.initial (leaf : Fin n → Fin m) (dummy : Fin n) : MergeState n m where
  forest := Forest.singleton n
  treeRoot := Vector.ofFn leaf
  treeParent := Vector.ofFn id
  edgeLabel := Vector.replicate m dummy

@[simp] theorem MergeState.initial_top (leaf : Fin n → Fin m) (dummy x : Fin n) :
    (MergeState.initial leaf dummy).top x = leaf x := by
  have walk : Walk (Forest.singleton n) x x 1 := .stop (by simp [Forest.singleton, Forest.parent])
  have actual := (Forest.singleton n).find_walk (Forest.singleton_valid _) x
  have eq := (actual.unique walk).1
  simp [MergeState.initial, MergeState.top, MergeState.component, MergeState.getRoot, eq]

/-- `connect` receives two already-read representatives; their old
root IDs are read before the survivor's root cell is replaced. -/
def MergeState.connect (s : MergeState n m) (lose win edge : Fin n) (join : Fin m) : MergeState n m :=
  ⟨s.forest.attach lose win,
    s.treeRoot.set win join,
    (s.treeParent.set (s.getRoot lose) join).set (s.getRoot win) join,
    s.edgeLabel.set join edge⟩

@[simp] theorem MergeState.connect_top (s : MergeState n m) (ok : s.forest.Valid)
    (lose win edge : Fin n) (join : Fin m)
    (distinct : lose ≠ win) (atLose : s.forest.parent lose = lose) (atWin : s.forest.parent win = win)
    (smaller : s.forest.massAt lose ≤ s.forest.massAt win) (x : Fin n) :
    (s.connect lose win edge join).top x =
      if s.component x = lose ∨ s.component x = win then join else s.top x := by
  have cmp : (s.connect lose win edge join).component x =
      if s.component x = lose then win else s.component x :=
    Forest.find_attach ok distinct atLose atWin smaller x
  unfold MergeState.top
  rw [cmp]
  by_cases l : s.component x = lose
  · simp [l, MergeState.getRoot, MergeState.connect]
  · by_cases w : s.component x = win
    · simp [w, MergeState.getRoot, MergeState.connect]
    · have rw : win.val ≠ (s.component x).val := fun h => w (Fin.ext h.symm)
      simp [l, w, MergeState.getRoot, MergeState.connect, rw]

@[simp] theorem MergeState.connect_label (s : MergeState n m) (lose win edge : Fin n) (join x : Fin m) :
    (s.connect lose win edge join).label x = if x = join then edge else s.label x := by
  by_cases w : x = join
  · subst x
    simp [MergeState.connect, MergeState.label]
  · have rw : join.val ≠ x.val := fun h => w (Fin.ext h.symm)
    simp [MergeState.connect, MergeState.label, w, rw]

@[simp] theorem MergeState.connect_link (s : MergeState n m) (lose win edge : Fin n) (join x : Fin m) :
    (s.connect lose win edge join).link x =
      if x = s.getRoot lose ∨ x = s.getRoot win then join else s.link x := by
  by_cases winRoot : x = s.getRoot win
  · subst x
    simp [MergeState.connect, MergeState.link]
  · have winId : (s.getRoot win).val ≠ x.val := fun h => winRoot (Fin.ext h.symm)
    by_cases loseRoot : x = s.getRoot lose
    · subst x
      simp [MergeState.connect, MergeState.link, winId]
    · have loseId : (s.getRoot lose).val ≠ x.val := fun h => loseRoot (Fin.ext h.symm)
      simp [MergeState.connect, MergeState.link, winRoot, loseRoot, winId, loseId]

private theorem choose_order {α : Type} (w : α → Nat) (x y : α) :
    let pair := if w x ≤ w y then (x, y) else (y, x)
    w pair.1 ≤ w pair.2 ∧ (pair = (x, y) ∨ pair = (y, x)) := by
  by_cases h : w x ≤ w y
  · simp [h]
  · exact by simp [h, Nat.le_of_lt (Nat.lt_of_not_ge h)]

/-- One executable union, with the number of parent reads returned
separately from the constant-size update. On a tree's processing
order its two finds always name distinct representatives. -/
def MergeState.merge (s : MergeState n m) (x y edge : Fin n) (join : Fin m) : MergeState n m × Nat :=
  let a := s.forest.find x
  let b := s.forest.find y
  if a.1 = b.1 then (s, a.2 + b.2)
  else
    let pair := if s.forest.massAt a.1 ≤ s.forest.massAt b.1 then (a.1, b.1) else (b.1, a.1)
    (s.connect pair.1 pair.2 edge join, a.2 + b.2)

private theorem MergeState.merge_connect (s : MergeState n m) (ok : s.forest.Valid) (x y edge : Fin n)
    (join : Fin m) (distinct : s.component x ≠ s.component y) :
    let t := (s.merge x y edge join).1
    ∃ lose win, t = s.connect lose win edge join ∧
      (lose = s.component x ∧ win = s.component y ∨ lose = s.component y ∧ win = s.component x) ∧
      lose ≠ win ∧ s.forest.parent lose = lose ∧ s.forest.parent win = win ∧
      s.forest.massAt lose ≤ s.forest.massAt win := by
  let a := s.component x
  let b := s.component y
  have ar : s.forest.parent a = a := (s.forest.find_walk ok x).root
  have br : s.forest.parent b = b := (s.forest.find_walk ok y).root
  let pair := if s.forest.massAt a ≤ s.forest.massAt b then (a, b) else (b, a)
  have order := choose_order s.forest.massAt a b
  change s.forest.massAt pair.1 ≤ s.forest.massAt pair.2 ∧
    (pair = (a,b) ∨ pair = (b,a)) at order
  have state : (s.merge x y edge join).1 = s.connect pair.1 pair.2 edge join := by
    unfold MergeState.merge
    have different : (s.forest.find x).1 ≠ (s.forest.find y).1 := distinct
    simp only [ite_eq_right different]
    rfl
  rcases order.2 with same | same
  · rw [same] at state order
    exact ⟨a, b, state, Or.inl ⟨rfl, rfl⟩, distinct, ar, br, order.1⟩
  · rw [same] at state order
    exact ⟨b, a, state, Or.inr ⟨rfl, rfl⟩, Ne.symm distinct, br, ar, order.1⟩

/-- The executable union has the two exact link writes needed by the
reconstruction replay. The other parent cells and edge labels are
carried forward by the same equation. -/
theorem MergeState.merge_spec (s : MergeState n m) (ok : s.forest.Valid) (x y edge : Fin n)
    (join : Fin m) (distinct : s.component x ≠ s.component y) :
    let next := s.merge x y edge join
    next.1.forest.Valid ∧
      next.2 ≤ 2 * (n.log2 + 1) ∧
      (∀ v, next.1.top v =
        if s.component v = s.component x ∨ s.component v = s.component y
        then join else s.top v) ∧
      (∀ v, next.1.link v = if v = s.top x ∨ v = s.top y then join else s.link v) ∧
      (∀ v, next.1.label v = if v = join then edge else s.label v) := by
  dsimp only
  obtain ⟨lose, win, after, placed, ne, atLose, atWin, smaller⟩ :=
    s.merge_connect ok x y edge join distinct
  have readCost : (s.merge x y edge join).2 ≤ 2 * (n.log2 + 1) := by
    have hx := s.forest.find_reads_le ok x
    have hy := s.forest.find_reads_le ok y
    unfold MergeState.merge
    dsimp only
    split <;> simp only <;> omega
  rw [after]
  refine ⟨Forest.attach_valid ok ne atLose atWin smaller, readCost, ?_, ?_, ?_⟩
  · intro v
    rw [MergeState.connect_top s ok lose win edge join ne atLose atWin smaller]
    rcases placed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp only [or_comm]
  · intro v
    rw [MergeState.connect_link]
    rcases placed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp only [MergeState.top, or_comm] <;> rfl
  · exact MergeState.connect_label s lose win edge join

private theorem rep_eq_after_link {lose win a b : Fin n} (different : lose ≠ win) :
    (if a = lose then win else a) = (if b = lose then win else b) ↔
      a = b ∨ (a = lose ∧ b = win) ∨ (a = win ∧ b = lose) := by
  by_cases h : a = lose <;> by_cases k : b = lose
  · rw [h, k]
    simp [different]
  · rw [h]
    simp [k, different, Ne.symm k, eq_comm]
  · rw [k]
    simp [h, different, eq_comm]
  · simp [h, k]

/-- The two old representatives are coalesced, with all other
representative equalities preserved. This is the executable version
of the cut-profile update. -/
theorem MergeState.merge_components (s : MergeState n m) (ok : s.forest.Valid)
    (x y edge : Fin n) (join : Fin m) (distinct : s.component x ≠ s.component y) (a b : Fin n) :
    let t := (s.merge x y edge join).1
    t.component a = t.component b ↔
      s.component a = s.component b ∨
      (s.component a = s.component x ∧ s.component b = s.component y) ∨
      (s.component a = s.component y ∧ s.component b = s.component x) := by
  dsimp only
  obtain ⟨lose, win, after, placed, ne, atLose, atWin, smaller⟩ :=
    s.merge_connect ok x y edge join distinct
  have h (v : Fin n) : (s.merge x y edge join).1.component v =
      if s.component v = lose then win else s.component v := by
    rw [after]
    exact Forest.find_attach ok ne atLose atWin smaller v
  rw [h a, h b, rep_eq_after_link ne]
  rcases placed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simp only [or_comm]

end PaperB.StaticLookup.Reconstruction.UnionForest
