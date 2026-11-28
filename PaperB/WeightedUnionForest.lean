module

public import Lean

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.Reconstruction.UnionForest

/-- The disjoint-set tree is independent of the reconstruction tree.
A component keeps its size at the representative. A linked
representative keeps its old size for the proof of the find bound. -/
structure Forest (n : Nat) where
  up : Vector (Fin n) n
  size : Vector Nat n

variable {n : Nat}

def Forest.parent (F : Forest n) (v : Fin n) : Fin n := F.up[v.val]'v.isLt

def Forest.massAt (F : Forest n) (v : Fin n) : Nat := F.size[v.val]'v.isLt

def Forest.rootMass (F : Forest n) (v : Fin n) : Nat :=
  if F.parent v = v then F.massAt v else 0

def Forest.total (F : Forest n) : Nat :=
  (List.ofFn F.rootMass).sum

/-- Conservation refers only to live component representatives. Old
sizes on linked vertices witness the geometric growth along a path. -/
structure Forest.Valid (F : Forest n) : Prop where
  positive : ∀ x, 0 < F.massAt x
  doubles : ∀ x, F.parent x ≠ x → 2 * F.massAt x ≤ F.massAt (F.parent x)
  total_eq : F.total = n

private theorem sum_ofFn_add (f g : Fin n → Nat) :
    (List.ofFn (fun x => f x + g x)).sum =
      (List.ofFn f).sum + (List.ofFn g).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons, ih]
    omega

private theorem sum_const (n w : Nat) : (List.ofFn (fun _ : Fin n => w)).sum = n * w := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem succ_ne_zero (i : Fin n) : i.succ ≠ 0 := by
  intro h
  have eq := congrArg Fin.val h
  change i.val + 1 = 0 at eq
  omega

private theorem sum_single (x : Fin n) (w : Nat) :
    (List.ofFn (fun y : Fin n => if y = x then w else 0)).sum = w := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [List.ofFn_succ, succ_ne_zero, sum_const]
    · have same (y : Fin n) : y.succ = j.succ ↔ y = j := ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
      simp [List.ofFn_succ, same, ih j, Ne.symm (succ_ne_zero j)]

private theorem member_le_sum (f : Fin n → Nat) (x : Fin n) :
    f x ≤ (List.ofFn f).sum := by
  have h : f x ∈ List.ofFn f := List.mem_ofFn.mpr ⟨x, rfl⟩
  generalize List.ofFn f = xs at h ⊢
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a rest ih =>
    rcases List.mem_cons.mp h with eq | mem
    · rw [eq, List.sum_cons]; omega
    · have hRest := ih mem
      rw [List.sum_cons]
      omega

theorem Forest.Valid.mass_le {F : Forest n} (h : F.Valid) (x : Fin n) :
    F.massAt x ≤ n := by
  by_cases r : F.parent x = x
  · have bound := member_le_sum F.rootMass x
    change F.rootMass x ≤ F.total at bound
    rwa [Forest.rootMass, ite_eq_left r, h.total_eq] at bound
  · have next := h.mass_le (F.parent x)
    have step := h.doubles x r
    omega
termination_by n + (F.size.toList.sum) - F.massAt x
decreasing_by
  have upper : F.massAt (F.parent x) ≤ F.size.toList.sum := by
    have eq : F.size.toList = List.ofFn F.massAt := by
      apply List.ext_get
      · simp
      · intro i ih il
        simp [Forest.massAt, Vector.getElem_toList]
    rw [eq]
    exact member_le_sum _ _
  have grows := h.doubles x r
  have pos := h.positive x
  omega

def Forest.singleton (n : Nat) : Forest n where
  up := Vector.ofFn id
  size := Vector.replicate n 1

theorem Forest.singleton_valid (n : Nat) : (singleton n).Valid := by
  constructor
  · simp [singleton, Forest.massAt]
  · intro x ne
    apply False.elim
    exact ne (by simp [singleton, Forest.parent])
  · unfold Forest.total
    have const : (Forest.singleton n).rootMass = fun _ => 1 := by
      funext x
      simp [Forest.rootMass, singleton, Forest.parent, Forest.massAt]
    rw [const, sum_const]
    omega

/-- Link the smaller root to the larger one. The survivor's size is
the sum, and no other stored size is modified. -/
def Forest.attach (F : Forest n) (lose win : Fin n) : Forest n :=
  ⟨F.up.set lose win, F.size.set win (F.massAt win + F.massAt lose)⟩

@[simp] theorem Forest.parent_attach (F : Forest n) (lose win x : Fin n) :
    (F.attach lose win).parent x = if x = lose then win else F.parent x := by
  by_cases eq : x = lose
  · subst x
    simp [Forest.attach, Forest.parent]
  · have ne : lose.val ≠ x.val := fun e => eq (Fin.ext e.symm)
    simp [Forest.attach, Forest.parent, ne, eq]

@[simp] theorem Forest.mass_attach (F : Forest n) (lose win x : Fin n) :
    (F.attach lose win).massAt x =
      if x = win then F.massAt win + F.massAt lose else F.massAt x := by
  by_cases eq : x = win
  · subst x
    simp [Forest.attach, Forest.massAt]
  · have ne : win.val ≠ x.val := fun e => eq (Fin.ext e.symm)
    simp [Forest.attach, Forest.massAt, ne, eq]

private theorem Forest.mass_le_attach (F : Forest n) (lose win x : Fin n) :
    F.massAt x ≤ (F.attach lose win).massAt x := by
  simp only [Forest.mass_attach]
  split
  · rename_i eq
    rw [eq]; omega
  · exact Nat.le_refl _

private theorem Forest.total_attach (F : Forest n) {lose win : Fin n}
    (ne : lose ≠ win) (atLose : F.parent lose = lose) (atWin : F.parent win = win) :
    (F.attach lose win).total = F.total := by
  let addon (x y : Fin n) := if y = x then F.massAt lose else 0
  have point (y : Fin n) :
      (F.attach lose win).rootMass y + addon lose y = F.rootMass y + addon win y := by
    by_cases eqLose : y = lose
    · subst y
      simp [Forest.rootMass, addon, ne, Ne.symm ne, atLose]
    · by_cases eqWin : y = win
      · subst y
        simp [Forest.rootMass, addon, eqLose, atWin]
      · simp [Forest.rootMass, addon, eqLose, eqWin]
  have balance := congrArg (fun f : Fin n → Nat => (List.ofFn f).sum) (funext point)
  rw [sum_ofFn_add, sum_ofFn_add] at balance
  change (F.attach lose win).total + _ = F.total + _ at balance
  simp only [addon, sum_single] at balance
  omega

theorem Forest.attach_valid {F : Forest n} (h : F.Valid) {lose win : Fin n}
    (ne : lose ≠ win) (atLose : F.parent lose = lose) (atWin : F.parent win = win)
    (smaller : F.massAt lose ≤ F.massAt win) : (F.attach lose win).Valid := by
  constructor
  · intro x
    exact Nat.lt_of_lt_of_le (h.positive x) (F.mass_le_attach lose win x)
  · intro x linked
    by_cases losing : x = lose
    · subst x
      simp [ne]
      omega
    · have newParent : (F.attach lose win).parent x = F.parent x := by simp [losing]
      rw [newParent] at linked ⊢
      have here : x ≠ win := by intro e; subst x; exact linked atWin
      have old := h.doubles x linked
      rw [Forest.mass_attach, ite_eq_right here]
      exact Nat.le_trans old (F.mass_le_attach lose win (F.parent x))
  · rw [F.total_attach ne atLose atWin, h.total_eq]

private theorem Forest.Valid.log_le {F : Forest n} (h : F.Valid) (x : Fin n) :
    (F.massAt x).log2 ≤ n.log2 :=
  (Nat.le_log2 (by have := x.isLt; omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (h.positive x))) (h.mass_le x))

private theorem Forest.Valid.log_step {F : Forest n} (h : F.Valid) (x : Fin n)
    (linked : F.parent x ≠ x) : (F.massAt x).log2 + 1 ≤ (F.massAt (F.parent x)).log2 := by
  have pow := Nat.log2_self_le (Nat.ne_of_gt (h.positive x))
  apply (Nat.le_log2 (Nat.ne_of_gt (h.positive (F.parent x)))).mpr
  rw [Nat.pow_succ]
  have twice := h.doubles x linked
  omega

/-- `reads` includes the final load that sees a self parent. -/
inductive Walk (F : Forest n) : Fin n → Fin n → Nat → Prop where
  | stop {x : Fin n} : F.parent x = x → Walk F x x 1
  | step {x r : Fin n} {reads : Nat} :
      F.parent x ≠ x → Walk F (F.parent x) r reads → Walk F x r (reads + 1)

namespace Walk

variable {F : Forest n}

theorem root {x r : Fin n} {reads : Nat} (w : Walk F x r reads) :
    F.parent r = r := by
  induction w with
  | stop h => exact h
  | step _ _ ih => exact ih

theorem unique {x r s : Fin n} {l k : Nat}
    (a : Walk F x r l) (b : Walk F x s k) : r = s ∧ l = k := by
  induction a generalizing s k with
  | stop eq =>
    cases b with
    | stop => exact ⟨rfl, rfl⟩
    | step ne _ => exact False.elim (ne eq)
  | step ne tail ih =>
    cases b with
    | stop eq => exact False.elim (ne eq)
    | step _ next =>
      obtain ⟨eqR, eqK⟩ := ih next
      exact ⟨eqR, congrArg (· + 1) eqK⟩

theorem bound (ok : F.Valid) {x r : Fin n} {reads : Nat} (w : Walk F x r reads) :
    (F.massAt x).log2 + reads ≤ n.log2 + 1 := by
  induction w with
  | stop => exact Nat.add_le_add_right (ok.log_le _) 1
  | @step x r reads linked tail ih =>
    have step := ok.log_step x linked
    omega

/-- Linking a root changes exactly the finds that used to stop there,
and those finds take one extra parent read. -/
theorem attach {lose win : Fin n} (distinct : lose ≠ win)
    (atLose : F.parent lose = lose) (atWin : F.parent win = win)
    {x r : Fin n} {reads : Nat} (w : Walk F x r reads) :
    Walk (F.attach lose win) x (if r = lose then win else r)
      (if r = lose then reads + 1 else reads) := by
  induction w with
  | @stop x h =>
    by_cases eq : x = lose
    · subst x
      have pLose : (F.attach lose win).parent lose = win := by simp
      have pWin : (F.attach lose win).parent win = win := by simp [Ne.symm distinct, atWin]
      rw [ite_eq_left rfl, ite_eq_left rfl]
      refine .step (by rw [pLose]; exact Ne.symm distinct) ?_
      rw [pLose]
      exact .stop pWin
    · rw [ite_eq_right eq, ite_eq_right eq]
      exact .stop (by simp [eq, h])
  | @step x r reads linked tail ih =>
    have unchanged : x ≠ lose := fun eq => linked (eq ▸ atLose)
    have par : (F.attach lose win).parent x = F.parent x := by simp [unchanged]
    have step := Walk.step (F := F.attach lose win)
      (x := x) (by rw [par]; exact linked) (by rw [par]; exact ih)
    by_cases e : r = lose <;> simpa only [e, ite_true, ite_false] using step

end Walk

def Forest.findWithin (F : Forest n) : Nat → Fin n → Option (Fin n × Nat)
  | 0, _ => none
  | fuel + 1, x =>
    if F.parent x = x then some (x, 1) else
      (F.findWithin fuel (F.parent x)).map (fun (r, reads) => (r, reads + 1))

private theorem Forest.findWithin_exists {F : Forest n} (ok : F.Valid) (fuel : Nat) (x : Fin n)
    (enough : n.log2 < (F.massAt x).log2 + fuel) :
    ∃ r reads, F.findWithin fuel x = some (r, reads) ∧ Walk F x r reads := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_of_ge (ok.log_le x) enough)
  | succ fuel ih =>
    by_cases atRoot : F.parent x = x
    · exact ⟨x, 1, by simp [Forest.findWithin, atRoot], .stop atRoot⟩
    · have more := ok.log_step x atRoot
      obtain ⟨r, reads, rec, walk⟩ := ih (F.parent x) (by omega)
      exact ⟨r, reads + 1, by simp [Forest.findWithin, atRoot, rec], .step atRoot walk⟩

/-- The read budget is fixed before the first parent load. -/
def Forest.find (F : Forest n) (x : Fin n) : Fin n × Nat :=
  (F.findWithin (n.log2 + 1) x).getD (x, 0)

theorem Forest.find_walk {F : Forest n} (ok : F.Valid) (x : Fin n) :
    Walk F x (F.find x).1 (F.find x).2 := by
  obtain ⟨r, reads, found, walk⟩ := F.findWithin_exists ok (n.log2+1) x (by omega)
  simpa [Forest.find, found] using walk

theorem Forest.find_reads_le {F : Forest n} (ok : F.Valid) (x : Fin n) :
    (F.find x).2 ≤ n.log2 + 1 :=
  Nat.le_trans (Nat.le_add_left _ _) ((F.find_walk ok x).bound ok)

theorem Forest.find_attach {F : Forest n} (ok : F.Valid) {lose win : Fin n}
    (distinct : lose ≠ win) (atLose : F.parent lose = lose) (atWin : F.parent win = win)
    (smaller : F.massAt lose ≤ F.massAt win) (x : Fin n) :
    ((F.attach lose win).find x).1 = if (F.find x).1 = lose then win else (F.find x).1 := by
  have kept := (F.find_walk ok x).attach distinct atLose atWin
  have valid := F.attach_valid ok distinct atLose atWin smaller
  exact ((Forest.find_walk valid x).unique kept).1

end PaperB.StaticLookup.Reconstruction.UnionForest
