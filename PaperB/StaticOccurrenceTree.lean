module

public import PaperB.ExitKernels

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! The occurrence tree of Lemma 5.2. Each forest row owns two endpoint
occurrences and two reserved drop leaves. An unused leaf attaches neutrally
to the artificial root, which allows the physical IDs to stay dense. -/

namespace PaperB.StaticLookup.Occurrence

open PaperB.ExitMap

variable {n : Nat}

inductive Site (n : Nat) where
  | root
  | endpoint (row : Fin n) (slot : Fin 2)
  | drop (row : Fin n) (slot : Fin 2)
  deriving DecidableEq

def Site.id : Site n → Fin (4 * n + 1)
  | .root => 0
  | .endpoint row slot => ⟨4 * row.val + slot.val + 1, by omega⟩
  | .drop row slot => ⟨4 * row.val + slot.val + 3, by omega⟩

theorem Site.id_injective {x y : Site n} (eq : x.id = y.id) : x = y := by
  have val := congrArg Fin.val eq
  cases x <;> cases y <;> simp only [id, Fin.val_zero] at val
  all_goals first | rfl | omega | (congr <;> apply Fin.ext <;> omega)

def Site.ofId (i : Fin (4 * n + 1)) : Site n :=
  if zero : i.val = 0 then .root else
    let row : Fin n := ⟨(i.val - 1) / 4, by omega⟩
    let col := (i.val - 1) % 4
    if endpoint : col < 2 then .endpoint row ⟨col, endpoint⟩
    else .drop row ⟨col - 2, by dsimp [col]; omega⟩

@[simp] theorem Site.id_ofId (i : Fin (4 * n + 1)) : (ofId i).id = i := by
  unfold ofId
  split
  · next zero => exact Fin.ext zero.symm
  · dsimp only
    split <;> apply Fin.ext <;> simp only [id] <;> omega

@[simp] theorem Site.ofId_id (x : Site n) : ofId x.id = x :=
  id_injective (id_ofId _)

/-- Each row's map sends child values to parent values. Only real
parent-child edges have a map, and no two parent slots copy the same slot. -/
structure Forest (n : Nat) where
  parent : Fin n → Option (Fin n)
  earlier : ∀ {a c}, parent c = some a → a.val < c.val
  maps : Fin n → Map
  copy_unique : ∀ {c a : Fin n} {j k s : Fin 2},
    parent c = some a →
    (Two.get (maps c) j).slot = some s →
    (Two.get (maps c) k).slot = some s → j = k

namespace Forest

variable (F : Forest n)

def sourceSlot (c : Fin n) (s : Fin 2) : Option (Fin 2) :=
  if (Two.get (F.maps c) 0).slot = some s then some 0
  else if (Two.get (F.maps c) 1).slot = some s then some 1
  else none

theorem sourceSlot_of_copy {a c : Fin n} {j s : Fin 2}
    (pa : F.parent c = some a) (copy : (Two.get (F.maps c) j).slot = some s) :
    F.sourceSlot c s = some j := by
  by_cases zero : (Two.get (F.maps c) 0).slot = some s
  · rw [sourceSlot, ite_eq_left zero, F.copy_unique pa zero copy]
  · have jone : j = 1 := by
      have jnot : j ≠ 0 := fun hj => zero (hj ▸ copy)
      apply Fin.ext
      have hv : j.val ≠ 0 := fun v => jnot (Fin.ext v)
      omega
    subst j
    rw [sourceSlot, ite_eq_right zero, ite_eq_left copy]

/-- The parent and entering edge weight are a constant-size calculation
from one forest row and its two coordinates. -/
def entering : Site n → Site n × Interval
  | .root => (.root, .empty)
  | .endpoint c s =>
    match F.parent c, F.sourceSlot c s with
    | some a, some j => (.endpoint a j, (Two.get (F.maps c) j).base)
    | _, _ => (.root, .empty)
  | .drop c j =>
    match F.parent c, (Two.get (F.maps c) j).slot with
    | some a, none => (.endpoint a j, (Two.get (F.maps c) j).base)
    | _, _ => (.root, .empty)

theorem entering_copy {a c : Fin n} {j s : Fin 2}
    (pa : F.parent c = some a) (copy : (Two.get (F.maps c) j).slot = some s) :
    F.entering (.endpoint c s) = (.endpoint a j, (Two.get (F.maps c) j).base) := by
  simp [entering, pa, F.sourceSlot_of_copy pa copy]

theorem entering_drop {a c : Fin n} {j : Fin 2}
    (pa : F.parent c = some a) (drop : (Two.get (F.maps c) j).slot = none) :
    F.entering (.drop c j) = (.endpoint a j, (Two.get (F.maps c) j).base) := by
  simp [entering, pa, drop]

/-- Nonroot links point strictly backward in the dense ID order. -/
theorem entering_earlier {x : Site n} (nonroot : x ≠ .root) :
    (F.entering x).1.id.val < x.id.val := by
  cases x with
  | root => exact False.elim (nonroot rfl)
  | endpoint c s =>
    cases pa : F.parent c with
    | none => simp [entering, pa, Site.id]
    | some a =>
      have smaller := F.earlier pa
      cases h : F.sourceSlot c s <;> simp [entering, pa, h, Site.id] <;> omega
  | drop c j =>
    cases pa : F.parent c with
    | none => simp [entering, pa, Site.id]
    | some a =>
      have smaller := F.earlier pa
      cases h : (Two.get (F.maps c) j).slot <;> simp [entering, pa, h, Site.id] <;> omega

end Forest

/-- The joined edge intervals on an ancestor-to-descendant path. -/
inductive Path (F : Forest n) : Site n → Site n → Interval → Prop where
  | empty (x : Site n) : Path F x x .empty
  | extend {x y z : Site n} {w v : Interval} : z ≠ .root →
      F.entering z = (y, w) → Path F x y v → Path F x z (Interval.join v w)

namespace Path

variable {F : Forest n}

theorem prepend {x y z : Site n} {w v : Interval} (nonroot : y ≠ .root)
    (edge : F.entering y = (x, w)) (path : Path F y z v) :
    Path F x z (Interval.join w v) := by
  induction path with
  | empty =>
    simpa only [Interval.empty_join, Interval.join_empty] using
      Path.extend nonroot edge (Path.empty x)
  | extend down next _ ih =>
    simpa only [Interval.join_assoc] using Path.extend down next ih

theorem id_le {x z : Site n} {v : Interval} (path : Path F x z v) :
    x.id.val ≤ z.id.val := by
  induction path with
  | empty => exact Nat.le_refl _
  | extend nonroot edge _ ih =>
    have lt := F.entering_earlier nonroot
    rw [edge] at lt
    exact Nat.le_trans ih (Nat.le_of_lt lt)

theorem weight_unique {x z : Site n} {v w : Interval}
    (left : Path F x z v) (right : Path F x z w) : v = w := by
  induction left generalizing w with
  | empty =>
    cases right with
    | empty => rfl
    | extend nonroot edge prev =>
      have lt := F.entering_earlier nonroot
      rw [edge] at lt
      exact False.elim (Nat.not_lt_of_ge prev.id_le lt)
  | extend nonroot edge prev ih =>
    cases right with
    | empty =>
      have lt := F.entering_earlier nonroot
      rw [edge] at lt
      exact False.elim (Nat.not_lt_of_ge prev.id_le lt)
    | extend _ next suffix =>
      rw [edge] at next
      cases next
      rw [ih suffix]

theorem from_root (F : Forest n) (z : Site n) : ∃ w, Path F .root z w := by
  by_cases atRoot : z = .root
  · subst z
    exact ⟨.empty, .empty _⟩
  · obtain ⟨w, path⟩ := from_root F (F.entering z).1
    exact ⟨_, .extend atRoot (Prod.eta _) path⟩
termination_by z.id.val
decreasing_by exact F.entering_earlier atRoot

end Path

/-- A descending route of real pairs, in the order in which the maps
are applied to the path of an endpoint occurrence. -/
inductive Route (F : Forest n) : Fin n → Fin n → Type where
  | empty (a : Fin n) : Route F a a
  | step {a c z : Fin n} : F.parent c = some a → Route F c z → Route F a z

namespace Route

variable {F : Forest n}

/-- The composed map seen by the current logarithmic reader. -/
def composed {a z : Fin n} : Route F a z → Map
  | .empty _ => Map.identity
  | @step _ _ _ c _ _ tail => Map.compose tail.composed (F.maps c)

/-- The child row of a drop is on this route. In particular the first
edge below the start pair belongs to the range. -/
def Contains {a z : Fin n} (r : Route F a z) (q : Fin n) : Prop :=
  match r with
  | .empty _ => False
  | @step _ _ _ c _ _ tail => q = c ∨ tail.Contains q

/-- The composed coordinate's base is the join on the occurrence path.
Its live slot determines the last occurrence, or the path stops at the
first drop leaf reached along the forest route. -/
theorem path_composed {a z : Fin n} (r : Route F a z) (j : Fin 2) :
    let out := Two.get r.composed j
    match out.slot with
    | some k => Path F (.endpoint a j) (.endpoint z k) out.base
    | none => ∃ q v, r.Contains q ∧ (Two.get (F.maps q) v).slot = none ∧
        Path F (.endpoint a j) (.drop q v) out.base := by
  induction r generalizing j with
  | empty a =>
    have slots : j = 0 ∨ j = 1 := by
      by_cases zero : j = 0
      · exact Or.inl zero
      · right
        apply Fin.ext
        have hz : j.val ≠ 0 := fun h => zero (Fin.ext h)
        omega
    rcases slots with rfl | rfl <;> simp [composed, Map.identity] <;> exact .empty _
  | @step a c z pa tail ih =>
    let outer := Two.get (F.maps c) j
    have eq : Two.get (Route.composed (.step pa tail)) j =
        Coord.compose tail.composed outer := by
      simp [composed, Map.compose, outer]
    dsimp only
    rw [eq]
    cases h : outer.slot with
    | none =>
      simp only [Coord.compose, h]
      refine ⟨c, j, Or.inl rfl, h, ?_⟩
      have edge := F.entering_drop pa (show (Two.get (F.maps c) j).slot = none from h)
      simpa only [Interval.join_empty] using
        Path.prepend (by intro no; cases no) edge (Path.empty (.drop c j))
    | some k =>
      simp only [Coord.compose, h]
      have edge := F.entering_copy pa (show (Two.get (F.maps c) j).slot = some k from h)
      have next := ih k
      dsimp only at next
      cases last : (Two.get tail.composed k).slot with
      | none =>
        rw [last] at next
        obtain ⟨q, v, on, drop, hp⟩ := next
        exact ⟨q, v, Or.inr on, drop, .prepend (by intro no; cases no) edge hp⟩
      | some s =>
        rw [last] at next
        exact .prepend (by intro no; cases no) edge next

end Route

end PaperB.StaticLookup.Occurrence

namespace PaperB.BuiltExit.Model

open PaperB.ExitMap

variable {H : PaperB.LabelledQuotient} {m : Nat}

theorem endpoint_injective (W : Model H m) (B : PaperB.LabelledQuotient.CutPair H)
    {j k : Fin 2} (eq : W.endpoint B j = W.endpoint B k) : j = k := by
  apply Classical.byContradiction
  intro h
  have both (s : Fin 2) : W.endpoint B s = W.endpoint B j := by
    have : s = j ∨ s = k := by
      have distinct : j.val ≠ k.val := fun e => h (Fin.ext e)
      have sv := s.isLt
      have jv := j.isLt
      have kv := k.isLt
      by_cases same : s.val = j.val
      · exact Or.inl (Fin.ext same)
      · exact Or.inr (Fin.ext (by omega))
    rcases this with rfl | rfl
    · rfl
    · exact eq.symm
  obtain ⟨s, first⟩ := (W.mem_iff B B.fst).mp (Or.inl rfl)
  obtain ⟨t, second⟩ := (W.mem_iff B B.snd).mp (Or.inr rfl)
  exact B.ne (first.symm.trans ((both s).trans ((both t).symm.trans second)))

/-- The map's two coordinates inherit different child slots whenever both
endpoints persist. The interval constants can come from any summary sweep. -/
theorem pack_copy_unique (W : Model H m) (i : Fin m) (a b : Values)
    {j k s : Fin 2} (left : (Two.get (W.pack i a b) j).slot = some s)
    (right : (Two.get (W.pack i a b) k).slot = some s) : j = k := by
  simp only [pack, get_tab] at left right
  exact W.endpoint_injective _ ((W.slot_sound left).symm.trans (W.slot_sound right))

end PaperB.BuiltExit.Model

namespace PaperB.StaticLookup.Occurrence

open PaperB.ExitMap PaperB.BuiltExit

/-- The association between the ordered forest rows and the exit sweep.
A client supplies the readback equalities of its packed columns. -/
structure MapRows {H : PaperB.LabelledQuotient} {m n : Nat}
    (W : Model H m) (F : Forest n) where
  row : PaperB.LabelledQuotient.CutPair H → Fin n
  parents : ∀ i, F.parent (row (W.child i)) = some (row (W.parent i))
  maps : ∀ i, F.maps (row (W.child i)) = W.wantMap i

namespace MapRows

variable {H : PaperB.LabelledQuotient} {m n : Nat} {W : Model H m}
variable {F : Forest n} (rows : MapRows W F)
variable {S : Fin m → Prop} {z : Fin H.vertexCount}
variable {B : PaperB.LabelledQuotient.CutPair H}

def ofSweep {B : PaperB.LabelledQuotient.CutPair H} (r : BuiltExit.Route W S z B) :
    Σ C : PaperB.LabelledQuotient.CutPair H,
      { _path : Route F (rows.row B) (rows.row C) // W.owner z = some C } :=
  match r with
  | .seed h => ⟨_, .empty _, h⟩
  | .step i _ _ suffix =>
    let ⟨C, p, owner⟩ := ofSweep suffix
    ⟨C, .step (rows.parents i) p, owner⟩

theorem composed_ofSweep (r : BuiltExit.Route W S z B) (rm : MapReader S)
    (read : ∀ i hi, rm i hi = some (W.wantMap i)) :
    (rows.ofSweep r).2.val.composed = r.actual rm := by
  induction r with
  | seed => rfl
  | step i hi hp suffix ih =>
    simp only [ofSweep, Route.composed, BuiltExit.Route.actual, rows.maps, read,
      Option.getD_some]
    exact congrArg (fun m => Map.compose m (W.wantMap i)) ih

/-- The occurrence path is exact for the same exit intervals as the installed
map sweep. A dropped endpoint takes its interval from the drop leaf's path.
A retained endpoint also includes the terminal slot's base interval. -/
theorem ref_from_occurrence (r : BuiltExit.Route W S z B) (rm : MapReader S)
    (read : ∀ i hi, rm i hi = some (W.wantMap i)) (j : Fin 2) :
    let p := (rows.ofSweep r).2.val
    match (Two.get p.composed j).slot with
    | some k => ∃ w, Path F (.endpoint (rows.row B) j)
          (.endpoint (rows.row (rows.ofSweep r).1) k) w ∧
        Two.get (W.ref B z) j = Interval.join w (Two.get (W.wantBase z) k)
    | none => ∃ q v w, p.Contains q ∧ (Two.get (F.maps q) v).slot = none ∧
        Path F (.endpoint (rows.row B) j) (.drop q v) w ∧
        Two.get (W.ref B z) j = w := by
  dsimp only
  let p := (rows.ofSweep r).2.val
  let coord := Two.get p.composed j
  have exactValue : Two.get (W.ref B z) j = Coord.eval coord (W.wantBase z) := by
    rw [← r.actual_exact rm read, ← rows.composed_ofSweep r rm read]
    exact Two.get_map _ _ _
  have path := p.path_composed j
  change (match coord.slot with
    | some k => Path F (.endpoint (rows.row B) j)
        (.endpoint (rows.row (rows.ofSweep r).1) k) coord.base
    | none => ∃ q v, p.Contains q ∧ (Two.get (F.maps q) v).slot = none ∧
        Path F (.endpoint (rows.row B) j) (.drop q v) coord.base) at path
  change (match coord.slot with
    | some k => ∃ w, Path F (.endpoint (rows.row B) j)
          (.endpoint (rows.row (rows.ofSweep r).1) k) w ∧
        Two.get (W.ref B z) j = Interval.join w (Two.get (W.wantBase z) k)
    | none => ∃ q v w, p.Contains q ∧ (Two.get (F.maps q) v).slot = none ∧
        Path F (.endpoint (rows.row B) j) (.drop q v) w ∧
        Two.get (W.ref B z) j = w)
  cases slot : coord.slot with
  | some k =>
    rw [slot] at path
    exact ⟨coord.base, path, by simpa only [Coord.eval, slot] using exactValue⟩
  | none =>
    rw [slot] at path
    obtain ⟨q, v, on, drop, hp⟩ := path
    exact ⟨q, v, coord.base, on, drop, hp, by simpa only [Coord.eval, slot] using exactValue⟩

end MapRows
end PaperB.StaticLookup.Occurrence
