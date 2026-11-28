module

public import PaperB.RamDropThreshold
public import PaperB.PackedDropChildren

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 2048

namespace PaperB.StaticLookup.RamDropThreshold

open LabelledQuotient

variable {n : Nat} {root : Fin n} {parent : Fin n → Fin n} {depth : Fin n → Nat}
variable {weight : Fin n → Nat} {a c : Fin n} {threshold first left right : Nat}

/-- The two residual answers are used only when the first query succeeds. -/
def Reports (first left right : Nat) (e : Fin n) : Prop :=
  0 < first ∧ (e.val = first ∨ (0 < left ∧ e.val = left) ∨ (0 < right ∧ e.val = right))

private theorem answer_sound {id : Nat} (reply : Answer (parent := parent) weight a c threshold id)
    {e : Fin n} (positive : 0 < id) (same : e.val = id) :
    OnDownPath parent a c e ∧ weight e ≤ threshold := by
  rcases reply with ⟨zero, _⟩ | ⟨found, eq, _, path, pass, _⟩
  · omega
  · have exactId := Fin.ext (same.trans eq)
    subst found
    exact ⟨path, pass⟩

private theorem answer_exists {id : Nat} (reply : Answer (parent := parent) weight a c threshold id)
    {e : Fin n} (path : OnDownPath parent a c e) (passes : weight e ≤ threshold) :
    ∃ found, id = found.val ∧ 0 < id ∧ OnDownPath parent a c found ∧ weight found ≤ threshold := by
  rcases reply with ⟨_, none⟩ | ⟨found, eq, positive, on, pass, _⟩
  · exact (Nat.not_lt_of_ge passes (none e path)).elim
  · exact ⟨found, eq, positive, on, pass⟩

/-- The proof consumes the actual results of the three threshold calls.
It places no tie-breaking or consistency condition on their chosen minima. -/
theorem reports_iff (T : ValidDepthTree root parent depth) (anc : IsForestAncestor parent a c)
    (noTriple : ∀ x y z, OnDownPath parent a c x → OnDownPath parent a c y →
      OnDownPath parent a c z → weight x ≤ threshold → weight y ≤ threshold →
      weight z ≤ threshold → x ≠ y → x ≠ z → y ≠ z → False)
    (full : Answer (parent := parent) weight a c threshold first)
    (residual : ∀ b : Fin n, first = b.val → 0 < first →
      Answer (parent := parent) weight a (parent b) threshold left ∧
      Answer (parent := parent) weight b c threshold right)
    (e : Fin n) : Reports first left right e ↔ OnDownPath parent a c e ∧ weight e ≤ threshold := by
  rcases full with ⟨absent, none⟩ | ⟨b, found, valid, bPath, bPass, _⟩
  · constructor
    · intro reports
      exact (Nat.ne_of_gt reports.1 absent).elim
    · intro ⟨path, passes⟩
      exact (Nat.not_lt_of_ge passes (none e path)).elim
  · obtain ⟨up, down⟩ := residual b found valid
    have before {j : Fin n} (p : OnDownPath parent a (parent b) j) : OnDownPath parent a c j :=
      (downPath_split T anc bPath).mpr (Or.inr (Or.inl p))
    have after {j : Fin n} (p : OnDownPath parent b c j) : OnDownPath parent a c j :=
      (downPath_split T anc bPath).mpr (Or.inr (Or.inr p))
    have neUp {j : Fin n} (p : OnDownPath parent a (parent b) j) : j ≠ b := by
      intro eq
      subst j
      have real : b ≠ root := fun eq => bPath.2 (eq ▸ T.isForestAncestor_root _)
      have order := T.depth_le_of_isForestAncestor p.1
      have dst := T.depth_step b real
      omega
    have neDown {j : Fin n} (p : OnDownPath parent b c j) : j ≠ b :=
      fun eq => p.2 (eq ▸ IsForestAncestor.refl)
    constructor
    · rintro ⟨_, same | ⟨hit, same⟩ | ⟨hit, same⟩⟩
      · have eq : e = b := Fin.ext (same.trans found)
        subst e
        exact ⟨bPath, bPass⟩
      · obtain ⟨path, pass⟩ := answer_sound up hit same
        exact ⟨before path, pass⟩
      · obtain ⟨path, pass⟩ := answer_sound down hit same
        exact ⟨after path, pass⟩
    · rintro ⟨path, pass⟩
      refine ⟨valid, ?_⟩
      rcases (downPath_split T anc bPath).mp path with eq | above | below
      · exact Or.inl (congrArg Fin.val eq |>.trans found.symm)
      · obtain ⟨f, idx, pos, on, qual⟩ := answer_exists up above pass
        have eq : e = f := Classical.byContradiction fun ne =>
          noTriple e f b path (before on) bPath pass qual bPass ne (neUp above) (neUp on)
        exact Or.inr (Or.inl ⟨pos, (congrArg Fin.val eq).trans idx.symm⟩)
      · obtain ⟨f, idx, pos, on, qual⟩ := answer_exists down below pass
        have eq : e = f := Classical.byContradiction fun ne =>
          noTriple e f b path (after on) bPath pass qual bPass ne (neDown below) (neDown on)
        exact Or.inr (Or.inr ⟨pos, (congrArg Fin.val eq).trans idx.symm⟩)

/-- Use the native pair-forest numbering to interpret the three physical
answers as endpoint drops on the requested ancestor path. -/
theorem reports_native_iff
    {H : LabelledQuotient} {rank : Fin H.vertexCount → Nat}
    {F : JumpForest} {valid : ValidJumpForest F}
    (D : RamCanonicalDrops.Numbering H rank F valid)
    (rankArc : ∀ x y, H.HasQuotientArc x y → rank x < rank y) (flat : H.IsFlat)
    {A : CutPair H} {start finish : Fin F.size}
    (key : (buildProperLossForest H rank).nodeKey? (D.image start) = some A) :
    let par := _root_.EX24.PreStep.boundedJumpParent valid
    let w := RamDropWeightInputs.dropWeightAt D
    let h := F.depthOf start.val
    ∀ (_ : IsForestAncestor par start finish) {main before after : Nat},
      Answer (parent := par) w start finish h main →
      (∀ b : Fin F.size, main = b.val → 0 < main →
        Answer (parent := par) w start (par b) h before ∧
        Answer (parent := par) w b finish h after) →
      ∀ e : Fin F.size, Reports main before after e ↔
        OnDownPath par start finish e ∧ DropsFrom (buildProperLossForest H rank) A (D.image e) := by
  intro par w h path main before after full residual e
  rw [reports_iff (RamDropWeightInputs.validTree valid D.positive) path
    (D.noThreeOnDownPath rankArc flat key path) full residual]
  exact and_congr_right (D.dropWeightAt_qualifies rankArc flat key path)

end PaperB.StaticLookup.RamDropThreshold
