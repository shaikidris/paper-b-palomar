module

public import PaperB.SkewJumpLCA

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.OnlineForestCutoff

/-! Find the last covered node on a growing-tree path using the skew
jump pointers. The program receives a local coverage test. The cutoff
depth appears only in the correctness specification. -/

/-- Starting at an uncovered cursor, stay in the uncovered suffix until
its parent is covered. The counter includes the last parent move. -/
def seekFalse (F : JumpForest) (cover : Nat → Bool) : Nat → Nat → Nat × Nat
  | 0, u => (u, 0)
  | fuel + 1, u =>
    let parent := F.parentOf u
    if cover parent then
      (parent, 1)
    else
      let jump := F.jumpOf u
      let next := if cover jump then parent else jump
      let result := seekFalse F cover fuel next
      (result.1, result.2 + 1)

def seek (F : JumpForest) (cover : Nat → Bool) (u : Nat) : Nat × Nat :=
  if cover u then (u, 0) else seekFalse F cover (F.depthOf u) u

/-- Agreement of the coverage test with a prefix, on the one path being
searched. No global condition on the test at off-path nodes is needed. -/
def Represents (F : JumpForest) (cover : Nat → Bool) (u cut : Nat) : Prop :=
  ∀ a, IsAncestor F a u → (cover a = true ↔ F.depthOf a ≤ cut)

private theorem depth_le {F : JumpForest} (valid : ValidJumpForest F)
    {a u : Nat} (hu : u < F.size) (h : IsAncestor F a u) : F.depthOf a ≤ F.depthOf u := by
  obtain ⟨k, hk⟩ := h
  rw [← hk, valid.depth_iterParent hu]
  exact Nat.sub_le _ _

private theorem sameAncestor {F : JumpForest} (valid : ValidJumpForest F)
    {p u d : Nat} (hu : u < F.size) (hp : p < F.size)
    (chain : IsAncestor F p u) (depth : d ≤ F.depthOf p) :
    F.ancestorAtDepth p d = F.ancestorAtDepth u d := by
  obtain ⟨_, anc, hit⟩ := valid.ancestorAtDepth_spec hp depth
  exact (valid.ancestorAtDepth_unique hu (Nat.le_trans depth (depth_le valid hu chain))).mp
    ⟨anc.trans chain, hit⟩

private theorem seekFalse_spec {F : JumpForest} (valid : ValidJumpForest F)
    (cover : Nat → Bool) (cut : Nat) :
    ∀ fuel u, u < F.size → Represents F cover u cut → cut < F.depthOf u →
      F.depthOf u - cut ≤ fuel →
      (seekFalse F cover fuel u).1 = F.ancestorAtDepth u cut ∧
      (seekFalse F cover fuel u).2 = (F.traceMoves u (cut + 1)).length + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu represents below enough
    omega
  | succ fuel ih =>
    intro u hu represents below enough
    obtain ⟨_, inv⟩ := valid.exists_forestInvariant
    have pos : 0 < u := by
      apply Nat.pos_of_ne_zero
      intro z
      rw [z, inv.root_depth] at below
      omega
    let parent := F.parentOf u
    have parentAnc : IsAncestor F parent u := IsAncestor.parent F u
    have parentDepth := (inv.nodes u hu).pos_depth pos
    change F.depthOf u = F.depthOf parent + 1 at parentDepth
    by_cases hit : cover parent = true
    · have good := (represents parent parentAnc).mp hit
      have exactDepth : F.depthOf parent = cut := by omega
      have target := (valid.ancestorAtDepth_unique hu (Nat.le_of_lt below)).mp
        ⟨parentAnc, exactDepth⟩
      have done := traceMoves_of_ge F (show F.depthOf u ≤ cut + 1 by omega)
      simp only [seekFalse, show cover (F.parentOf u) = true from hit, ite_true,
        done, List.length_nil, Nat.zero_add]
      exact ⟨target, True.intro⟩
    · have parentBelow : cut < F.depthOf parent := by
        have := mt (represents parent parentAnc).mpr hit
        omega
      have deep : cut + 1 < F.depthOf u := by omega
      let next := F.stepToDepth u (cut + 1)
      let jump := F.jumpOf u
      have jumpAnc : IsAncestor F jump u := valid.jumpOf_isAncestor hu
      have select : (if cover jump then parent else jump) = next := by
        by_cases yes : cover jump = true
        · have h := (represents jump jumpAnc).mp yes
          simp only [yes, ite_true, next, JumpForest.stepToDepth,
            ite_eq_right (show ¬ cut + 1 ≤ F.depthOf jump by omega), parent, jump]
        · have h := mt (represents jump jumpAnc).mpr yes
          simp only [ite_eq_right yes, next, JumpForest.stepToDepth,
            ite_eq_left (show cut + 1 ≤ F.depthOf jump by omega), jump]
      have nextFit := valid.stepToDepth_lt_size hu (cut + 1)
      have nextAnc := valid.stepToDepth_isAncestor hu (cut + 1)
      have nextHigh := valid.depth_stepToDepth_ge hu deep
      have nextLow := valid.depth_stepToDepth_lt hu deep
      have down := ih next nextFit (fun a h => represents a (h.trans nextAnc))
        (by dsimp [next]; omega) (by dsimp [next]; omega)
      have agreement := sameAncestor valid hu nextFit nextAnc (show cut ≤ F.depthOf next by
        dsimp [next]; omega)
      have effect : seekFalse F cover (fuel + 1) u =
          ((seekFalse F cover fuel next).1, (seekFalse F cover fuel next).2 + 1) := by
        simp only [seekFalse, ite_eq_right (show cover (F.parentOf u) ≠ true from hit)]
        change ((seekFalse F cover fuel (if cover jump then parent else jump)).1,
          (seekFalse F cover fuel (if cover jump then parent else jump)).2 + 1) = _
        rw [select]
      rw [effect, valid.traceMoves_of_lt hu deep]
      exact ⟨down.1.trans agreement, by rw [down.2, List.length_cons]⟩

/-- The coverage search returns the exact last covered node with a single
logarithmic traversal. Each move uses at most two local coverage probes. -/
theorem seek_spec {F : JumpForest} (valid : ValidJumpForest F)
    {cover : Nat → Bool} {u cut n L : Nat} (hu : u < F.size)
    (represents : Represents F cover u cut)
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ L) :
    (seek F cover u).1 = F.ancestorAtDepth u cut ∧ (seek F cover u).2 ≤ 3 * L + 1 := by
  have top := represents u (IsAncestor.refl F u)
  by_cases ok : cover u = true
  · have h := top.mp ok
    have self := ancestorAtDepth_of_ge F h
    simp only [seek, ok, ite_true]
    exact ⟨self.symm, Nat.zero_le _⟩
  · have below : cut < F.depthOf u := Nat.lt_of_not_ge (mt top.mpr ok)
    have result := seekFalse_spec valid cover cut (F.depthOf u) u hu represents below (Nat.sub_le _ _)
    have work := traceMoves_length_le_of_bound valid hu nodes power (cut + 1)
    simp only [seek, ite_eq_right ok]
    exact ⟨result.1, by omega⟩

/-- Once the common ancestor is known, a vertex is covered above it by
proper loss. Below it coverage is exactly the local endpoint test. -/
def splitCover (F : JumpForest) (commonDepth : Nat) (endpoint : Nat → Bool) (a : Nat) : Bool :=
  decide (F.depthOf a ≤ commonDepth) || endpoint a

theorem splitCover_spec {F : JumpForest} (valid : ValidJumpForest F)
    {c z a : Nat} (hc : c < F.size) (hz : z < F.size) (path : IsAncestor F a c)
    (endpoint : Nat → Bool) :
    splitCover F (F.depthOf (JumpForestCommonAncestor.query F c z).1) endpoint a = true ↔
      IsAncestor F a z ∨ endpoint a = true := by
  let d := F.depthOf a
  let cut := JumpForestCommonAncestor.cut F c z
  have dc := depth_le valid hc path
  have ac := (valid.ancestorAtDepth_unique hc dc).mp ⟨path, rfl⟩
  obtain ⟨upper, _, bound⟩ := JumpForestCommonAncestor.cut_spec valid hc hz
  have right : JumpForestCommonAncestor.sharedDepth F c z ≤ F.depthOf z := Nat.min_le_right _ _
  have loss : d ≤ cut ↔ IsAncestor F a z := by
    constructor
    · intro yes
      have shared : d ≤ JumpForestCommonAncestor.sharedDepth F c z := Nat.le_trans yes upper
      have agree := (bound d shared).mpr yes
      have aEq : a = F.ancestorAtDepth z d := ac.trans agree
      rw [aEq]
      exact (valid.ancestorAtDepth_spec hz (Nat.le_trans shared right)).2.1
    · intro anc
      have dz := depth_le valid hz anc
      have az := (valid.ancestorAtDepth_unique hz dz).mp ⟨anc, rfl⟩
      exact (bound d (Nat.le_min.mpr ⟨dc, dz⟩)).mp (ac.symm.trans az)
  rw [splitCover, JumpForestCommonAncestor.query_depth valid hc hz, Bool.or_eq_true,
    decide_eq_true_eq]
  exact or_congr loss Iff.rfl

/-- Return the cutoff depth and the move count of the two climbs.
The caller's depth-alignment moves are accounted for separately. -/
def predecessorCut (F : JumpForest) (c z : Nat) (endpoint : Nat → Bool) : Nat × Nat :=
  let common := SkewJumpLCA.query F c z
  let result := seek F (splitCover F (F.depthOf common.1) endpoint) c
  (F.depthOf result.1, common.2 + result.2)

theorem predecessorCut_spec {F : JumpForest} (valid : ValidJumpForest F)
    {c z cut n L : Nat} (hc : c < F.size) (hz : z < F.size) (fits : cut ≤ F.depthOf c)
    (endpoint : Nat → Bool)
    (prefixCoverage : ∀ a, IsAncestor F a c →
      ((IsAncestor F a z ∨ endpoint a = true) ↔ F.depthOf a ≤ cut))
    (nodes : F.numInserted ≤ n) (power : n + 2 ≤ 2 ^ L) :
    let level := JumpForestCommonAncestor.sharedDepth F c z
    (predecessorCut F c z endpoint).1 = cut ∧
      (F.traceMoves c level).length + (F.traceMoves z level).length +
        (predecessorCut F c z endpoint).2 ≤ 12 * L + 2 := by
  have common := SkewJumpLCA.query_spec valid hc hz nodes power
  have represents : Represents F
      (splitCover F (F.depthOf (SkewJumpLCA.query F c z).1) endpoint) c cut := by
    intro a path
    rw [common.1]
    exact (splitCover_spec valid hc hz path endpoint).trans (prefixCoverage a path)
  have skipped := seek_spec valid hc represents nodes power
  have hCut := (valid.ancestorAtDepth_spec hc fits).2.2
  exact ⟨by change F.depthOf (seek F _ c).1 = cut; rw [skipped.1, hCut],
    by
      have lcaBound := common.2
      have seekBound := skipped.2
      simp only [predecessorCut]
      omega⟩

/-- Taking one minimum per predecessor is enough to classify all real
depths on the latest predecessor's path. -/
theorem row_min_spec {α : Type} (cutoff : α → Nat) (row : List α) (initial d : Nat) :
    d ≤ row.foldl (fun acc u => min acc (cutoff u)) initial ↔
      d ≤ initial ∧ ∀ u, u ∈ row → d ≤ cutoff u := by
  induction row generalizing initial with
  | nil => simp
  | cons x tail ih =>
    simp only [List.foldl_cons, ih, Nat.le_min, List.mem_cons]
    constructor
    · rintro ⟨⟨base, first⟩, rest⟩
      exact ⟨base, fun u h => h.elim (fun h => h.symm ▸ first) (rest u)⟩
    · rintro ⟨base, all⟩
      exact ⟨⟨base, all x (Or.inl rfl)⟩, fun u h => all u (Or.inr h)⟩

end PaperB.OnlineForestCutoff
