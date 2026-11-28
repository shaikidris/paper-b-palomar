module

public import PaperB.StaticEulerLCA

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup

open LabelledQuotient

variable {N length : Nat} {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}

private theorem EulerColumns.depth_floor (tour : EulerColumns root parent length)
    (tree : ValidDepthTree root parent depth) (lo hi : Fin length) (level : Nat)
    (right : level ≤ depth (tour.vertex hi))
    (noHit : ∀ i, lo.val < i.val → i.val ≤ hi.val → depth (tour.vertex i) ≠ level) :
    ∀ j : Fin length, lo.val ≤ j.val → j.val ≤ hi.val → level ≤ depth (tour.vertex j) := by
  have walk : ∀ d (bound : d ≤ hi.val - lo.val),
      level ≤ depth (tour.vertex ⟨hi.val - d, by have := hi.isLt; omega⟩) := by
    intro d
    induction d with
    | zero => intro _; simpa only [Nat.sub_zero] using right
    | succ d ih =>
      intro fit
      let i : Fin length := ⟨hi.val - (d + 1), by have := hi.isLt; omega⟩
      let next : Fin length := ⟨hi.val - d, by have := hi.isLt; omega⟩
      have stepFit : i.val + 1 < length := by dsimp [i]; have := hi.isLt; omega
      have successor : (⟨i.val + 1, stepFit⟩ : Fin length) = next :=
        Fin.ext (by dsimp [i, next]; omega)
      have step := tour.unit_steps tree i.val stepFit
      change depth (tour.vertex ⟨i.val + 1, stepFit⟩) = depth (tour.vertex i) + 1 ∨
        depth (tour.vertex i) = depth (tour.vertex ⟨i.val + 1, stepFit⟩) + 1 at step
      rw [successor] at step
      have high : level ≤ depth (tour.vertex next) := ih (by omega)
      have different := noHit next (by dsimp [next]; omega) (by dsimp [next]; omega)
      change level ≤ depth (tour.vertex i)
      rcases step with up | down <;> omega
  intro j left rightJ
  have exactPos : (⟨hi.val - (hi.val - j.val), by have := hi.isLt; omega⟩ : Fin length) = j :=
    Fin.ext (Nat.sub_sub_self rightJ)
  have fromRight := walk (hi.val - j.val) (by omega)
  rwa [exactPos] at fromRight

/-- The last occurrence of a requested level within the block is the
    ancestor of the vertex at the query position. -/
theorem EulerColumns.level_of_last_hit (tour : EulerColumns root parent length)
    (tree : ValidDepthTree root parent depth) (j hi : Fin length) (ordered : j.val ≤ hi.val)
    (level : Nat) (levelFits : level ≤ depth (tour.vertex hi))
    (hit : depth (tour.vertex j) = level)
    (last : ∀ i, j.val < i.val → i.val ≤ hi.val → depth (tour.vertex i) ≠ level) :
    IsForestAncestor parent (tour.vertex j) (tour.vertex hi) := by
  let data := tour.buildMinima tree
  let p := data.query j hi ordered
  have minimum := data.query_exact j hi ordered
  obtain ⟨atJ, atHi, _⟩ := tour.minimum_lca tree ordered minimum
  have floor := tour.depth_floor tree j hi level levelFits last p minimum.1
    (by have := minimum.2.1; omega)
  have exactDepth : depth (tour.vertex j) ≤ depth (tour.vertex p) := hit.symm ▸ floor
  have same := tree.eq_of_isForestAncestor_le_depth atJ exactDepth
  rwa [same] at atHi

/-- If the clipped block has no occurrence of the requested level,
    the first position is above that depth. Its ancestor at the level
    also answers the original query. -/
theorem EulerColumns.level_of_block_miss (tour : EulerColumns root parent length)
    (tree : ValidDepthTree root parent depth) (lo hi : Fin length) (ordered : lo.val ≤ hi.val)
    (level : Nat) (levelFits : level ≤ depth (tour.vertex hi))
    (miss : ∀ i, lo.val ≤ i.val → i.val ≤ hi.val → depth (tour.vertex i) ≠ level) :
    level < depth (tour.vertex lo) ∧ ∀ a,
      IsForestAncestor parent a (tour.vertex lo) → depth a = level →
      IsForestAncestor parent a (tour.vertex hi) := by
  have above := tour.depth_floor tree lo hi level levelFits (fun i lower upper =>
    miss i (Nat.le_of_lt lower) upper)
  have lower := above lo (Nat.le_refl _) ordered
  have away := miss lo (Nat.le_refl _) ordered
  refine ⟨by omega, ?_⟩
  intro a atLo atLevel
  let data := tour.buildMinima tree
  let p := data.query lo hi ordered
  have minimum := data.query_exact lo hi ordered
  obtain ⟨minLo, minHi, _⟩ := tour.minimum_lca tree ordered minimum
  have floor := above p minimum.1 (by have := minimum.2.1; omega)
  have below : depth a ≤ depth (tour.vertex p) := by rw [atLevel]; exact floor
  exact (ancestor_of_common_depth_le tree atLo minLo below).trans minHi

/-- A fixed position at the beginning of each block is the only
    starting point needed by the nonlocal level-ancestor reader. -/
def BlockPartition.firstPosition {blocks : Nat} (P : BlockPartition length blocks)
    (b : Fin blocks) : Fin length :=
  ⟨P.start b, Nat.lt_of_lt_of_le (P.nonempty b) (P.fits b)⟩

/-- The local table returns the last hit in the prefix of a block or
    reports that there is none. The boundary table then reads one ancestor
    of the block's first Euler vertex. -/
structure LevelBlockLookups {blocks : Nat} (P : BlockPartition length blocks)
    (tour : EulerColumns root parent length) (depth : Fin N → Nat) where
  last : Fin length → Nat → Option (Fin length)
  hit : ∀ i h j, last i h = some j →
    P.start (P.owner i) ≤ j.val ∧ j.val ≤ i.val ∧ depth (tour.vertex j) = h ∧
      ∀ p, j.val < p.val → p.val ≤ i.val → depth (tour.vertex p) ≠ h
  miss : ∀ i h, last i h = none →
    ∀ p, P.start (P.owner i) ≤ p.val → p.val ≤ i.val → depth (tour.vertex p) ≠ h
  boundary : Fin blocks → Nat → Fin N
  boundary_exact : ∀ b h, h ≤ depth (tour.vertex (P.firstPosition b)) →
    IsForestAncestor parent (boundary b h) (tour.vertex (P.firstPosition b)) ∧
      depth (boundary b h) = h

/-- Probe the local table once and use at most one boundary lookup. -/
def LevelBlockLookups.levelRead {blocks : Nat} {P : BlockPartition length blocks}
    {tour : EulerColumns root parent length} (T : LevelBlockLookups P tour depth)
    (x : Fin N) (h : Nat) : Fin N :=
  let i := tour.first x
  match T.last i h with
  | some j => tour.vertex j
  | none => T.boundary (P.owner i) h

theorem LevelBlockLookups.levelRead_exact {blocks : Nat} {P : BlockPartition length blocks}
    {tour : EulerColumns root parent length} (T : LevelBlockLookups P tour depth)
    (tree : ValidDepthTree root parent depth) (x : Fin N) (h : Nat) (fits : h ≤ depth x) :
    IsForestAncestor parent (T.levelRead x h) x ∧ depth (T.levelRead x h) = h := by
  let i := tour.first x
  have atX : tour.vertex i = x := tour.first_at x
  have hFits : h ≤ depth (tour.vertex i) := by rw [atX]; exact fits
  unfold levelRead
  change (IsForestAncestor parent (match T.last i h with
    | some j => tour.vertex j
    | none => T.boundary (P.owner i) h) x) ∧ depth (match T.last i h with
    | some j => tour.vertex j
    | none => T.boundary (P.owner i) h) = h
  cases found : T.last i h with
  | some j =>
    obtain ⟨_, ordered, hit, last⟩ := T.hit i h j found
    have anc := tour.level_of_last_hit tree j i ordered h hFits hit last
    exact ⟨atX ▸ anc, hit⟩
  | none =>
    let b := P.owner i
    let p := P.firstPosition b
    have order : p.val ≤ i.val := (P.contains i).1
    obtain ⟨lower, carries⟩ := tour.level_of_block_miss tree p i order h hFits (T.miss i h found)
    obtain ⟨anc, level⟩ := T.boundary_exact b h (Nat.le_of_lt lower)
    exact ⟨atX ▸ carries _ anc level, level⟩

/-- Binary jumps are needed only at block starts. A ladder can read
    upward by at least the distance to any descendant of its anchor,
    provided the requested level is nonnegative. -/
structure SampledLadders {samples : Nat} (sample : Fin samples → Fin N)
    (parent : Fin N → Fin N) (depth : Fin N → Nat) where
  jump : Fin samples → Nat → Fin N
  jump_exact : ∀ i k, 2 ^ k ≤ depth (sample i) →
    IsForestAncestor parent (jump i k) (sample i) ∧ depth (jump i k) + 2 ^ k = depth (sample i)
  ladder : Fin N → Nat → Fin N
  ladder_exact : ∀ {anchor witness}, IsForestAncestor parent anchor witness →
    ∀ h, h ≤ depth anchor → depth anchor - h ≤ depth witness - depth anchor →
      IsForestAncestor parent (ladder anchor h) anchor ∧ depth (ladder anchor h) = h

/-- One power-of-two jump leaves a residual ascent shorter than the
    distance just traversed. The destination ladder covers that ascent. -/
def SampledLadders.levelRead {samples : Nat} {sample : Fin samples → Fin N}
    (T : SampledLadders sample parent depth) (i : Fin samples) (h : Nat) : Fin N :=
  let distance := depth (sample i) - h
  if distance = 0 then sample i else T.ladder (T.jump i distance.log2) h

theorem SampledLadders.levelRead_exact {samples : Nat} {sample : Fin samples → Fin N}
    (T : SampledLadders sample parent depth) (i : Fin samples) (h : Nat)
    (fits : h ≤ depth (sample i)) :
    IsForestAncestor parent (T.levelRead i h) (sample i) ∧ depth (T.levelRead i h) = h := by
  let distance := depth (sample i) - h
  unfold levelRead
  change IsForestAncestor parent (if distance = 0 then sample i else T.ladder (T.jump i distance.log2) h)
    (sample i) ∧ depth (if distance = 0 then sample i else T.ladder (T.jump i distance.log2) h) = h
  by_cases zero : distance = 0
  · rw [ite_eq_left zero]
    exact ⟨.refl, by dsimp only [distance] at zero; omega⟩
  · rw [ite_eq_right zero]
    have enough := Nat.log2_self_le zero
    have limit : distance < 2 ^ (distance.log2 + 1) :=
      (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
    rw [Nat.pow_succ] at limit
    obtain ⟨jump, jumpsDepth⟩ := T.jump_exact i distance.log2
      (Nat.le_trans enough (Nat.sub_le _ _))
    have distanceEq : distance = depth (sample i) - h := rfl
    obtain ⟨higher, read⟩ := T.ladder_exact jump h (by omega) (by omega)
    exact ⟨higher.trans jump, read⟩

/-- One logarithmic jump row per block fits in a linear number of
    cells at the same canonical width as the Euler range tables. -/
theorem boundaryJumpCells_le (n : Nat) :
    blockCount n (blockWidth n) * OracleContract.L n ≤ 9 * (n + 1) := by
  apply Nat.le_trans _ (blockSparseTable_words n)
  apply Nat.mul_le_mul_right
  unfold blockCount
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1

end PaperB.StaticLookup
