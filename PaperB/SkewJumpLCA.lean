module

public import PaperB.JumpLCA

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! Synchronized skew jumps for lowest common ancestor queries in a growing
forest. The existing depth-seek traversal supplies the move bound. -/

namespace PaperB.SkewJumpLCA

/-- Nodes at the same depth have the same skew-block decomposition. -/
theorem exponents_eq_at_depth {F : JumpForest} {exps : Nat → List Nat}
    (inv : ForestInvariant F exps) {u v : Nat}
    (hu : u < F.size) (hv : v < F.size) (hd : F.depthOf u = F.depthOf v) :
    exps u = exps v := by
  have aux : ∀ d u v, u < F.size → v < F.size →
      F.depthOf u = d → F.depthOf v = d → exps u = exps v := by
    intro d
    induction d with
    | zero =>
      intro x y hx hy hxd hyd
      rw [(inv.depth_eq_zero_iff hx).mp hxd, (inv.depth_eq_zero_iff hy).mp hyd]
    | succ d ih =>
      intro x y hx hy hxd hyd
      have hxpos : 0 < x := by
        apply Nat.pos_of_ne_zero
        intro hx0
        rw [hx0, inv.root_depth] at hxd
        omega
      have hypos : 0 < y := by
        apply Nat.pos_of_ne_zero
        intro hy0
        rw [hy0, inv.root_depth] at hyd
        omega
      have xs := inv.nodes x hx
      have ys := inv.nodes y hy
      rw [xs.pos_exps_eq hxpos, ys.pos_exps_eq hypos]
      apply congrArg skewPush
      exact ih _ _ xs.parent_lt_size ys.parent_lt_size
        (by have := xs.pos_depth hxpos; omega)
        (by have := ys.pos_depth hypos; omega)
  exact aux _ u v hu hv rfl hd.symm

/-- Equal-depth jumps land at the same depth, even on distinct branches. -/
theorem jump_depth_eq {F : JumpForest} (valid : ValidJumpForest F) {u v : Nat}
    (hu : u < F.size) (hv : v < F.size) (hd : F.depthOf u = F.depthOf v) :
    F.depthOf (F.jumpOf u) = F.depthOf (F.jumpOf v) := by
  obtain ⟨exps, inv⟩ := valid.exists_forestInvariant
  have same := exponents_eq_at_depth inv hu hv hd
  have us := inv.nodes u hu
  have vs := inv.nodes v hv
  cases hks : exps u with
  | nil =>
    have hu0 : F.depthOf u = 0 := by rw [us.depth_eq_blockSum, hks]; rfl
    rw [(inv.depth_eq_zero_iff hu).mp hu0,
      (inv.depth_eq_zero_iff hv).mp (hd.symm.trans hu0)]
  | cons k rest =>
    rw [(inv.nodes _ us.jump_lt_size).depth_eq_blockSum,
      (inv.nodes _ vs.jump_lt_size).depth_eq_blockSum,
      us.jump_exps k rest hks, vs.jump_exps k rest (same.symm.trans hks)]

/-- The climb compares jump IDs and moves both cursors in one iteration. Its
second output counts the iterations that advance the cursors. -/
def climb (F : JumpForest) : Nat → Nat → Nat → Nat × Nat
  | 0, u, _ => (u, 0)
  | fuel + 1, u, v =>
      if u = v then (u, 0)
      else
        let j := F.jumpOf u
        let k := F.jumpOf v
        let (u', v') := if j = k then (F.parentOf u, F.parentOf v) else (j, k)
        let answer := climb F fuel u' v'
        (answer.1, answer.2 + 1)

private theorem path_getter {F : JumpForest} (valid : ValidJumpForest F)
    {p u depth : Nat} (hu : u < F.size) (hp : p < F.size)
    (hpu : IsAncestor F p u) (hd : depth ≤ F.depthOf p) :
    F.ancestorAtDepth p depth = F.ancestorAtDepth u depth := by
  obtain ⟨k, hk⟩ := hpu
  have hle : F.depthOf p ≤ F.depthOf u := by
    rw [← hk, valid.depth_iterParent hu]
    exact Nat.sub_le _ _
  obtain ⟨_, hAnc, hDepth⟩ := valid.ancestorAtDepth_spec hp hd
  exact (valid.ancestorAtDepth_unique hu (Nat.le_trans hd hle)).mp
    ⟨hAnc.trans ⟨k, hk⟩, hDepth⟩

/-- Below the common ancestor, the two cursor updates simulate the ordinary
depth traversal to one level below it. At that level one parent step finishes. -/
theorem climb_spec {F : JumpForest} (valid : ValidJumpForest F)
    (d fuel u v : Nat) (hu : u < F.size) (hv : v < F.size)
    (hd : F.depthOf u = F.depthOf v) (hmin : d ≤ F.depthOf u)
    (hbudget : F.depthOf u - d ≤ fuel)
    (agree : ∀ t, t ≤ F.depthOf u →
      (F.ancestorAtDepth u t = F.ancestorAtDepth v t ↔ t ≤ d)) :
    (climb F fuel u v).1 = F.ancestorAtDepth u d ∧
      (climb F fuel u v).2 ≤ (F.traceMoves u (d + 1)).length + 1 := by
  induction fuel generalizing u v with
  | zero =>
    rw [climb, ancestorAtDepth_of_ge F (by omega : F.depthOf u ≤ d)]
    exact ⟨rfl, Nat.zero_le _⟩
  | succ fuel ih =>
    by_cases heq : F.depthOf u = d
    · have same := (agree d hmin).mpr (Nat.le_refl _)
      rw [ancestorAtDepth_of_ge F (by omega : F.depthOf u ≤ d),
        ancestorAtDepth_of_ge F (by omega : F.depthOf v ≤ d)] at same
      rw [climb, ite_eq_left same, ancestorAtDepth_of_ge F (by omega : F.depthOf u ≤ d)]
      exact ⟨rfl, Nat.zero_le _⟩
    · have hne : u ≠ v := by
        intro same
        have h := (agree (F.depthOf u) (Nat.le_refl _)).mp (by rw [same])
        omega
      obtain ⟨_, inv⟩ := valid.exists_forestInvariant
      have upos : 0 < u := by
        apply Nat.pos_of_ne_zero
        intro eqZero
        rw [eqZero, inv.root_depth] at heq hmin
        omega
      have vpos : 0 < v := by
        apply Nat.pos_of_ne_zero
        intro eqZero
        rw [eqZero, inv.root_depth] at hd
        omega
      have hjd := jump_depth_eq valid hu hv hd
      have hjle := inv.depth_jump_lt upos hu
      have hJ : F.jumpOf u = F.jumpOf v ↔ F.depthOf (F.jumpOf u) ≤ d := by
        have hju := (valid.ancestorAtDepth_unique hu (Nat.le_of_lt hjle)).mp
          ⟨valid.jumpOf_isAncestor hu, rfl⟩
        have hjv := (valid.ancestorAtDepth_unique hv (by omega :
            F.depthOf (F.jumpOf u) ≤ F.depthOf v)).mp
          ⟨valid.jumpOf_isAncestor hv, hjd.symm⟩
        exact (Iff.intro (fun e => hju.symm.trans (e.trans hjv))
          (fun e => hju.trans (e.trans hjv.symm))).trans (agree _ (Nat.le_of_lt hjle))
      by_cases last : F.depthOf u = d + 1
      · have upd := (inv.nodes u hu).pos_depth upos
        have vpd := (inv.nodes v hv).pos_depth vpos
        have p := (valid.ancestorAtDepth_unique hu hmin).mp
          ⟨IsAncestor.parent F u, by omega⟩
        have q := (valid.ancestorAtDepth_unique hv (by omega : d ≤ F.depthOf v)).mp
          ⟨IsAncestor.parent F v, by omega⟩
        have same : F.parentOf u = F.parentOf v := by
          rw [p, q]
          exact (agree d hmin).mpr (Nat.le_refl _)
        have here : climb F fuel (F.parentOf u) (F.parentOf v) = (F.parentOf u, 0) := by
          rw [← same]
          cases fuel <;> simp [climb]
        simp only [climb, ite_eq_right hne, ite_eq_left (hJ.mpr (by omega)), here]
        exact ⟨p, by omega⟩
      · let stepU := F.stepToDepth u (d + 1)
        let stepV := F.stepToDepth v (d + 1)
        have hok : d + 1 < F.depthOf u := by omega
        have hokV : d + 1 < F.depthOf v := by omega
        have huu := valid.stepToDepth_lt_size hu (d + 1)
        have hvv := valid.stepToDepth_lt_size hv (d + 1)
        have hlow := valid.depth_stepToDepth_ge hu hok
        have hlowV := valid.depth_stepToDepth_ge hv hokV
        have hlt := valid.depth_stepToDepth_lt hu hok
        have sameDepth : F.depthOf stepU = F.depthOf stepV := by
          by_cases j : F.depthOf (F.jumpOf u) ≤ d
          · simpa only [stepU, stepV, JumpForest.stepToDepth, ite_eq_right (by omega :
                ¬ d + 1 ≤ F.depthOf (F.jumpOf u)), ite_eq_right (by omega :
                ¬ d + 1 ≤ F.depthOf (F.jumpOf v))] using
              (show F.depthOf (F.parentOf u) = F.depthOf (F.parentOf v) by
                have := (inv.nodes u hu).pos_depth upos
                have := (inv.nodes v hv).pos_depth vpos
                omega)
          · simpa only [stepU, stepV, JumpForest.stepToDepth, ite_eq_left (by omega :
                d + 1 ≤ F.depthOf (F.jumpOf u)), ite_eq_left (by omega :
                d + 1 ≤ F.depthOf (F.jumpOf v))] using hjd
        have agreeU (t : Nat) (ht : t ≤ F.depthOf stepU) :
            F.ancestorAtDepth stepU t = F.ancestorAtDepth u t :=
          path_getter valid hu huu (valid.stepToDepth_isAncestor hu _) ht
        have agreeV (t : Nat) (ht : t ≤ F.depthOf stepV) :
            F.ancestorAtDepth stepV t = F.ancestorAtDepth v t :=
          path_getter valid hv hvv (valid.stepToDepth_isAncestor hv _) ht
        have next := ih stepU stepV huu hvv sameDepth (by dsimp [stepU]; omega)
          (by dsimp [stepU]; omega) (by
            intro t ht
            rw [agreeU t ht, agreeV t (by omega)]
            exact agree t (by dsimp [stepU] at ht; omega))
        have nextEq : climb F (fuel + 1) u v =
            ((climb F fuel stepU stepV).1, (climb F fuel stepU stepV).2 + 1) := by
          by_cases j : F.depthOf (F.jumpOf u) ≤ d
          · simp only [climb, ite_eq_right hne, ite_eq_left (hJ.mpr j), stepU, stepV,
              JumpForest.stepToDepth, ite_eq_right (by omega : ¬ d + 1 ≤ F.depthOf (F.jumpOf u)),
              ite_eq_right (by omega : ¬ d + 1 ≤ F.depthOf (F.jumpOf v))]
          · simp only [climb, ite_eq_right hne, ite_eq_right (mt hJ.mp j), stepU, stepV,
              JumpForest.stepToDepth, ite_eq_left (by omega : d + 1 ≤ F.depthOf (F.jumpOf u)),
              ite_eq_left (by omega : d + 1 ≤ F.depthOf (F.jumpOf v))]
        rw [nextEq, valid.traceMoves_of_lt hu hok]
        exact ⟨next.1.trans (agreeU d (by dsimp [stepU]; omega)), by
          simp only [List.length_cons]
          exact Nat.add_le_add_right next.2 1⟩

/-- Equalize the cursor depths and then run the synchronized climb. The
counter records the synchronized moves. The two initial seeks are charged
separately in `query_spec`. -/
def query (F : JumpForest) (u v : Nat) : Nat × Nat :=
  let level := JumpForestCommonAncestor.sharedDepth F u v
  climb F level (F.ancestorAtDepth u level) (F.ancestorAtDepth v level)

/-- Refinement of the existing semantic LCA and a uniform move count for
the two alignment seeks and the synchronized climb together. -/
theorem query_spec {F : JumpForest} (valid : ValidJumpForest F)
    {u v n L : Nat} (hu : u < F.size) (hv : v < F.size)
    (nodes : F.numInserted ≤ n) (words : n + 2 ≤ 2 ^ L) :
    let level := JumpForestCommonAncestor.sharedDepth F u v
    (query F u v).1 = (JumpForestCommonAncestor.query F u v).1 ∧
      (F.traceMoves u level).length + (F.traceMoves v level).length +
        (query F u v).2 ≤ 9 * L + 1 := by
  let level := JumpForestCommonAncestor.sharedDepth F u v
  let d := JumpForestCommonAncestor.cut F u v
  have left : level ≤ F.depthOf u := Nat.min_le_left _ _
  have right : level ≤ F.depthOf v := Nat.min_le_right _ _
  obtain ⟨ua, up, ud⟩ := valid.ancestorAtDepth_spec hu left
  obtain ⟨va, vp, vd⟩ := valid.ancestorAtDepth_spec hv right
  obtain ⟨bound, _, spec⟩ := JumpForestCommonAncestor.cut_spec valid hu hv
  have hd : d ≤ level := bound
  have align := climb_spec valid d level _ _ ua va (ud.trans vd.symm)
    (by rw [ud]; exact hd) (by rw [ud]; exact Nat.sub_le _ _)
    (by
      intro t ht
      rw [ud] at ht
      rw [path_getter valid hu ua up (ud.symm ▸ ht),
        path_getter valid hv va vp (vd.symm ▸ ht)]
      exact spec t ht)
  have moveU := traceMoves_length_le_of_bound valid hu nodes words level
  have moveV := traceMoves_length_le_of_bound valid hv nodes words level
  have movePair := traceMoves_length_le_of_bound valid ua nodes words (d + 1)
  change (climb F level (F.ancestorAtDepth u level) (F.ancestorAtDepth v level)).1 =
      (JumpForestCommonAncestor.query F u v).1 ∧
    (F.traceMoves u level).length + (F.traceMoves v level).length +
      (climb F level (F.ancestorAtDepth u level) (F.ancestorAtDepth v level)).2 ≤ 9 * L + 1
  rw [JumpForestCommonAncestor.query_vertex]
  exact ⟨align.1.trans (path_getter valid hu ua up (ud.symm ▸ hd)), by
    have h := align.2
    omega⟩

/-- Equalizing the inputs' depths preserves their canonical common ancestor. -/
theorem query_aligned {F : JumpForest} (valid : ValidJumpForest F)
    {u v : Nat} (hu : u < F.size) (hv : v < F.size) :
    let level := JumpForestCommonAncestor.sharedDepth F u v
    (JumpForestCommonAncestor.query F (F.ancestorAtDepth u level)
      (F.ancestorAtDepth v level)).1 = (JumpForestCommonAncestor.query F u v).1 := by
  let level := JumpForestCommonAncestor.sharedDepth F u v
  let a := F.ancestorAtDepth u level
  let b := F.ancestorAtDepth v level
  have left : level ≤ F.depthOf u := Nat.min_le_left _ _
  have right : level ≤ F.depthOf v := Nat.min_le_right _ _
  obtain ⟨ha, au, ad⟩ := valid.ancestorAtDepth_spec hu left
  obtain ⟨hb, bv, bd⟩ := valid.ancestorAtDepth_spec hv right
  change a < F.size at ha
  change b < F.size at hb
  change IsAncestor F a u at au
  change IsAncestor F b v at bv
  change F.depthOf a = level at ad
  change F.depthOf b = level at bd
  have alignedDepth : JumpForestCommonAncestor.sharedDepth F a b = level := by
    change min (F.depthOf a) (F.depthOf b) = level
    rw [ad, bd, Nat.min_self]
  have samePaths (d : Nat) (hd : d ≤ level) :
      (F.ancestorAtDepth a d = F.ancestorAtDepth b d) ↔
        (F.ancestorAtDepth u d = F.ancestorAtDepth v d) := by
    rw [path_getter valid hu ha au (ad.symm ▸ hd),
      path_getter valid hv hb bv (bd.symm ▸ hd)]
  obtain ⟨origBound, origEq, origSpec⟩ := JumpForestCommonAncestor.cut_spec valid hu hv
  obtain ⟨newBound, newEq, newSpec⟩ := JumpForestCommonAncestor.cut_spec valid
    (show a < F.size from ha) (show b < F.size from hb)
  have cuts : JumpForestCommonAncestor.cut F a b = JumpForestCommonAncestor.cut F u v := by
    apply Nat.le_antisymm
    · have h : JumpForestCommonAncestor.cut F a b ≤ level := alignedDepth ▸ newBound
      exact (origSpec _ h).mp ((samePaths _ h).mp newEq)
    · exact (newSpec _ (alignedDepth.symm ▸ origBound)).mp ((samePaths _ origBound).mpr origEq)
  change (JumpForestCommonAncestor.query F a b).1 = (JumpForestCommonAncestor.query F u v).1
  simp only [JumpForestCommonAncestor.query_vertex, cuts]
  exact path_getter valid hu ha au (by rw [ad]; exact origBound)

end PaperB.SkewJumpLCA
