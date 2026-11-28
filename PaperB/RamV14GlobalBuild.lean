module

public import PaperB.RamV14Contract
public import PaperB.RamV14QueryDispatch
public import PaperB.RamV14GlobalRedirect
public import PaperB.RamV14GlobalPack
public import PaperB.RamReducibleFilter
public import PaperB.RamDagReachKahn
public import PaperB.RamGlobalStaticTree
public import PaperB.RamPrefixAndForestLoop
public import PaperB.RamQuotientEmitter
public import PaperB.RamFamilyForestLoop
public import PaperB.RamSealedIndexShift
public import PaperB.RamSealedOracleObservation
public import PaperB.RamDataSliceAdapter
public import PaperB.RamWorkerHaltPC

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-!
# Global Builder Shell & `OracleContractV14` Theorem (`M2a`)

Assembles the full 16-register Paper B v1.4 Release 1 preprocessing ROM (`v14BuildCode`)
parameterized by an arbitrary `owner : OwnerCodeFactory` and `ol : OwnerLoopContract owner`:
- Stage 1a: `reducibleDfsAndFilterProgram` (DFS reachability + cycle-arc filtering)
- Stage 1b: `copyFiltAndClearCode` (stage filtered graph at `filtBaseV14`, clear prefix arena)
- Stage 2a: `stride3Code` (`dagReachKahnProgram` on filtered graph)
- Stage 2b: `prepDenseInCode` (dense incoming CSR -> `denseInBase`, pointers in slots `0, 1, gtPtrSlotV14`)
- Stage 3: `liftProgram` (`globalStaticTreePhase` on `denseInBase -> gtArenaBaseV14`)
- Stage 3b: `stage3bCode` (copy 11 packed dominator columns `gtArena -> treeBase`, set `r5 = Q, r6 = treeBase`)
- Stage 4a/4b/4c: `stride3Code` (`adapter1Code`, `quotientEmitProgram`) + `adapter2Code`
- Stage 5: `modeFamilyForestLoopProgram` (`.cutoff` sweep)
- Stage 6a: `packFixedHeaderCode` (pack 24-word header + dense/orig maps + selfSlot + ownerCount + gtSlice + zeroed dir)
- Stage 6b: `ol.ownerCode` (large-owner retention loop)
- Stage 6c: `shiftDirAndTotalCode` + `shiftToZeroPhase` (shift directory pointers, write `hdrTotalWords`, shift `[sb..)` to `[0..)`)

Proves `validGlobalQueryIndex_of_sealed` (`ValidGlobalQueryIndexV14 owner g r I`) and
`oracleContractV14_of_owner` (`OracleContractV14 (fixedInterfaceV14 (v14BuildCode owner ol) (v14QueryCode owner))`).
-/

namespace PaperB.RamV14GlobalBuild

open PaperB
open PaperB.Machine (Word)
open PaperB.WordOps (add add_no_wrap)
open PaperB.OracleContract (L WordIndex wordBits one_le_L)
open PaperB.OracleContractV14
open PaperB.OracleSealedIndexLayout (hdrTotalWords)
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamDagReach
open PaperB.RamDomBuild (DenseIncomingSpec denseDigraph)
open PaperB.RamReducibleDFS (reducibleWorkCap)
open PaperB.RamReducibleFilter
open PaperB.RamBuildPrefix (prefixQuarter prefixTreeBase prefixDenseInBase)
open PaperB.LabelledQuotient (ValidDepthTree)
open PaperB.StaticLookup
open PaperB.StaticLookup.RamGlobalStaticTree
open PaperB.RamQuotientEmitter
open PaperB.RamStaticReaderBridge
open PaperB.RamPrefixAndForestLoop
open PaperB.RamFamilyForestLoop (countingSortedArcs countingSortedArcs_length modeFamilyForestLoopProgram)
open PaperB.RamForestProgram.RawBuild (rawInputCap rawWorkCap)
open PaperB.RamSealedOracleAssembly
open PaperB.RamSealedPacker
open PaperB.RamSealedOracleObservation
open PaperB.RamDataSliceAdapter
open PaperB.RamV14QueryDispatch
open PaperB.RamV14GlobalRedirect
open PaperB.RamV14GlobalPack

private theorem word_mem_eq_of_map_val {bits : Nat} {xs : Array (Word bits)} {idx v : Nat}
    (h : (xs[idx]?).map Fin.val = some v) : ∃ w : Word bits, xs[idx]? = some w ∧ w.val = v := by
  cases hg : xs[idx]? with
  | none => simp [hg] at h
  | some w => simp only [hg, Option.map_some, Option.some.injEq] at h; exact ⟨w, rfl, h⟩

/-! ## Section 1: Stage 3b (`11 * Q` Dominator Columns Copy & `r5/r6` Setup) -/

section Stage3b

private def stage3bSetupCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.imm rZero ⟨0, Nat.lt_of_lt_of_le (by decide) h32⟩,
    .imm rOne ⟨1, Nat.lt_of_lt_of_le (by decide) h32⟩,
    .loadData r5 rZero,
    .loadData r5 r5,
    .loadData r6 rOne,
    .imm r10 ⟨gtPtrSlotV14 n m, hGtSlotLt⟩,
    .loadData r10 r10,
    .mov r11 r6,
    .add r12 r5 r5,
    .add r13 r5 r12,
    .add r12 r12 r12,
    .add r12 r12 r12,
    .add r12 r12 r13,
    .halt]

private theorem stage3bSetupCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits) :
    (stage3bSetupCode (hi := hi) (hw := hw) n m h32 hGtSlotLt).size = 14 := rfl

private theorem stage3bSetup_arith {Q bits : Nat} (h11Q : 11 * Q < 2 ^ bits) :
    Q + Q < 2 ^ bits ∧ Q + 2 * Q < 2 ^ bits ∧ 2 * Q + 2 * Q < 2 ^ bits ∧
    4 * Q + 4 * Q < 2 ^ bits ∧ 8 * Q + 3 * Q < 2 ^ bits := by
  omega

private theorem run_stage3bSetup {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {denseInBase Q treeBase gtArena : Nat}
    (hDInLt : denseInBase < 2 ^ bits) (h11Q : 11 * Q < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (h0 : s.data[0]? = some ⟨denseInBase, hDInLt⟩)
    (hQAt : (s.data[denseInBase]?).map Fin.val = some Q)
    (hTreeAt : (s.data[1]?).map Fin.val = some treeBase)
    (hGtAt : (s.data[gtPtrSlotV14 n m]?).map Fin.val = some gtArena) :
    let code := stage3bSetupCode (hi := hi) (hw := hw) n m h32 hGtSlotLt
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      t.pc = 13 ∧ t.data = s.data ∧
      (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧
      (reg t r5).val = Q ∧ (reg t r6).val = treeBase ∧
      (reg t r10).val = gtArena ∧ (reg t r11).val = treeBase ∧ (reg t r12).val = 11 * Q := by
  intro code
  have hSz : code.size = 14 := rfl
  have ⟨h2Q, h3Q, h4Q, h8Q, h11Q'⟩ := stage3bSetup_arith h11Q
  obtain ⟨wQ, hwQ, hwQv⟩ := word_mem_eq_of_map_val hQAt
  obtain ⟨wT, hwT, hwTv⟩ := word_mem_eq_of_map_val hTreeAt
  obtain ⟨wG, hwG, hwGv⟩ := word_mem_eq_of_map_val hGtAt
  let s0 := Phase.initial s
  have d0Eq : s0.data = s.data := rfl
  obtain ⟨s1, hs1, pc1, r1_0, k1, d1⟩ := step16_imm code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  obtain ⟨s2, hs2, pc2, r2_1, k2, d2⟩ := step16_imm code input pc1 rfl (by rw [hSz]; decide)
  have v2_0 : (reg s2 rZero).val = 0 := by rw [k2 rZero (by decide), r1_0]
  have d2Eq : s2.data = s.data := by rw [d2, d1, d0Eq]
  obtain ⟨s3, hs3, pc3, r3_5, k3, d3⟩ :=
    step16_loadData code input pc2 rfl (by rw [d2Eq, v2_0]; exact h0) (by rw [hSz]; decide)
  have v3_5 : (reg s3 r5).val = denseInBase := by rw [r3_5]
  have d3Eq : s3.data = s.data := by rw [d3, d2Eq]
  obtain ⟨s4, hs4, pc4, r4_5, k4, d4⟩ :=
    step16_loadData code input pc3 rfl (by rw [d3Eq, v3_5]; exact hwQ) (by rw [hSz]; decide)
  have v4_5 : (reg s4 r5).val = Q := by rw [r4_5, hwQv]
  have v4_1 : (reg s4 rOne).val = 1 := by
    rw [k4 rOne (by decide), k3 rOne (by decide), r2_1]
  have d4Eq : s4.data = s.data := by rw [d4, d3Eq]
  obtain ⟨s5, hs5, pc5, r5_6, k5, d5⟩ :=
    step16_loadData code input pc4 rfl (by rw [d4Eq, v4_1]; exact hwT) (by rw [hSz]; decide)
  have v5_6 : (reg s5 r6).val = treeBase := by rw [r5_6, hwTv]
  obtain ⟨s6, hs6, pc6, r6_10, k6, d6⟩ := step16_imm code input pc5 rfl (by rw [hSz]; decide)
  have v6_10 : (reg s6 r10).val = gtPtrSlotV14 n m := by rw [r6_10]
  have d6Eq : s6.data = s.data := by rw [d6, d5, d4Eq]
  obtain ⟨s7, hs7, pc7, r7_10, k7, d7⟩ :=
    step16_loadData code input pc6 rfl (by rw [d6Eq, v6_10]; exact hwG) (by rw [hSz]; decide)
  have v7_10 : (reg s7 r10).val = gtArena := by rw [r7_10, hwGv]
  have v7_6 : reg s7 r6 = reg s5 r6 := by rw [k7 r6 (by decide), k6 r6 (by decide)]
  obtain ⟨s8, hs8, pc8, r8_11, k8, d8⟩ := step16_mov code input pc7 rfl (by rw [hSz]; decide)
  have v8_11 : (reg s8 r11).val = treeBase := by rw [r8_11, v7_6, v5_6]
  have v8_5 : (reg s8 r5).val = Q := by
    rw [k8 r5 (by decide), k7 r5 (by decide), k6 r5 (by decide), k5 r5 (by decide), v4_5]
  obtain ⟨s9, hs9, pc9, r9_12, k9, d9⟩ := step16_add code input pc8 rfl (by rw [hSz]; decide)
  have v9_12 : (reg s9 r12).val = 2 * Q := by
    rw [r9_12, add_no_wrap _ _ (by rw [v8_5]; exact h2Q), v8_5]; omega
  have v9_5 : (reg s9 r5).val = Q := by rw [k9 r5 (by decide), v8_5]
  obtain ⟨s10, hs10, pc10, r10_13, k10, d10⟩ := step16_add code input pc9 rfl (by rw [hSz]; decide)
  have v10_13 : (reg s10 r13).val = 3 * Q := by
    rw [r10_13, add_no_wrap _ _ (by rw [v9_5, v9_12]; exact h3Q), v9_5, v9_12]; omega
  have v10_12 : (reg s10 r12).val = 2 * Q := by rw [k10 r12 (by decide), v9_12]
  obtain ⟨s11, hs11, pc11, r11_12, k11, d11⟩ := step16_add code input pc10 rfl (by rw [hSz]; decide)
  have v11_12 : (reg s11 r12).val = 4 * Q := by
    rw [r11_12, add_no_wrap _ _ (by rw [v10_12]; exact h4Q), v10_12]; omega
  obtain ⟨s12, hs12, pc12, r12_12, k12, d12⟩ := step16_add code input pc11 rfl (by rw [hSz]; decide)
  have v12_12 : (reg s12 r12).val = 8 * Q := by
    rw [r12_12, add_no_wrap _ _ (by rw [v11_12]; exact h8Q), v11_12]; omega
  have v12_13 : (reg s12 r13).val = 3 * Q := by
    rw [k12 r13 (by decide), k11 r13 (by decide), v10_13]
  obtain ⟨s13, hs13, pc13, r13_12, k13, d13⟩ := step16_add code input pc12 rfl (by rw [hSz]; decide)
  have v13_12 : (reg s13 r12).val = 11 * Q := by
    rw [r13_12, add_no_wrap _ _ (by rw [v12_12, v12_13]; exact h11Q'), v12_12, v12_13]; omega
  have hSteps : Steps code input 13 s0 s13 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.zero s13)))))))))))))
  have k8_13 : ∀ q : Fin 16, q.val < 12 → reg s13 q = reg s8 q := fun q hq => by
    have hn12 : q ≠ r12 := by intro e; subst e; exact absurd hq (by decide)
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    rw [k13 q hn12, k12 q hn12, k11 q hn12, k10 q hn13, k9 q hn12]
  have v8_0 : (reg s8 rZero).val = 0 := by
    rw [k8 rZero (by decide), k7 rZero (by decide), k6 rZero (by decide), k5 rZero (by decide),
      k4 rZero (by decide), k3 rZero (by decide), v2_0]
  have v8_1 : (reg s8 rOne).val = 1 := by
    rw [k8 rOne (by decide), k7 rOne (by decide), k6 rOne (by decide), k5 rOne (by decide), v4_1]
  have v8_6 : (reg s8 r6).val = treeBase := by
    rw [k8 r6 (by decide), v7_6, v5_6]
  have v8_10 : (reg s8 r10).val = gtArena := by
    rw [k8 r10 (by decide), v7_10]
  refine ⟨s13, hSteps.halts (step_halt_at (by rw [pc13]; rfl)), pc13,
    by rw [d13, d12, d11, d10, d9, d8, d7, d6Eq],
    by rw [k8_13 rZero (by decide)]; exact v8_0,
    by rw [k8_13 rOne (by decide)]; exact v8_1,
    by rw [k8_13 r5 (by decide)]; exact v8_5,
    by rw [k8_13 r6 (by decide)]; exact v8_6,
    by rw [k8_13 r10 (by decide)]; exact v8_10,
    by rw [k8_13 r11 (by decide)]; exact v8_11,
    v13_12⟩

def stage3bCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  joinHalt (stage3bSetupCode (hi := hi) (hw := hw) n m h32 hGtSlotLt) (copyRangeCode r10 r11 r12)
    (by rw [stage3bSetupCode_size]; decide)

theorem stage3bCode_pos {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits) :
    0 < (stage3bCode (hi := hi) (hw := hw) n m h32 hGtSlotLt).size :=
  joinHalt_pos _ _ (by rw [stage3bSetupCode_size]; decide) (by rw [copyRangeCode_size]; decide)

theorem stage3bCode_halt {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits) :
    (stage3bCode (hi := hi) (hw := hw) n m h32 hGtSlotLt)[
      (stage3bCode (hi := hi) (hw := hw) n m h32 hGtSlotLt).size - 1]? = some .halt :=
  joinHalt_last _ _ (by rw [stage3bSetupCode_size]; decide) (by rw [copyRangeCode_size]; decide) rfl

private theorem run_stage3b {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {denseInBase Q treeBase gtArena : Nat}
    (hDInLt : denseInBase < 2 ^ bits) (h11Q : 11 * Q < 2 ^ bits)
    (hGtFit : gtArena + 11 * Q ≤ workCap) (hTreeFit : treeBase + 11 * Q ≤ workCap)
    (hDisj : gtArena + 11 * Q ≤ treeBase ∨ treeBase + 11 * Q ≤ gtArena)
    (s : State (layout16 bits inputCap workCap hi hw))
    (h0 : s.data[0]? = some ⟨denseInBase, hDInLt⟩)
    (hQAt : (s.data[denseInBase]?).map Fin.val = some Q)
    (hTreeAt : (s.data[1]?).map Fin.val = some treeBase)
    (hGtAt : (s.data[gtPtrSlotV14 n m]?).map Fin.val = some gtArena) :
    let code := stage3bCode (hi := hi) (hw := hw) n m h32 hGtSlotLt
    ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw)),
      steps ≤ 77 * Q + 17 ∧
      run code input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
      t.pc = code.size - 1 ∧ t.data.size = workCap ∧
      (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧
      (reg t r5).val = Q ∧ (reg t r6).val = treeBase ∧
      (∀ j < 11 * Q, t.data[treeBase + j]? = s.data[gtArena + j]?) ∧
      (∀ addr, (addr < treeBase ∨ treeBase + 11 * Q ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro code
  obtain ⟨t1, hRun1, pc1, dt1, v1_0, v1_1, v1_5, v1_6, v1_10, v1_11, v1_12⟩ :=
    run_stage3bSetup n m h32 hGtSlotLt input hDInLt h11Q s h0 hQAt hTreeAt hGtAt
  obtain ⟨t2, hRun2, pc2, dt2sz, kt2, hCp, hFr⟩ :=
    run_copyRange input (rSrc := r10) (rDst := r11) (rLen := r12) (by decide)
      hGtFit hTreeFit hDisj t1 v1_0 v1_1 v1_10 v1_11 v1_12
  have hs1 : 0 < (stage3bSetupCode (hi := hi) (hw := hw) n m h32 hGtSlotLt).size := by
    rw [stage3bSetupCode_size]; decide
  have hs2 : 0 < (copyRangeCode (hi := hi) (hw := hw) r10 r11 r12).size := by
    rw [copyRangeCode_size]; decide
  obtain ⟨_, _, t, _, jreg, jdt, jpct, hRunTot, _, _⟩ :=
    run_joinHalt_end _ _ hs1 hs2 rfl rfl hRun1 pc1 rfl rfl hRun2 pc2
  refine ⟨14 + (7 * (11 * Q) + 3), t, by omega, hRunTot, jpct, by rw [jdt, dt2sz],
    by rw [reg_of_regs_eq jreg rZero, kt2 rZero (by decide) (by decide) (by decide)]; exact v1_0,
    by rw [reg_of_regs_eq jreg rOne, kt2 rOne (by decide) (by decide) (by decide)]; exact v1_1,
    by rw [reg_of_regs_eq jreg r5, kt2 r5 (by decide) (by decide) (by decide)]; exact v1_5,
    by rw [reg_of_regs_eq jreg r6, kt2 r6 (by decide) (by decide) (by decide)]; exact v1_6,
    fun j hj => by rw [jdt, hCp j hj, dt1],
    fun addr hOut => by rw [jdt, hFr addr hOut, dt1]⟩

end Stage3b

/-! ## Section 2: `OwnerLoopContract` Interface (Parameterizing over M1/Owner Wire) -/

section OwnerContractSection

/-- Abstract contract for `@owner-wire`'s global owner-retention loop (Stage 6b),
taking the post-`packFixedHeaderCode` state (`[0..sb)` preserved, headers + maps +
`selfSlot` + `ownerCount` + `gtSlice` + zeroed directory populated inside `[sb..sb+dirRel+2Q)`)
and outputting retained owner structures inside `[sb + dirRel + 2Q .. sb + dirRel + 2Q + ownerUsed)`
plus unshifted pointers in `[sb + dirRel .. sb + dirRel + 2Q)` satisfying `ownerBridge`
on the final 0-shifted `WordIndex`. -/
structure OwnerLoopContract (owner : OwnerCodeFactory) : Type 1 where
  codeLen : Nat
  codeLen_pos : 0 < codeLen
  stepFactor : Nat
  stepFactor_le : stepFactor ≤ 990000000
  retainedFactor : Nat
  retainedFactor_le : retainedFactor ≤ 150000
  ownerCode : ∀ {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits},
    24 < 2 ^ bits → Program (layout16 bits inputCap workCap hi hw)
  size_eq : ∀ {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits),
    (ownerCode (hi := hi) (hw := hw) h24).size = codeLen
  halt_at : ∀ {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits),
    (ownerCode (hi := hi) (hw := hw) h24)[codeLen - 1]? = some .halt
  run_spec : ∀ {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (_h32 : 32 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g g' : Digraph} {r : Fin g'.vertexCount}
    (hnEq : g'.vertexCount = g.vertexCount) (_hmLe : g'.arcCount ≤ g.arcCount)
    (_acyc : g'.IsAcyclic)
    (order : List (Fin g'.vertexCount)) (_hlen : order.length = g'.vertexCount)
    (hTopo : g'.IsTopologicalList order)
    {treeBase emitBase loopBase sb gtLen forestUsed : Nat}
    (_hWorkCap : workCap = masterWorkCapV14 g.vertexCount g.arcCount)
    (_hBits : workCap < 2 ^ bits)
    (_hSbEq : sb = sealedBaseV14 g.vertexCount g.arcCount)
    (_hForestLe : forestUsed ≤ 38 * g.vertexCount)
    (s : State (layout16 bits inputCap workCap hi hw)),
    let Q := (denseVertices g' r order hTopo).length
    let gtBase := 24 + g.vertexCount + 3 * Q
    let dirRel := gtBase + gtLen
    s.data.size = workCap →
    1 ≤ Q →
    Q ≤ g.vertexCount →
    ConstRegs g.vertexCount g'.arcCount r.val s →
    (reg s r5).val = Q →
    (reg s r6).val = treeBase →
    (reg s r7).val = emitBase →
    (reg s r8).val = loopBase →
    (reg s r9).val = sb →
    ∀ (S : StaticTreeSlice s.data treeBase g' r (denseVertices g' r order hTopo)),
      MatchesPackedLayout S →
      (∀ d : Fin Q, (S.ramQuotient d).IsFlat) →
      (∀ d : Fin Q, OwnerForestPackedRecord S d loopBase g.vertexCount g'.arcCount forestUsed s.data) →
      (∀ j ≤ Q, (s.data[emitBase + 2 * g.vertexCount + j]?).map Fin.val = some (qStartFn S j)) →
      (∀ (d : Fin Q) (p : Nat) (hp : p < (S.emittedArcs d).length),
        let ea := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[p]'(
          Nat.lt_of_lt_of_eq hp (countingSortedArcs_length _ (fun _ hx => (S.emittedArc_bounds d hx).2.1)).symm)
        (s.data[emitBase + 3 * g.vertexCount + 1 + (qStartFn S d.val + p)]?).map Fin.val = some ea.srcLocal ∧
        (s.data[emitBase + 3 * g.vertexCount + g'.arcCount + 1 + (qStartFn S d.val + p)]?).map Fin.val = some ea.headLocal ∧
        (s.data[emitBase + 3 * g.vertexCount + 2 * g'.arcCount + 1 + (qStartFn S d.val + p)]?).map Fin.val = some ea.tailEntry) →
      (s.data[sb + hdrQ]?).map Fin.val = some Q →
      (s.data[sb + hdrSelfSlot]?).map Fin.val = some (24 + g.vertexCount + Q) →
      (s.data[sb + hdrEntryBase]?).map Fin.val = some (gtBase + 4 * Q) →
      (s.data[sb + hdrStopBase]?).map Fin.val = some (gtBase + 5 * Q) →
      (s.data[sb + hdrDepthBase]?).map Fin.val = some (gtBase + Q) →
      (s.data[sb + hdrOwnerDir]?).map Fin.val = some dirRel →
      (s.data[sb + hdrOwnerCountBase]?).map Fin.val = some (24 + g.vertexCount + 2 * Q) →
      (∀ i : Fin Q, (s.data[sb + 24 + g.vertexCount + Q + i.val]?).map Fin.val =
        some (S.selfSlotFn i)) →
      (∀ j < 2 * Q, (s.data[sb + dirRel + j]?).map Fin.val = some 0) →
      (∀ j < 11 * Q, s.data[sb + gtBase + j]? = s.data[treeBase + j]?) →
      (∀ i : Fin Q, (s.data[sb + 24 + g.vertexCount + 2 * Q + i.val]?).map Fin.val =
        some (1 + (S.childSlice i).length)) →
      11 * Q ≤ gtLen →
      gtLen ≤ gtSubWorkCapV14 g.vertexCount →
      emitBase + 3 * g.vertexCount + 3 * g'.arcCount + 1 ≤ sb →
      sb + dirRel + 2 * Q ≤ workCap →
      ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw)) (ownerUsed : Nat),
        steps ≤ stepFactor * ((g.vertexCount + g.arcCount + 1) * L g.vertexCount) ∧
        ownerUsed ≤ retainedFactor * g.vertexCount ∧
        sb + dirRel + 2 * Q + ownerUsed ≤ workCap ∧
        run (ownerCode (hi := hi) (hw := hw) h24) input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
        t.pc = codeLen - 1 ∧ t.data.size = workCap ∧
        ConstRegs g.vertexCount g'.arcCount r.val t ∧
        (reg t r5).val = Q ∧ (reg t r6).val = treeBase ∧
        (reg t r8).val = ownerUsed ∧ (reg t r9).val = sb ∧
        (∀ addr < sb + dirRel, t.data[addr]? = s.data[addr]?) ∧
        (∀ j < 2 * Q, ∃ w : Word bits, t.data[sb + dirRel + j]? = some w ∧
          (w.val = 0 ∨ (sb + dirRel + 2 * Q ≤ w.val ∧ w.val < sb + dirRel + 2 * Q + ownerUsed))) ∧
        (∀ (Iwords : Array (Word bits)) (hI : Iwords.size ≤ 2 ^ bits)
           (hWork : OracleContractV14.queryWorkCapV14 ≤ 2 ^ bits)
           (gtBaseW dirBaseW : Word bits)
           {gDag : Digraph} (dagVC : gDag.vertexCount = Q)
           (_hDagReach : ∀ (failed : Fin g.vertexCount → Prop) (tD : Fin Q),
             gDag.SurvivingPath
               (fun x => failed ⟨((denseVertices g' r order hTopo)[x.val]'(Nat.lt_of_lt_of_eq x.isLt dagVC)).val,
                 Nat.lt_of_lt_of_eq ((denseVertices g' r order hTopo)[x.val]'(Nat.lt_of_lt_of_eq x.isLt dagVC)).isLt hnEq⟩)
               ⟨0, Nat.lt_of_lt_of_eq S.qPos dagVC.symm⟩ ⟨tD.val, Nat.lt_of_lt_of_eq tD.isLt dagVC.symm⟩ ↔
               g'.SurvivingPath (fun x => failed ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hnEq⟩) r
                 ((denseVertices g' r order hTopo)[tD.val]'tD.isLt)),
           Iwords.size = dirRel + 2 * Q + ownerUsed →
           gtBaseW.val = gtBase →
           dirBaseW.val = dirRel →
           (∀ j < Iwords.size, j ≠ hdrRetainedWords → (j < dirRel ∨ dirRel + 2 * Q ≤ j) →
             Iwords[j]? = t.data[sb + j]?) →
           (∀ j < 2 * Q, ∃ w₀ w₁ : Word bits,
             t.data[sb + dirRel + j]? = some w₀ ∧ Iwords[dirRel + j]? = some w₁ ∧
             w₁.val = if w₀.val = 0 then 0 else w₀.val - sb) →
           ∀ {d a b tD u v y : Fin Q} {uSlotW vSlotW ySlotW : Word bits},
             Iwords[(24 + g.vertexCount + Q) + u.val]? = some uSlotW →
             Iwords[(24 + g.vertexCount + Q) + v.val]? = some vSlotW →
             Iwords[(24 + g.vertexCount + Q) + y.val]? = some ySlotW →
             ¬ LabelledQuotient.IsForestAncestor S.domParent a b →
             ¬ LabelledQuotient.IsForestAncestor S.domParent b a →
             LabelledQuotient.IsForestAncestor S.domParent d a →
             LabelledQuotient.IsForestAncestor S.domParent d b →
             LabelledQuotient.IsForestAncestor S.domParent d tD →
             tD ≠ d → tD ≠ a → tD ≠ b →
             (∀ z, LabelledQuotient.IsForestAncestor S.domParent z a →
               LabelledQuotient.IsForestAncestor S.domParent z b →
               LabelledQuotient.IsForestAncestor S.domParent z d) →
             LabelledQuotient.IsForestAncestor S.domParent u a → S.domDepth u = S.domDepth d + 1 →
             LabelledQuotient.IsForestAncestor S.domParent v b → S.domDepth v = S.domDepth d + 1 →
             LabelledQuotient.IsForestAncestor S.domParent y tD → S.domDepth y = S.domDepth d + 1 →
             u ≠ v → y ≠ u → y ≠ v →
             ∀ {st : State (layout16 bits Iwords.size OracleContractV14.queryWorkCapV14 hI hWork)},
               st.pc = (computeLayoutPCs bits h24 owner.codeLen).offOwner →
               st.data.size = 64 →
               (readReg st rZero).val = d.val →
               readReg st rOne = uSlotW →
               readReg st (2 : Fin 16) = vSlotW →
               readReg st (3 : Fin 16) = ySlotW →
               readReg st (4 : Fin 16) = dirBaseW →
               readReg st r15 = gtBaseW →
               ∀ {aW bW : Word bits},
                 aW.val = a.val → bW.val = b.val →
                 st.data[scA]? = some aW → st.data[scB]? = some bW →
                 ∃ res k, k ≤ owner.stepBound ∧
                 Steps (v14QueryArray bits h24 owner) ⟨Iwords, rfl⟩ k st res ∧
                 res.pc = (computeLayoutPCs bits h24 owner.codeLen).offHalt ∧
                 ((readReg res rZero).val ≠ 0 ↔
                   gDag.SurvivingPath (fun w => w.val = a.val ∨ w.val = b.val)
                     ⟨0, Nat.lt_of_lt_of_eq S.qPos dagVC.symm⟩ ⟨tD.val, Nat.lt_of_lt_of_eq tD.isLt dagVC.symm⟩))

end OwnerContractSection

/-! ## Section 3: Master Builder Bytecode `v14BuildCode` & Execution Proof -/

section MasterBuildProgram

private theorem joinHalt_pos_left {bits : Nat} {L : Layout bits}
    (left right : Program L) (hl : 0 < left.size) :
    0 < (joinHalt left right hl).size := by
  rw [joinHalt_size]; omega

private theorem copyFiltAndClearCode_pos {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    0 < (copyFiltAndClearCode (hi := hi) (hw := hw) h5).size := by
  unfold copyFiltAndClearCode
  rw [joinHalt_size, joinHalt_size, joinHalt_size, joinHalt_size, copyRangeCode_size]
  omega

private theorem copyFiltAndClearCode_last {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    (copyFiltAndClearCode (hi := hi) (hw := hw) h5)[
      (copyFiltAndClearCode (hi := hi) (hw := hw) h5).size - 1]? = some .halt := by
  unfold copyFiltAndClearCode
  apply joinHalt_last
  · exact Nat.zero_lt_succ _
  · rfl

private theorem prepDenseInCode_pos {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    0 < (prepDenseInCode (hi := hi) (hw := hw) h5).size := by
  unfold prepDenseInCode
  rw [joinHalt_size, copyRangeCode_size]
  omega

private theorem prepDenseInCode_last {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    (prepDenseInCode (hi := hi) (hw := hw) h5)[
      (prepDenseInCode (hi := hi) (hw := hw) h5).size - 1]? = some .halt := by
  unfold prepDenseInCode
  apply joinHalt_last
  · rw [copyRangeCode_size]; decide
  · rfl

private theorem packFixedHeaderCode_pos {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    0 < (packFixedHeaderCode (hi := hi) (hw := hw) h24).size := by
  unfold packFixedHeaderCode
  rw [joinHalt_size]
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_left _ _)

private theorem packFixedHeaderCode_last {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    (packFixedHeaderCode (hi := hi) (hw := hw) h24)[
      (packFixedHeaderCode (hi := hi) (hw := hw) h24).size - 1]? = some .halt := by
  unfold packFixedHeaderCode
  apply joinHalt_last
  · exact Nat.zero_lt_succ _
  · rfl

private theorem shiftDirAndTotalCode_pos {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    0 < (shiftDirAndTotalCode (hi := hi) (hw := hw) h24).size := by
  unfold shiftDirAndTotalCode
  rw [joinHalt_size]
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_left _ _)

private theorem shiftDirAndTotalCode_last {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    (shiftDirAndTotalCode (hi := hi) (hw := hw) h24)[
      (shiftDirAndTotalCode (hi := hi) (hw := hw) h24).size - 1]? = some .halt := by
  unfold shiftDirAndTotalCode
  apply joinHalt_last
  · exact Nat.zero_lt_succ _
  · rfl

private theorem stride3Code_pos {bits : Nat}
    (filtBaseW : Word bits) (tmpOf : Fin 16 → Fin 16)
    (code : Array (Instr bits 16)) :
    0 < (stride3Code filtBaseW tmpOf code).size := by
  rw [stride3Code_size]; omega

private theorem stride3Code_last {bits : Nat}
    (filtBaseW : Word bits) (tmpOf : Fin 16 → Fin 16)
    (code : Array (Instr bits 16)) :
    (stride3Code filtBaseW tmpOf code)[(stride3Code filtBaseW tmpOf code).size - 1]? = some .halt := by
  have hSz : (stride3Code filtBaseW tmpOf code).size - 1 = 3 * code.size := by
    rw [stride3Code_size]; omega
  rw [hSz]
  have hIn : 3 * code.size < (stride3Code filtBaseW tmpOf code).size := by
    rw [stride3Code_size]; omega
  rw [Array.getElem?_eq_getElem hIn]
  simp [stride3Code]

private theorem adapter2Code_pos {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    0 < (adapter2Code (hi := hi) (hw := hw)).size := by
  unfold adapter2Code; simp

private theorem adapter2Code_last {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (adapter2Code (hi := hi) (hw := hw))[(adapter2Code (hi := hi) (hw := hw)).size - 1]? = some .halt := by
  unfold adapter2Code; simp

private def v14Code12ab {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 n m ≤ workCap) :
    Program (layout16 bits inputCap workCap hi hw) :=
  let h5 : 5 ≤ 2 ^ bits := Nat.le_trans (by decide) h32
  let hPrefBits : prefixCapV14 n m ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_of_le_of_lt hPrefFit hBits)
  let filtBaseW : Word bits := ⟨filtBaseV14 n m, by
    unfold filtBaseV14; rw [← prefixCapV14]; exact Nat.lt_of_le_of_lt hPrefFit hBits⟩
  let p1a := (reducibleDfsAndFilterPhase (hi := hi) (hw := hw) h5).code
  let p1b := copyFiltAndClearCode (hi := hi) (hw := hw) h5
  let p1ab := join p1a p1b (reducibleDfsAndFilterPhase h5).haltPC (reducibleDfsAndFilterPhase h5).haltFits
  let hp1ab : 0 < p1ab.size := join_pos _ _ _ (copyFiltAndClearCode_pos h5)
  let p2a := stride3Code filtBaseW defaultTmp
    (dagReachKahnProgram (hi := hi) (hw := hPrefBits) h5)
  let p12a := joinHalt p1ab p2a hp1ab
  let hp12a : 0 < p12a.size := joinHalt_pos_left p1ab p2a hp1ab
  let p2b := prepDenseInCode (hi := hi) (hw := hw) h5
  joinHalt p12a p2b hp12a

private theorem v14Code12ab_pos {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 n m ≤ workCap) :
    0 < (v14Code12ab (hi := hi) (hw := hw) n m h32 hBits hPrefFit).size := by
  unfold v14Code12ab
  exact joinHalt_pos_left _ _ (joinHalt_pos_left _ _ (join_pos _ _ _ (copyFiltAndClearCode_pos _)))

private def v14FrontCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 n m ≤ workCap)
    (hGtInFit : gtSubInCapV14 n m ≤ 2 ^ bits) (hGtWorkFit : gtSubWorkCapV14 n ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  let h16 : 16 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide) h32
  let p12ab := v14Code12ab (hi := hi) (hw := hw) n m h32 hBits hPrefFit
  let hp12ab : 0 < p12ab.size := v14Code12ab_pos n m h32 hBits hPrefFit
  let gtCode : Program (PaperB.RamForestProgram.layout bits
      (gtSubInCapV14 n m) (gtSubWorkCapV14 n) hGtInFit hGtWorkFit) :=
    (globalStaticTreePhase (hi := hGtInFit) (hw := hGtWorkFit) h16).code
  let p3 := liftProgram (regs := 15)
    (subL := PaperB.RamForestProgram.layout bits
      (gtSubInCapV14 n m) (gtSubWorkCapV14 n) hGtInFit hGtWorkFit)
    (bigL := layout16 bits inputCap workCap hi hw) rfl rfl
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 32) h32⟩ ⟨gtPtrSlotV14 n m, hGtSlotLt⟩ gtCode
  let p123 := joinHalt p12ab p3 hp12ab
  let hp123 : 0 < p123.size := joinHalt_pos_left p12ab p3 hp12ab
  let p3b := stage3bCode (hi := hi) (hw := hw) n m h32 hGtSlotLt
  joinHalt p123 p3b hp123

private theorem v14FrontCode_pos {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 n m ≤ workCap)
    (hGtInFit : gtSubInCapV14 n m ≤ 2 ^ bits) (hGtWorkFit : gtSubWorkCapV14 n ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits) :
    0 < (v14FrontCode (hi := hi) (hw := hw) n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt).size := by
  unfold v14FrontCode
  exact joinHalt_pos_left _ _ (joinHalt_pos_left _ _ (v14Code12ab_pos n m h32 hBits hPrefFit))

private theorem v14FrontCode_last {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 n m ≤ workCap)
    (hGtInFit : gtSubInCapV14 n m ≤ 2 ^ bits) (hGtWorkFit : gtSubWorkCapV14 n ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits) :
    (v14FrontCode (hi := hi) (hw := hw) n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt)[
      (v14FrontCode (hi := hi) (hw := hw) n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt).size - 1]? = some .halt := by
  unfold v14FrontCode
  exact joinHalt_last _ _ _ (stage3bCode_pos n m h32 hGtSlotLt) (stage3bCode_halt n m h32 hGtSlotLt)

private def v14BackCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 n m ≤ workCap)
    (owner : OwnerCodeFactory) (ol : OwnerLoopContract owner) :
    Program (layout16 bits inputCap workCap hi hw) :=
  let L := layout16 bits inputCap workCap hi hw
  let h24 : 24 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide) h32
  let h10 : 10 ≤ 2 ^ bits := Nat.le_trans (by decide) h32
  let hPrefBits : prefixCapV14 n m ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_of_le_of_lt hPrefFit hBits)
  let filtBaseW : Word bits := ⟨filtBaseV14 n m, by unfold filtBaseV14; rw [← prefixCapV14]; exact Nat.lt_of_le_of_lt hPrefFit hBits⟩
  let p4a : Program L := stride3Code filtBaseW defaultTmp (adapter1Code (hi := hi) (hw := hPrefBits) h10)
  let hp4a : 0 < p4a.size := stride3Code_pos filtBaseW defaultTmp _
  let p4b : Program L := stride3Code filtBaseW defaultTmp (quotientEmitProgram (hi := hi) (hw := hPrefBits))
  let p4ab : Program L := joinHalt p4a p4b hp4a
  let hp4ab : 0 < p4ab.size := joinHalt_pos_left p4a p4b hp4a
  let p4c : Program L := adapter2Code (hi := hi) (hw := hw)
  let p4 : Program L := joinHalt p4ab p4c hp4ab
  let hp4 : 0 < p4.size := joinHalt_pos_left p4ab p4c hp4ab
  let p5 : Program L := modeFamilyForestLoopProgram (hi := hi) (hw := hw) hw hw h32
    (.cutoff (Nat.lt_of_lt_of_le (by decide) h32))
  let p45 : Program L := joinHalt p4 p5 hp4
  let hp45 : 0 < p45.size := joinHalt_pos_left p4 p5 hp4
  let p6a : Program L := packFixedHeaderCode (hi := hi) (hw := hw) h24
  let p456a : Program L := joinHalt p45 p6a hp45
  let hp456a : 0 < p456a.size := joinHalt_pos_left p45 p6a hp45
  let p6b : Program L := ol.ownerCode (hi := hi) (hw := hw) h24
  let p456ab : Program L := joinHalt p456a p6b hp456a
  let hp456ab : 0 < p456ab.size := joinHalt_pos_left p456a p6b hp456a
  let p6c1 : Program L := shiftDirAndTotalCode (hi := hi) (hw := hw) h24
  let p456ac1 : Program L := joinHalt p456ab p6c1 hp456ab
  let hp456ac1 : 0 < p456ac1.size := joinHalt_pos_left p456ab p6c1 hp456ab
  let p6c2 : Program L := (shiftToZeroPhase (hi := hi) (hw := hw) h32).code
  joinHalt p456ac1 p6c2 hp456ac1

private def v14BuildCodeAux {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (n m : Nat) (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 n m ≤ workCap)
    (hGtInFit : gtSubInCapV14 n m ≤ 2 ^ bits) (hGtWorkFit : gtSubWorkCapV14 n ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits)
    (owner : OwnerCodeFactory) (ol : OwnerLoopContract owner) :
    Program (layout16 bits inputCap workCap hi hw) :=
  joinHalt
    (v14FrontCode (hi := hi) (hw := hw) n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt)
    (v14BackCode (hi := hi) (hw := hw) n m h32 hBits hPrefFit owner ol)
    (v14FrontCode_pos (hi := hi) (hw := hw) n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt)

def v14BuildCode (owner : OwnerCodeFactory) (ol : OwnerLoopContract owner) : BuildCodeV14 :=
  fun n m =>
    let bits := wordBits oracleWordSlackV14 n m
    let hi := rawDagInputCap_fits_v14 n m
    let hw := masterWorkCapV14_fits n m
    let h32 := masterV14_h32 n m
    let hBits := masterWorkCapV14_lt n m
    let hPrefFit : prefixCapV14 n m ≤ masterWorkCapV14 n m := by
      unfold prefixCapV14 masterWorkCapV14; omega
    let hGtInFit := gtSubInCapV14_fits n m
    let hGtWorkFit := gtSubWorkCapV14_fits n m
    let hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits := by
      exact oracle_v14_slack_linear_fits n m 520 (gtPtrSlotV14 n m) (by decide)
        (by unfold gtPtrSlotV14; omega)
    v14BuildCodeAux (hi := hi) (hw := hw) n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt owner ol

end MasterBuildProgram

/-! ## Section 4: Program-Invariance Helpers & Stages 1–3 Execution (`run_v14Stages1to3`) -/

section Stages1to3

private theorem run_linked_pair_pc {bits : Nat} {L : Layout bits}
    (p : Phase L) (right : Program L) (nonempty : 0 < right.size)
    {input : Input L} {start middle u : State L} {a b : Nat}
    (first : run p.code input a (Phase.initial start) = some ⟨middle, a⟩)
    (second : run right input b (Phase.initial middle) = some ⟨u, b⟩) :
    let code := join p.code right p.haltPC p.haltFits
    ∃ v states, v.pc = p.code.size + u.pc ∧ v.regs = u.regs ∧ v.data = u.data ∧
      run code input (a + b) (Phase.initial start) = some ⟨v, a + b⟩ ∧
      SuccessfulTrace code input (Phase.initial start) states ⟨v, a + b⟩ ∧
      tracePeakWords input states = footprint L := by
  let code := join p.code right p.haltPC p.haltFits
  have jmp : Steps code input a (Phase.initial start)
      { middle with pc := p.code.size } := by
    have src : relocateStatePC 0 (Phase.initial start) = Phase.initial start := rfl
    have link := linked_return_of_run_multi (linked := code) (base := 0)
      (ret := fun _ => p.code.size) first
      (fun i op h nonhalt => by
        have neq : i ≠ p.haltPC := fun e => nonhalt
          (Option.some.inj (h.symm.trans (e.symm ▸ p.haltAt)))
        have same : relocateInstr 0 op = op := by cases op <;> simp only [relocateInstr, Nat.zero_add]
        simpa only [code, Nat.zero_add, same] using fetch_left p.code right p.haltFits neq h)
      (fun i h => by
        rw [p.uniqueHalt i h, Nat.zero_add]
        have patched := fetch_halt p.code right p.haltFits
        exact ⟨patched.1, patched.2 nonempty⟩)
    rw [src] at link
    exact link
  obtain ⟨k, last, route, halt, cost⟩ := run_has_steps_then_halt second
  have placed : RelocatedSlice right code p.code.size :=
    relocated_right p.code right p.haltFits
  have after := route.relocate placed
  have sameEntry : relocateStatePC p.code.size (Phase.initial middle) =
      { middle with pc := p.code.size } := by
    simp only [relocateStatePC, Phase.initial, Nat.add_zero]
  rw [sameEntry] at after
  obtain ⟨atHalt, sameHalt⟩ := halted_fetch_and_state halt
  have terminal : step code input (relocateStatePC p.code.size last) =
      some (.halted (relocateStatePC p.code.size u)) := by
    change u = last at sameHalt
    rw [sameHalt]
    exact step_halt_at (s := relocateStatePC p.code.size last) (placed last.pc .halt atHalt)
  have execution := (jmp.append after).halts terminal
  change b = k + 1 at cost
  rw [Nat.add_assoc, ← cost] at execution
  obtain ⟨states, checked⟩ := run_has_successfulTrace execution
  exact ⟨relocateStatePC p.code.size u, states, rfl, rfl, rfl, execution, checked, checked.peak_eq⟩

private theorem lMono {a b : Nat} (h : a ≤ b) : L a ≤ L b := by
  unfold L
  exact Nat.add_le_add_right ((Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.add_le_add_right h 1))) 1

private theorem dagReachKahnProgram_cast {bits c1 w1 c2 w2 : Nat}
    {hi1 : c1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits}
    {hi2 : c2 ≤ 2 ^ bits} {hw2 : w2 ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    (dagReachKahnProgram (hi := hi1) (hw := hw1) h5 : Array (Instr bits 16)) =
      dagReachKahnProgram (hi := hi2) (hw := hw2) h5 := rfl

private theorem quotientEmitProgram_cast {bits c1 w1 c2 w2 : Nat}
    {hi1 : c1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits}
    {hi2 : c2 ≤ 2 ^ bits} {hw2 : w2 ≤ 2 ^ bits} :
    (quotientEmitProgram (hi := hi1) (hw := hw1) : Array (Instr bits 16)) =
      quotientEmitProgram (hi := hi2) (hw := hw2) := rfl

private theorem adapter1Code_cast {bits c1 w1 c2 w2 : Nat}
    {hi1 : c1 ≤ 2 ^ bits} {hw1 : w1 ≤ 2 ^ bits}
    {hi2 : c2 ≤ 2 ^ bits} {hw2 : w2 ≤ 2 ^ bits} (h10 : 10 ≤ 2 ^ bits) :
    (adapter1Code (hi := hi1) (hw := hw1) h10 : Array (Instr bits 16)) =
      adapter1Code (hi := hi2) (hw := hw2) h10 := rfl

private theorem modeFamilyForestLoopProgram_sub_indep_local
    {bits inputCap workCap c₁ d₁ c₂ d₂ : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (h₁ : c₁ ≤ 2 ^ bits) (k₁ : d₁ ≤ 2 ^ bits)
    (h₂ : c₂ ≤ 2 ^ bits) (k₂ : d₂ ≤ 2 ^ bits) (h32 : 32 ≤ 2 ^ bits)
    (mode : PaperB.RamForestProgram.Sweep.SearchMode bits) :
    modeFamilyForestLoopProgram (hi := hi) (hw := hw) h₁ k₁ h32 mode =
      modeFamilyForestLoopProgram (hi := hi) (hw := hw) h₂ k₂ h32 mode := by
  have h8 : 8 ≤ 2 ^ bits := Nat.le_trans (by decide : 8 ≤ 32) h32
  unfold modeFamilyForestLoopProgram
  rw [PaperB.RamForestProgram.RawBuild.modeLargeBuildProgram_cap_indep h₁ k₁ h₂ k₂ h8 mode]

private theorem initiallyReachable_pred_of_ne {g : Digraph} {r v : Fin g.vertexCount}
    (hr : g.InitiallyReachable r v) (hne : v ≠ r) :
    ∃ u : Fin g.vertexCount, g.InitiallyReachable r u ∧ g.HasArc u v := by
  suffices h : ∀ a b, AvoidPath g.HasArc (fun _ => False) a b → b ≠ a →
      ∃ u, AvoidPath g.HasArc (fun _ => False) a u ∧ g.HasArc u b from h r v hr hne
  intro a b p
  induction p with
  | refl _ _ => intro h; exact absurd rfl h
  | step x w y _ hxw _ ih =>
    intro hyx
    by_cases hwyEq : y = w
    · subst hwyEq; exact ⟨x, AvoidPath.refl x not_false, hxw⟩
    · obtain ⟨u, huReach, huArc⟩ := ih hwyEq
      exact ⟨u, AvoidPath.step x w u not_false hxw huReach, huArc⟩

private structure Stages1to2abResult {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {g : Digraph} (r : Fin g.vertexCount)
    (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 g.vertexCount g.arcCount ≤ workCap)
    (hGtInFit : gtSubInCapV14 g.vertexCount g.arcCount ≤ 2 ^ bits)
    (hGtWorkFit : gtSubWorkCapV14 g.vertexCount ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 g.vertexCount g.arcCount < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s₀ : State (layout16 bits inputCap workCap hi hw)) : Type where
  st12ab : Nat
  t12ab : State (layout16 bits inputCap workCap hi hw)
  stBound : st12ab ≤ 3000 * (g.vertexCount + g.arcCount + 1) + 210
  hCode12abPos : 0 < (v14Code12ab (hi := hi) (hw := hw) g.vertexCount g.arcCount h32 hBits hPrefFit).size
  hCode12abLast : (v14Code12ab (hi := hi) (hw := hw) g.vertexCount g.arcCount h32 hBits hPrefFit)[
    (v14Code12ab (hi := hi) (hw := hw) g.vertexCount g.arcCount h32 hBits hPrefFit).size - 1]? = some .halt
  hRun : run (v14Code12ab (hi := hi) (hw := hw) g.vertexCount g.arcCount h32 hBits hPrefFit)
    input st12ab (Phase.initial s₀) = some ⟨t12ab, st12ab⟩
  hPc : t12ab.pc = (v14Code12ab (hi := hi) (hw := hw) g.vertexCount g.arcCount h32 hBits hPrefFit).size - 1
  hSz : t12ab.data.size = workCap
  g' : Digraph
  hnEq : g'.vertexCount = g.vertexCount
  hmLe : g'.arcCount ≤ g.arcCount
  acyc' : g'.IsAcyclic
  hSurv : ∀ failed target,
    g'.SurvivingPath (fun x => failed ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hnEq⟩)
      ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ target ↔
      g.SurvivingPath failed r ⟨target.val, Nat.lt_of_lt_of_eq target.isLt hnEq⟩
  order : List (Fin g'.vertexCount)
  hlen : order.length = g'.vertexCount
  hTopo : g'.IsTopologicalList order
  mReach : Nat
  hmReachLe : mReach ≤ g'.arcCount
  inStart : Nat → Nat
  inSrc : Nat → Nat
  qPos : 1 ≤ (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
  qLe : (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length ≤ g.vertexCount
  hDense0 : (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[0]'(
    denseVertices_length_pos g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo) =
    ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩
  hDenseReach : ∀ i (hi' : i < (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length),
    g'.InitiallyReachable ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩
      ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[i]'hi')
  hDenseDigraph : ∀ u v : Fin (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    (denseDigraph (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length inStart inSrc).HasArc u v ↔
      g'.HasArc ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[u.val]'u.isLt)
        ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[v.val]'v.isLt)
  hDenseTopo : ∀ u v : Fin (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    g'.HasArc ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[u.val]'u.isLt)
      ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[v.val]'v.isLt) →
    u.val < v.val
  hStartZero : inStart 0 = 0
  hStartEnd : inStart (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length = mReach
  hStartMono : ∀ v < (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    inStart v ≤ inStart (v + 1)
  hNonemptyRow : ∀ v, 1 ≤ v →
    v < (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length →
    inStart v < inStart (v + 1)
  hSrcPred : ∀ v k, 1 ≤ v →
    v < (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length →
    inStart v ≤ k → k < inStart (v + 1) → inSrc k < v
  hDenseToOrig : ∀ i (hi' : i < (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length),
    (t12ab.data[denseToOrigBase g.vertexCount g'.arcCount + i]?).map Fin.val =
      some ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[i]'hi').val
  hOrigToDenseReach : ∀ v : Fin g'.vertexCount,
    g'.InitiallyReachable ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ v →
    (t12ab.data[origToDensePlusOneBase g.vertexCount g'.arcCount + v.val]?).map Fin.val =
      some ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).idxOf v + 1)
  hOrigToDenseUnreach : ∀ v : Fin g'.vertexCount,
    ¬ g'.InitiallyReachable ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ v →
    (t12ab.data[origToDensePlusOneBase g.vertexCount g'.arcCount + v.val]?).map Fin.val = some 0
  hPtr0 : t12ab.data[0]? = some ⟨prefixDenseInBase (prefixCapV14 g.vertexCount g.arcCount), by
    rw [prefixDenseInBase_prefixCap]; have := Nat.lt_of_le_of_lt hPrefFit hBits; unfold prefixCapV14 at *; omega⟩
  hPtr1 : t12ab.data[1]? = some ⟨prefixTreeBase (prefixCapV14 g.vertexCount g.arcCount), by
    rw [prefixTreeBase_prefixCap]; have := Nat.lt_of_le_of_lt hPrefFit hBits; unfold prefixCapV14 at *; omega⟩
  hGtArenaLt : gtArenaBaseV14 g.vertexCount g.arcCount < 2 ^ bits
  hGtAt : t12ab.data[gtPtrSlotV14 g.vertexCount g.arcCount]? =
    some ⟨gtArenaBaseV14 g.vertexCount g.arcCount, hGtArenaLt⟩
  hDenseInQ : (t12ab.data[prefixDenseInBase (prefixCapV14 g.vertexCount g.arcCount)]?).map Fin.val =
    some (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
  hDenseInM : (t12ab.data[prefixDenseInBase (prefixCapV14 g.vertexCount g.arcCount) + 1]?).map Fin.val = some mReach
  hDenseInStart : ∀ i ≤ (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    (t12ab.data[prefixDenseInBase (prefixCapV14 g.vertexCount g.arcCount) + 2 + i]?).map Fin.val = some (inStart i)
  hDenseInSrc : ∀ k < mReach,
    (t12ab.data[prefixDenseInBase (prefixCapV14 g.vertexCount g.arcCount) + 3 +
      (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length + k]?).map Fin.val = some (inSrc k)
  hPrefBits : prefixCapV14 g.vertexCount g.arcCount ≤ 2 ^ bits
  hHiOut : rawDagInputCap g.vertexCount g'.arcCount ≤ 2 ^ bits
  filtIn : Input (layout16 bits (rawDagInputCap g.vertexCount g'.arcCount) (prefixCapV14 g.vertexCount g.arcCount) hHiOut hPrefBits)
  rawFilt : RawDagInput filtIn g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩
  hFiltMem : ∀ j < rawDagInputCap g.vertexCount g'.arcCount,
    t12ab.data[filtBaseV14 g.vertexCount g.arcCount + j]? = filtIn.words[j]?

private theorem run_v14Stages1to2ab {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {g : Digraph} (r : Fin g.vertexCount)
    (h32 : 32 ≤ 2 ^ bits) (hWorkCap : workCap = masterWorkCapV14 g.vertexCount g.arcCount)
    (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 g.vertexCount g.arcCount ≤ workCap)
    (hGtInFit : gtSubInCapV14 g.vertexCount g.arcCount ≤ 2 ^ bits)
    (hGtWorkFit : gtSubWorkCapV14 g.vertexCount ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 g.vertexCount g.arcCount < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (raw : RawDagInput input g r) (red : g.IsReducibleFrom r)
    (s₀ : State (layout16 bits inputCap workCap hi hw)) (_hs0 : s₀.data.size = workCap) :
    Nonempty (Stages1to2abResult r h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt input s₀) := by
  let n := g.vertexCount
  let m := g.arcCount
  have h5 : 5 ≤ 2 ^ bits := Nat.le_trans (by decide) h32
  have hPrefBits : prefixCapV14 n m ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_of_le_of_lt hPrefFit hBits)
  have hCap517 : 517 * (n + m + 1) ≤ workCap := by
    rw [hWorkCap]; unfold masterWorkCapV14; omega
  have hBits517 : 517 * (n + m + 1) < 2 ^ bits := Nat.lt_of_le_of_lt hCap517 hBits
  have hGtArenaLt : gtArenaBaseV14 n m < 2 ^ bits := by
    change 517 * (n + m + 1) < 2 ^ bits; exact hBits517
  have hWorkRoom : reducibleWorkCap n m ≤ workCap := by
    rw [hWorkCap]; unfold reducibleWorkCap masterWorkCapV14; omega
  -- Stage 1a
  obtain ⟨t1, _, st1, T_dfs, vis, tin, tout, hSt1, hRun1a, _, _, hm', _, _, _, hRed, hExtract⟩ :=
    run_reducibleDfsAndFilter input raw hWorkRoom s₀
  obtain ⟨acyc', hSurv0, _⟩ := hRed red
  let g' := g.filterArcs (RamReducibleFilter.keepOfIntervals vis tin tout)
  have hm'Le : g'.arcCount ≤ m := hm'
  have hnEq : g'.vertexCount = n := rfl
  have hHiOut : rawDagInputCap n g'.arcCount ≤ 2 ^ bits := by
    have hLe : rawDagInputCap n g'.arcCount ≤ rawDagInputCap n m := by
      unfold rawDagInputCap; omega
    have hmCap : rawDagInputCap n m ≤ workCap := by
      have := hCap517; dsimp only [n, m] at *; unfold rawDagInputCap; omega
    exact Nat.le_trans hLe (Nat.le_of_lt (Nat.lt_of_le_of_lt hmCap hBits))
  have hBound : 5 * n + rawDagInputCap n g'.arcCount ≤ workCap := by
    have := hCap517; dsimp only [n, m] at *; unfold rawDagInputCap; omega
  let filtIn := extractFilteredInput t1 n g'.arcCount hPrefBits hHiOut hBound
  have rawFilt : RawDagInput filtIn g' ⟨r.val, r.isLt⟩ := hExtract hPrefBits hHiOut hBound
  have hmAt : (t1.data[5 * n + 1]?).map Fin.val = some g'.arcCount := by
    have h1 := rawFilt.hdr_m
    have h1Lt : 1 < rawDagInputCap n g'.arcCount := by unfold rawDagInputCap; omega
    have hwEq : filtIn.words[1]? = some (t1.data[5 * n + 1]'(by
        rw [t1.data_size]; exact Nat.lt_of_lt_of_le (by omega) hBound)) := by
      dsimp only [filtIn, extractFilteredInput]; simp [h1Lt]
    rw [hwEq] at h1
    rw [Array.getElem?_eq_getElem (by rw [t1.data_size]; exact Nat.lt_of_lt_of_le (by omega) hBound)]
    exact h1
  -- Stage 1b
  obtain ⟨st1b, t1b, _, hSt1b, hRun1b, _, _, pct1b, dt1bSz, hCp1b, _⟩ :=
    run_copyFiltAndClear h5 input raw hm' hCap517 hBits517 t1 hmAt
  let p1a := reducibleDfsAndFilterPhase (hi := hi) (hw := hw) h5
  let p1b := copyFiltAndClearCode (hi := hi) (hw := hw) h5
  let p1ab := join p1a.code p1b p1a.haltPC p1a.haltFits
  have hRun1a' : run p1a.code input st1 (Phase.initial s₀) = some ⟨t1, st1⟩ := by
    change run (reducibleDfsAndFilterPhase h5).code _ _ _ = _; rw [reducibleDfsAndFilterPhase_code]; exact hRun1a
  obtain ⟨t1ab, _, hPc1abRaw, hReg1ab, hDt1ab, hRun1ab, _, _⟩ :=
    run_linked_pair_pc p1a p1b (copyFiltAndClearCode_pos h5) hRun1a' hRun1b
  have hPos1b : 0 < p1b.size := copyFiltAndClearCode_pos (hi := hi) (hw := hw) h5
  have hSz1ab : p1ab.size = p1a.code.size + p1b.size := by
    unfold p1ab join; rw [Array.size_append, Array.size_set, Array.size_map]
  have hPos1ab : 0 < p1ab.size := join_pos _ _ _ hPos1b
  have hLast1ab : p1ab[p1ab.size - 1]? = some .halt := by
    have hIdx : p1ab.size - 1 = p1a.code.size + (p1b.size - 1) := by rw [hSz1ab]; omega
    rw [hIdx]
    exact relocated_right p1a.code p1b p1a.haltFits (p1b.size - 1) .halt (copyFiltAndClearCode_last h5)
  have pct1b' : t1b.pc = p1b.size - 1 := pct1b
  have hPc1ab : t1ab.pc = p1ab.size - 1 := by rw [hPc1abRaw, pct1b', hSz1ab]; omega
  have hDt1abSz : t1ab.data.size = workCap := by rw [hDt1ab, dt1bSz]
  have hFilt1ab : ∀ j < rawDagInputCap n g'.arcCount, t1ab.data[filtBaseV14 n m + j]? = filtIn.words[j]? := by
    intro j hj
    rw [hDt1ab, hCp1b j hj]
    have hLtData : 5 * n + j < t1.data.size := by
      rw [t1.data_size]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hBound
    rw [Array.getElem?_eq_getElem hLtData]
    dsimp only [filtIn, extractFilteredInput]
    simp [hj]
  -- Stage 2a
  let s0_2a : State (layout16 bits (rawDagInputCap n g'.arcCount) (prefixCapV14 n m) hHiOut hPrefBits) :=
    { regs := t1ab.regs
      data := t1ab.data.extract 0 (prefixCapV14 n m)
      pc := 0
      regs_size := t1ab.regs_size
      data_size := by rw [Array.size_extract, hDt1abSz]; exact Nat.min_eq_left hPrefFit }
  have hWorkRoom2a : rawDagWorkCap n g'.arcCount ≤ prefixCapV14 n m := by
    unfold rawDagWorkCap prefixCapV14; dsimp only [n, m]; omega
  obtain ⟨t2a_sub, _, st2a_sub, order, hlen, hTopo, hSt2a, hRun2a_sub, _, _,
      hConsts2a, hr5_2a, hr6_2a, hQPos, hQLe, hmReachLe, hD0, _, _, _,
      hDReach, hDToO, hOToDReach, hOToDUnreach, hDTopo,
      hInStart, hInBounds, hInDiff, hInSrc, _, hArcIff⟩ :=
    run_dag_reach_kahn filtIn rawFilt acyc' hWorkRoom2a s0_2a
  have hSt2a' : st2a_sub ≤ 90 * (n + m + 1) := by
    have : st2a_sub ≤ 90 * (g'.vertexCount + g'.arcCount + 1) := hSt2a
    omega
  let filtBaseW : Word bits := ⟨filtBaseV14 n m, by
    unfold filtBaseV14; rw [← prefixCapV14]; exact Nat.lt_of_le_of_lt hPrefFit hBits⟩
  have hSafe2a : checkSafeRedirect
      ((dagReachKahnProgram (hi := hHiOut) (hw := hPrefBits) h5).map shapeOfInstr)
      defaultTmp prefixLiveRegs dagReachKahnMasks = true := by
    rw [dagReachKahn_map_shape]; exact dagReachKahn_safe
  have hFit2a : prefixCapV14 n m + rawDagInputCap n g'.arcCount ≤ workCap := by
    unfold prefixCapV14 rawDagInputCap; dsimp only [n, m]; omega
  obtain ⟨k2a, t2a, hk2a, hRun2a_cast, pct2a_raw, hRegs2a, hLow2a, hHigh2a⟩ :=
    run_stride3Redirect (S₀ := Phase.initial t1ab) hFit2a filtBaseW rfl defaultTmp prefixLiveRegs hSafe2a
      filtIn input hRun2a_sub rfl rfl rfl
      (fun j hj => by
        change t1ab.data[j]? = (t1ab.data.extract 0 (prefixCapV14 n m))[j]?
        rw [Array.getElem?_extract, Nat.zero_add,
          Nat.min_eq_left (by rw [hDt1abSz]; exact hPrefFit), Nat.sub_zero, ite_eq_left hj])
      hFilt1ab
  have hCast2a : stride3Code filtBaseW defaultTmp (dagReachKahnProgram (hi := hHiOut) (hw := hPrefBits) h5) =
      stride3Code filtBaseW defaultTmp (dagReachKahnProgram (hi := hi) (hw := hPrefBits) h5) := by
    unfold stride3Code; rw [dagReachKahnProgram_cast (hi1 := hHiOut) (hi2 := hi) (hw1 := hPrefBits) (hw2 := hPrefBits)]
  let p2a := stride3Code filtBaseW defaultTmp (dagReachKahnProgram (hi := hi) (hw := hPrefBits) h5)
  have hRun2a : run p2a input k2a (Phase.initial t1ab) = some ⟨t2a, k2a⟩ := by
    dsimp only [p2a]; rw [← hCast2a]; exact hRun2a_cast
  have hPc2a : t2a.pc = p2a.size - 1 := by
    rw [pct2a_raw]
    dsimp only [p2a]
    rw [stride3Code_size, dagReachKahnProgram_cast (hi1 := hi) (hi2 := hHiOut) (hw1 := hPrefBits) (hw2 := hPrefBits)]
    omega
  let p12a := joinHalt p1ab p2a hPos1ab
  have hPos2a : 0 < p2a.size := stride3Code_pos filtBaseW defaultTmp _
  obtain ⟨hPos12a, hLast12a, t12a, _, hReg12a, hDt12a, hPc12a, hRun12a, _⟩ :=
    run_joinHalt_end p1ab p2a hPos1ab hPos2a hLast1ab (stride3Code_last filtBaseW defaultTmp _)
      hRun1ab hPc1ab rfl rfl hRun2a hPc2a
  have hRegLive2a : ∀ r' : Fin 16, r'.val ≤ 8 → reg t2a r' = reg t2a_sub r' :=
    fun r' hr' => hRegs2a r' (by simpa [prefixLiveRegs] using hr')
  -- Stage 2b
  let dense := denseVertices g' ⟨r.val, r.isLt⟩ order hTopo
  let Q := dense.length
  have hQLe' : Q ≤ n := hQLe
  let mReach := denseReachArcCount g' dense
  have hmReachLe' : mReach ≤ g'.arcCount := hmReachLe
  let inStart := denseInPrefix g' dense
  let inSrc : Nat → Nat := fun k => (t2a_sub.data[inSrcBase g'.vertexCount g'.arcCount + k]?).elim 0 Fin.val
  have hInStart12a : ∀ i ≤ Q, (t12a.data[6 * n + i]?).map Fin.val = some (inStart i) := by
    intro i hiQ
    have hLt : 6 * n + i < prefixCapV14 n m := by unfold prefixCapV14; dsimp only [n, m]; omega
    rw [hDt12a, hLow2a (6 * n + i) hLt]
    simpa [inStartBase, hnEq] using hInStart i hiQ
  have hInSrc12a : ∀ k < mReach, (t12a.data[7 * n + 1 + k]?).map Fin.val = some (inSrc k) := by
    intro k hk
    have hLt : 7 * n + 1 + k < prefixCapV14 n m := by unfold prefixCapV14; dsimp only [n, m]; omega
    rw [hDt12a, hLow2a (7 * n + 1 + k) hLt]
    have hInS : ∃ v : Fin Q,
        denseInPrefix g' dense v.val ≤ k ∧ k < denseInPrefix g' dense (v.val + 1) := by
      clear hInStart12a
      suffices ∀ j : Nat, j ≤ Q → k < denseInPrefix g' dense j →
          ∃ v : Fin Q, denseInPrefix g' dense v.val ≤ k ∧ k < denseInPrefix g' dense (v.val + 1) by
        exact this Q (Nat.le_refl Q) (by rw [hInBounds.2]; exact hk)
      intro j hj
      induction j with
      | zero => rw [hInBounds.1]; intro hk0; omega
      | succ j ih =>
        intro hkJ
        by_cases hkPrev : k < denseInPrefix g' dense j
        · exact ih (Nat.le_of_lt hj) hkPrev
        · exact ⟨⟨j, hj⟩, Nat.le_of_not_lt hkPrev, hkJ⟩
    obtain ⟨v, hlo, hhi⟩ := hInS
    obtain ⟨u, hu⟩ := hInSrc v k hlo hhi
    cases hc : t2a_sub.data[inSrcBase g'.vertexCount g'.arcCount + k]? with
    | none => rw [hc] at hu; cases hu
    | some w =>
      dsimp only [inSrc]
      rw [hc]
      have hW' : t2a_sub.data[7 * n + 1 + k]? = some w := by
        simpa [inSrcBase, hnEq] using hc
      rw [hW']
      rfl
  have hR5_12a : (reg t12a r5).val = Q := by
    rw [reg_of_regs_eq hReg12a r5, hRegLive2a r5 (by decide)]; exact hr5_2a
  have hR6_12a : (reg t12a r6).val = mReach := by
    rw [reg_of_regs_eq hReg12a r6, hRegLive2a r6 (by decide)]; exact hr6_2a
  have hDt12aSz : t12a.data.size = workCap := by rw [hDt12a, t2a.data_size]
  obtain ⟨st2b, t2b, _, hSt2b, hRun2b, _, _, pct2b, dt2bSz, h2b0, h2b1, h2bGt, h2bQ, h2bM, h2bStart, h2bSrc, h2bFr⟩ :=
    run_prepDenseIn h5 input raw hQLe' (Nat.le_trans hmReachLe' hm'Le) hCap517 hBits517 t12a hDt12aSz
      hR5_12a hR6_12a hInStart12a hInSrc12a
  let p2b := prepDenseInCode (hi := hi) (hw := hw) h5
  obtain ⟨hPos12ab, hLast12ab, t12ab, _, _, hDt12ab, hPc12ab, hRun12ab, _⟩ :=
    run_joinHalt_end p12a p2b hPos12a (prepDenseInCode_pos h5) hLast12a (prepDenseInCode_last h5)
      hRun12a hPc12a rfl rfl hRun2b pct2b
  -- Check remaining obligations on t12ab
  have hDt12abSz : t12ab.data.size = workCap := by rw [hDt12ab, dt2bSz]
  have hDenseInEq : prefixDenseInBase (prefixCapV14 n m) = 384 * (n + m + 1) :=
    prefixDenseInBase_prefixCap n m
  have hSrcPred' : ∀ v k, 1 ≤ v → v < Q → inStart v ≤ k → k < inStart (v + 1) → inSrc k < v := by
    intro v k _ hvQ hkLo hkHi
    obtain ⟨u, hu⟩ := hInSrc ⟨v, hvQ⟩ k hkLo hkHi
    have huVal : inSrc k = u.val := by
      cases hc : t2a_sub.data[inSrcBase g'.vertexCount g'.arcCount + k]? with
      | none => rw [hc] at hu; cases hu
      | some w =>
        have : w.val = u.val := Option.some.inj (by rw [hc] at hu; exact hu)
        dsimp only [inSrc]; rw [hc]; exact this
    have hArcG : g'.HasArc (dense[u.val]'u.isLt) (dense[v]'hvQ) :=
      (hArcIff u ⟨v, hvQ⟩).mpr ⟨k, hkLo, hkHi, hu⟩
    rw [huVal]
    exact hDTopo u ⟨v, hvQ⟩ hArcG
  have hDenseDigraph' : ∀ u v : Fin Q,
      (denseDigraph Q inStart inSrc).HasArc u v ↔ g'.HasArc (dense[u.val]'u.isLt) (dense[v.val]'v.isLt) := by
    intro u v
    rw [RamDomBuild.denseDigraph_hasArc_iff]
    constructor
    · rintro ⟨_, k, hkLo, hkHi, hkEq⟩
      obtain ⟨u', hu'⟩ := hInSrc v k hkLo hkHi
      have hu'Val : inSrc k = u'.val := by
        cases hc : t2a_sub.data[inSrcBase g'.vertexCount g'.arcCount + k]? with
        | none => rw [hc] at hu'; cases hu'
        | some w =>
          have : w.val = u'.val := Option.some.inj (by rw [hc] at hu'; exact hu')
          dsimp only [inSrc]; rw [hc]; exact this
      have hEqU : u'.val = u.val := by rw [← hu'Val]; exact hkEq
      have hu'' : (t2a_sub.data[inSrcBase g'.vertexCount g'.arcCount + k]?).map Fin.val = some u.val := by
        rw [← hEqU]; exact hu'
      exact (hArcIff u v).mpr ⟨k, hkLo, hkHi, hu''⟩
    · intro hArc
      have huv : u.val < v.val := hDTopo u v hArc
      obtain ⟨k, hkLo, hkHi, hkAt⟩ := (hArcIff u v).mp hArc
      refine ⟨by omega, k, hkLo, hkHi, ?_⟩
      cases hc : t2a_sub.data[inSrcBase g'.vertexCount g'.arcCount + k]? with
      | none => rw [hc] at hkAt; cases hkAt
      | some w =>
        have : w.val = u.val := Option.some.inj (by rw [hc] at hkAt; exact hkAt)
        dsimp only [inSrc]; rw [hc]; exact this
  have hStartMono' : ∀ v < Q, inStart v ≤ inStart (v + 1) := fun v _ =>
    denseInPrefix_mono g' dense (Nat.le_succ v)
  have hNonemptyRow' : ∀ v, 1 ≤ v → v < Q → inStart v < inStart (v + 1) := by
    intro v hv1 hvQ
    have hvReach := hDReach v hvQ
    have hvNe : dense[v]'hvQ ≠ ⟨r.val, r.isLt⟩ := by
      rw [← hD0]
      intro e
      have hNodup := denseVertices_nodup g' ⟨r.val, r.isLt⟩ order hTopo
      have := nodup_getElem_inj_local hNodup hvQ (denseVertices_length_pos g' ⟨r.val, r.isLt⟩ order hTopo) e
      omega
    obtain ⟨uOrig, huReach, huArc⟩ := initiallyReachable_pred_of_ne hvReach hvNe
    have huMem : uOrig ∈ dense := (denseVertices_mem_iff g' ⟨r.val, r.isLt⟩ order hTopo uOrig).mpr huReach
    obtain ⟨ui, huiLt, huiEq⟩ := List.mem_iff_getElem.mp huMem
    have hArc' : g'.HasArc (dense[ui]'huiLt) (dense[v]'hvQ) := by rw [huiEq]; exact huArc
    obtain ⟨k, hkLo, hkHi, _⟩ := (hArcIff ⟨ui, huiLt⟩ ⟨v, hvQ⟩).mp hArc'
    dsimp only [inStart]
    exact Nat.lt_of_le_of_lt hkLo hkHi
  have hStTot : st1 + st1b + k2a + st2b ≤ 3000 * (n + m + 1) + 210 := by
    dsimp only [n, m] at hSt1 hSt1b hSt2a' hk2a hSt2b
    omega
  refine ⟨⟨st1 + st1b + k2a + st2b, t12ab, hStTot, hPos12ab, hLast12ab,
      hRun12ab, hPc12ab, hDt12abSz, g', hnEq, hm'Le, acyc',
      fun failed target => by
        exact hSurv0 (fun x => failed ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hnEq⟩) target,
      order, hlen, hTopo, mReach, hmReachLe', inStart, inSrc, hQPos, hQLe', hD0,
      hDReach, hDenseDigraph', hDTopo, hInBounds.1, hInBounds.2, hStartMono', hNonemptyRow', hSrcPred',
      fun i hi' => by
        rw [hDt12ab, h2bFr _ (by unfold denseToOrigBase; omega) (by unfold denseToOrigBase; omega)
          (by unfold denseToOrigBase gtPtrSlotV14; omega)
          (Or.inl (by rw [hDenseInEq]; unfold denseToOrigBase; omega))]
        rw [hDt12a, hLow2a _ (by unfold denseToOrigBase prefixCapV14; omega)]
        simpa [denseToOrigBase, hnEq] using hDToO i hi',
      fun v hv => by
        rw [hDt12ab, h2bFr _ (by unfold origToDensePlusOneBase; omega) (by unfold origToDensePlusOneBase; omega)
          (by unfold origToDensePlusOneBase gtPtrSlotV14; omega)
          (Or.inl (by rw [hDenseInEq]; unfold origToDensePlusOneBase; omega))]
        rw [hDt12a, hLow2a _ (by unfold origToDensePlusOneBase prefixCapV14; omega)]
        have hvMem : v ∈ dense := (denseVertices_mem_iff g' ⟨r.val, r.isLt⟩ order hTopo v).mpr hv
        obtain ⟨i, hi', hiEq⟩ := List.mem_iff_getElem.mp hvMem
        have hIdx : dense.idxOf v = i := by
          rw [← hiEq]; exact List.Nodup.idxOf_getElem (denseVertices_nodup g' ⟨r.val, r.isLt⟩ order hTopo) i hi'
        rw [hIdx, ← hiEq]
        simpa [origToDensePlusOneBase, hnEq] using hOToDReach i hi',
      fun v hv => by
        rw [hDt12ab, h2bFr _ (by unfold origToDensePlusOneBase; omega) (by unfold origToDensePlusOneBase; omega)
          (by unfold origToDensePlusOneBase gtPtrSlotV14; omega)
          (Or.inl (by rw [hDenseInEq]; unfold origToDensePlusOneBase; omega))]
        rw [hDt12a, hLow2a _ (by unfold origToDensePlusOneBase prefixCapV14; omega)]
        simpa [origToDensePlusOneBase, hnEq] using hOToDUnreach v hv,
      by rw [hDt12ab]; exact h2b0,
      by rw [hDt12ab]; exact h2b1,
      hGtArenaLt,
      by rw [hDt12ab]; exact h2bGt,
      by rw [hDt12ab]; exact h2bQ,
      by rw [hDt12ab]; exact h2bM,
      fun i hiQ => by rw [hDt12ab]; exact h2bStart i hiQ,
      fun k hk => by rw [hDt12ab]; exact h2bSrc k hk,
      hPrefBits, hHiOut, filtIn, rawFilt,
      fun j hj => by
        have hjBnd : j < 4 + n + 2 * m := by
          have : j < rawDagInputCap g.vertexCount g'.arcCount := hj
          unfold rawDagInputCap at this; dsimp only [n, m]; omega
        have hGe : 512 * (n + m + 1) ≤ filtBaseV14 g.vertexCount g.arcCount + j := by
          unfold filtBaseV14; dsimp only [n, m]; omega
        have hNeGt : filtBaseV14 g.vertexCount g.arcCount + j ≠ gtPtrSlotV14 n m := by
          unfold filtBaseV14 gtPtrSlotV14; dsimp only [n, m]; omega
        have hNotDense : prefixDenseInBase (prefixCapV14 n m) + 3 + Q + mReach ≤ filtBaseV14 g.vertexCount g.arcCount + j := by
          rw [hDenseInEq]; unfold filtBaseV14; dsimp only [n, m]; omega
        rw [hDt12ab, h2bFr _ (by omega) (by omega) hNeGt (Or.inr hNotDense)]
        rw [hDt12a, hHigh2a _ (by unfold prefixCapV14 filtBaseV14; dsimp only [n, m]; omega)]
        exact hFilt1ab j hj⟩⟩

private structure Stages1to3Result {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {g : Digraph} (r : Fin g.vertexCount)
    (h32 : 32 ≤ 2 ^ bits) (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 g.vertexCount g.arcCount ≤ workCap)
    (hGtInFit : gtSubInCapV14 g.vertexCount g.arcCount ≤ 2 ^ bits)
    (hGtWorkFit : gtSubWorkCapV14 g.vertexCount ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 g.vertexCount g.arcCount < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s₀ : State (layout16 bits inputCap workCap hi hw)) : Type where
  stFront : Nat
  tFront : State (layout16 bits inputCap workCap hi hw)
  stBound : stFront ≤ 97000 * ((g.vertexCount + g.arcCount + 1) * L g.vertexCount)
  hRun : run (v14FrontCode (hi := hi) (hw := hw) g.vertexCount g.arcCount h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt)
    input stFront (Phase.initial s₀) = some ⟨tFront, stFront⟩
  hPc : tFront.pc =
    (v14FrontCode (hi := hi) (hw := hw) g.vertexCount g.arcCount h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt).size - 1
  hSz : tFront.data.size = workCap
  g' : Digraph
  hnEq : g'.vertexCount = g.vertexCount
  hmLe : g'.arcCount ≤ g.arcCount
  acyc' : g'.IsAcyclic
  hSurv : ∀ failed target,
    g'.SurvivingPath (fun x => failed ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hnEq⟩)
      ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ target ↔
      g.SurvivingPath failed r ⟨target.val, Nat.lt_of_lt_of_eq target.isLt hnEq⟩
  order : List (Fin g'.vertexCount)
  hlen : order.length = g'.vertexCount
  hTopo : g'.IsTopologicalList order
  mReach : Nat
  hmReachLe : mReach ≤ g'.arcCount
  inStart : Nat → Nat
  inSrc : Nat → Nat
  qPos : 1 ≤ (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
  qLe : (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length ≤ g.vertexCount
  hDense0 : (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[0]'(
    denseVertices_length_pos g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo) =
    ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩
  hDenseReach : ∀ i (hi' : i < (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length),
    g'.InitiallyReachable ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩
      ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[i]'hi')
  hDenseDigraph : ∀ u v : Fin (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    (denseDigraph (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length inStart inSrc).HasArc u v ↔
      g'.HasArc ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[u.val]'u.isLt)
        ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[v.val]'v.isLt)
  hDenseToOrig : ∀ i (hi' : i < (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length),
    (tFront.data[denseToOrigBase g.vertexCount g'.arcCount + i]?).map Fin.val =
      some ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[i]'hi').val
  hOrigToDenseReach : ∀ v : Fin g'.vertexCount,
    g'.InitiallyReachable ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ v →
    (tFront.data[origToDensePlusOneBase g.vertexCount g'.arcCount + v.val]?).map Fin.val =
      some ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).idxOf v + 1)
  hOrigToDenseUnreach : ∀ v : Fin g'.vertexCount,
    ¬ g'.InitiallyReachable ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ v →
    (tFront.data[origToDensePlusOneBase g.vertexCount g'.arcCount + v.val]?).map Fin.val = some 0
  S : StaticTreeSlice tFront.data (prefixTreeBase (prefixCapV14 g.vertexCount g.arcCount)) g'
    ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩
    (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)
  hMatches : MatchesPackedLayout S
  hFlat : ∀ d, (S.ramQuotient d).IsFlat
  hR0 : (reg tFront rZero).val = 0
  hR1 : (reg tFront rOne).val = 1
  hR5 : (reg tFront r5).val = (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
  hR6 : (reg tFront r6).val = prefixTreeBase (prefixCapV14 g.vertexCount g.arcCount)
  hPrefBits : prefixCapV14 g.vertexCount g.arcCount ≤ 2 ^ bits
  hHiOut : rawDagInputCap g.vertexCount g'.arcCount ≤ 2 ^ bits
  filtIn : Input (layout16 bits (rawDagInputCap g.vertexCount g'.arcCount) (prefixCapV14 g.vertexCount g.arcCount) hHiOut hPrefBits)
  rawFilt : RawDagInput filtIn g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩
  hFiltMem : ∀ j < rawDagInputCap g.vertexCount g'.arcCount,
    tFront.data[filtBaseV14 g.vertexCount g.arcCount + j]? = filtIn.words[j]?
  hGtAt : (tFront.data[gtPtrSlotV14 g.vertexCount g.arcCount]?).map Fin.val =
    some (gtArenaBaseV14 g.vertexCount g.arcCount)
  parent : Fin (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length →
    Fin (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
  depth : Fin (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length → Nat
  hParEq : S.domParent = parent
  hDepEq : S.domDepth = depth
  hParSpec : Digraph.ParentSpec
    (denseDigraph (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length inStart inSrc)
    ⟨0, qPos⟩ parent
  hTree : ValidDepthTree ⟨0, qPos⟩ parent depth
  hArenaLe : globalTreeWorkCap (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length ≤
    gtSubWorkCapV14 g.vertexCount
  hWordGt : globalTreeWorkCap (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length <
    2 ^ bits
  hRetainedLe : (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
    (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12 ≤ gtSubWorkCapV14 g.vertexCount
  hGtMin : 21 * (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length + 6 + 12 ≤
    (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12
  hFirstAt : (tFront.data[gtArenaBaseV14 g.vertexCount g.arcCount +
    (21 * (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length + 6 - 2)]?).map Fin.val =
    some (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).firstBase
  hVisitsAt : (tFront.data[gtArenaBaseV14 g.vertexCount g.arcCount +
    (21 * (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length + 6 - 1)]?).map Fin.val =
    some (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).visitBase
  hAddrs : RamTreeLayoutInit.AddressWords (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
    (21 * (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length + 6)
    (tFront.data.extract (gtArenaBaseV14 g.vertexCount g.arcCount)
      (gtArenaBaseV14 g.vertexCount g.arcCount + ((globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
        (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12)))
  hSrcs : RamStaticTreeFinish.SourceAddresses
    (globalSource (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length)
    (21 * (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length + 6)
    (tFront.data.extract (gtArenaBaseV14 g.vertexCount g.arcCount)
      (gtArenaBaseV14 g.vertexCount g.arcCount + ((globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
        (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12)))
  earlier : ∀ v : Fin (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    v ≠ ⟨0, qPos⟩ → (parent v).val < v.val
  hRetainedSz : (tFront.data.extract (gtArenaBaseV14 g.vertexCount g.arcCount)
    (gtArenaBaseV14 g.vertexCount g.arcCount + ((globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12))).size =
    (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12
  hLevelPayload : Nonempty (RamLevelQuery.Payload (depth := depth)
    (hi := globalTree_retained_fits qPos hArenaLe hWordGt)
    (hw := globalTree_retained_fits qPos hArenaLe hWordGt)
    ⟨tFront.data.extract (gtArenaBaseV14 g.vertexCount g.arcCount)
      (gtArenaBaseV14 g.vertexCount g.arcCount + ((globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
        (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12)), hRetainedSz⟩
    (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header
    (buildEulerColumns hTree) (RamTreeRecords.Build.ladderOrder earlier)
    (blockWidth_pos (RamStaticTreeBanks.tourWords (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length))
    (by have := qPos; omega))
  hEulerPayload : RamStaticEulerTables.QueryPayload
    (hi := globalTree_retained_fits qPos hArenaLe hWordGt)
    (hw := globalTree_retained_fits qPos hArenaLe hWordGt)
    (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).euler
    ⟨tFront.data.extract (gtArenaBaseV14 g.vertexCount g.arcCount)
      (gtArenaBaseV14 g.vertexCount g.arcCount + ((globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
        (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12)), hRetainedSz⟩
    (fun i => depth ((buildEulerColumns hTree).vertex i))
    (blockWidth_pos (RamStaticTreeBanks.tourWords (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length))
    (Fin.pos ((buildEulerColumns hTree).first ⟨0, qPos⟩))
  hEulerCols : RamEulerLCA.Columns (buildEulerColumns hTree)
    (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).firstBase
    (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).visitBase
    (tFront.data.extract (gtArenaBaseV14 g.vertexCount g.arcCount)
      (gtArenaBaseV14 g.vertexCount g.arcCount + ((globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
        (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12)))
  childStart : Nat → Nat
  hCsMono : ∀ d < (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    childStart d ≤ childStart (d + 1) ∧
    childStart (d + 1) ≤ (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length - 1
  hCsAt : ∀ d ≤ (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    (tFront.data[prefixTreeBase (prefixCapV14 g.vertexCount g.arcCount) +
      7 * (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length + d]?).map Fin.val =
      some (childStart d)
  hGtSliceEq : ∀ j < (globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
      (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12,
    (tFront.data.extract (gtArenaBaseV14 g.vertexCount g.arcCount)
      (gtArenaBaseV14 g.vertexCount g.arcCount + ((globalBanks (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length
        (gtSubWorkCapV14 g.vertexCount) qPos hArenaLe).header + 12)))[j]? =
      tFront.data[gtArenaBaseV14 g.vertexCount g.arcCount + j]?
  hDenseTopo : ∀ u v : Fin (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    g'.HasArc ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[u.val]'u.isLt)
      ((denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo)[v.val]'v.isLt) →
    u.val < v.val
  hTreeGtEq : ∀ j < 11 * (denseVertices g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hnEq.symm⟩ order hTopo).length,
    tFront.data[gtArenaBaseV14 g.vertexCount g.arcCount + j]? =
      tFront.data[prefixTreeBase (prefixCapV14 g.vertexCount g.arcCount) + j]?

private theorem run_v14Stages1to3 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {g : Digraph} (r : Fin g.vertexCount)
    (h32 : 32 ≤ 2 ^ bits) (hWorkCap : workCap = masterWorkCapV14 g.vertexCount g.arcCount)
    (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 g.vertexCount g.arcCount ≤ workCap)
    (hGtInFit : gtSubInCapV14 g.vertexCount g.arcCount ≤ 2 ^ bits)
    (hGtWorkFit : gtSubWorkCapV14 g.vertexCount ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 g.vertexCount g.arcCount < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (raw : RawDagInput input g r) (red : g.IsReducibleFrom r)
    (s₀ : State (layout16 bits inputCap workCap hi hw)) (hs0 : s₀.data.size = workCap) :
    Nonempty (Stages1to3Result r h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt input s₀) := by
  let n := g.vertexCount
  let m := g.arcCount
  have h16 : 16 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide) h32
  obtain ⟨r12⟩ := run_v14Stages1to2ab r h32 hWorkCap hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt input raw red s₀ hs0
  let g' := r12.g'
  let r' : Fin g'.vertexCount := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r12.hnEq.symm⟩
  let dense := denseVertices g' r' r12.order r12.hTopo
  let Q := dense.length
  let cap := prefixCapV14 n m
  let denseInBase := prefixDenseInBase cap
  let treeBase := prefixTreeBase cap
  let gtArena := gtArenaBaseV14 n m
  have hDenseInEq : denseInBase = 384 * (n + m + 1) := prefixDenseInBase_prefixCap n m
  have hTreeEq : treeBase = 128 * (n + m + 1) := prefixTreeBase_prefixCap n m
  have hCap517 : 517 * (n + m + 1) ≤ workCap := by rw [hWorkCap]; unfold masterWorkCapV14; omega
  have hGtFitEnd : gtArena + gtSubWorkCapV14 n ≤ workCap := by
    rw [hWorkCap]; dsimp only [gtArena, n, m]; unfold gtArenaBaseV14 gtSubWorkCapV14 masterWorkCapV14; omega
  -- Stage 3: lifted globalStaticTreePhase
  let subL := PaperB.RamForestProgram.layout bits (gtSubInCapV14 n m) (gtSubWorkCapV14 n) hGtInFit hGtWorkFit
  have hSubInFit : denseInBase + gtSubInCapV14 n m ≤ workCap := by
    rw [hDenseInEq, hWorkCap]; dsimp only [n, m]; unfold gtSubInCapV14 masterWorkCapV14; omega
  let subIn : Input subL :=
    { words := r12.t12ab.data.extract denseInBase (denseInBase + gtSubInCapV14 n m)
      size_eq := by rw [Array.size_extract, r12.hSz, Nat.min_eq_left hSubInFit, Nat.add_sub_cancel_left] }
  have hSubInAt : ∀ j < gtSubInCapV14 n m, subIn.words[j]? = r12.t12ab.data[denseInBase + j]? := by
    intro j hj
    dsimp only [subIn]
    rw [Array.getElem?_extract, Nat.min_eq_left (by rw [r12.hSz]; exact hSubInFit), ite_eq_left (by omega)]
  have hQLe : Q ≤ n := r12.qLe
  have hmReachLe : r12.mReach ≤ m := Nat.le_trans r12.hmReachLe r12.hmLe
  have spec : DenseIncomingSpec subIn Q r12.mReach r12.inStart r12.inSrc :=
    { qPos := r12.qPos
      inBounds := by dsimp only [subL, PaperB.RamForestProgram.layout]; unfold gtSubInCapV14; omega
      workBounds := by dsimp only [subL, PaperB.RamForestProgram.layout]; unfold gtSubWorkCapV14; omega
      word0 := by
        rw [hSubInAt 0 (by unfold gtSubInCapV14; omega), Nat.add_zero]
        exact r12.hDenseInQ
      word1 := by
        rw [hSubInAt 1 (by unfold gtSubInCapV14; omega)]
        exact r12.hDenseInM
      startZero := r12.hStartZero
      startEnd := r12.hStartEnd
      startMono := r12.hStartMono
      nonemptyRow := r12.hNonemptyRow
      srcPred := r12.hSrcPred
      startCell := fun i hiQ => by
        rw [hSubInAt (2 + i) (by unfold gtSubInCapV14; omega), ← Nat.add_assoc]
        exact r12.hDenseInStart i hiQ
      srcCell := fun k hk => by
        rw [hSubInAt (3 + Q + k) (by unfold gtSubInCapV14; omega)]
        dsimp only [denseInBase, cap, Q, dense, r', g']
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        exact r12.hDenseInSrc k hk }
  have hArenaLe : globalTreeWorkCap Q ≤ gtSubWorkCapV14 n := by
    unfold globalTreeWorkCap gtSubWorkCapV14; omega
  have hGtWorkCapLe : gtSubWorkCapV14 n ≤ workCap := by
    rw [hWorkCap]; dsimp only [n, m]; unfold gtSubWorkCapV14 masterWorkCapV14; omega
  have hWordGt : globalTreeWorkCap Q < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_trans hArenaLe hGtWorkCapLe) hBits
  let B := globalBanks Q (gtSubWorkCapV14 n) r12.qPos hArenaLe
  have hRetainedBits : B.header + 12 ≤ 2 ^ bits :=
    globalTree_retained_fits r12.qPos hArenaLe hWordGt
  let subStart : State subL :=
    { regs := r12.t12ab.regs.extract 0 15
      data := r12.t12ab.data.extract gtArena (gtArena + gtSubWorkCapV14 n)
      pc := 0
      regs_size := by rw [Array.size_extract, r12.t12ab.regs_size]; change min 15 16 - 0 = 15; decide
      data_size := by rw [Array.size_extract, r12.hSz, Nat.min_eq_left hGtFitEnd, Nat.add_sub_cancel_left] }
  obtain ⟨t3_sub, _, work3_sub, parent, depth, hW3Le, hRun3_sub, _, _, hParSpec, hTree, earlier,
      hP3_par, hP3_dep, hP3_ent, hP3_stp, hP3_de, hCols11, hAddrs3, hSrcs3, hRetLe, fits3,
      hLvl3, hEul3, hCol3⟩ :=
    run_globalStaticTree_cols spec h16 hArenaLe hWordGt subStart (queryFit := hRetainedBits)
  have hDenseInLt : denseInBase < 2 ^ bits :=
    Nat.lt_of_le_of_lt (by rw [hDenseInEq]; exact Nat.le_trans (by omega) hCap517) hBits
  have hGtArenaLt : gtArena < 2 ^ bits := r12.hGtArenaLt
  let inPtrAddr : Word bits := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 32) h32⟩
  let dataPtrAddr : Word bits := ⟨gtPtrSlotV14 n m, hGtSlotLt⟩
  have hCfg : SliceConfig subL (layout16 bits inputCap workCap hi hw) inPtrAddr dataPtrAddr
      denseInBase gtArena subIn r12.t12ab.data :=
    { inBaseLt := hDenseInLt
      dataBaseLt := hGtArenaLt
      inPtr_lt := by dsimp only [inPtrAddr]; omega
      dataPtr_lt := by dsimp only [dataPtrAddr, n, m]; unfold gtPtrSlotV14; omega
      inFit := hSubInFit
      dataFit := hGtFitEnd
      inPtr_at := r12.hPtr0
      dataPtr_at := r12.hGtAt
      inPtr_outside := Or.inl (by dsimp only [inPtrAddr, gtArena]; unfold gtArenaBaseV14; omega)
      dataPtr_outside := Or.inl (by dsimp only [dataPtrAddr, gtArena, n, m]; unfold gtPtrSlotV14 gtArenaBaseV14; omega)
      slices_disjoint := Or.inl (by rw [hDenseInEq]; dsimp only [subL, PaperB.RamForestProgram.layout, gtArena, n, m]; unfold gtSubInCapV14 gtArenaBaseV14; omega)
      inSlice_eq := fun j hj => (hSubInAt j hj).symm }
  have hSubReg : subL.registerCount = 15 := rfl
  have hBigReg : (layout16 bits inputCap workCap hi hw).registerCount = 15 + 1 := rfl
  have hSim : SliceSim hSubReg hBigReg gtArena 0 r12.t12ab.data (Phase.initial subStart) (Phase.initial r12.t12ab) :=
    { pc_eq := rfl
      regs_eq := fun i => by
        change r12.t12ab.regs[i.val]? = (r12.t12ab.regs.extract 0 15)[i.val]?
        rw [Array.getElem?_extract, r12.t12ab.regs_size]
        simp
      dataSlice_eq := fun j hj => by
        dsimp only [subL, PaperB.RamForestProgram.layout] at hj
        change r12.t12ab.data[gtArena + j]? = (r12.t12ab.data.extract gtArena (gtArena + gtSubWorkCapV14 n))[j]?
        rw [Array.getElem?_extract, Nat.min_eq_left (by rw [r12.hSz]; exact hGtFitEnd), ite_eq_left (by omega)]
      frame_eq := fun _ _ => rfl }
  let gtCode := (globalStaticTreePhase (hi := hGtInFit) (hw := hGtWorkFit) h16).code
  let p3 := liftProgram (regs := 15) (subL := subL) (bigL := layout16 bits inputCap workCap hi hw)
    hSubReg hBigReg inPtrAddr dataPtrAddr gtCode
  obtain ⟨st3, t3, _, hSt3Le, hRun3, _, _, hPc3Raw, _, hData3, hFrame3⟩ :=
    liftProgram_run hSubReg hBigReg gtCode subIn input inPtrAddr dataPtrAddr denseInBase gtArena
      work3_sub (Phase.initial subStart) ⟨t3_sub, work3_sub⟩ (Phase.initial r12.t12ab)
      hRun3_sub hCfg hSim
  have hPos3 : 0 < p3.size := by dsimp only [p3]; rw [liftProgram_size]; omega
  have hLast3 : p3[p3.size - 1]? = some .halt := by
    have hIdx : p3.size - 1 = 4 * gtCode.size := by dsimp only [p3]; rw [liftProgram_size]; omega
    rw [hIdx]
    exact liftProgram_exit hSubReg hBigReg inPtrAddr dataPtrAddr gtCode
  have hPc3 : t3.pc = p3.size - 1 := by
    rw [hPc3Raw]; dsimp only [p3]; rw [liftProgram_size]; omega
  let p12ab := v14Code12ab (hi := hi) (hw := hw) n m h32 hBits hPrefFit
  obtain ⟨hPos123, hLast123, t123, _, _, hDt123, hPc123, hRun123, _⟩ :=
    run_joinHalt_end p12ab p3 r12.hCode12abPos hPos3 r12.hCode12abLast hLast3
      r12.hRun r12.hPc rfl rfl hRun3 hPc3
  -- Stage 3b: stage3bCode
  have h11Q : 11 * Q < 2 ^ bits := by
    have : 11 * Q < workCap := by rw [hWorkCap]; unfold masterWorkCapV14; omega
    exact Nat.lt_of_lt_of_le this (Nat.le_of_lt hBits)
  have hGt11Q : gtArena + 11 * Q ≤ workCap := by
    have : 11 * Q ≤ gtSubWorkCapV14 n := by unfold gtSubWorkCapV14; omega
    omega
  have hTree11Q : treeBase + 11 * Q ≤ workCap := by
    rw [hTreeEq, hWorkCap]; dsimp only [n, m]; unfold masterWorkCapV14; omega
  have hDisj3b : gtArena + 11 * Q ≤ treeBase ∨ treeBase + 11 * Q ≤ gtArena :=
    Or.inr (by rw [hTreeEq]; dsimp only [gtArena, n, m]; unfold gtArenaBaseV14; omega)
  have h0_123 : t123.data[0]? = some ⟨denseInBase, hDenseInLt⟩ := by
    rw [hDt123, hFrame3 0 (Or.inl (by dsimp only [gtArena]; unfold gtArenaBaseV14; omega))]; exact r12.hPtr0
  have hQ_123 : (t123.data[denseInBase]?).map Fin.val = some Q := by
    rw [hDt123, hFrame3 denseInBase (Or.inl (by rw [hDenseInEq]; dsimp only [gtArena, n, m]; unfold gtArenaBaseV14; omega))]; exact r12.hDenseInQ
  have hTree_123 : t123.data[1]? = some ⟨treeBase, by
      exact Nat.lt_of_le_of_lt (by rw [hTreeEq]; exact Nat.le_trans (by omega) hCap517) hBits⟩ := by
    rw [hDt123, hFrame3 1 (Or.inl (by dsimp only [gtArena]; unfold gtArenaBaseV14; omega))]; exact r12.hPtr1
  have hTreeMap_123 : (t123.data[1]?).map Fin.val = some treeBase := by rw [hTree_123]; rfl
  have hGtAt_123 : (t123.data[gtPtrSlotV14 n m]?).map Fin.val = some gtArena := by
    rw [hDt123, hFrame3 (gtPtrSlotV14 n m) (Or.inl (by dsimp only [gtArena, n, m]; unfold gtPtrSlotV14 gtArenaBaseV14; omega))]
    dsimp only [gtArena, n, m]
    change Option.map Fin.val r12.t12ab.data[gtPtrSlotV14 g.vertexCount g.arcCount]? =
      some (gtArenaBaseV14 g.vertexCount g.arcCount)
    rw [r12.hGtAt]
    rfl
  obtain ⟨st3b, t3b, hSt3b, hRun3b, pct3b, _, hR0_3b, hR1_3b, hR5_3b, hR6_3b, hCp3b, hFr3b⟩ :=
    run_stage3b n m h32 hGtSlotLt input hDenseInLt h11Q hGt11Q hTree11Q hDisj3b t123
      h0_123 hQ_123 hTreeMap_123 hGtAt_123
  let p3b := stage3bCode (hi := hi) (hw := hw) n m h32 hGtSlotLt
  let p123 := joinHalt p12ab p3 r12.hCode12abPos
  obtain ⟨_, _, tFront, _, hRegF, hDtF, hPcF, hRunF, _⟩ :=
    run_joinHalt_end p123 p3b hPos123 (stage3bCode_pos n m h32 hGtSlotLt) hLast123 (stage3bCode_halt n m h32 hGtSlotLt)
      hRun123 hPc123 rfl rfl hRun3b pct3b
  have hGtPreserve : ∀ j < gtSubWorkCapV14 n, tFront.data[gtArena + j]? = t3_sub.data[j]? := by
    intro j hj
    rw [hDtF, hFr3b (gtArena + j) (Or.inr (by rw [hTreeEq]; dsimp only [gtArena, n, m]; unfold gtArenaBaseV14; omega)),
      hDt123, hData3 j hj]
  have hTreeCopy : ∀ j < 11 * Q, tFront.data[treeBase + j]? = t3_sub.data[j]? := by
    intro j hj
    have h11 : 11 * Q ≤ gtSubWorkCapV14 n := by unfold gtSubWorkCapV14; omega
    rw [hDtF, hCp3b j hj, hDt123, hData3 j (Nat.lt_of_lt_of_le hj h11)]
  have hBeforeTree : ∀ addr < treeBase, tFront.data[addr]? = r12.t12ab.data[addr]? := by
    intro addr haddr
    rw [hDtF, hFr3b addr (Or.inl haddr), hDt123, hFrame3 addr (Or.inl (by
      have : treeBase ≤ gtArena := by rw [hTreeEq]; dsimp only [gtArena, n, m]; unfold gtArenaBaseV14; omega
      omega))]
    rfl
  have hGtSlotFront : (tFront.data[gtPtrSlotV14 n m]?).map Fin.val = some gtArena := by
    rw [hDtF, hFr3b (gtPtrSlotV14 n m) (Or.inr (by rw [hTreeEq]; dsimp only [gtArena, n, m]; unfold gtPtrSlotV14; omega)), hGtAt_123]
  have hRetLe' : B.header + 12 ≤ gtSubWorkCapV14 n := Nat.le_trans hRetLe hArenaLe
  have hGtMin' : 21 * Q + 6 + 12 ≤ B.header + 12 := by
    dsimp only [B, globalBanks]
    unfold RamStaticTreeBanks.banks RamStaticTreeBanks.placement
    simp only [id_eq, globalSource]
    omega
  have hGtMin22 : 21 * Q + 22 ≤ B.header + 12 := by
    dsimp only [B, globalBanks]
    unfold RamStaticTreeBanks.banks RamStaticTreeBanks.placement
    simp only [id_eq, globalSource]
    omega
  have hRetSz : (tFront.data.extract gtArena (gtArena + (B.header + 12))).size = B.header + 12 := by
    have hFitB : gtArena + (B.header + 12) ≤ workCap := by
      have : gtArena + gtSubWorkCapV14 n ≤ workCap := hGtFitEnd
      omega
    rw [Array.size_extract, hDtF, t3b.data_size, Nat.min_eq_left hFitB, Nat.add_sub_cancel_left]
  have hGtSliceEq : ∀ j < B.header + 12,
      (tFront.data.extract gtArena (gtArena + (B.header + 12)))[j]? = tFront.data[gtArena + j]? := by
    intro j hj
    have hFitB : gtArena + (B.header + 12) ≤ workCap := by
      have : gtArena + gtSubWorkCapV14 n ≤ workCap := hGtFitEnd
      omega
    rw [Array.getElem?_extract, Nat.min_eq_left (by rw [hDtF, t3b.data_size]; exact hFitB), ite_eq_left (by omega)]
  have hExtractEq :
      (⟨tFront.data.extract gtArena (gtArena + (B.header + 12)), hRetSz⟩ :
        Input (RamForestProgram.layout bits (B.header + 12) (B.header + 12) hRetainedBits hRetainedBits)) =
      RamStaticEulerSeal.prefixInput
        (hi := hRetainedBits) (hw := hRetainedBits) t3_sub.data fits3 := by
    have hW : tFront.data.extract gtArena (gtArena + (B.header + 12)) =
        (RamStaticEulerSeal.prefixInput (hi := hRetainedBits) (hw := hRetainedBits) t3_sub.data fits3).words := by
      apply Array.ext
      · rw [hRetSz]
        dsimp only [RamStaticEulerSeal.prefixInput]
        rw [Array.size_extract, Nat.min_eq_left fits3, Nat.sub_zero]
      · intro i hiL hiR
        have hiBnd : i < B.header + 12 := by simpa [hRetSz] using hiL
        have h1 := hGtSliceEq i hiBnd
        have h2 := hGtPreserve i (by omega)
        have h3 : (RamStaticEulerSeal.prefixInput (hi := hRetainedBits) (hw := hRetainedBits) t3_sub.data fits3).words[i]? =
            t3_sub.data[i]? := by
          dsimp only [RamStaticEulerSeal.prefixInput]
          rw [Array.getElem?_extract, Nat.min_eq_left fits3, Nat.sub_zero, Nat.zero_add, ite_eq_left hiBnd]
        have hEqOpt : (tFront.data.extract gtArena (gtArena + (B.header + 12)))[i]? =
            (RamStaticEulerSeal.prefixInput (hi := hRetainedBits) (hw := hRetainedBits) t3_sub.data fits3).words[i]? := by
          rw [h1, h2, ← h3]
        rwa [Array.getElem?_eq_getElem hiL, Array.getElem?_eq_getElem hiR, Option.some.injEq] at hEqOpt
    cases hp : RamStaticEulerSeal.prefixInput (hi := hRetainedBits) (hw := hRetainedBits) t3_sub.data fits3
    simp only [hp] at hW ⊢
    congr 1
  have hAddrsSlice : RamTreeLayoutInit.AddressWords Q (21 * Q + 6)
      (tFront.data.extract gtArena (gtArena + (B.header + 12))) := by
    intro i
    have hiDir : i.val < 16 := i.isLt
    have hMin := hGtMin22
    rw [hGtSliceEq _ (by omega), hGtPreserve _ (by unfold gtSubWorkCapV14; omega)]
    exact hAddrs3 i
  have hSrcsSlice : RamStaticTreeFinish.SourceAddresses (globalSource Q) (21 * Q + 6)
      (tFront.data.extract gtArena (gtArena + (B.header + 12))) := by
    have hMin := hGtMin'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ((tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 - 6]?).map Fin.val = some (globalSource Q).rank
      rw [hGtSliceEq _ (by omega), hGtPreserve _ (by unfold gtSubWorkCapV14; omega)]; exact hSrcs3.rank
    · change ((tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 - 5]?).map Fin.val = some (globalSource Q).parent
      rw [hGtSliceEq _ (by omega), hGtPreserve _ (by unfold gtSubWorkCapV14; omega)]; exact hSrcs3.parent
    · change ((tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 - 4]?).map Fin.val = some (globalSource Q).depth
      rw [hGtSliceEq _ (by omega), hGtPreserve _ (by unfold gtSubWorkCapV14; omega)]; exact hSrcs3.depth
    · change ((tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 - 2]?).map Fin.val = some (globalSource Q).first
      rw [hGtSliceEq _ (by omega), hGtPreserve _ (by unfold gtSubWorkCapV14; omega)]; exact hSrcs3.first
    · change ((tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 - 1]?).map Fin.val = some (globalSource Q).visits
      rw [hGtSliceEq _ (by omega), hGtPreserve _ (by unfold gtSubWorkCapV14; omega)]; exact hSrcs3.visits
  -- Build StaticTreeSlice on tFront.data at treeBase
  have hQPos' : 1 ≤ Q := r12.qPos
  have hParLt : ∀ v : Fin Q, 1 ≤ v.val → (parent v).val < v.val := by
    intro v hv
    exact earlier v (fun e => by rw [e] at hv; exact Nat.lt_irrefl 0 hv)
  have hStaticFit : treeBase + staticTreeWords Q ≤ tFront.data.size := by
    rw [hDtF, t3b.data_size, hTreeEq]
    change 128 * (n + m + 1) + staticTreeWords Q ≤ workCap
    rw [hWorkCap]
    unfold staticTreeWords masterWorkCapV14
    omega
  have hMPar : ∀ v : Fin Q, (tFront.data[treeBase + v.val]?).map Fin.val = some (parent v).val := fun v => by
    have hv := v.isLt; rw [hTreeCopy v.val (by omega)]; exact hP3_par v
  have hMDep : ∀ v : Fin Q, (tFront.data[treeBase + Q + v.val]?).map Fin.val = some (depth v) := fun v => by
    have hv := v.isLt
    rw [show treeBase + Q + v.val = treeBase + (Q + v.val) by omega, hTreeCopy _ (by omega)]; exact hP3_dep v
  have hMHeavy : ∀ u : Fin Q, (tFront.data[treeBase + 2 * Q + u.val]?).map Fin.val =
      some (match (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).packed.heavy.read u with
        | none => Q | some h => h.val) := fun u => by
    have hu := u.isLt
    rw [show treeBase + 2 * Q + u.val = treeBase + (2 * Q + u.val) by omega, hTreeCopy _ (by omega)]
    have hH := hCols11.heavies u
    rcases hr : (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).packed.heavy.read u with _ | hv <;>
      simpa [hr] using hH
  have hMHead : ∀ v : Fin Q, (tFront.data[treeBase + 3 * Q + v.val]?).map Fin.val =
      some ((StaticHeadSweep.tables (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).packed).head v).val := fun v => by
    have hv := v.isLt
    rw [show treeBase + 3 * Q + v.val = treeBase + (3 * Q + v.val) by omega, hTreeCopy _ (by omega)]
    exact hCols11.heads v
  have hMEnt : ∀ v : Fin Q, (tFront.data[treeBase + 4 * Q + v.val]?).map Fin.val =
      some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.entry.read v) := fun v => by
    have hv := v.isLt
    rw [show treeBase + 4 * Q + v.val = treeBase + (4 * Q + v.val) by omega, hTreeCopy _ (by omega)]; exact hP3_ent v
  have hMStp : ∀ v : Fin Q, (tFront.data[treeBase + 5 * Q + v.val]?).map Fin.val =
      some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.stop.read v) := fun v => by
    have hv := v.isLt
    rw [show treeBase + 5 * Q + v.val = treeBase + (5 * Q + v.val) by omega, hTreeCopy _ (by omega)]; exact hP3_stp v
  have hMDe : ∀ v : Fin Q,
      (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.entry.read v <
        (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.stop.read v ∧
      (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.stop.read v ≤ Q ∧
      (tFront.data[treeBase + 6 * Q +
        (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.entry.read v]?).map Fin.val =
        some v.val := fun v => by
    obtain ⟨h1, h2, h3⟩ := hP3_de v
    have h2' : (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.stop.read v ≤ Q := h2
    refine ⟨h1, h2', ?_⟩
    rw [show treeBase + 6 * Q + (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.entry.read v =
      treeBase + (6 * Q + (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.entry.read v) by omega,
      hTreeCopy _ (by omega)]
    exact h3
  have hMCsr0 : (tFront.data[treeBase + 7 * Q]?).map Fin.val = some 0 := by
    rw [show treeBase + 7 * Q = treeBase + (7 * Q) by omega, hTreeCopy _ (by omega)]; exact hCols11.csr0
  have hMCsrLast : (tFront.data[treeBase + 8 * Q]?).map Fin.val = some (Q - 1) := by
    rw [show treeBase + 8 * Q = treeBase + (8 * Q) by omega, hTreeCopy _ (by omega)]; exact hCols11.csrLast
  have hMBuckets : ∀ u : Fin Q, ∃ lo hiB : Nat,
      (tFront.data[treeBase + 7 * Q + u.val]?).map Fin.val = some lo ∧
      (tFront.data[treeBase + 7 * Q + u.val + 1]?).map Fin.val = some hiB ∧
      hiB = lo + (LabelledQuotient.bucketChildren ⟨0, hQPos'⟩ parent u).length ∧
      hiB ≤ Q - 1 ∧
      (∀ j : Nat, ∀ hj : j < (LabelledQuotient.bucketChildren ⟨0, hQPos'⟩ parent u).length,
        let c := (LabelledQuotient.bucketChildren ⟨0, hQPos'⟩ parent u)[j]'hj
        (tFront.data[treeBase + 10 * Q + 1 + lo + j]?).map Fin.val = some c.val ∧
        (tFront.data[treeBase + 8 * Q + 1 + lo + j]?).map Fin.val =
          some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.entry.read c) ∧
        (tFront.data[treeBase + 9 * Q + 1 + lo + j]?).map Fin.val =
          some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).endpoints.stop.read c)) ∧
      (∀ i j : Nat, i < j → j < hiB - lo → ∃ ei ej : Nat,
        (tFront.data[treeBase + 8 * Q + 1 + lo + i]?).map Fin.val = some ei ∧
        (tFront.data[treeBase + 8 * Q + 1 + lo + j]?).map Fin.val = some ej ∧ ei < ej) := fun u => by
    have hu := u.isLt
    obtain ⟨lo, hiB, hLo, hHi, hEq, hLeB, hKids, hStr⟩ := hCols11.buckets u
    have hEq' : hiB = lo + (LabelledQuotient.bucketChildren ⟨0, hQPos'⟩ parent u).length := hEq
    have hLeB' : hiB ≤ Q - 1 := hLeB
    refine ⟨lo, hiB, ?_, ?_, hEq', hLeB', ?_, ?_⟩
    · rw [show treeBase + 7 * Q + u.val = treeBase + (7 * Q + u.val) by omega, hTreeCopy _ (by omega)]; exact hLo
    · rw [show treeBase + 7 * Q + u.val + 1 = treeBase + (7 * Q + u.val + 1) by omega, hTreeCopy _ (by omega)]; exact hHi
    · intro j hj
      obtain ⟨hc, he, hs⟩ := hKids j hj
      refine ⟨?_, ?_, ?_⟩
      · rw [show treeBase + 10 * Q + 1 + lo + j = treeBase + (10 * Q + 1 + lo + j) by omega, hTreeCopy _ (by omega)]; exact hc
      · rw [show treeBase + 8 * Q + 1 + lo + j = treeBase + (8 * Q + 1 + lo + j) by omega, hTreeCopy _ (by omega)]; exact he
      · rw [show treeBase + 9 * Q + 1 + lo + j = treeBase + (9 * Q + 1 + lo + j) by omega, hTreeCopy _ (by omega)]; exact hs
    · intro i j hij hjB
      obtain ⟨ei, ej, hei, hej, hlt⟩ := hStr i j hij hjB
      refine ⟨ei, ej, ?_, ?_, hlt⟩
      · rw [show treeBase + 8 * Q + 1 + lo + i = treeBase + (8 * Q + 1 + lo + i) by omega, hTreeCopy _ (by omega)]; exact hei
      · rw [show treeBase + 8 * Q + 1 + lo + j = treeBase + (8 * Q + 1 + lo + j) by omega, hTreeCopy _ (by omega)]; exact hej
  let S : StaticTreeSlice tFront.data treeBase g' r' dense :=
    buildStaticTreeSlice tFront.data treeBase r12.acyc' hStaticFit r12.qPos r12.hDense0
      r12.hDenseReach r12.hDenseDigraph hParSpec hTree hParLt
      (by simpa only [Q, dense, g', r'] using hMPar)
      (by simpa only [Q, dense, g', r'] using hMDep)
      (fun u => by
        have hH := hMHeavy u
        dsimp only [Q, dense, g', r'] at hH ⊢
        rcases hr : (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).packed.heavy.read u with _ | hv <;>
          simpa [hr] using hH)
      (by simpa only [Q, dense, g', r'] using hMHead)
      (by simpa only [Q, dense, g', r'] using hMEnt)
      (by simpa only [Q, dense, g', r'] using hMStp)
      (by simpa only [Q, dense, g', r'] using hMDe)
      (by simpa only [Q, dense, g', r'] using hMCsr0)
      (by simpa only [Q, dense, g', r'] using hMCsrLast)
      (by simpa only [Q, dense, g', r'] using hMBuckets)
  have hMatches : MatchesPackedLayout S :=
    buildStaticTreeSlice_matches r12.acyc' hStaticFit r12.qPos r12.hDense0
      r12.hDenseReach r12.hDenseDigraph hParSpec hTree hParLt
      (by simpa only [Q, dense, g', r'] using hMPar)
      (by simpa only [Q, dense, g', r'] using hMDep)
      (fun u => by
        have hH := hMHeavy u
        dsimp only [Q, dense, g', r'] at hH ⊢
        rcases hr : (PackedStaticLayout.build (RamDomAndStaticTree.staticInput r12.qPos parent depth)).packed.heavy.read u with _ | hv <;>
          simpa [hr] using hH)
      (by simpa only [Q, dense, g', r'] using hMHead)
      (by simpa only [Q, dense, g', r'] using hMEnt)
      (by simpa only [Q, dense, g', r'] using hMStp)
      (by simpa only [Q, dense, g', r'] using hMDe)
      (by simpa only [Q, dense, g', r'] using hMCsr0)
      (by simpa only [Q, dense, g', r'] using hMCsrLast)
      (by simpa only [Q, dense, g', r'] using hMBuckets)
  have hFlat : ∀ d, (S.ramQuotient d).IsFlat :=
    buildStaticTreeSlice_isFlat r12.acyc' r12.hlen r12.hTopo S hMatches
  have hQLt : 1 ≤ L n := one_le_L n
  have hLqLe : L Q ≤ L n := lMono hQLe
  have hNmLe : n + m + 1 ≤ (n + m + 1) * L n := Nat.le_mul_of_pos_right _ hQLt
  have hNLe : n ≤ (n + m + 1) * L n := Nat.le_trans (by omega) hNmLe
  have hStTot : r12.st12ab + st3 + st3b ≤ 97000 * ((n + m + 1) * L n) := by
    have h1 := r12.stBound
    have h2 : work3_sub ≤ 23000 * ((n + m + 1) * L n) + 200 := by
      have : (Q + r12.mReach) * L Q ≤ (n + m + 1) * L n :=
        Nat.mul_le_mul (by omega) hLqLe
      omega
    have h3 : st3 ≤ 92000 * ((n + m + 1) * L n) + 801 := by
      change st3 ≤ 4 * work3_sub + 1 at hSt3Le
      omega
    have h4 : st3b ≤ 77 * n + 17 := by omega
    have h5n : 1 ≤ (n + m + 1) * L n := Nat.mul_pos (by omega) hQLt
    omega
  have hCsEnd : S.childStart Q = Q - 1 := by
    have hm1 := S.childStart_mem Q (Nat.le_refl Q)
    have hIdx : treeBase + 7 * dense.length + Q = treeBase + 8 * Q := by dsimp only [Q]; omega
    rw [hIdx, hMCsrLast] at hm1
    exact (Option.some.inj (by simpa [Q] using hm1)).symm
  refine ⟨⟨r12.st12ab + st3 + st3b, tFront, hStTot, hRunF, hPcF,
      by rw [hDtF, t3b.data_size], r12.g', r12.hnEq, r12.hmLe, r12.acyc',
      r12.hSurv, r12.order, r12.hlen, r12.hTopo, r12.mReach, r12.hmReachLe,
      r12.inStart, r12.inSrc, r12.qPos, r12.qLe, r12.hDense0, r12.hDenseReach,
      r12.hDenseDigraph,
      fun i hi' => by
        have : i < n := Nat.lt_of_lt_of_le hi' (by simpa [Q] using hQLe)
        rw [hBeforeTree _ (by unfold denseToOrigBase; rw [hTreeEq]; omega)]
        exact r12.hDenseToOrig i hi',
      fun v hv => by
        have : v.val < n := Nat.lt_of_lt_of_eq v.isLt r12.hnEq
        rw [hBeforeTree _ (by unfold origToDensePlusOneBase; rw [hTreeEq]; omega)]
        exact r12.hOrigToDenseReach v hv,
      fun v hv => by
        have : v.val < n := Nat.lt_of_lt_of_eq v.isLt r12.hnEq
        rw [hBeforeTree _ (by unfold origToDensePlusOneBase; rw [hTreeEq]; omega)]
        exact r12.hOrigToDenseUnreach v hv,
      S, hMatches, hFlat,
      by rw [reg_of_regs_eq hRegF rZero]; exact hR0_3b,
      by rw [reg_of_regs_eq hRegF rOne]; exact hR1_3b,
      by rw [reg_of_regs_eq hRegF r5]; exact hR5_3b,
      by rw [reg_of_regs_eq hRegF r6]; exact hR6_3b,
      r12.hPrefBits, r12.hHiOut, r12.filtIn, r12.rawFilt,
      fun j hj => by
        have hGe : treeBase + 11 * Q ≤ filtBaseV14 n m + j := by
          rw [hTreeEq]; unfold filtBaseV14; omega
        have hjB : j < 5 + n + 2 * m := by
          have : j < rawDagInputCap n g'.arcCount := hj
          have : g'.arcCount ≤ m := r12.hmLe
          unfold rawDagInputCap at *; omega
        rw [hDtF, hFr3b _ (Or.inr hGe), hDt123, hFrame3 _ (Or.inl (by
          dsimp only [gtArena, n, m]; unfold filtBaseV14 gtArenaBaseV14; omega))]
        exact r12.hFiltMem j hj,
      hGtSlotFront, parent, depth, rfl, rfl, hParSpec, hTree, hArenaLe, hWordGt, hRetLe', hGtMin',
      by
        have hQL : (denseVertices r12.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r12.hnEq.symm⟩ r12.order r12.hTopo).length ≤ n := by
          simpa only [Q, dense, g', r'] using hQLe
        rw [hGtPreserve _ (by unfold gtSubWorkCapV14; omega)]
        exact hSrcs3.first,
      by
        have hQL : (denseVertices r12.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r12.hnEq.symm⟩ r12.order r12.hTopo).length ≤ n := by
          simpa only [Q, dense, g', r'] using hQLe
        rw [hGtPreserve _ (by unfold gtSubWorkCapV14; omega)]
        exact hSrcs3.visits,
      hAddrsSlice, hSrcsSlice, earlier, hRetSz,
      by rw [hExtractEq]; exact hLvl3,
      by rw [hExtractEq]; exact hEul3,
      by
        have hExW := congrArg Input.words hExtractEq
        dsimp only [gtArena, B, Q, dense, g', r', n, m] at hExW
        rw [hExW]
        simpa only [Q, dense, g', r', n] using hCol3,
      S.childStart,
      fun d hd => ⟨S.childStart_mono d (d + 1) (Nat.le_succ d) hd, by
        have hle := S.childStart_mono (d + 1) _ hd (Nat.le_refl _)
        have hE : S.childStart _ = _ - 1 := hCsEnd
        dsimp only [Q, dense, g', r'] at hE
        omega⟩,
      fun d hd => S.childStart_mem d hd,
      hGtSliceEq,
      r12.hDenseTopo,
      fun j hj => by
        have hQL := r12.qLe
        rw [hGtPreserve j (by unfold gtSubWorkCapV14; omega), hTreeCopy j hj]⟩⟩

end Stages1to3

/-! ## Section 5: Stages 4–6 (`run_v14Stages4to6`) -/

section Stages4to6

private theorem run_adapter1_local {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} {h10 : 10 ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r)
    {Q quarter : Nat} (hEmitLt : 2 * quarter < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hr5 : (reg s r5).val = Q)
    (hr6 : (reg s r6).val = quarter) :
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run (adapter1Code (hi := hi) (hw := hw) h10) input 8 (Phase.initial s) = some ⟨t, 8⟩ ∧
      t.data = s.data ∧
      EmitterRegs g.vertexCount g.arcCount r.val Q quarter (2 * quarter) t := by
  let code := adapter1Code (hi := hi) (hw := hw) h10
  let s0 := Phase.initial s
  have hSz : code.size = 8 := rfl
  obtain ⟨wN, hwN, hwNv⟩ := word_mem_eq_of_map_val raw.hdr_n
  obtain ⟨wM, hwM, hwMv⟩ := word_mem_eq_of_map_val raw.hdr_m
  obtain ⟨wR, hwR, hwRv⟩ := word_mem_eq_of_map_val raw.hdr_r
  obtain ⟨s1, hs1, pc1, r1_0, k1, d1⟩ :=
    step16_imm code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  obtain ⟨s2, hs2, pc2, r2_1, k2, d2⟩ :=
    step16_imm code input pc1 rfl (by rw [hSz]; decide)
  have pc2' : s2.pc = 2 := by rw [pc2]
  have v2_0 : (reg s2 rZero).val = 0 := by rw [k2 rZero (by decide), r1_0]
  have v2_1 : (reg s2 rOne).val = 1 := by rw [r2_1]
  have hf2 : code[s2.pc]? = some (.loadInput rN rZero) := by rw [pc2']; rfl
  obtain ⟨s3, hs3, pc3, r3_N, k3, d3⟩ :=
    step_loadInput16 (code := code) (input := input) hf2 (by rw [pc2', hSz]; decide)
      (by rw [v2_0]; exact hwN)
  have pc3' : s3.pc = 3 := by rw [pc3, pc2']
  have v3_1 : (reg s3 rOne).val = 1 := by rw [k3 rOne (by decide), v2_1]
  have hf3 : code[s3.pc]? = some (.loadInput rM rOne) := by rw [pc3']; rfl
  obtain ⟨s4, hs4, pc4, r4_M, k4, d4⟩ :=
    step_loadInput16 (code := code) (input := input) hf3 (by rw [pc3', hSz]; decide)
      (by rw [v3_1]; exact hwM)
  have pc4' : s4.pc = 4 := by rw [pc4, pc3']
  obtain ⟨s5, hs5, pc5, r5_rt, k5, d5⟩ :=
    step16_imm code input pc4' rfl (by rw [hSz]; decide)
  have pc5' : s5.pc = 5 := by rw [pc5]
  have v5_rt : (reg s5 rRoot).val = 2 := by rw [r5_rt]
  have hf5 : code[s5.pc]? = some (.loadInput rRoot rRoot) := by rw [pc5']; rfl
  obtain ⟨s6, hs6, pc6, r6_rt, k6, d6⟩ :=
    step_loadInput16 (code := code) (input := input) hf5 (by rw [pc5', hSz]; decide)
      (by rw [v5_rt]; exact hwR)
  have pc6' : s6.pc = 6 := by rw [pc6, pc5']
  have v6_6 : (reg s6 r6).val = quarter := by
    rw [k6 r6 (by decide), k5 r6 (by decide), k4 r6 (by decide),
      k3 r6 (by decide), k2 r6 (by decide), k1 r6 (by decide)]
    exact hr6
  obtain ⟨s7, hs7, pc7, r7_7, k7, d7⟩ :=
    step16_add code input pc6' rfl (by rw [hSz]; decide)
  have pc7' : s7.pc = 7 := by rw [pc7]
  have hf7 : code[s7.pc]? = some .halt := by rw [pc7']; rfl
  have hSteps : Steps code input 7 s0 s7 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
      (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.zero _)))))))
  have hRun8 : run code input 8 s0 = some ⟨s7, 8⟩ := hSteps.halts (step_halt_at hf7)
  have hConsts : ConstRegs g.vertexCount g.arcCount r.val s7 :=
    { zero := by
        rw [k7 rZero (by decide), k6 rZero (by decide), k5 rZero (by decide),
          k4 rZero (by decide), k3 rZero (by decide)]
        exact v2_0
      one := by
        rw [k7 rOne (by decide), k6 rOne (by decide), k5 rOne (by decide),
          k4 rOne (by decide)]
        exact v3_1
      nVal := by
        rw [k7 rN (by decide), k6 rN (by decide), k5 rN (by decide),
          k4 rN (by decide), r3_N]
        exact hwNv
      mVal := by
        rw [k7 rM (by decide), k6 rM (by decide), k5 rM (by decide), r4_M]
        exact hwMv
      rootVal := by rw [k7 rRoot (by decide), r6_rt]; exact hwRv }
  refine ⟨s7, hRun8, ?_, ⟨hConsts, ?_, ?_, ?_⟩⟩
  · rw [d7, d6, d5, d4, d3, d2, d1]; rfl
  · rw [k7 r5 (by decide), k6 r5 (by decide), k5 r5 (by decide),
      k4 r5 (by decide), k3 r5 (by decide), k2 r5 (by decide), k1 r5 (by decide)]
    exact hr5
  · rw [k7 r6 (by decide)]; exact v6_6
  · rw [r7_7, add_no_wrap _ _ (by rw [v6_6]; omega), v6_6]; omega

private theorem run_adapter2_local {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {n m root Q quarter : Nat} (hLoopLt : 3 * quarter < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hEmit : EmitterRegs n m root Q quarter (2 * quarter) s) :
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run (adapter2Code (hi := hi) (hw := hw)) input 2 (Phase.initial s) = some ⟨t, 2⟩ ∧
      t.pc = (adapter2Code (hi := hi) (hw := hw)).size - 1 ∧
      t.data = s.data ∧
      RamFamilyForestLoop.LoopEntryRegs n m root Q quarter (2 * quarter) (3 * quarter) t := by
  let code := adapter2Code (hi := hi) (hw := hw)
  let s0 := Phase.initial s
  have hSz : code.size = 2 := rfl
  obtain ⟨s1, hs1, pc1, r1_8, k1, d1⟩ :=
    step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have hf1 : code[s1.pc]? = some .halt := by rw [pc1]; rfl
  have hRun2 : run code input 2 s0 = some ⟨s1, 2⟩ :=
    (Steps.cons hs1 (Steps.zero _)).halts (step_halt_at hf1)
  have hConsts : ConstRegs n m root s1 :=
    { zero := by rw [k1 rZero (by decide)]; exact hEmit.consts.zero
      one := by rw [k1 rOne (by decide)]; exact hEmit.consts.one
      nVal := by rw [k1 rN (by decide)]; exact hEmit.consts.nVal
      mVal := by rw [k1 rM (by decide)]; exact hEmit.consts.mVal
      rootVal := by rw [k1 rRoot (by decide)]; exact hEmit.consts.rootVal }
  refine ⟨s1, hRun2, pc1, d1,
    ⟨hConsts,
      by rw [k1 r5 (by decide)]; exact hEmit.qVal,
      by rw [k1 r6 (by decide)]; exact hEmit.treeBaseVal,
      by rw [k1 r7 (by decide)]; exact hEmit.emitBaseVal,
      ?_⟩⟩
  have h06 : (reg s0 r6).val = quarter := hEmit.treeBaseVal
  have h07 : (reg s0 r7).val = 2 * quarter := hEmit.emitBaseVal
  rw [r1_8, add_no_wrap _ _ (by rw [h06, h07]; omega), h06, h07]
  omega

private def staticTreeSlice_ofMem {bits : Nat} {mem₁ mem₂ : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem₁ treeBase g r dense)
    (hFit : treeBase + staticTreeWords dense.length ≤ mem₂.size)
    (hMem : ∀ k, treeBase ≤ k → k < treeBase + staticTreeWords dense.length → mem₂[k]? = mem₁[k]?) :
    StaticTreeSlice mem₂ treeBase g r dense :=
  { S with
    fit := hFit
    domParent_mem := fun v => by
      have hk := hMem (treeBase + v.val) (Nat.le_add_right _ _)
        (by unfold staticTreeWords; have := v.isLt; omega)
      rw [hk]; exact S.domParent_mem v
    domDepth_mem := fun v => by
      have hk := hMem (treeBase + dense.length + v.val) (by omega)
        (by unfold staticTreeWords; have := v.isLt; omega)
      rw [hk]; exact S.domDepth_mem v
    heavy_mem := fun v => by
      have hk := hMem (treeBase + 2 * dense.length + v.val) (by omega)
        (by unfold staticTreeWords; have := v.isLt; omega)
      rw [hk]; exact S.heavy_mem v
    head_mem := fun v => by
      have hk := hMem (treeBase + 3 * dense.length + v.val) (by omega)
        (by unfold staticTreeWords; have := v.isLt; omega)
      rw [hk]; exact S.head_mem v
    entry_mem := fun v => by
      have hk := hMem (treeBase + 4 * dense.length + v.val) (by omega)
        (by unfold staticTreeWords; have := v.isLt; omega)
      rw [hk]; exact S.entry_mem v
    stop_mem := fun v => by
      have hk := hMem (treeBase + 5 * dense.length + v.val) (by omega)
        (by unfold staticTreeWords; have := v.isLt; omega)
      rw [hk]; exact S.stop_mem v
    denseOfEntry_mem := fun k => by
      have hk := hMem (treeBase + 6 * dense.length + k.val) (by omega)
        (by unfold staticTreeWords; have := k.isLt; omega)
      rw [hk]; exact S.denseOfEntry_mem k
    childStart_mem := fun d hd => by
      have hk := hMem (treeBase + 7 * dense.length + d) (by omega)
        (by unfold staticTreeWords; have := S.qPos; omega)
      rw [hk]; exact S.childStart_mem d hd
    childEntries_mem := fun pos => by
      have hk := hMem (treeBase + (8 * dense.length + 1) + pos.val) (by omega)
        (by unfold staticTreeWords; have := pos.isLt; omega)
      rw [hk]; exact S.childEntries_mem pos
    childStops_mem := fun pos => by
      have hk := hMem (treeBase + (9 * dense.length + 1) + pos.val) (by omega)
        (by unfold staticTreeWords; have := pos.isLt; omega)
      rw [hk]; exact S.childStops_mem pos
    childIds_mem := fun pos => by
      have hk := hMem (treeBase + (10 * dense.length + 1) + pos.val) (by omega)
        (by unfold staticTreeWords; have := pos.isLt; omega)
      rw [hk]; exact S.childIds_mem pos }

private theorem matchesPackedLayout_ofMem {bits : Nat}
    {mem₁ mem₂ : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {S : StaticTreeSlice mem₁ treeBase g r dense}
    (hMatch : MatchesPackedLayout S)
    (hFit : treeBase + staticTreeWords dense.length ≤ mem₂.size)
    (hPres : ∀ k, treeBase ≤ k → k < treeBase + staticTreeWords dense.length → mem₂[k]? = mem₁[k]?) :
    MatchesPackedLayout (staticTreeSlice_ofMem S hFit hPres) :=
  ⟨hMatch.head_eq, hMatch.heavy_eq, hMatch.entry_eq, hMatch.stop_eq, hMatch.childSlice_eq⟩

private theorem ownerForestPackedRecord_ofMem {bits : Nat}
    {mem₁ mem₂ : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem₁ treeBase g r dense)
    (hFit : treeBase + staticTreeWords dense.length ≤ mem₂.size)
    (hPres : ∀ k, treeBase ≤ k → k < treeBase + staticTreeWords dense.length → mem₂[k]? = mem₁[k]?)
    {d : Fin dense.length} {loopBase n m forestUsed : Nat}
    {data₁ data₂ : Array (Word bits)} (hData : data₂ = data₁)
    (h : OwnerForestPackedRecord S d loopBase n m forestUsed data₁) :
    OwnerForestPackedRecord (staticTreeSlice_ofMem S hFit hPres) d loopBase n m forestUsed data₂ := by
  subst hData; exact h

private structure Stages4to6Result {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {g : Digraph} (r : Fin g.vertexCount)
    (h32 : 32 ≤ 2 ^ bits) (hWorkCap : workCap = masterWorkCapV14 g.vertexCount g.arcCount)
    (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 g.vertexCount g.arcCount ≤ workCap)
    (hGtInFit : gtSubInCapV14 g.vertexCount g.arcCount ≤ 2 ^ bits)
    (hGtWorkFit : gtSubWorkCapV14 g.vertexCount ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 g.vertexCount g.arcCount < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s₀ : State (layout16 bits inputCap workCap hi hw))
    (owner : OwnerCodeFactory) (ol : OwnerLoopContract owner)
    (r13 : Stages1to3Result r h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt input s₀) : Type where
  stBack : Nat
  tBack : State (layout16 bits inputCap workCap hi hw)
  stBackBound : stBack ≤ 991200000 * ((g.vertexCount + g.arcCount + 1) * L g.vertexCount)
  hRun : run (v14BackCode (hi := hi) (hw := hw) g.vertexCount g.arcCount h32 hBits hPrefFit owner ol)
    input stBack (Phase.initial r13.tFront) = some ⟨tBack, stBack⟩
  hSz : tBack.data.size = workCap
  ownerUsed : Nat
  hOwnerLe : ownerUsed ≤ ol.retainedFactor * g.vertexCount
  B : RamLevelSeal.Banks
    (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length
    (RamStaticTreeBanks.tourWords
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
    (blockWidth (RamStaticTreeBanks.tourWords
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length))
    (L (RamStaticTreeBanks.tourWords
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length))
    ((blockCount
      (RamStaticTreeBanks.tourWords
        (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
      (blockWidth (RamStaticTreeBanks.tourWords
        (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length))).log2 + 1)
    (gtSubWorkCapV14 g.vertexCount)
  hBEq : B = globalBanks
    (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length
    (gtSubWorkCapV14 g.vertexCount) r13.qPos r13.hArenaLe
  gtBase : Nat
  gtLen : Nat
  dirRel : Nat
  totalWords : Nat
  hGtBaseEq : gtBase = 24 + g.vertexCount + 3 *
    (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length
  hGtLenEq : gtLen = B.header + 12
  hDirRelEq : dirRel = gtBase + gtLen
  hTotEq : totalWords = dirRel + 2 *
    (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length + ownerUsed
  hTotFit : sealedBaseV14 g.vertexCount g.arcCount + totalWords ≤ workCap
  hTotLeBound : totalWords ≤ 151000 * g.vertexCount + 1000
  hTotCell : (tBack.data[hdrTotalWords]?).map Fin.val = some totalWords
  hHeaderCopy : ∀ j < dirRel,
    (j = hdrTotalWords → True) ∧
    (j ≠ hdrTotalWords → ∀ _t6bData : Array (Word bits),
      (∀ _addr < sealedBaseV14 g.vertexCount g.arcCount + dirRel, True) → True)
  hHdrOrigN : (tBack.data[hdrOrigN]?).map Fin.val = some g.vertexCount
  hHdrSourceOrig : (tBack.data[hdrSourceOrig]?).map Fin.val = some r.val
  hHdrQ : (tBack.data[hdrQ]?).map Fin.val = some
    (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length
  hHdrOrigToDense : (tBack.data[hdrOrigToDense]?).map Fin.val = some 24
  hHdrDenseToOrig : (tBack.data[hdrDenseToOrig]?).map Fin.val = some (24 + g.vertexCount)
  hHdrGtBase : (tBack.data[hdrGlobalTreeBase]?).map Fin.val = some gtBase
  hHdrGtLen : (tBack.data[hdrGlobalTreeLen]?).map Fin.val = some gtLen
  hHdrTreeHeader : (tBack.data[hdrTreeHeader]?).map Fin.val = some B.header
  hHdrFirstBase : (tBack.data[hdrFirstBase]?).map Fin.val = some B.firstBase
  hHdrVisitBase : (tBack.data[hdrVisitBase]?).map Fin.val = some B.visitBase
  hHdrEulerOwner : (tBack.data[hdrEulerOwner]?).map Fin.val =
    some (B.euler.euler.metadata.source +
      RamStaticTreeBanks.tourWords
        (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
  hHdrMicroBase : (tBack.data[hdrMicroBase]?).map Fin.val = some B.euler.micro.base
  hHdrEulerCtrl : (tBack.data[hdrEulerControl]?).map Fin.val = some B.euler.euler.control
  hHdrTourDepth : (tBack.data[hdrTourDepth]?).map Fin.val = some B.euler.euler.metadata.source
  hHdrSelfSlot : (tBack.data[hdrSelfSlot]?).map Fin.val =
    some (24 + g.vertexCount +
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
  hHdrEntryBase : (tBack.data[hdrEntryBase]?).map Fin.val =
    some (gtBase + 4 *
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
  hHdrStopBase : (tBack.data[hdrStopBase]?).map Fin.val =
    some (gtBase + 5 *
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
  hHdrDepthBase : (tBack.data[hdrDepthBase]?).map Fin.val =
    some (gtBase +
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
  hHdrOwnerDir : (tBack.data[hdrOwnerDir]?).map Fin.val = some dirRel
  hHdrOwnerCnt : (tBack.data[hdrOwnerCountBase]?).map Fin.val =
    some (24 + g.vertexCount + 2 *
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
  hOrigToDenseReach : ∀ v : Fin r13.g'.vertexCount,
    r13.g'.InitiallyReachable ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ v →
    (tBack.data[24 + v.val]?).map Fin.val =
      some ((denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).idxOf v + 1)
  hOrigToDenseUnreach : ∀ v : Fin r13.g'.vertexCount,
    ¬ r13.g'.InitiallyReachable ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ v →
    (tBack.data[24 + v.val]?).map Fin.val = some 0
  hOwnerCountAt : ∀ d <
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length,
    (tBack.data[24 + g.vertexCount + 2 *
        (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length + d]?).map Fin.val =
      some (1 + (r13.childStart (d + 1) - r13.childStart d))
  hGtSliceMatch : ∀ j < gtLen,
    tBack.data[gtBase + j]? = r13.tFront.data[gtArenaBaseV14 g.vertexCount g.arcCount + j]?
  hSelfSlotAt : ∀ d : Fin (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length,
    ∃ w : Word bits, tBack.data[(24 + g.vertexCount +
      (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length) + d.val]? = some w
  hOwnerBridge : ∀ (Iwords : Array (Word bits)) (hI : Iwords.size ≤ 2 ^ bits)
      (hWork : OracleContractV14.queryWorkCapV14 ≤ 2 ^ bits)
      (gtBaseW dirBaseW : Word bits)
      {gDag : Digraph} (dagVC : gDag.vertexCount =
        (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length)
      (_hDagReach : ∀ (failed : Fin g.vertexCount → Prop) (tD : Fin
          (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length),
        gDag.SurvivingPath
          (fun x => failed ⟨((denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo)[x.val]'(
              Nat.lt_of_lt_of_eq x.isLt dagVC)).val,
            Nat.lt_of_lt_of_eq ((denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo)[x.val]'(
              Nat.lt_of_lt_of_eq x.isLt dagVC)).isLt r13.hnEq⟩)
          ⟨0, Nat.lt_of_lt_of_eq r13.S.qPos dagVC.symm⟩ ⟨tD.val, Nat.lt_of_lt_of_eq tD.isLt dagVC.symm⟩ ↔
          r13.g'.SurvivingPath (fun x => failed ⟨x.val, Nat.lt_of_lt_of_eq x.isLt r13.hnEq⟩)
            ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩
            ((denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo)[tD.val]'tD.isLt)),
      Iwords.size = totalWords →
      gtBaseW.val = gtBase →
      dirBaseW.val = dirRel →
      (∀ j < totalWords, Iwords[j]? = tBack.data[j]?) →
      ∀ {d a b tD u v y : Fin
          (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length}
        {uSlotW vSlotW ySlotW : Word bits},
        Iwords[(24 + g.vertexCount +
            (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length) + u.val]? = some uSlotW →
        Iwords[(24 + g.vertexCount +
            (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length) + v.val]? = some vSlotW →
        Iwords[(24 + g.vertexCount +
            (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length) + y.val]? = some ySlotW →
        ¬ LabelledQuotient.IsForestAncestor r13.parent a b →
        ¬ LabelledQuotient.IsForestAncestor r13.parent b a →
        LabelledQuotient.IsForestAncestor r13.parent d a →
        LabelledQuotient.IsForestAncestor r13.parent d b →
        LabelledQuotient.IsForestAncestor r13.parent d tD →
        tD ≠ d → tD ≠ a → tD ≠ b →
        (∀ z, LabelledQuotient.IsForestAncestor r13.parent z a →
          LabelledQuotient.IsForestAncestor r13.parent z b →
          LabelledQuotient.IsForestAncestor r13.parent z d) →
        LabelledQuotient.IsForestAncestor r13.parent u a → r13.depth u = r13.depth d + 1 →
        LabelledQuotient.IsForestAncestor r13.parent v b → r13.depth v = r13.depth d + 1 →
        LabelledQuotient.IsForestAncestor r13.parent y tD → r13.depth y = r13.depth d + 1 →
        u ≠ v → y ≠ u → y ≠ v →
        ∀ {st : State (layout16 bits Iwords.size OracleContractV14.queryWorkCapV14 hI hWork)},
          st.pc = (computeLayoutPCs bits (Nat.lt_of_lt_of_le (by decide) h32) owner.codeLen).offOwner →
          st.data.size = 64 →
          (readReg st rZero).val = d.val →
          readReg st rOne = uSlotW →
          readReg st (2 : Fin 16) = vSlotW →
          readReg st (3 : Fin 16) = ySlotW →
          readReg st (4 : Fin 16) = dirBaseW →
          readReg st r15 = gtBaseW →
          ∀ {aW bW : Word bits},
            aW.val = a.val → bW.val = b.val →
            st.data[scA]? = some aW → st.data[scB]? = some bW →
            ∃ res k, k ≤ owner.stepBound ∧
            Steps (v14QueryArray bits (Nat.lt_of_lt_of_le (by decide) h32) owner) ⟨Iwords, rfl⟩ k st res ∧
            res.pc = (computeLayoutPCs bits (Nat.lt_of_lt_of_le (by decide) h32) owner.codeLen).offHalt ∧
            ((readReg res rZero).val ≠ 0 ↔
              gDag.SurvivingPath (fun w => w.val = a.val ∨ w.val = b.val)
                ⟨0, Nat.lt_of_lt_of_eq r13.qPos dagVC.symm⟩ ⟨tD.val, Nat.lt_of_lt_of_eq tD.isLt dagVC.symm⟩)

private theorem run_v14Stages4to6 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {g : Digraph} (r : Fin g.vertexCount)
    (h32 : 32 ≤ 2 ^ bits) (hWorkCap : workCap = masterWorkCapV14 g.vertexCount g.arcCount)
    (hBits : workCap < 2 ^ bits)
    (hPrefFit : prefixCapV14 g.vertexCount g.arcCount ≤ workCap)
    (hGtInFit : gtSubInCapV14 g.vertexCount g.arcCount ≤ 2 ^ bits)
    (hGtWorkFit : gtSubWorkCapV14 g.vertexCount ≤ 2 ^ bits)
    (hGtSlotLt : gtPtrSlotV14 g.vertexCount g.arcCount < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s₀ : State (layout16 bits inputCap workCap hi hw))
    (owner : OwnerCodeFactory) (ol : OwnerLoopContract owner)
    (raw : RawDagInput input g r)
    (r13 : Stages1to3Result r h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt input s₀) :
    Nonempty (Stages4to6Result r h32 hWorkCap hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt input s₀ owner ol r13) := by
  let n := g.vertexCount
  let m := g.arcCount
  let g' := r13.g'
  let r' : Fin g'.vertexCount := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩
  let dense := denseVertices g' r' r13.order r13.hTopo
  let Q := dense.length
  let cap := prefixCapV14 n m
  let quarter := prefixQuarter cap
  let treeBase := prefixTreeBase cap
  let emitBase := 2 * quarter
  let loopBase := 3 * quarter
  let gtArena := gtArenaBaseV14 n m
  let sb := sealedBaseV14 n m
  have h10 : 10 ≤ 2 ^ bits := Nat.le_trans (by decide) h32
  have h24 : 24 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide) h32
  have hPrefBits : cap ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_of_le_of_lt hPrefFit hBits)
  have hQuarterEq : quarter = 128 * (n + m + 1) := by
    dsimp only [quarter, cap]; unfold prefixQuarter prefixCapV14; omega
  have hTreeEq : treeBase = 128 * (n + m + 1) := prefixTreeBase_prefixCap n m
  have hEmitEq : emitBase = 256 * (n + m + 1) := by dsimp only [emitBase]; omega
  have hLoopEq : loopBase = 384 * (n + m + 1) := by dsimp only [loopBase]; omega
  have hCapEq : cap = 512 * (n + m + 1) := rfl
  have hTreeLtQ : 2 * quarter < 2 ^ bits := by
    have : 2 * quarter ≤ cap := by dsimp only [quarter, cap]; unfold prefixQuarter; omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans this hPrefFit) hBits
  have hLoopLtQ : 3 * quarter < 2 ^ bits := by
    have : 3 * quarter ≤ cap := by dsimp only [quarter, cap]; unfold prefixQuarter; omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans this hPrefFit) hBits
  have hQLe : Q ≤ n := r13.qLe
  have hm'Le : g'.arcCount ≤ m := r13.hmLe
  have hnPos : 1 ≤ n := r.pos
  have hEmitWorkEnd : emitBase + emitterWorkWords n g'.arcCount ≤ cap := by
    rw [hEmitEq, hCapEq]; unfold emitterWorkWords; omega
  have hLoopWorkEnd : loopBase + RamFamilyForestLoop.loopWorkWords n g'.arcCount ≤ cap := by
    rw [hLoopEq, hCapEq]; unfold RamFamilyForestLoop.loopWorkWords; omega
  let filtBaseW : Word bits := ⟨filtBaseV14 n m, by
    unfold filtBaseV14; rw [← prefixCapV14]; exact Nat.lt_of_le_of_lt hPrefFit hBits⟩
  have hFitCap : cap + rawDagInputCap n g'.arcCount ≤ workCap := by
    rw [hWorkCap]; dsimp only [cap, n, m]; unfold prefixCapV14 rawDagInputCap masterWorkCapV14; omega
  -- Stage 4a: redirected adapter1Code
  let s0_4a : State (layout16 bits (rawDagInputCap n g'.arcCount) cap r13.hHiOut r13.hPrefBits) :=
    { regs := r13.tFront.regs
      data := r13.tFront.data.extract 0 cap
      pc := 0
      regs_size := r13.tFront.regs_size
      data_size := by rw [Array.size_extract, r13.hSz, Nat.min_eq_left hPrefFit, Nat.sub_zero] }
  obtain ⟨t4a_sub, hRun4a_sub, hDt4a_sub, hEmit4a_sub⟩ :=
    run_adapter1_local r13.filtIn r13.rawFilt hTreeLtQ s0_4a
      (by change (reg r13.tFront r5).val = Q; exact r13.hR5)
      (by have h : (reg s0_4a r6).val = treeBase := r13.hR6; rw [h, hTreeEq, hQuarterEq])
  have hSafe4a : checkSafeRedirect
      ((adapter1Code (hi := r13.hHiOut) (hw := r13.hPrefBits) h10).map shapeOfInstr)
      defaultTmp prefixLiveRegs (computeMasks adapter1Shapes defaultTmp) = true := by
    rw [adapter1_map_shape]; exact adapter1_safe
  obtain ⟨k4a, t4a, hk4a, hRun4a_cast, pct4a_raw, hRegs4a, hLow4a, hHigh4a⟩ :=
    run_stride3Redirect (S₀ := Phase.initial r13.tFront) hFitCap filtBaseW rfl defaultTmp prefixLiveRegs
      hSafe4a r13.filtIn input hRun4a_sub rfl rfl rfl
      (fun j hj => by
        change r13.tFront.data[j]? = (r13.tFront.data.extract 0 cap)[j]?
        rw [Array.getElem?_extract, Nat.min_eq_left (by rw [r13.hSz]; exact hPrefFit), Nat.sub_zero, Nat.zero_add,
          ite_eq_left hj])
      (fun j hj => by
        change r13.tFront.data[filtBaseV14 n m + j]? = r13.filtIn.words[j]?
        exact r13.hFiltMem j hj)
  let p4a : Program (layout16 bits inputCap workCap hi hw) :=
    stride3Code filtBaseW defaultTmp (adapter1Code (hi := hi) (hw := hPrefBits) h10)
  have hRun4a : run p4a input k4a (Phase.initial r13.tFront) = some ⟨t4a, k4a⟩ := by
    dsimp only [p4a]; rw [adapter1Code_cast h10]; exact hRun4a_cast
  have pct4a : t4a.pc = p4a.size - 1 := by
    rw [pct4a_raw]; dsimp only [p4a]
    rw [stride3Code_size, ← adapter1Code_cast h10 (hi1 := hi) (hw1 := hPrefBits) (hi2 := r13.hHiOut) (hw2 := r13.hPrefBits)]
    omega
  have hT4aEqFront : ∀ addr : Nat, t4a.data[addr]? = r13.tFront.data[addr]? := by
    intro addr
    by_cases hlt : addr < cap
    · rw [hLow4a addr hlt, hDt4a_sub]
      change (r13.tFront.data.extract 0 cap)[addr]? = r13.tFront.data[addr]?
      rw [Array.getElem?_extract, Nat.min_eq_left (by rw [r13.hSz]; exact hPrefFit), Nat.sub_zero, Nat.zero_add,
        ite_eq_left hlt]
    · rw [hHigh4a addr (Nat.le_of_not_lt hlt)]; rfl
  -- Stage 4b: redirected quotientEmitProgram
  let s0_4b : State (layout16 bits (rawDagInputCap n g'.arcCount) cap r13.hHiOut r13.hPrefBits) :=
    { regs := t4a.regs
      data := t4a.data.extract 0 cap
      pc := 0
      regs_size := t4a.regs_size
      data_size := by rw [Array.size_extract, t4a.data_size, Nat.min_eq_left hPrefFit, Nat.sub_zero] }
  have hS0_4bAt : ∀ j < cap, s0_4b.data[j]? = r13.tFront.data[j]? := by
    intro j hj
    dsimp only [s0_4b]
    rw [Array.getElem?_extract, Nat.min_eq_left (by rw [t4a.data_size]; exact hPrefFit), Nat.sub_zero, Nat.zero_add,
      ite_eq_left hj, hT4aEqFront]
  have hTreeFit4b : treeBase + staticTreeWords dense.length ≤ s0_4b.data.size := by
    rw [s0_4b.data_size]; change treeBase + staticTreeWords dense.length ≤ cap
    rw [hTreeEq, hCapEq]; unfold staticTreeWords; dsimp only [Q] at hQLe; omega
  have hTreeMem4b : ∀ k, treeBase ≤ k → k < treeBase + staticTreeWords dense.length →
      s0_4b.data[k]? = r13.tFront.data[k]? := fun k _ hk => by
    apply hS0_4bAt; rw [hTreeEq] at hk; unfold staticTreeWords at hk; dsimp only [Q] at hQLe; omega
  let S4b := staticTreeSlice_ofMem r13.S hTreeFit4b hTreeMem4b
  have hRegs4b : EmitterRegs g'.vertexCount g'.arcCount r'.val dense.length treeBase emitBase s0_4b := by
    have hrFn : ∀ r' : Fin 16, r'.val ≤ 8 → reg s0_4b r' = reg t4a_sub r' := fun r' hr' => by
      change reg t4a r' = reg t4a_sub r'
      exact hRegs4a r' (by dsimp only [prefixLiveRegs]; exact decide_eq_true hr')
    refine
      { consts :=
          { zero := by rw [hrFn rZero (by decide)]; exact hEmit4a_sub.consts.zero
            one := by rw [hrFn rOne (by decide)]; exact hEmit4a_sub.consts.one
            nVal := by rw [hrFn rN (by decide)]; exact hEmit4a_sub.consts.nVal
            mVal := by rw [hrFn rM (by decide)]; exact hEmit4a_sub.consts.mVal
            rootVal := by rw [hrFn rRoot (by decide)]; exact hEmit4a_sub.consts.rootVal }
        qVal := by rw [hrFn r5 (by decide)]; exact hEmit4a_sub.qVal
        treeBaseVal := by rw [hrFn r6 (by decide)]; exact hEmit4a_sub.treeBaseVal
        emitBaseVal := by rw [hrFn r7 (by decide)]; exact hEmit4a_sub.emitBaseVal }
  have hDToO4b : ∀ u' : Fin dense.length,
      (s0_4b.data[denseToOrigBase g'.vertexCount g'.arcCount + u'.val]?).map Fin.val =
        some (dense[u'.val]'u'.isLt).val := fun u' => by
    have huLt : u'.val < Q := u'.isLt
    have hIdx : denseToOrigBase g'.vertexCount g'.arcCount + u'.val < cap := by
      unfold denseToOrigBase; dsimp only [g', n] at *; rw [hCapEq]; have := r13.hnEq; omega
    have hBaseEq : denseToOrigBase g'.vertexCount g'.arcCount = denseToOrigBase g.vertexCount g'.arcCount := by
      unfold denseToOrigBase; dsimp only [g']; have := r13.hnEq; omega
    rw [hS0_4bAt _ hIdx, hBaseEq]
    exact r13.hDenseToOrig u'.val huLt
  have hOToD4b : ∀ v : Fin g'.vertexCount, g'.InitiallyReachable r' v →
      (s0_4b.data[origToDensePlusOneBase g'.vertexCount g'.arcCount + v.val]?).map Fin.val =
        some (dense.idxOf v + 1) := fun v hv => by
    have hvN : v.val < n := Nat.lt_of_lt_of_eq v.isLt r13.hnEq
    have hIdx : origToDensePlusOneBase g'.vertexCount g'.arcCount + v.val < cap := by
      unfold origToDensePlusOneBase; dsimp only [g', n] at *; rw [hCapEq]; have := r13.hnEq; omega
    have hBaseEq : origToDensePlusOneBase g'.vertexCount g'.arcCount = origToDensePlusOneBase g.vertexCount g'.arcCount := by
      unfold origToDensePlusOneBase; dsimp only [g']; have := r13.hnEq; omega
    rw [hS0_4bAt _ hIdx, hBaseEq]
    exact r13.hOrigToDenseReach v hv
  have hFitEmit4b : emitBase + emitterWorkWords g'.vertexCount g'.arcCount ≤ s0_4b.data.size := by
    rw [s0_4b.data_size, r13.hnEq]; exact hEmitWorkEnd
  have hDisjRE4b : 5 * g'.vertexCount ≤ emitBase := by rw [r13.hnEq, hEmitEq]; omega
  have hDisjTE4b : treeBase + staticTreeWords dense.length ≤ emitBase ∨
      emitBase + emitterWorkWords g'.vertexCount g'.arcCount ≤ treeBase :=
    Or.inl (by rw [hTreeEq, hEmitEq]; unfold staticTreeWords; dsimp only [Q] at hQLe; omega)
  obtain ⟨t4b_sub, _, steps4b_sub, hSt4bLe, hRun4b_sub, _, _, hRegs4b_out, _, hDt4b_sz, hFr4b_sub,
      hSelf4b_sub, hQSt4b_sub, _, hArcs4b_sub⟩ :=
    run_quotient_emit r13.filtIn r13.rawFilt r13.acyc' hRegs4b S4b hDToO4b hOToD4b
      hFitEmit4b hDisjRE4b hDisjTE4b
  have hSafe4b : checkSafeRedirect
      ((quotientEmitProgram (hi := r13.hHiOut) (hw := r13.hPrefBits)).map shapeOfInstr)
      defaultTmp prefixLiveRegs quotientEmitMasks = true := by
    rw [quotientEmit_map_shape]; exact quotientEmit_safe
  obtain ⟨k4b, t4b, hk4b, hRun4b_cast, pct4b_raw, hRegs4b_big, hLow4b, hHigh4b⟩ :=
    run_stride3Redirect (S₀ := Phase.initial t4a) hFitCap filtBaseW rfl defaultTmp prefixLiveRegs
      hSafe4b r13.filtIn input hRun4b_sub rfl rfl rfl
      (fun j hj => by
        change t4a.data[j]? = s0_4b.data[j]?
        dsimp only [s0_4b]
        rw [Array.getElem?_extract, Nat.min_eq_left (by rw [t4a.data_size]; exact hPrefFit), Nat.sub_zero, Nat.zero_add,
          ite_eq_left hj])
      (fun j hj => by
        change t4a.data[filtBaseV14 n m + j]? = r13.filtIn.words[j]?
        rw [hT4aEqFront]
        exact r13.hFiltMem j hj)
  let p4b : Program (layout16 bits inputCap workCap hi hw) :=
    stride3Code filtBaseW defaultTmp (quotientEmitProgram (hi := hi) (hw := hPrefBits))
  have hRun4b : run p4b input k4b (Phase.initial t4a) = some ⟨t4b, k4b⟩ := by
    dsimp only [p4b]; rw [quotientEmitProgram_cast]; exact hRun4b_cast
  have pct4b : t4b.pc = p4b.size - 1 := by
    rw [pct4b_raw]; dsimp only [p4b]
    rw [stride3Code_size, ← quotientEmitProgram_cast (hi1 := hi) (hw1 := hPrefBits) (hi2 := r13.hHiOut) (hw2 := r13.hPrefBits)]
    omega
  -- Stage 4c: adapter2Code
  let p4ab := joinHalt p4a p4b (stride3Code_pos filtBaseW defaultTmp _)
  obtain ⟨hPos4ab, hLast4ab, t4ab, _, hReg4ab, hDt4ab, hPc4ab, hRun4ab, _⟩ :=
    run_joinHalt_end p4a p4b (stride3Code_pos filtBaseW defaultTmp _) (stride3Code_pos filtBaseW defaultTmp _)
      (stride3Code_last filtBaseW defaultTmp _) (stride3Code_last filtBaseW defaultTmp _)
      hRun4a pct4a rfl rfl hRun4b pct4b
  have hEmit4b_big : EmitterRegs n g'.arcCount r.val Q treeBase emitBase t4ab := by
    have hrFn : ∀ rx : Fin 16, rx.val ≤ 8 → reg t4ab rx = reg t4b_sub rx := fun rx hrx => by
      rw [reg_of_regs_eq hReg4ab rx]
      exact hRegs4b_big rx (by dsimp only [prefixLiveRegs]; exact decide_eq_true hrx)
    exact
      { consts :=
          { zero := by rw [hrFn rZero (by decide)]; exact hRegs4b_out.consts.zero
            one := by rw [hrFn rOne (by decide)]; exact hRegs4b_out.consts.one
            nVal := by rw [hrFn rN (by decide)]; exact hRegs4b_out.consts.nVal.trans r13.hnEq
            mVal := by rw [hrFn rM (by decide)]; exact hRegs4b_out.consts.mVal
            rootVal := by rw [hrFn rRoot (by decide)]; exact hRegs4b_out.consts.rootVal }
        qVal := by rw [hrFn r5 (by decide)]; exact hRegs4b_out.qVal
        treeBaseVal := by rw [hrFn r6 (by decide)]; exact hRegs4b_out.treeBaseVal
        emitBaseVal := by rw [hrFn r7 (by decide)]; exact hRegs4b_out.emitBaseVal }
  obtain ⟨t4c, hRun4c, pct4c, hDt4c, hRegs4c⟩ :=
    run_adapter2_local input hLoopLtQ t4ab hEmit4b_big
  let p4c : Program (layout16 bits inputCap workCap hi hw) := adapter2Code (hi := hi) (hw := hw)
  let p4 := joinHalt p4ab p4c hPos4ab
  obtain ⟨hPos4, hLast4, t4, _, hReg4, hDt4, hPc4, hRun4, _⟩ :=
    run_joinHalt_end p4ab p4c hPos4ab (adapter2Code_pos (hi := hi) (hw := hw))
      hLast4ab (adapter2Code_last (hi := hi) (hw := hw))
      hRun4ab hPc4ab rfl rfl hRun4c pct4c
  have hT4BeforeEmit : ∀ addr, addr < emitBase → t4.data[addr]? = r13.tFront.data[addr]? := by
    intro addr haddr
    have hltCap : addr < cap := by omega
    rw [hDt4, hDt4c, hDt4ab, hLow4b addr hltCap, hFr4b_sub addr (Or.inl haddr)]
    exact hS0_4bAt addr hltCap
  have hT4AfterCap : ∀ addr, cap ≤ addr → t4.data[addr]? = r13.tFront.data[addr]? := by
    intro addr haddr
    rw [hDt4, hDt4c, hDt4ab, hHigh4b addr haddr]; exact hT4aEqFront addr
  -- Stage 5: modeFamilyForestLoopProgram (.cutoff)
  have hsi : rawInputCap g'.arcCount ≤ 2 ^ bits := by
    have : rawInputCap g'.arcCount ≤ cap := by unfold rawInputCap; rw [hCapEq]; omega
    exact Nat.le_trans this hPrefBits
  have hsw : rawWorkCap g'.vertexCount g'.arcCount ≤ 2 ^ bits := by
    have : rawWorkCap g'.vertexCount g'.arcCount ≤ cap := by
      unfold rawWorkCap; rw [r13.hnEq, hCapEq]; omega
    exact Nat.le_trans this hPrefBits
  have hTreeFit5 : treeBase + staticTreeWords Q ≤ t4.data.size := by
    rw [t4.data_size]; change treeBase + staticTreeWords Q ≤ workCap
    rw [hTreeEq, hWorkCap]; unfold staticTreeWords masterWorkCapV14; omega
  have hTreeMem5 : ∀ k, treeBase ≤ k → k < treeBase + staticTreeWords Q → t4.data[k]? = r13.tFront.data[k]? :=
    fun k hk1 hk2 => by apply hT4BeforeEmit; rw [hTreeEq] at hk2; rw [hEmitEq]; unfold staticTreeWords at hk2; omega
  let S5 := staticTreeSlice_ofMem r13.S hTreeFit5 hTreeMem5
  have hFlat5 : ∀ d : Fin dense.length, (S5.ramQuotient d).IsFlat := r13.hFlat
  have hRegs5In : RamFamilyForestLoop.LoopEntryRegs g'.vertexCount g'.arcCount r'.val Q treeBase emitBase loopBase t4 :=
    { consts :=
        { zero := by rw [reg_of_regs_eq hReg4 rZero]; exact hRegs4c.consts.zero
          one := by rw [reg_of_regs_eq hReg4 rOne]; exact hRegs4c.consts.one
          nVal := by rw [reg_of_regs_eq hReg4 rN]; exact hRegs4c.consts.nVal.trans r13.hnEq.symm
          mVal := by rw [reg_of_regs_eq hReg4 rM]; exact hRegs4c.consts.mVal
          rootVal := by rw [reg_of_regs_eq hReg4 rRoot]; exact hRegs4c.consts.rootVal }
      qVal := by rw [reg_of_regs_eq hReg4 r5]; exact hRegs4c.qVal
      treeBaseVal := by rw [reg_of_regs_eq hReg4 r6]; exact hRegs4c.treeBaseVal
      emitBaseVal := by rw [reg_of_regs_eq hReg4 r7]; exact hRegs4c.emitBaseVal
      loopBaseVal := by rw [reg_of_regs_eq hReg4 r8]; exact hRegs4c.loopBaseVal }
  have hQSt5 : ∀ j ≤ Q, (t4.data[emitBase + 2 * g'.vertexCount + j]?).map Fin.val = some (qStartFn S5 j) := by
    intro j hj
    have hEqData : (t4.data[emitBase + 2 * g'.vertexCount + j]?).map Fin.val =
        (t4b_sub.data[emitBase + 2 * g'.vertexCount + j]?).map Fin.val := by
      rw [hDt4, hDt4c, hDt4ab, hLow4b _ (by
        dsimp only [g'] at *; rw [hEmitEq, hCapEq]; have := r13.hnEq; dsimp only [n] at *; omega)]
    exact hEqData.trans (hQSt4b_sub j hj)
  have hArcs5 : ∀ (d : Fin dense.length) (p : Nat) (hp : p < (S5.emittedArcs d).length),
      let ea := (S5.emittedArcs d)[p]'hp
      (t4.data[emitBase + 3 * g'.vertexCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val = some ea.srcLocal ∧
      (t4.data[emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val = some ea.headLocal ∧
      (t4.data[emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val = some ea.tailEntry := by
    intro d p hp
    have h1 := hArcs4b_sub d p hp
    have hBoundP : qStartFn r13.S d.val + p < g'.arcCount := by
      have hpS : p < (r13.S.emittedArcs d).length := hp
      have : qStartFn r13.S d.val + (r13.S.emittedArcs d).length ≤ g'.arcCount := by
        rw [← qStartFn_succ r13.S d.isLt]; exact qStartFn_le_arcCount r13.S (d.val + 1)
      omega
    have hEq1 : (t4.data[emitBase + 3 * g'.vertexCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val =
        (t4b_sub.data[emitBase + 3 * g'.vertexCount + 1 + (qStartFn S4b d.val + p)]?).map Fin.val := by
      have hIdxLt : emitBase + 3 * g'.vertexCount + 1 + (qStartFn r13.S d.val + p) < cap := by
        dsimp only [g'] at *; have := r13.hnEq; have := hEmitEq; have := hCapEq; dsimp only [n] at *; omega
      change (t4.data[emitBase + 3 * g'.vertexCount + 1 + (qStartFn r13.S d.val + p)]?).map Fin.val =
        (t4b_sub.data[emitBase + 3 * g'.vertexCount + 1 + (qStartFn r13.S d.val + p)]?).map Fin.val
      rw [hDt4, hDt4c, hDt4ab, hLow4b _ hIdxLt]
    have hEq2 : (t4.data[emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val =
        (t4b_sub.data[emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn S4b d.val + p)]?).map Fin.val := by
      have hIdxLt : emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn r13.S d.val + p) < cap := by
        dsimp only [g'] at *; have := r13.hnEq; have := hEmitEq; have := hCapEq; dsimp only [n] at *; omega
      change (t4.data[emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn r13.S d.val + p)]?).map Fin.val =
        (t4b_sub.data[emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn r13.S d.val + p)]?).map Fin.val
      rw [hDt4, hDt4c, hDt4ab, hLow4b _ hIdxLt]
    have hEq3 : (t4.data[emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val =
        (t4b_sub.data[emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn S4b d.val + p)]?).map Fin.val := by
      have hIdxLt : emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn r13.S d.val + p) < cap := by
        dsimp only [g'] at *; have := r13.hnEq; have := hEmitEq; have := hCapEq; dsimp only [n] at *; omega
      change (t4.data[emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn r13.S d.val + p)]?).map Fin.val =
        (t4b_sub.data[emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn r13.S d.val + p)]?).map Fin.val
      rw [hDt4, hDt4c, hDt4ab, hLow4b _ hIdxLt]
    exact ⟨hEq1.trans h1.1, hEq2.trans h1.2.1, hEq3.trans h1.2.2⟩
  let hCutMode := PaperB.RamForestProgram.Sweep.SearchMode.cutoff (Nat.lt_of_lt_of_le (by decide) h32)
  have hEmitWorkEnd' : emitBase + emitterWorkWords g'.vertexCount g'.arcCount ≤ cap := by
    dsimp only [g'] at *; have := r13.hnEq; rw [hEmitEq, hCapEq]; unfold emitterWorkWords; omega
  have hLoopWorkEnd' : loopBase + RamFamilyForestLoop.loopWorkWords g'.vertexCount g'.arcCount ≤ cap := by
    dsimp only [g'] at *; have := r13.hnEq; rw [hLoopEq, hCapEq]; unfold RamFamilyForestLoop.loopWorkWords; omega
  have hTreeCap5 : treeBase + staticTreeWords Q ≤ cap := by
    change prefixTreeBase (prefixCapV14 n m) + staticTreeWords Q ≤ prefixCapV14 n m
    have := hQLe
    unfold staticTreeWords prefixTreeBase prefixQuarter prefixCapV14
    omega
  obtain ⟨t5, _, st5, forestUsed, hSt5Le, hRun5_sub, _, _, pct5_sub, hRegs5, hForestLe, hSz5,
      hTreePres5, hQSt5_out, hArcs5_out, hRecs5, hFrame5⟩ :=
    RamFamilyForestLoop.run_family_forest_loop_packed hsi hsw h32 input S5 rfl rfl rfl r13.acyc' hFlat5
      (by unfold prefixTreeBase prefixQuarter prefixCapV14; omega)
      (by change 3 ≤ emitBase; rw [hEmitEq]; omega)
      (by change 3 ≤ loopBase; rw [hLoopEq]; omega)
      (by change loopBase + RamFamilyForestLoop.loopWorkWords g'.vertexCount g'.arcCount ≤ workCap; rw [hWorkCap]; exact Nat.le_trans hLoopWorkEnd' (by rw [← hWorkCap]; exact hPrefFit))
      (Nat.le_trans hTreeCap5 hPrefFit)
      (by change emitBase + emitterWorkWords g'.vertexCount g'.arcCount ≤ workCap; rw [hWorkCap]; exact Nat.le_trans hEmitWorkEnd' (by rw [← hWorkCap]; exact hPrefFit))
      (Or.inl (by change treeBase + staticTreeWords Q ≤ emitBase; rw [hTreeEq, hEmitEq]; have := hQLe; unfold staticTreeWords; omega))
      (Or.inl (by change treeBase + staticTreeWords Q ≤ loopBase; rw [hTreeEq, hLoopEq]; have := hQLe; unfold staticTreeWords; omega))
      (Or.inr (by change emitBase + emitterWorkWords g'.vertexCount g'.arcCount ≤ loopBase; rw [hEmitEq, hLoopEq]; unfold emitterWorkWords; have := r13.hnEq; have := hm'Le; dsimp only [g', n, m] at *; omega))
      hBits hRegs5In
      (fun k hk1 hk2 => (hTreeMem5 k hk1 hk2).symm ▸ rfl)
      hQSt5 hArcs5 hCutMode
  let p5 : Program (layout16 bits inputCap workCap hi hw) :=
    modeFamilyForestLoopProgram (hi := hi) (hw := hw) hw hw h32 hCutMode
  have hRun5 : run p5 input st5 (Phase.initial t4) = some ⟨t5, st5⟩ := by
    dsimp only [p5]; rw [modeFamilyForestLoopProgram_sub_indep_local hw hw hsi hsw h32 hCutMode]; exact hRun5_sub
  have pct5 : t5.pc = p5.size - 1 := by
    dsimp only [p5]; rw [modeFamilyForestLoopProgram_sub_indep_local hw hw hsi hsw h32 hCutMode]; exact pct5_sub
  have hp5Pos : 0 < p5.size := by
    dsimp only [p5]; rw [modeFamilyForestLoopProgram_sub_indep_local hw hw hsi hsw h32 hCutMode]
    unfold modeFamilyForestLoopProgram; rw [RamFamilyForestLoop.familyForestLoopCode_size]; omega
  have hp5Last : p5[p5.size - 1]? = some .halt := by
    obtain ⟨_, last, _, halt, _⟩ := run_has_steps_then_halt hRun5
    obtain ⟨atHalt, eqState⟩ := halted_fetch_and_state halt
    change t5 = last at eqState
    rw [← eqState, pct5] at atHalt
    exact atHalt
  let p45 := joinHalt p4 p5 hPos4
  obtain ⟨hPos45, hLast45, t45, _, hReg45, hDt45, hPc45, hRun45, _⟩ :=
    run_joinHalt_end p4 p5 hPos4 hp5Pos hLast4 hp5Last hRun4 hPc4 rfl rfl hRun5 pct5
  have hT45AfterCap : ∀ addr, cap ≤ addr → t45.data[addr]? = r13.tFront.data[addr]? := by
    intro addr haddr
    have hGt3 : 3 ≤ addr := by rw [hCapEq] at haddr; omega
    have hFrame := hFrame5 addr (by unfold RamFamilyForestLoop.inPtrAddr; omega)
      (by unfold RamFamilyForestLoop.dataPtrAddr; omega)
      (by unfold RamFamilyForestLoop.statePtrAddr; omega)
      (Or.inr (Nat.le_trans hEmitWorkEnd' haddr))
      (Or.inr (Nat.le_trans hLoopWorkEnd' haddr))
    rw [hDt45, hFrame, hT4AfterCap addr haddr]
  have hT45LtEmit : ∀ addr, 3 ≤ addr → addr < emitBase → t45.data[addr]? = r13.tFront.data[addr]? := by
    intro addr ha1 ha2
    have hFrame := hFrame5 addr (by unfold RamFamilyForestLoop.inPtrAddr; omega)
      (by unfold RamFamilyForestLoop.dataPtrAddr; omega)
      (by unfold RamFamilyForestLoop.statePtrAddr; omega)
      (Or.inl (by omega))
      (Or.inl (by rw [hEmitEq] at ha2; rw [hLoopEq]; omega))
    rw [hDt45, hFrame, hT4BeforeEmit addr ha2]
  have hSelf5_out : ∀ d : Fin Q, (t5.data[emitBase + d.val]?).map Fin.val = some (r13.S.selfSlotFn d) := by
    intro d
    have hIdxLt : emitBase + d.val < cap := by
      have := d.isLt; rw [hEmitEq, hCapEq]; omega
    have hEmLt3n : emitBase + d.val < emitBase + 3 * g'.vertexCount + 1 := by
      have := d.isLt; have := hQLe; rw [r13.hnEq]; omega
    have hLoopDisj : emitBase + d.val < loopBase := by
      have := d.isLt; rw [hEmitEq, hLoopEq]; omega
    rw [hFrame5 (emitBase + d.val)
          (by unfold RamFamilyForestLoop.inPtrAddr; rw [hEmitEq]; omega)
          (by unfold RamFamilyForestLoop.dataPtrAddr; rw [hEmitEq]; omega)
          (by unfold RamFamilyForestLoop.statePtrAddr; rw [hEmitEq]; omega)
          (Or.inl hEmLt3n) (Or.inl hLoopDisj),
        hDt4, hDt4c, hDt4ab, hLow4b _ hIdxLt]
    exact hSelf4b_sub d
  -- Stage 6a: packFixedHeaderCode
  let B : RamLevelSeal.Banks Q (RamStaticTreeBanks.tourWords Q) (blockWidth (RamStaticTreeBanks.tourWords Q))
      (L (RamStaticTreeBanks.tourWords Q))
      ((blockCount (RamStaticTreeBanks.tourWords Q) (blockWidth (RamStaticTreeBanks.tourWords Q))).log2 + 1)
      (gtSubWorkCapV14 n) :=
    globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe
  have hTourAtSlice : ((r13.tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 + 0]?).map Fin.val =
      some B.euler.euler.metadata.source := by
    have hA := r13.hAddrs ⟨0, by decide⟩
    dsimp only [RamTreeLayoutInit.addressValues, RamTreeLayoutInit.directoryWords] at hA
    rw [hA]
    dsimp only [B, globalBanks]
    unfold RamStaticTreeBanks.banks
    dsimp only [globalSource]
    rfl
  have hMicroAtSlice : ((r13.tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 + 3]?).map Fin.val =
      some B.euler.micro.base := by
    have hA := r13.hAddrs ⟨3, by decide⟩
    dsimp only [RamTreeLayoutInit.addressValues, RamTreeLayoutInit.directoryWords] at hA
    rw [hA]
    dsimp only [B, globalBanks]
    unfold RamStaticTreeBanks.banks
    dsimp only [globalSource]
    rfl
  have hHdrAtSlice : ((r13.tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 + 9]?).map Fin.val =
      some B.header := by
    have hA := r13.hAddrs ⟨9, by decide⟩
    dsimp only [RamTreeLayoutInit.addressValues, RamTreeLayoutInit.directoryWords] at hA
    rw [hA]
    dsimp only [B, globalBanks]
    unfold RamStaticTreeBanks.banks
    dsimp only [globalSource]
    rfl
  have hMacroAtSlice : ((r13.tFront.data.extract gtArena (gtArena + (B.header + 12)))[21 * Q + 6 + 2]?).map Fin.val =
      some B.euler.euler.macroBank.base := by
    have hA := r13.hAddrs ⟨2, by decide⟩
    dsimp only [RamTreeLayoutInit.addressValues, RamTreeLayoutInit.directoryWords] at hA
    rw [hA]
    dsimp only [B, globalBanks]
    unfold RamStaticTreeBanks.banks
    dsimp only [globalSource]
    rfl
  have hMacroGe7 : 7 ≤ B.euler.euler.macroBank.base := by
    dsimp only [B, globalBanks]; unfold RamStaticTreeBanks.banks RamStaticTreeBanks.placement; dsimp only [id]; omega
  have hCtrlEq : B.euler.euler.macroBank.base - 7 = B.euler.euler.control := by
    dsimp only [B, globalBanks]
    unfold RamStaticTreeBanks.banks RamStaticTreeBanks.placement RamStaticMacroTables.EulerLayout.control
    dsimp only [id]; omega
  have hTourEq22 : B.euler.euler.metadata.source = 21 * Q + 22 := by
    dsimp only [B, globalBanks]
    unfold RamStaticTreeBanks.banks RamStaticTreeBanks.placement
    dsimp only [globalSource]
    rfl
  have hGtMinQ : 21 * Q + 6 + 12 ≤ B.header + 12 := r13.hGtMin
  have hRetLeQ : B.header + 12 ≤ gtSubWorkCapV14 n := r13.hRetainedLe
  have hGtMin22 : 21 * Q + 22 ≤ B.header + 12 := by
    dsimp only [B, globalBanks]; unfold RamStaticTreeBanks.banks RamStaticTreeBanks.placement; dsimp only [id, globalSource]; omega
  have hGtArena45 : ∀ j < B.header + 12, t45.data[gtArena + j]? = r13.tFront.data[gtArena + j]? := fun j hj => by
    apply hT45AfterCap; rw [hCapEq]; dsimp only [gtArena]; unfold gtArenaBaseV14; omega
  have hGtSlot45 : (t45.data[gtPtrSlotV14 n m]?).map Fin.val = some gtArena := by
    rw [hT45AfterCap _ (by rw [hCapEq]; unfold gtPtrSlotV14; omega)]; exact r13.hGtAt
  have hFirst45 : (t45.data[gtArena + (21 * Q + 6 - 2)]?).map Fin.val = some B.firstBase := by
    rw [hGtArena45 _ (by omega)]; exact r13.hFirstAt
  have hVisits45 : (t45.data[gtArena + (21 * Q + 6 - 1)]?).map Fin.val = some B.visitBase := by
    rw [hGtArena45 _ (by omega)]; exact r13.hVisitsAt
  have hTD45 : (t45.data[gtArena + (21 * Q + 6) + 0]?).map Fin.val = some B.euler.euler.metadata.source := by
    have hB : 21 * Q + 6 + 12 ≤ B.header + 12 := hGtMinQ
    rw [Nat.add_assoc, hGtArena45 _ (by omega), ← r13.hGtSliceEq _ (by change _ < B.header + 12; omega)]
    exact hTourAtSlice
  have hMB45 : (t45.data[gtArena + (21 * Q + 6) + 3]?).map Fin.val = some B.euler.micro.base := by
    have hB : 21 * Q + 6 + 12 ≤ B.header + 12 := hGtMinQ
    rw [Nat.add_assoc, hGtArena45 _ (by omega), ← r13.hGtSliceEq _ (by change _ < B.header + 12; omega)]
    exact hMicroAtSlice
  have hPHdr45 : (t45.data[gtArena + (21 * Q + 6) + 9]?).map Fin.val = some B.header := by
    have hB : 21 * Q + 6 + 12 ≤ B.header + 12 := hGtMinQ
    rw [Nat.add_assoc, hGtArena45 _ (by omega), ← r13.hGtSliceEq _ (by change _ < B.header + 12; omega)]
    exact hHdrAtSlice
  have hMacro45 : (t45.data[gtArena + (21 * Q + 6) + 2]?).map Fin.val = some B.euler.euler.macroBank.base := by
    have hB : 21 * Q + 6 + 12 ≤ B.header + 12 := hGtMinQ
    rw [Nat.add_assoc, hGtArena45 _ (by omega), ← r13.hGtSliceEq _ (by change _ < B.header + 12; omega)]
    exact hMacroAtSlice
  have hCs45 : ∀ d ≤ Q, (t45.data[treeBase + 7 * Q + d]?).map Fin.val = some (r13.childStart d) := fun d hd => by
    rw [hT45LtEmit _ (by rw [hTreeEq]; omega) (by rw [hTreeEq, hEmitEq]; omega)]
    exact r13.hCsAt d hd
  have hGtFit6a : gtArena + (21 * Q + 6 + 11) < workCap := by
    rw [hWorkCap]; dsimp only [gtArena, n, m]; unfold gtArenaBaseV14 gtSubWorkCapV14 masterWorkCapV14 at *; omega
  have hGtDisj6a : gtArena + (B.header + 12) ≤ sb := by
    dsimp only [gtArena, sb]; unfold gtArenaBaseV14 sealedBaseV14 gtSubWorkCapV14 at *; omega
  have hSbFit6a : sb + 24 + n + 3 * Q + (B.header + 12) + 2 * Q ≤ workCap := by
    rw [hWorkCap]; dsimp only [sb, n, m]; unfold sealedBaseV14 gtSubWorkCapV14 masterWorkCapV14 at *; omega
  have hEulerLt6a : B.euler.euler.metadata.source + 2 * Q < 2 ^ bits := by
    rw [hTourEq22]
    have : 21 * Q + 22 + 2 * Q < workCap := by rw [hWorkCap]; unfold masterWorkCapV14; omega
    exact Nat.lt_of_lt_of_le this (Nat.le_of_lt hBits)
  obtain ⟨st6a, t6a, _, hSt6aLe, hRun6a, _, _, pct6a, hSz6a, hRegs6aKeep, h6a_9,
      h6a_n, h6a_r, h6a_Q, h6a_od, h6a_do, h6a_gtb, h6a_gtl, h6a_thdr, h6a_fb, h6a_vb,
      h6a_eo, h6a_mb, h6a_ecRaw, h6a_td, h6a_ss, h6a_rw, h6a_eb, h6a_sb, h6a_db, h6a_dir, h6a_oc,
      h6a_odArr, h6a_doArr, h6a_ssArr, h6a_ocArr, h6a_gtSlice, h6a_dirZero, h6a_frame⟩ :=
    run_packFixedHeader h24 input raw (m' := g'.arcCount) (loopBase := loopBase)
      r13.qPos hQLe hGtFit6a hGtDisj6a hGtMinQ
      (by have := hQLe; change Q ≤ n at this; change 4 * n + Q ≤ sealedBaseV14 n m; unfold sealedBaseV14; omega)
      (by change treeBase + 7 * Q + (Q + 1) ≤ sealedBaseV14 n m; rw [hTreeEq]; unfold sealedBaseV14; omega)
      (by change emitBase + 2 * n + Q ≤ sealedBaseV14 n m; rw [hEmitEq]; have := hQLe; unfold sealedBaseV14; omega)
      hSbFit6a hBits hEulerLt6a hMacroGe7 t45 (by rw [hDt45, hSz5])
      (by rw [reg_of_regs_eq hReg45 rZero]; exact hRegs5.entry.consts.zero)
      (by rw [reg_of_regs_eq hReg45 rOne]; exact hRegs5.entry.consts.one)
      (by rw [reg_of_regs_eq hReg45 rN]; exact hRegs5.entry.consts.nVal.trans r13.hnEq)
      (by rw [reg_of_regs_eq hReg45 rM]; exact hRegs5.entry.consts.mVal)
      (by rw [reg_of_regs_eq hReg45 rRoot]; exact hRegs5.entry.consts.rootVal)
      (by rw [reg_of_regs_eq hReg45 r5]; exact hRegs5.entry.qVal)
      (by rw [reg_of_regs_eq hReg45 r6]; exact hRegs5.entry.treeBaseVal)
      (by rw [reg_of_regs_eq hReg45 r7]; exact hRegs5.entry.emitBaseVal)
      (by rw [reg_of_regs_eq hReg45 r8]; exact hRegs5.entry.loopBaseVal)
      hGtSlot45 hFirst45 hVisits45 hTD45 hMB45 hPHdr45 hMacro45 r13.hCsMono hCs45
  have h6a_ec : (t6a.data[sb + hdrEulerControl]?).map Fin.val = some B.euler.euler.control := by
    rw [h6a_ecRaw, hCtrlEq]
  let p6a : Program (layout16 bits inputCap workCap hi hw) := packFixedHeaderCode (hi := hi) (hw := hw) h24
  let p456a := joinHalt p45 p6a hPos45
  obtain ⟨hPos456a, hLast456a, t456a, _, hReg456a, hDt456a, hPc456a, hRun456a, _⟩ :=
    run_joinHalt_end p45 p6a hPos45 (packFixedHeaderCode_pos h24) hLast45 (packFixedHeaderCode_last h24)
      hRun45 hPc45 rfl rfl hRun6a pct6a
  -- Stage 6b: ol.ownerCode
  have hTreeFit6a : treeBase + staticTreeWords Q ≤ t456a.data.size := by
    rw [hDt456a, hSz6a, hTreeEq, hWorkCap]; unfold staticTreeWords masterWorkCapV14; omega
  have hTreeMem6a : ∀ k, treeBase ≤ k → k < treeBase + staticTreeWords Q → t456a.data[k]? = r13.tFront.data[k]? :=
    fun k hk1 hk2 => by
      have hLtSb : k < sb := by
        dsimp only [sb, treeBase, quarter, cap, Q] at *
        unfold staticTreeWords prefixTreeBase prefixQuarter prefixCapV14 at hk2
        unfold sealedBaseV14; omega
      have hLtEmit : k < emitBase := by rw [hTreeEq] at hk2; rw [hEmitEq]; unfold staticTreeWords at hk2; omega
      rw [hDt456a, h6a_frame k hLtSb]; exact hT45LtEmit k (by rw [hTreeEq] at hk1; omega) hLtEmit
  let S6a := staticTreeSlice_ofMem r13.S hTreeFit6a hTreeMem6a
  have hMatch6a : MatchesPackedLayout S6a := matchesPackedLayout_ofMem r13.hMatches hTreeFit6a hTreeMem6a
  have hFlat6a : ∀ d : Fin Q, (S6a.ramQuotient d).IsFlat := r13.hFlat
  have hRecs6a : ∀ d : Fin Q, OwnerForestPackedRecord S6a d loopBase n g'.arcCount forestUsed t456a.data := by
    intro d
    have hOld := hRecs5 d
    have hVEq : g'.vertexCount = n := r13.hnEq
    have hEndN : RamFamilyForestLoop.ownerForestPtrsBase (384 * (n + m + 1)) n g'.arcCount + 6 * n + 38 * n =
        384 * (n + m + 1) + (78 * n + 10 * g'.arcCount + 37) := by
      have h1 := RamFamilyForestLoop.forestArenaEnd_eq loopBase n g'.arcCount
      unfold RamFamilyForestLoop.forestArenaBase RamFamilyForestLoop.loopWorkWords at h1
      rw [hLoopEq] at h1
      exact h1
    have hSmall : 1 + (S5.childSlice d).length < 3 →
        ∀ k < 6, (t456a.data[RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + k]?).map Fin.val = some 0 := by
      intro hSm k hk
      have hLtSb : RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + k < sb := by
        have := d.isLt; have := hQLe; dsimp only [sb]; rw [hLoopEq]; unfold sealedBaseV14; omega
      have hPtrIdxEq : RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + k =
          RamFamilyForestLoop.ownerForestPtrsBase loopBase g'.vertexCount g'.arcCount + 6 * d.val + k := by
        rw [hVEq]
      rw [hDt456a, h6a_frame _ hLtSb, hPtrIdxEq, hDt45]
      dsimp only [OwnerForestPackedRecord] at hOld
      rw [ite_eq_left_iff.mpr fun hn => absurd hSm hn] at hOld
      exact hOld k hk
    -- Transfer `OwnerForestPackedRecord` from `t5.data` to `t456a.data` via cell equality below `sb`
    dsimp only [OwnerForestPackedRecord] at hOld ⊢
    by_cases hSm : 1 + (S5.childSlice d).length < 3
    · have hSm6 : 1 + (S6a.childSlice d).length < 3 := hSm
      exact (ite_eq_left_iff.mpr fun hn => False.elim (hn hSm6)).mpr (hSmall hSm)
    · have hSm6 : ¬ (1 + (S6a.childSlice d).length < 3) := hSm
      rw [ite_eq_right_iff.mpr fun hp => absurd hp hSm] at hOld
      rcases hOld with ⟨pH, dataH, sizeH, rankH, hlarge, incH, covH, rArcH, ordResH, hWidth, ptrBase,
        hSer, hWle, hPtrLo, hPtrHi, hp0, hp1, hp2, hp3, hp4, hp5, hPay⟩
      have hPtrBaseIdx0 : RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val =
          RamFamilyForestLoop.ownerForestPtrsBase loopBase g'.vertexCount g'.arcCount + 6 * d.val := by
        rw [hVEq]
      have hPtrBaseIdx : ∀ off, RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + off =
          RamFamilyForestLoop.ownerForestPtrsBase loopBase g'.vertexCount g'.arcCount + 6 * d.val + off := by
        intro off; rw [hVEq]
      have hArenaEq : RamFamilyForestLoop.forestArenaBase loopBase n g'.arcCount =
          RamFamilyForestLoop.forestArenaBase loopBase g'.vertexCount g'.arcCount := by
        rw [hVEq]
      have hPtrLtSb0 : ∀ off < 6, RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + off < sb := by
        intro off hoff
        have := d.isLt; have := hQLe; dsimp only [sb]; rw [hLoopEq]; unfold sealedBaseV14; omega
      have hp0' : (t456a.data[RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val]?).map Fin.val =
          some ptrBase := by
        have h0Sb := hPtrLtSb0 0 (by decide); rw [Nat.add_zero] at h0Sb
        rw [hDt456a, h6a_frame _ h0Sb, hPtrBaseIdx0, hDt45]; exact hp0
      have hp1' : (t456a.data[RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + 1]?).map Fin.val =
          some (ptrBase + (1 + 3 * ((RetainedProperLoss.packWordColumns ordResH hWidth).dictionary[0]?.map Fin.val).getD 0)) := by
        rw [hDt456a, h6a_frame _ (hPtrLtSb0 1 (by decide)), hPtrBaseIdx, hDt45]; exact hp1
      have hp2' : (t456a.data[RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + 2]?).map Fin.val =
          some (ptrBase + (1 + 3 * ((RetainedProperLoss.packWordColumns ordResH hWidth).dictionary[0]?.map Fin.val).getD 0) +
            (1 + (S5.childSlice d).length + 1)) := by
        rw [hDt456a, h6a_frame _ (hPtrLtSb0 2 (by decide)), hPtrBaseIdx, hDt45]; exact hp2
      have hp3' : (t456a.data[RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + 3]?).map Fin.val =
          some (ptrBase + (1 + 3 * ((RetainedProperLoss.packWordColumns ordResH hWidth).dictionary[0]?.map Fin.val).getD 0) +
            2 * (1 + (S5.childSlice d).length + 1)) := by
        rw [hDt456a, h6a_frame _ (hPtrLtSb0 3 (by decide)), hPtrBaseIdx, hDt45]; exact hp3
      have hp4' : (t456a.data[RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + 4]?).map Fin.val =
          some (ptrBase + (1 + 3 * ((RetainedProperLoss.packWordColumns ordResH hWidth).dictionary[0]?.map Fin.val).getD 0) +
            2 * (1 + (S5.childSlice d).length + 1) + (1 + (S5.childSlice d).length)) := by
        rw [hDt456a, h6a_frame _ (hPtrLtSb0 4 (by decide)), hPtrBaseIdx, hDt45]; exact hp4
      have hp5' : (t456a.data[RamFamilyForestLoop.ownerForestPtrsBase loopBase n g'.arcCount + 6 * d.val + 5]?).map Fin.val =
          some (ptrBase + (1 + 3 * ((RetainedProperLoss.packWordColumns ordResH hWidth).dictionary[0]?.map Fin.val).getD 0) +
            2 * (1 + (S5.childSlice d).length + 1) + (1 + (S5.childSlice d).length) +
            (RetainedProperLoss.packWordColumns ordResH hWidth).entry.size) := by
        rw [hDt456a, h6a_frame _ (hPtrLtSb0 5 (by decide)), hPtrBaseIdx, hDt45]; exact hp5
      have hPay' : ∀ k < (RetainedProperLoss.packWordColumns ordResH hWidth).wordCount,
          t456a.data[ptrBase + k]? =
            (RamForestProgram.Finish.packedPayload (RetainedProperLoss.packWordColumns ordResH hWidth))[k]? := by
        intro k hk
        have hPtrLtSb : ptrBase + k < sb := by
          have hEndG : RamFamilyForestLoop.forestArenaBase (384 * (n + m + 1)) g'.vertexCount g'.arcCount + 38 * g'.vertexCount =
              384 * (n + m + 1) + (78 * g'.vertexCount + 10 * g'.arcCount + 37) := by
            have h1 := RamFamilyForestLoop.forestArenaEnd_eq loopBase g'.vertexCount g'.arcCount
            unfold RamFamilyForestLoop.loopWorkWords at h1
            rw [hLoopEq] at h1
            exact h1
          have hPtrHi' := hPtrHi; rw [hLoopEq] at hPtrHi'
          have : ptrBase + (RetainedProperLoss.packWordColumns ordResH hWidth).wordCount ≤
              RamFamilyForestLoop.forestArenaBase (384 * (n + m + 1)) g'.vertexCount g'.arcCount + forestUsed := hPtrHi'
          have : RamFamilyForestLoop.forestArenaBase (384 * (n + m + 1)) g'.vertexCount g'.arcCount + forestUsed < sb := by
            have := r13.hnEq; have := hForestLe; dsimp only [sb, g'] at *; unfold sealedBaseV14; omega
          omega
        rw [hDt456a, h6a_frame _ hPtrLtSb, hDt45]; exact hPay k hk
      exact (ite_eq_right_iff.mpr fun hp => False.elim (hSm6 hp)).mpr
        ⟨pH, dataH, sizeH, rankH, hlarge, incH, covH, rArcH, ordResH, hWidth, ptrBase,
          hSer, hWle, hArenaEq ▸ hPtrLo, hArenaEq ▸ hPtrHi, hp0', hp1', hp2', hp3', hp4', hp5', hPay'⟩
  have hQSt6a : ∀ j ≤ Q, (t456a.data[emitBase + 2 * n + j]?).map Fin.val = some (qStartFn S6a j) := by
    intro j hj
    have hEqData : (t456a.data[emitBase + 2 * n + j]?).map Fin.val =
        (t5.data[emitBase + 2 * g'.vertexCount + j]?).map Fin.val := by
      have hIdxEq : emitBase + 2 * n + j = emitBase + 2 * g'.vertexCount + j := by
        have := r13.hnEq; dsimp only [g', n] at *; omega
      rw [hIdxEq, hDt456a, h6a_frame _ (by dsimp only [sb, g'] at *; have := r13.hnEq; rw [hEmitEq]; unfold sealedBaseV14; omega), ← hDt45]
    exact hEqData.trans (hQSt5_out j hj)
  have hArcs6a : ∀ (d : Fin Q) (p : Nat) (hp : p < (S6a.emittedArcs d).length),
      let ea := (countingSortedArcs (1 + (S6a.childSlice d).length) (S6a.emittedArcs d))[p]'(
        Nat.lt_of_lt_of_eq hp (countingSortedArcs_length _ (fun _ hx => (S6a.emittedArc_bounds d hx).2.1)).symm)
      (t456a.data[emitBase + 3 * n + 1 + (qStartFn S6a d.val + p)]?).map Fin.val = some ea.srcLocal ∧
      (t456a.data[emitBase + 3 * n + g'.arcCount + 1 + (qStartFn S6a d.val + p)]?).map Fin.val = some ea.headLocal ∧
      (t456a.data[emitBase + 3 * n + 2 * g'.arcCount + 1 + (qStartFn S6a d.val + p)]?).map Fin.val = some ea.tailEntry := by
    intro d p hp
    have hBoundP : qStartFn S5 d.val + p < g'.arcCount := by
      have hpS : p < (r13.S.emittedArcs d).length := hp
      have : qStartFn r13.S d.val + (r13.S.emittedArcs d).length ≤ g'.arcCount := by
        rw [← qStartFn_succ r13.S d.isLt]; exact qStartFn_le_arcCount r13.S (d.val + 1)
      change qStartFn r13.S d.val + p < g'.arcCount; omega
    have h1 := hArcs5_out d p hp
    have hIdx1 : emitBase + 3 * n + 1 + (qStartFn S6a d.val + p) =
        emitBase + 3 * g'.vertexCount + 1 + (qStartFn S5 d.val + p) := by
      change emitBase + 3 * n + 1 + (qStartFn S5 d.val + p) = _; have := r13.hnEq; dsimp only [g', n] at *; omega
    have hIdx2 : emitBase + 3 * n + g'.arcCount + 1 + (qStartFn S6a d.val + p) =
        emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn S5 d.val + p) := by
      change emitBase + 3 * n + g'.arcCount + 1 + (qStartFn S5 d.val + p) = _; have := r13.hnEq; dsimp only [g', n] at *; omega
    have hIdx3 : emitBase + 3 * n + 2 * g'.arcCount + 1 + (qStartFn S6a d.val + p) =
        emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn S5 d.val + p) := by
      change emitBase + 3 * n + 2 * g'.arcCount + 1 + (qStartFn S5 d.val + p) = _; have := r13.hnEq; dsimp only [g', n] at *; omega
    have hLtSb1 : emitBase + 3 * g'.vertexCount + 1 + (qStartFn S5 d.val + p) < sb := by
      dsimp only [sb, g'] at *; have := r13.hnEq; rw [hEmitEq]; unfold sealedBaseV14; omega
    have hLtSb2 : emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn S5 d.val + p) < sb := by
      dsimp only [sb, g'] at *; have := r13.hnEq; have := hm'Le; rw [hEmitEq]; unfold sealedBaseV14; omega
    have hLtSb3 : emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn S5 d.val + p) < sb := by
      dsimp only [sb, g'] at *; have := r13.hnEq; have := hm'Le; rw [hEmitEq]; unfold sealedBaseV14; omega
    have hEq1 : (t456a.data[emitBase + 3 * n + 1 + (qStartFn S6a d.val + p)]?).map Fin.val =
        (t5.data[emitBase + 3 * g'.vertexCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val := by
      rw [hIdx1, hDt456a, h6a_frame _ hLtSb1, ← hDt45]
    have hEq2 : (t456a.data[emitBase + 3 * n + g'.arcCount + 1 + (qStartFn S6a d.val + p)]?).map Fin.val =
        (t5.data[emitBase + 3 * g'.vertexCount + g'.arcCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val := by
      rw [hIdx2, hDt456a, h6a_frame _ hLtSb2, ← hDt45]
    have hEq3 : (t456a.data[emitBase + 3 * n + 2 * g'.arcCount + 1 + (qStartFn S6a d.val + p)]?).map Fin.val =
        (t5.data[emitBase + 3 * g'.vertexCount + 2 * g'.arcCount + 1 + (qStartFn S5 d.val + p)]?).map Fin.val := by
      rw [hIdx3, hDt456a, h6a_frame _ hLtSb3, ← hDt45]
    exact ⟨hEq1.trans h1.1, hEq2.trans h1.2.1, hEq3.trans h1.2.2⟩
  have hConst6a : ConstRegs n g'.arcCount r.val t456a :=
    { zero := by rw [reg_of_regs_eq hReg456a rZero, hRegs6aKeep rZero (by decide), reg_of_regs_eq hReg45 rZero]; exact hRegs5.entry.consts.zero
      one := by rw [reg_of_regs_eq hReg456a rOne, hRegs6aKeep rOne (by decide), reg_of_regs_eq hReg45 rOne]; exact hRegs5.entry.consts.one
      nVal := by rw [reg_of_regs_eq hReg456a rN, hRegs6aKeep rN (by decide), reg_of_regs_eq hReg45 rN]; exact hRegs5.entry.consts.nVal.trans r13.hnEq
      mVal := by rw [reg_of_regs_eq hReg456a rM, hRegs6aKeep rM (by decide), reg_of_regs_eq hReg45 rM]; exact hRegs5.entry.consts.mVal
      rootVal := by rw [reg_of_regs_eq hReg456a rRoot, hRegs6aKeep rRoot (by decide), reg_of_regs_eq hReg45 rRoot]; exact hRegs5.entry.consts.rootVal }
  obtain ⟨st6b, t6b, ownerUsed, hSt6bLe, hOwnerUsedLe, hSbTotFit, hRun6b, pct6b, hSz6b,
      hConst6b, hr5_6b, hr6_6b, hr8_6b, hr9_6b, hFr6b, hDir6b, hBridge6b⟩ :=
    ol.run_spec h24 h32 input r13.hnEq r13.hmLe r13.acyc' r13.order r13.hlen r13.hTopo
      hWorkCap hBits rfl (by rw [← r13.hnEq]; exact hForestLe) t456a (by rw [hDt456a, hSz6a]) r13.qPos hQLe hConst6a
      (by rw [reg_of_regs_eq hReg456a r5, hRegs6aKeep r5 (by decide), reg_of_regs_eq hReg45 r5]; exact hRegs5.entry.qVal)
      (by rw [reg_of_regs_eq hReg456a r6, hRegs6aKeep r6 (by decide), reg_of_regs_eq hReg45 r6]; exact hRegs5.entry.treeBaseVal)
      (by rw [reg_of_regs_eq hReg456a r7, hRegs6aKeep r7 (by decide), reg_of_regs_eq hReg45 r7]; exact hRegs5.entry.emitBaseVal)
      (by rw [reg_of_regs_eq hReg456a r8, hRegs6aKeep r8 (by decide), reg_of_regs_eq hReg45 r8]; exact hRegs5.entry.loopBaseVal)
      (by rw [reg_of_regs_eq hReg456a r9]; exact h6a_9)
      S6a hMatch6a hFlat6a hRecs6a hQSt6a hArcs6a
      (by rw [hDt456a]; exact h6a_Q)
      (by rw [hDt456a]; exact h6a_ss)
      (by rw [hDt456a]; exact h6a_eb)
      (by rw [hDt456a]; exact h6a_sb)
      (by rw [hDt456a]; exact h6a_db)
      (by rw [hDt456a]; exact h6a_dir)
      (by rw [hDt456a]; exact h6a_oc)
      (fun i => by
        have stored : t456a.data[sb + 24 + n + Q + i.val]? =
            t5.data[emitBase + i.val]? := by
          rw [hDt456a, h6a_ssArr i.val i.isLt, hDt45]
        change (t456a.data[sb + 24 + n + Q + i.val]?).map Fin.val =
          some (S6a.selfSlotFn i)
        rw [stored]
        exact hSelf5_out i)
      (fun j hj => by rw [hDt456a]; exact h6a_dirZero j hj)
      (fun j hj => by
        have hj' : j < 11 * Q := hj
        have hjGt : j < B.header + 12 := by
          have hB : 21 * Q + 6 + 12 ≤ B.header + 12 := r13.hGtMin; omega
        have hLtEmit : treeBase + j < emitBase := by
          rw [hTreeEq, hEmitEq]; have := hQLe; omega
        have hLtSb : treeBase + j < sb := by
          dsimp only [sb]; rw [hTreeEq]; have := hQLe; unfold sealedBaseV14; omega
        have hGtTree : t45.data[gtArena + j]? = t45.data[treeBase + j]? := by
          rw [hGtArena45 j hjGt, hT45LtEmit (treeBase + j) (by rw [hTreeEq]; omega) hLtEmit]
          exact r13.hTreeGtEq j hj
        rw [hDt456a, h6a_gtSlice j hjGt, hGtTree, ← h6a_frame (treeBase + j) hLtSb])
      (fun i => by
        have hCs1 : r13.S.childStart i.val = r13.childStart i.val :=
          Option.some.inj ((r13.S.childStart_mem i.val (Nat.le_of_lt i.isLt)).symm.trans
            (r13.hCsAt i.val (Nat.le_of_lt i.isLt)))
        have hCs2 : r13.S.childStart (i.val + 1) = r13.childStart (i.val + 1) :=
          Option.some.inj ((r13.S.childStart_mem (i.val + 1) i.isLt).symm.trans
            (r13.hCsAt (i.val + 1) i.isLt))
        have hSpan : (S6a.childSlice i).length = r13.childStart (i.val + 1) - r13.childStart i.val := by
          change (r13.S.childSlice i).length = _; simp [StaticTreeSlice.childSlice, hCs1, hCs2]
        rw [hSpan, hDt456a]
        exact h6a_ocArr i.val i.isLt)
      (by change 11 * Q ≤ B.header + 12; omega)
      hRetLeQ
      (by
        have hm' : r13.g'.arcCount ≤ g.arcCount := r13.hmLe
        rw [hEmitEq]
        dsimp only [n, m]
        unfold sealedBaseV14
        omega)
      (by
        have h1 : sb + (24 + n + 3 * Q + (B.header + 12)) + 2 * Q ≤ workCap := by
          have := hSbFit6a; omega
        exact h1)
  let p6b : Program (layout16 bits inputCap workCap hi hw) := ol.ownerCode (hi := hi) (hw := hw) h24
  let p456ab := joinHalt p456a p6b hPos456a
  have hP6bPos : 0 < p6b.size := by dsimp only [p6b]; rw [ol.size_eq h24]; exact ol.codeLen_pos
  have hP6bLast : p6b[p6b.size - 1]? = some .halt := by dsimp only [p6b]; rw [ol.size_eq h24]; exact ol.halt_at h24
  have pct6b' : t6b.pc = p6b.size - 1 := by dsimp only [p6b]; rw [ol.size_eq h24]; exact pct6b
  obtain ⟨hPos456ab, hLast456ab, t456ab, _, hReg456ab, hDt456ab, hPc456ab, hRun456ab, _⟩ :=
    run_joinHalt_end p456a p6b hPos456a hP6bPos hLast456a hP6bLast hRun456a hPc456a rfl rfl hRun6b pct6b'
  -- Stage 6c1: shiftDirAndTotalCode
  let dirRel' := 24 + n + 3 * Q + (B.header + 12)
  have hTotLeBound : dirRel' + 2 * Q + ownerUsed ≤ 151000 * n + 1000 := by
    have hRetB : B.header + 12 ≤ gtSubWorkCapV14 n := r13.hRetainedLe
    have hRetF := ol.retainedFactor_le
    have hOl : ownerUsed ≤ ol.retainedFactor * n := hOwnerUsedLe
    have : ol.retainedFactor * n ≤ 150000 * n := Nat.mul_le_mul_right n hRetF
    have hQLe' := hQLe
    dsimp only [dirRel']
    unfold gtSubWorkCapV14 at hRetB
    omega
  have hTotLtBits : dirRel' + 2 * Q + ownerUsed < 2 ^ bits := by
    have : sb + (dirRel' + 2 * Q + ownerUsed) ≤ workCap := by
      dsimp only [dirRel']; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hSbTotFit
    exact Nat.lt_of_le_of_lt (by omega) hBits
  have hDirAt6b : (t456ab.data[sb + hdrOwnerDir]?).map Fin.val = some dirRel' := by
    rw [hDt456ab, hFr6b _ (by dsimp only [dirRel', sb, n, m, Q] at *; unfold hdrOwnerDir; omega), hDt456a]
    exact h6a_dir
  have hDirVals6b : ∀ j < 2 * Q, ∃ w : Word bits, t456ab.data[sb + dirRel' + j]? = some w ∧ (w.val = 0 ∨ sb ≤ w.val) := by
    intro j hj
    obtain ⟨w, hwAt, hwRg⟩ := hDir6b j hj
    refine ⟨w, ?_, ?_⟩
    · rw [hDt456ab]; exact hwAt
    · rcases hwRg with h0 | ⟨hlo, _⟩
      · left; exact h0
      · right; dsimp only [sb, n, m] at *; omega
  have hConst6c1In : ConstRegs n g'.arcCount r.val t456ab :=
    { zero := by rw [reg_of_regs_eq hReg456ab rZero]; exact hConst6b.zero
      one := by rw [reg_of_regs_eq hReg456ab rOne]; exact hConst6b.one
      nVal := by rw [reg_of_regs_eq hReg456ab rN]; exact hConst6b.nVal
      mVal := by rw [reg_of_regs_eq hReg456ab rM]; exact hConst6b.mVal
      rootVal := by rw [reg_of_regs_eq hReg456ab rRoot]; exact hConst6b.rootVal }
  obtain ⟨st6c1, t6c1, _, hSt6c1Le, hRun6c1, _, _, pct6c1, hSz6c1, hRegs6c1, hTot6c1, hShifted6c1, hFr6c1⟩ :=
    run_shiftDirAndTotal h24 input (treeBase := treeBase)
      (hSbFit := by have := hSbTotFit; omega)
      (hSbLt := Nat.lt_of_le_of_lt (by have := hSbTotFit; omega) hBits)
      (hDirFit := by dsimp only [dirRel'] at hSbTotFit ⊢; omega)
      (hDirLt := Nat.lt_of_le_of_lt (by dsimp only [dirRel'] at hSbTotFit ⊢; omega) hBits)
      hTotLtBits (by dsimp only [dirRel']; omega)
      t456ab (by rw [hDt456ab, hSz6b]) hConst6c1In
      (by rw [reg_of_regs_eq hReg456ab r5]; exact hr5_6b)
      (by rw [reg_of_regs_eq hReg456ab r6]; exact hr6_6b)
      (by rw [reg_of_regs_eq hReg456ab r8]; exact hr8_6b)
      (by rw [reg_of_regs_eq hReg456ab r9]; exact hr9_6b)
      hDirAt6b hDirVals6b
  let p6c1 : Program (layout16 bits inputCap workCap hi hw) := shiftDirAndTotalCode (hi := hi) (hw := hw) h24
  let p456ac1 := joinHalt p456ab p6c1 hPos456ab
  obtain ⟨hPos456ac1, hLast456ac1, t456ac1, _, hReg456ac1, hDt456ac1, hPc456ac1, hRun456ac1, _⟩ :=
    run_joinHalt_end p456ab p6c1 hPos456ab (shiftDirAndTotalCode_pos h24) hLast456ab (shiftDirAndTotalCode_last h24)
      hRun456ab hPc456ab rfl rfl hRun6c1 pct6c1
  -- Stage 6c2: shiftToZeroPhase
  let totalWords := dirRel' + 2 * Q + ownerUsed
  have hTotFitEnd : sb + totalWords ≤ workCap := by
    dsimp only [totalWords, dirRel']; rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hSbTotFit
  have hRegs6c2In : RamSealedPacker.SealedPackEntryRegs n g'.arcCount r.val Q treeBase 0 0 sb t456ac1 :=
    { consts :=
        { zero := by rw [reg_of_regs_eq hReg456ac1 rZero]; exact hRegs6c1.consts.zero
          one := by rw [reg_of_regs_eq hReg456ac1 rOne]; exact hRegs6c1.consts.one
          nVal := by rw [reg_of_regs_eq hReg456ac1 rN]; exact hRegs6c1.consts.nVal
          mVal := by rw [reg_of_regs_eq hReg456ac1 rM]; exact hRegs6c1.consts.mVal
          rootVal := by rw [reg_of_regs_eq hReg456ac1 rRoot]; exact hRegs6c1.consts.rootVal }
      qVal := by rw [reg_of_regs_eq hReg456ac1 r5]; exact hRegs6c1.qVal
      treeBaseVal := by rw [reg_of_regs_eq hReg456ac1 r6]; exact hRegs6c1.treeBaseVal
      forestPtrsVal := by rw [reg_of_regs_eq hReg456ac1 r7]; exact hRegs6c1.forestPtrsVal
      exitPtrsVal := by rw [reg_of_regs_eq hReg456ac1 r8]; exact hRegs6c1.exitPtrsVal
      sealedBaseVal := by rw [reg_of_regs_eq hReg456ac1 r9]; exact hRegs6c1.sealedBaseVal }
  obtain ⟨t6c2, st6c2, hSt6c2Eq, hRun6c2, hSz6c2, hCopy6c2⟩ :=
    run_shiftToZeroPhase h32 hBits hRegs6c2In (by rw [hDt456ac1, hSz6c1])
      (by rw [hDt456ac1]; exact hTot6c1) (by dsimp only [sb]; unfold sealedBaseV14; omega) hTotFitEnd
  let p6c2 : Program (layout16 bits inputCap workCap hi hw) := (shiftToZeroPhase (hi := hi) (hw := hw) h32).code
  have hp6c2Pos : 0 < p6c2.size := by
    change 0 < (shiftToZeroCode (hi := hi) (hw := hw) h32).size
    rw [shiftToZeroCode_size]; decide
  obtain ⟨tBack, _, _, hDtBack, _, hRunBack, _, _⟩ :=
    run_joinHalt p456ac1 p6c2 hPos456ac1 hLast456ac1 hp6c2Pos hRun456ac1 hPc456ac1 hRun6c2
  have hBackEqFront : ∀ j < dirRel', j ≠ hdrTotalWords →
      tBack.data[j]? = t456a.data[sb + j]? := fun j hj hne => by
    have hjTot : j < totalWords := by dsimp only [totalWords]; omega
    have hLtDir0 : sb + j < sb + dirRel' := by omega
    have hLtDir : sb + j < sealedBaseV14 g.vertexCount g.arcCount +
        (24 + g.vertexCount + 3 * (denseVertices r13.g' ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩ r13.order r13.hTopo).length + (B.header + 12)) := by
      change sb + j < sb + dirRel' at hLtDir0; exact hLtDir0
    rw [hDtBack, hCopy6c2 j hjTot, hDt456ac1,
      hFr6c1 (sb + j) (by intro e; apply hne; have : hdrTotalWords = 15 := rfl; omega) (Or.inl (by omega)),
      hDt456ab, hFr6b (sb + j) hLtDir]
  have hBackHdrEq : ∀ {off : Nat} (hLt : off < 24), off ≠ hdrTotalWords →
      tBack.data[off]? = t456a.data[sb + off]? := fun {off} hLt hne =>
    hBackEqFront off (by dsimp only [dirRel']; omega) hne
  have hStBackBound : k4a + k4b + 2 + st5 + st6a + st6b + st6c1 + st6c2 ≤
      991200000 * ((n + m + 1) * L n) := by
    have hL : 1 ≤ L n := one_le_L n
    have hNm : 1 ≤ (n + m + 1) * L n := Nat.mul_pos (by omega) hL
    have hNmLe : n + m + 1 ≤ (n + m + 1) * L n := Nat.le_mul_of_pos_right _ hL
    have hmLe' : g'.arcCount ≤ m := hm'Le
    have h4bBnd : k4b ≤ 384 * ((n + m + 1) * L n) := by
      have hSub : steps4b_sub ≤ 128 * ((n + m + 1) * L n) := by
        have h1 := hSt4bLe; rw [r13.hnEq] at h1
        have h2 : (n + g'.arcCount + 1) * L n ≤ (n + m + 1) * L n :=
          Nat.mul_le_mul_right (L n) (by omega)
        calc steps4b_sub ≤ 128 * (n + g'.arcCount + 1) * L n := h1
          _ = 128 * ((n + g'.arcCount + 1) * L n) := Nat.mul_assoc 128 (n + g'.arcCount + 1) (L n)
          _ ≤ 128 * ((n + m + 1) * L n) := Nat.mul_le_mul_left 128 h2
      omega
    have h5Bnd : st5 ≤ 94500 * ((n + m + 1) * L n) := by
      have h1 := hSt5Le
      have hSf : PaperB.RamForestProgram.Sweep.sweepFactor hCutMode (L g'.vertexCount) = L n := by
        dsimp only [hCutMode, PaperB.RamForestProgram.Sweep.sweepFactor]; rw [r13.hnEq]
      rw [hSf, r13.hnEq] at h1
      have h2 : (n + g'.arcCount + 1) * L n ≤ (n + m + 1) * L n := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans h1 (Nat.mul_le_mul_left 94500 h2)
    have h6aBnd : st6a ≤ 15400 * ((n + m + 1) * L n) := by omega
    have h6bBnd : st6b ≤ 990000000 * ((n + m + 1) * L n) := by
      have h1 := hSt6bLe
      have hSf := ol.stepFactor_le
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hSf)
    have h6c2Bnd : st6c2 ≤ 907000 * ((n + m + 1) * L n) := by
      have : totalWords ≤ 151000 * n + 1000 := hTotLeBound
      rw [hSt6c2Eq]
      omega
    omega
  let gtBase := 24 + n + 3 * Q
  let gtLen := B.header + 12
  have hBackEq : v14BackCode n m h32 hBits hPrefFit owner ol = joinHalt p456ac1 p6c2 hPos456ac1 := rfl
  exact ⟨⟨k4a + k4b + 2 + st5 + st6a + st6b + st6c1 + st6c2, tBack, hStBackBound,
    by
      rw [hBackEq]
      simpa only [Nat.add_assoc] using hRunBack,
    tBack.data_size, ownerUsed, hOwnerUsedLe, B, rfl, gtBase, gtLen, dirRel', totalWords,
    rfl, rfl, rfl, rfl, hTotFitEnd, hTotLeBound,
    by rw [hDtBack, hCopy6c2 hdrTotalWords (by dsimp only [totalWords, dirRel']; have : hdrTotalWords = 15 := rfl; omega), hDt456ac1]; exact hTot6c1,
    fun _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_n,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_r,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_Q,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_od,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_do,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_gtb,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_gtl,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_thdr,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_fb,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_vb,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_eo,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_mb,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_ec,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_td,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_ss,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_eb,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_sb,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_db,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_dir,
    by dsimp only [sb, n, m] at *; rw [hBackHdrEq (by decide) (by decide), hDt456a]; exact h6a_oc,
    fun v hv => by
      have hvN : v.val < n := Nat.lt_of_lt_of_eq v.isLt r13.hnEq
      have hIdx : sb + (24 + v.val) = sealedBaseV14 g.vertexCount g.arcCount + 24 + v.val := by
        dsimp only [sb, n, m]; omega
      have hLo : 3 ≤ 3 * g.vertexCount + v.val := by have := hnPos; dsimp only [n] at *; omega
      have hHi : 3 * g.vertexCount + v.val < emitBase := by
        rw [hEmitEq]; dsimp only [n] at *; omega
      have hOrigBase : origToDensePlusOneBase g.vertexCount r13.g'.arcCount + v.val = 3 * g.vertexCount + v.val := by
        unfold origToDensePlusOneBase; omega
      rw [hBackEqFront (24 + v.val) (by dsimp only [dirRel']; omega) (by have : hdrTotalWords = 15 := rfl; omega),
        hDt456a, hIdx, h6a_odArr v.val hvN, hT45LtEmit _ hLo hHi, ← hOrigBase]
      exact r13.hOrigToDenseReach v hv,
    fun v hnv => by
      have hvN : v.val < n := Nat.lt_of_lt_of_eq v.isLt r13.hnEq
      have hIdx : sb + (24 + v.val) = sealedBaseV14 g.vertexCount g.arcCount + 24 + v.val := by
        dsimp only [sb, n, m]; omega
      have hLo : 3 ≤ 3 * g.vertexCount + v.val := by have := hnPos; dsimp only [n] at *; omega
      have hHi : 3 * g.vertexCount + v.val < emitBase := by
        rw [hEmitEq]; dsimp only [n] at *; omega
      have hOrigBase : origToDensePlusOneBase g.vertexCount r13.g'.arcCount + v.val = 3 * g.vertexCount + v.val := by
        unfold origToDensePlusOneBase; omega
      rw [hBackEqFront (24 + v.val) (by dsimp only [dirRel']; omega) (by have : hdrTotalWords = 15 := rfl; omega),
        hDt456a, hIdx, h6a_odArr v.val hvN, hT45LtEmit _ hLo hHi, ← hOrigBase]
      exact r13.hOrigToDenseUnreach v hnv,
    fun d hd => by
      have hd' : d < Q := hd
      have hIdx : sb + (24 + n + 2 * Q + d) =
          sealedBaseV14 g.vertexCount g.arcCount + 24 + g.vertexCount + 2 * Q + d := by
        dsimp only [sb, n, m]; omega
      rw [hBackEqFront (24 + n + 2 * Q + d) (by dsimp only [dirRel']; omega) (by have : hdrTotalWords = 15 := rfl; omega),
        hDt456a, hIdx]
      exact h6a_ocArr d hd,
    fun j hj => by
      have hjLt : gtBase + j < dirRel' := by dsimp only [dirRel', gtBase, gtLen]; omega
      have hIdx : sb + (gtBase + j) =
          sealedBaseV14 g.vertexCount g.arcCount + (24 + g.vertexCount + 3 * Q) + j := by
        dsimp only [sb, gtBase, n, m]; omega
      rw [hBackEqFront (gtBase + j) hjLt (by dsimp only [gtBase]; have : hdrTotalWords = 15 := rfl; omega),
        hDt456a, hIdx, h6a_gtSlice j hj]
      exact hGtArena45 j hj,
    fun d => by
      have hSs := hSelf5_out d
      have hd' : d.val < Q := d.isLt
      have hIdx1 : sb + (24 + n + Q + d.val) =
          sealedBaseV14 g.vertexCount g.arcCount + 24 + g.vertexCount + Q + d.val := by
        dsimp only [sb, n, m]; omega
      obtain ⟨w, hwAt, _⟩ := word_mem_eq_of_map_val (by
        rw [hBackEqFront (24 + n + Q + d.val) (by dsimp only [dirRel']; omega) (by have : hdrTotalWords = 15 := rfl; omega),
          hDt456a, hIdx1, h6a_ssArr d.val d.isLt, hDt45]
        exact hSs)
      exact ⟨w, hwAt⟩,
    fun Iwords hI hWork gtBaseW dirBaseW {gDag} dagVC hDagReach hISz hGtW hDirW hCopy => by
      intro d a b tD u v y uSlotW vSlotW ySlotW huSlot hvSlot hySlot hNab hNba hda hdb hdt htd hta htb
        hlca hua hud hvb hvd hyd hyg huv hyu hyv st hpc hdsz hr0 hr1 hr2 hr3 hr4 hr15 aW bW haW hbW hsa hsb
      have hCopyOut : ∀ j < Iwords.size, j ≠ hdrRetainedWords → (j < dirRel' ∨ dirRel' + 2 * Q ≤ j) →
          Iwords[j]? = t6b.data[sb + j]? := by
        intro j hj hn15 hjOut
        have hjTot : j < totalWords := by rw [← hISz]; exact hj
        rw [hCopy j hjTot, hDtBack, hCopy6c2 j hjTot, hDt456ac1,
          hFr6c1 (sb + j) (by intro e; apply hn15; have : hdrRetainedWords = 15 := rfl; have : hdrTotalWords = 15 := rfl; omega)
            (by
              rcases hjOut with hl | hr
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)),
          hDt456ab]
      have hCopyDir : ∀ j < 2 * Q, ∃ w₀ w₁ : Word bits,
          t6b.data[sb + dirRel' + j]? = some w₀ ∧ Iwords[dirRel' + j]? = some w₁ ∧
          w₁.val = if w₀.val = 0 then 0 else w₀.val - sb := by
        intro j hj
        obtain ⟨w₀, w₁, hw₀, hw₁, hwEq⟩ := hShifted6c1 j hj
        refine ⟨w₀, w₁, by rw [← hDt456ab]; exact hw₀, ?_, hwEq⟩
        have hjTot : dirRel' + j < totalWords := by dsimp only [totalWords]; omega
        rw [hCopy (dirRel' + j) hjTot, hDtBack, hCopy6c2 (dirRel' + j) hjTot, hDt456ac1, ← Nat.add_assoc]
        exact hw₁
      have hP : S6a.domParent = r13.parent := r13.hParEq
      have hD : S6a.domDepth = r13.depth := r13.hDepEq
      rw [← hP] at hNab hNba hda hdb hdt hlca hua hvb hyd
      rw [← hD] at hud hvd hyg
      exact hBridge6b Iwords hI hWork gtBaseW dirBaseW dagVC hDagReach hISz hGtW hDirW hCopyOut hCopyDir
        huSlot hvSlot hySlot hNab hNba hda hdb hdt htd hta htb hlca hua hud hvb hvd hyd hyg huv hyu hyv
        hpc hdsz hr0 hr1 hr2 hr3 hr4 hr15 haW hbW hsa hsb⟩⟩

end Stages4to6

/-! ## Section 6: `validGlobalQueryIndex_of_sealed` & `oracleContractV14_of_owner` (`Theorem 1.1`) -/

section MasterTheorem

private theorem queryPayload_retarget {bits inCap1 inCap2 w1 w2 : Nat}
    {hi1 : inCap1 ≤ 2 ^ bits} {hi2 : inCap2 ≤ 2 ^ bits}
    {hw1 : w1 ≤ 2 ^ bits} {hw2 : w2 ≤ 2 ^ bits}
    {length width extra arenaCap : Nat}
    {B : RamStaticEulerTables.Banks length width (extra + 1) arenaCap}
    (hCap : inCap1 = inCap2)
    {in1 : Input (RamForestProgram.layout bits inCap1 w1 hi1 hw1)}
    {in2 : Input (RamForestProgram.layout bits inCap2 w2 hi2 hw2)}
    {values : Fin length → Nat} {positive : 0 < width} {nonempty : 0 < length}
    (hEq : in2.words = in1.words)
    (P : RamStaticEulerTables.QueryPayload B in1 values positive nonempty) :
    RamStaticEulerTables.QueryPayload B in2 values positive nonempty := by
  subst hCap
  exact
    { depths := fun i => by rw [hEq]; exact P.depths i
      metadata := fun k => by rw [hEq]; exact P.metadata k
      micro := ⟨P.micro.fits, fun c => by rw [hEq]; exact P.micro.shape c,
        fun c lo => by rw [hEq]; exact P.micro.row c lo,
        fun c lo hi' => by rw [hEq]; exact P.micro.answer c lo hi'⟩
      macroControl := by rw [hEq]; exact P.macroControl
      macroReady := by
        obtain ⟨Q', minAt, hB, hM, hMac⟩ := P.macroReady
        exact ⟨Q', minAt, hB, hM,
          ⟨fun s hs => by rw [hEq]; exact hMac.log s hs, hMac.levelsFit,
           fun l => by rw [hEq]; exact hMac.power l,
           fun l => by rw [hEq]; exact hMac.directory l,
           fun l j => by rw [hEq]; exact hMac.entries l j,
           fun j => by rw [hEq]; exact hMac.depths j,
           fun j => by rw [hEq]; exact hMac.positions j⟩⟩ }

private def levelPayload_retarget {bits inCap1 inCap2 w1 w2 N length width : Nat}
    {hi1 : inCap1 ≤ 2 ^ bits} {hi2 : inCap2 ≤ 2 ^ bits}
    {hw1 : w1 ≤ 2 ^ bits} {hw2 : w2 ≤ 2 ^ bits}
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (hCap : inCap1 = inCap2)
    {in1 : Input (RamForestProgram.layout bits inCap1 w1 hi1 hw1)}
    {in2 : Input (RamForestProgram.layout bits inCap2 w2 hi2 hw2)}
    {header : Nat} {tour : EulerColumns root parent length}
    {order : LadderHeights.Order root parent}
    {positive : 0 < width} {nonempty : 0 < length}
    (hEq : in2.words = in1.words)
    (P : RamLevelQuery.Payload (depth := depth) in1 header tour order positive nonempty) :
    RamLevelQuery.Payload (depth := depth) in2 header tour order positive nonempty := by
  subst hCap
  exact
    { arenaCap := P.arenaCap
      slots := P.slots
      firstBase := P.firstBase
      microBase := P.microBase
      visitBase := P.visitBase
      vertexDepthBase := P.vertexDepthBase
      bottomBase := P.bottomBase
      logBase := P.logBase
      blockLayout := P.blockLayout
      ladderBank := P.ladderBank
      jumpBank := P.jumpBank
      forest := P.forest
      first := fun x => by rw [hEq]; exact P.first x
      metadata := fun k => by rw [hEq]; exact P.metadata k
      depths := fun p => by rw [hEq]; exact P.depths p
      micro := ⟨P.micro.fits, fun c => by rw [hEq]; exact P.micro.shape c,
        fun c lv => by rw [hEq]; exact P.micro.row c lv,
        fun c lv i => by rw [hEq]; exact P.micro.cell c lv i⟩
      boundary := ⟨P.boundary.model, P.boundary.forest, P.boundary.enoughSlots,
        fun i => by rw [hEq]; exact P.boundary.visits i,
        fun d hd => by rw [hEq]; exact P.boundary.log d hd,
        ⟨fun j => by rw [hEq]; exact P.boundary.jumps.directory j,
         fun j k hk => by rw [hEq]; exact P.boundary.jumps.rows j k hk⟩,
        by rw [hEq]; exact P.boundary.ladder⟩
      descriptor := by rw [hEq]; exact P.descriptor }

private theorem depth_le_val_of_earlier {Q : Nat} {hQPos : 0 < Q}
    {parent : Fin Q → Fin Q} {depth : Fin Q → Nat}
    (hTree : ValidDepthTree ⟨0, hQPos⟩ parent depth)
    (earlier : ∀ v : Fin Q, v ≠ ⟨0, hQPos⟩ → (parent v).val < v.val) :
    ∀ v : Fin Q, depth v ≤ v.val := by
  suffices h : ∀ k (v : Fin Q), v.val ≤ k → depth v ≤ v.val from fun v => h v.val v (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro v hv
    have hV0 : v.val = 0 := Nat.le_zero.mp hv
    have hEq : v = ⟨0, hQPos⟩ := Fin.ext hV0
    rw [hEq, hTree.depth_root]; omega
  | succ k ih =>
    intro v hv
    by_cases hv0 : v = ⟨0, hQPos⟩
    · rw [hv0, hTree.depth_root]; omega
    · have hLt := earlier v hv0
      have hPar := ih (parent v) (by omega)
      rw [hTree.depth_step v hv0]
      omega

private theorem observeSealedState_of_run_local {bits : Nat} {L : Layout bits} (code : Program L)
    {input : Input L} {fuel : Nat} {t : State L} {steps : Nat}
    (cfg : SealedBuild.SealLayout L)
    (hRun : run code input fuel (SealedBuild.initialState L) = some ⟨t, steps⟩)
    (hHead : ((t.data[hdrTotalWords]?).map Fin.val).getD 0 = cfg.k) :
    let retained := SealedBuild.copyPrefix cfg t
    observeSealedState code input fuel cfg.registerFits =
      some ⟨retained, steps + L.registerCount + L.workCap + retained.size,
        input.words.size + L.registerCount + L.workCap + retained.size, retained.size⟩ := by
  unfold observeSealedState
  rw [hRun]
  dsimp only
  rw [hHead, dite_eq_left cfg.k_le_workCap]

private theorem nodup_getElem_inj_local {α : Type _} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i]'hi = xs[j]'hj) :
    i = j := by
  have hpw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hnd)
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hpw i j hi hj hlt heq)
  · rfl
  · exact False.elim (hpw j i hj hi hgt heq.symm)

private noncomputable def mkValidGlobalQueryIndex
    {g : Digraph} {r : Fin g.vertexCount}
    (owner : OwnerCodeFactory) (ol : OwnerLoopContract owner)
    (r13 : Stages1to3Result r (masterV14_h32 g.vertexCount g.arcCount) (masterWorkCapV14_lt g.vertexCount g.arcCount)
      (by unfold prefixCapV14 masterWorkCapV14; omega)
      (gtSubInCapV14_fits g.vertexCount g.arcCount)
      (gtSubWorkCapV14_fits g.vertexCount g.arcCount)
      (oracle_v14_slack_linear_fits g.vertexCount g.arcCount 520 (gtPtrSlotV14 g.vertexCount g.arcCount)
        (by decide) (by unfold gtPtrSlotV14; omega))
      (rawInputOfDigraph g r (rawDagInputCap_fits_v14 g.vertexCount g.arcCount) (masterWorkCapV14_fits g.vertexCount g.arcCount))
      (SealedBuild.initialState _))
    (r46 : Stages4to6Result r (masterV14_h32 g.vertexCount g.arcCount) rfl
      (masterWorkCapV14_lt g.vertexCount g.arcCount)
      (by unfold prefixCapV14 masterWorkCapV14; omega)
      (gtSubInCapV14_fits g.vertexCount g.arcCount)
      (gtSubWorkCapV14_fits g.vertexCount g.arcCount)
      (oracle_v14_slack_linear_fits g.vertexCount g.arcCount 520 (gtPtrSlotV14 g.vertexCount g.arcCount)
        (by decide) (by unfold gtPtrSlotV14; omega))
      (rawInputOfDigraph g r (rawDagInputCap_fits_v14 g.vertexCount g.arcCount) (masterWorkCapV14_fits g.vertexCount g.arcCount))
      (SealedBuild.initialState _) owner ol r13)
    (cfg : SealedBuild.SealLayout (layout16 (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)
      (rawDagInputCap g.vertexCount g.arcCount) (masterWorkCapV14 g.vertexCount g.arcCount)
      (rawDagInputCap_fits_v14 g.vertexCount g.arcCount) (masterWorkCapV14_fits g.vertexCount g.arcCount)))
    (hCfgK : cfg.k = r46.totalWords) :
    let retained := SealedBuild.copyPrefix cfg r46.tBack
    let b : OracleContract.BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount) :=
      ⟨retained, (r13.stFront + r46.stBack) + 16 + masterWorkCapV14 g.vertexCount g.arcCount + retained.size,
        (rawDagInputCap g.vertexCount g.arcCount) + 16 + masterWorkCapV14 g.vertexCount g.arcCount + retained.size,
        retained.size⟩
    ValidGlobalQueryIndexV14 owner g r (b.index g.vertexCount) := by
  intro retained b
  let n := g.vertexCount
  let m := g.arcCount
  let bits := wordBits oracleWordSlackV14 n m
  let g' := r13.g'
  let r' : Fin g'.vertexCount := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt r13.hnEq.symm⟩
  let dense := denseVertices g' r' r13.order r13.hTopo
  let Q := dense.length
  let I := b.index g.vertexCount
  have hRetSize : retained.size = r46.totalWords := by simp [retained, SealedBuild.copyPrefix, hCfgK]
  have hRetAt : ∀ j < r46.totalWords, retained[j]? = r46.tBack.data[j]? := by
    intro j hj
    have hjCfg : j < cfg.k := hCfgK ▸ hj
    have hL : (SealedBuild.copyPrefix cfg r46.tBack)[j]? =
        some (r46.tBack.data[j]'(by rw [r46.hSz]; exact Nat.le_trans hjCfg cfg.k_le_workCap)) := by
      simp [SealedBuild.copyPrefix, hjCfg]
    rw [hL, Array.getElem?_eq_getElem (by rw [r46.hSz]; exact Nat.le_trans hjCfg cfg.k_le_workCap)]
  have hIAt : ∀ j < r46.totalWords, I.words[j]? = r46.tBack.data[j]? := hRetAt
  have hISize : I.words.size = r46.totalWords := hRetSize
  have h32 := masterV14_h32 n m
  have h24 : 24 < 2 ^ bits := Nat.lt_of_lt_of_le (by decide) h32
  have hBits := masterWorkCapV14_lt n m
  have hILtWork : I.words.size ≤ masterWorkCapV14 n m := by rw [hISize, ← hCfgK]; exact cfg.k_le_workCap
  have hI : I.words.size ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_of_le_of_lt hILtWork hBits)
  have hWork : OracleContractV14.queryWorkCapV14 ≤ 2 ^ bits := masterV14_h64 n m
  have hV : n ≤ 2 ^ bits := by
    have : n ≤ masterWorkCapV14 n m := by unfold masterWorkCapV14; omega
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt this hBits)
  have hQPos : 0 < Q := r13.qPos
  have hQLe : Q ≤ n := r13.qLe
  have hQLtBits : Q ≤ 2 ^ bits := Nat.le_trans hQLe hV
  have hDirLeTot : r46.dirRel ≤ r46.totalWords := by rw [r46.hTotEq]; omega
  have hHdrFit : hdrV14Size ≤ I.words.size := by
    rw [hISize]; have : r46.dirRel = r46.gtBase + r46.gtLen := r46.hDirRelEq
    have : r46.gtBase = 24 + n + 3 * Q := r46.hGtBaseEq
    unfold hdrV14Size; omega
  let denseToOrig : Fin Q → Fin n :=
    fun d => ⟨(dense[d.val]'d.isLt).val, Nat.lt_of_lt_of_eq (dense[d.val]'d.isLt).isLt r13.hnEq⟩
  letI : DecidablePred (g'.InitiallyReachable r') := fun _ => Classical.propDecidable _
  let origToDense : Fin n → Nat := fun v =>
    if g'.InitiallyReachable r' ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩ then
      dense.idxOf ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩ + 1
    else 0
  let gDag := denseDigraph Q r13.inStart r13.inSrc
  have hDagVC : gDag.vertexCount = Q := rfl
  have hDagAcyc : gDag.IsAcyclic := ⟨Fin.val, fun u v hArc => r13.hDenseTopo u v ((r13.hDenseDigraph u v).mp hArc)⟩
  have hSurvInit : ∀ v : Fin n,
      g.InitiallyReachable r v ↔ g'.InitiallyReachable r' ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩ := by
    intro v
    exact (r13.hSurv (fun _ => False) ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩).symm
  have hNodup := denseVertices_nodup g' r' r13.order r13.hTopo
  have hRootEq : denseToOrig ⟨0, hQPos⟩ = r :=
    Fin.ext (congrArg (Fin.val : Fin g'.vertexCount → Nat) r13.hDense0)
  have hUnreachMap : ∀ v, ¬ g.InitiallyReachable r v → origToDense v = 0 := by
    intro v hnv; dsimp only [origToDense]
    exact ite_eq_right_iff.mpr fun h => absurd h (fun hh => hnv ((hSurvInit v).mpr hh))
  have hReachMap : ∀ v, g.InitiallyReachable r v → ∃ d : Fin Q, origToDense v = d.val + 1 ∧ denseToOrig d = v := by
    intro v hv
    have hv' := (hSurvInit v).mp hv
    have hMem : (⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩ : Fin g'.vertexCount) ∈ dense :=
      (denseVertices_mem_iff g' r' r13.order r13.hTopo _).mpr hv'
    have hLt : dense.idxOf ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩ < Q := List.idxOf_lt_length_of_mem hMem
    refine ⟨⟨dense.idxOf ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩, hLt⟩, ?_, ?_⟩
    · dsimp only [origToDense]; exact ite_eq_left_iff.mpr fun h => absurd hv' h
    · exact Fin.ext (congrArg (Fin.val : Fin g'.vertexCount → Nat) (List.getElem_idxOf hLt))
  have hDenseReach : ∀ d : Fin Q, g.InitiallyReachable r (denseToOrig d) ∧ origToDense (denseToOrig d) = d.val + 1 := by
    intro d
    have hr' := r13.hDenseReach d.val d.isLt
    have hrOrig := (hSurvInit (denseToOrig d)).mpr hr'
    refine ⟨hrOrig, ?_⟩
    dsimp only [origToDense]
    rw [ite_eq_left_iff.mpr fun h => absurd hr' h]
    have hIdx : dense.idxOf (dense[d.val]'d.isLt) = d.val :=
      nodup_getElem_inj_local hNodup (List.idxOf_lt_length_of_mem (List.getElem_mem d.isLt)) d.isLt
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem d.isLt)))
    rw [show (⟨(denseToOrig d).val, Nat.lt_of_lt_of_eq (denseToOrig d).isLt r13.hnEq.symm⟩ : Fin g'.vertexCount) =
      dense[d.val]'d.isLt from rfl, hIdx]
  have hDagSurv : ∀ (failed : Fin n → Prop) (tD : Fin Q),
      gDag.SurvivingPath (fun x => failed (denseToOrig ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hDagVC.symm⟩))
        ⟨0, Nat.lt_of_lt_of_eq hQPos hDagVC.symm⟩ ⟨tD.val, Nat.lt_of_lt_of_eq tD.isLt hDagVC.symm⟩ ↔
        g.SurvivingPath failed r (denseToOrig tD) := by
    intro failed tD
    have hG' := r13.hSurv failed (dense[tD.val]'tD.isLt)
    have hD0' : dense[0]'(denseVertices_length_pos g' r' r13.order r13.hTopo) = r' := r13.hDense0
    constructor
    · intro hp
      change (denseDigraph dense.length r13.inStart r13.inSrc).SurvivingPath
        (fun x => failed ⟨(dense[x.val]'x.isLt).val, Nat.lt_of_lt_of_eq (dense[x.val]'x.isLt).isLt r13.hnEq⟩)
        ⟨0, hQPos⟩ tD at hp
      have hp' := denseDigraph_survivingPath_to_g_local (Q := dense.length)
        (failed := fun y : Fin g'.vertexCount => failed ⟨y.val, Nat.lt_of_lt_of_eq y.isLt r13.hnEq⟩)
        rfl r13.hDenseDigraph hp
      rw [hD0'] at hp'
      exact hG'.mp hp'
    · intro hp
      obtain ⟨bD, hbEq, hpD⟩ := g_survivingPath_to_denseDigraph_local r13.hDenseDigraph r13.hDenseReach
        (hG'.mpr hp) ⟨0, hQPos⟩ hD0'
      have hbIdx : bD = tD := Fin.ext (nodup_getElem_inj_local hNodup bD.isLt tD.isLt hbEq)
      subst hbIdx; exact hpD
  -- Slice agreement `[gtBase .. gtBase + gtLen)` with `tFront.data[gtArena .. gtArena + gtLen)`
  let gtSlice := I.words.extract r46.gtBase (r46.gtBase + r46.gtLen)
  have hGtFitI : r46.gtBase + r46.gtLen ≤ I.words.size := by
    rw [hISize, r46.hTotEq, r46.hDirRelEq]; omega
  have hGtFits : gtSlice.size ≤ 2 ^ bits := by
    dsimp only [gtSlice]; rw [Array.size_extract]; omega
  have hGtAgree : ∀ j < gtSlice.size, I.words[r46.gtBase + j]? = gtSlice[j]? := by
    intro j hj
    dsimp only [gtSlice]
    rw [Array.getElem?_extract, Nat.min_eq_left hGtFitI, ite_eq_left (by simpa [gtSlice, hGtFitI] using hj)]
  have hGtSliceEqFront : gtSlice = r13.tFront.data.extract (gtArenaBaseV14 n m)
      (gtArenaBaseV14 n m + ((globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12)) := by
    have hGtLenRfl : r46.gtLen = (globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12 := by
      rw [r46.hGtLenEq, r46.hBEq]
    apply Array.ext
    · rw [Array.size_extract, Nat.min_eq_left hGtFitI, Nat.add_sub_cancel_left]
      exact hGtLenRfl.trans r13.hRetainedSz.symm
    · intro i hiL hiR
      have hiBnd : i < r46.gtLen := by simpa [gtSlice, hGtFitI] using hiL
      have h1 : gtSlice[i]? = I.words[r46.gtBase + i]? := (hGtAgree i hiL).symm
      have h2 : I.words[r46.gtBase + i]? = r46.tBack.data[r46.gtBase + i]? :=
        hIAt (r46.gtBase + i) (by omega)
      have h3 : r46.tBack.data[r46.gtBase + i]? = r13.tFront.data[gtArenaBaseV14 n m + i]? :=
        r46.hGtSliceMatch i hiBnd
      have h4 := (r13.hGtSliceEq i (hGtLenRfl ▸ hiBnd)).symm
      have hOpt : gtSlice[i]? =
          (r13.tFront.data.extract (gtArenaBaseV14 n m)
            (gtArenaBaseV14 n m + ((globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12)))[i]? := by
        rw [h1, h2, h3]
        exact h4
      exact Option.some.inj ((Array.getElem?_eq_getElem hiL).symm.trans (hOpt.trans (Array.getElem?_eq_getElem hiR)))
  have hGtLenEqFront : gtSlice.size = (globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12 := by
    rw [hGtSliceEqFront]
    dsimp only [n, m, Q, r', g']
    exact r13.hRetainedSz
  have hGtSizeEq : gtSlice.size = r46.B.header + 12 := by rw [hGtLenEqFront, r46.hBEq]
  have hLenNonempty : 0 < RamStaticTreeBanks.tourWords Q := by unfold RamStaticTreeBanks.tourWords; omega
  have hLenFit : RamStaticTreeBanks.tourWords Q ≤ 2 ^ bits := by
    have : RamStaticTreeBanks.tourWords Q ≤ masterWorkCapV14 n m := by
      unfold RamStaticTreeBanks.tourWords masterWorkCapV14; omega
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt this hBits)
  have hWidthPos := blockWidth_pos (RamStaticTreeBanks.tourWords Q)
  have hWidthLe := RamStaticTreeBanks.width_le (N := Q) hQPos
  have hWidthFit : blockWidth (RamStaticTreeBanks.tourWords Q) + blockWidth (RamStaticTreeBanks.tourWords Q) < 2 ^ bits := by
    have : blockWidth (RamStaticTreeBanks.tourWords Q) + blockWidth (RamStaticTreeBanks.tourWords Q) < masterWorkCapV14 n m := by
      unfold RamStaticTreeBanks.tourWords masterWorkCapV14 at *; omega
    exact Nat.lt_trans this hBits
  let hLvl13 := Classical.choice r13.hLevelPayload
  have hLvlRet : RamLevelQuery.Payload (depth := r13.depth)
      (⟨gtSlice, rfl⟩ : Input (RamForestProgram.layout bits gtSlice.size 0 hGtFits (Nat.zero_le _)))
      r46.B.header (buildEulerColumns r13.hTree) (RamTreeRecords.Build.ladderOrder r13.earlier)
      hWidthPos hLenNonempty := by
    have hInEq : (⟨gtSlice, rfl⟩ : Input (RamForestProgram.layout bits gtSlice.size 0 hGtFits (Nat.zero_le _))).words =
        (⟨r13.tFront.data.extract (gtArenaBaseV14 n m)
          (gtArenaBaseV14 n m + ((globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12)),
          r13.hRetainedSz⟩ :
          Input (RamForestProgram.layout bits ((globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12)
            ((globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12)
            (globalTree_retained_fits r13.qPos r13.hArenaLe r13.hWordGt)
            (globalTree_retained_fits r13.qPos r13.hArenaLe r13.hWordGt))).words := hGtSliceEqFront
    rw [r46.hBEq]
    exact levelPayload_retarget hGtLenEqFront.symm hInEq hLvl13
  have hEulRet : RamStaticEulerTables.QueryPayload r46.B.euler
      (⟨gtSlice, rfl⟩ : Input (RamForestProgram.layout bits gtSlice.size 2 hGtFits
        (Nat.le_trans (by decide : 2 ≤ OracleContractV14.queryWorkCapV14) hWork)))
      (fun i => r13.depth ((buildEulerColumns r13.hTree).vertex i))
      hWidthPos (Fin.pos ((buildEulerColumns r13.hTree).first ⟨0, hQPos⟩)) := by
    have hInEq : (⟨gtSlice, rfl⟩ : Input (RamForestProgram.layout bits gtSlice.size 2 hGtFits
        (Nat.le_trans (by decide : 2 ≤ OracleContractV14.queryWorkCapV14) hWork))).words =
        (⟨r13.tFront.data.extract (gtArenaBaseV14 n m)
          (gtArenaBaseV14 n m + ((globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12)),
          r13.hRetainedSz⟩ :
          Input (RamForestProgram.layout bits ((globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12)
            ((globalBanks Q (gtSubWorkCapV14 n) r13.qPos r13.hArenaLe).header + 12)
            (globalTree_retained_fits r13.qPos r13.hArenaLe r13.hWordGt)
            (globalTree_retained_fits r13.qPos r13.hArenaLe r13.hWordGt))).words := hGtSliceEqFront
    rw [r46.hBEq]
    exact queryPayload_retarget hGtLenEqFront.symm hInEq r13.hEulerPayload
  have hEulCols : RamEulerLCA.Columns (buildEulerColumns r13.hTree) r46.B.firstBase r46.B.visitBase gtSlice := by
    rw [hGtSliceEqFront, r46.hBEq]; exact r13.hEulerCols
  -- Obtain header words on `I.words`
  let hdrWord {off val : Nat} (hLt : off < r46.totalWords)
      (h : (r46.tBack.data[off]?).map Fin.val = some val) :
      { w : Word bits // I.words[off]? = some w ∧ w.val = val } :=
    let ex := word_mem_eq_of_map_val (by
      have hEq : (I.words[off]?).map Fin.val = (r46.tBack.data[off]?).map Fin.val :=
        congrArg (Option.map Fin.val) (hIAt off hLt)
      exact hEq.trans h)
    ⟨Classical.choose ex, Classical.choose_spec ex⟩
  let hdrWordEx {off val : Nat} (hLt : off < r46.totalWords)
      (h : (r46.tBack.data[off]?).map Fin.val = some val) :
      ∃ w : Word bits, I.words[off]? = some w ∧ w.val = val :=
    let r := hdrWord hLt h; ⟨r.1, r.2⟩
  have hHdrLt : ∀ {off : Nat}, off < 24 → off < r46.totalWords := fun h => by
    rw [r46.hTotEq, r46.hDirRelEq, r46.hGtBaseEq]; omega
  obtain ⟨gtBaseW, hgtBaseW, hgtBaseWVal⟩ := hdrWord (hHdrLt (by decide)) r46.hHdrGtBase
  obtain ⟨odBaseW, hodBaseW, hodBaseWVal⟩ := hdrWord (hHdrLt (by decide)) r46.hHdrOrigToDense
  obtain ⟨dirBaseW, hdirBaseW, hdirBaseWVal⟩ := hdrWord (hHdrLt (by decide)) r46.hHdrOwnerDir
  -- Tree `entry`, `stop`, `depth` at `gtBase + ...`
  have hGtMin : 21 * Q + 6 + 12 ≤ r46.gtLen := by
    rw [r46.hGtLenEq, r46.hBEq]; exact r13.hGtMin
  have hpFun : r13.S.packedInput.parent.read = r13.parent := funext fun v => by
    simp [RamQuotientEmitter.StaticTreeSlice.packedInput, StaticHeadSweep.Slots.read, Array.getElem_ofFn, r13.hParEq]
  have hdFun : r13.S.packedInput.depth.read = r13.depth := funext fun v => by
    simp [RamQuotientEmitter.StaticTreeSlice.packedInput, StaticHeadSweep.Slots.read, Array.getElem_ofFn, r13.hDepEq]
  have hEntryExact : ∀ d : Fin Q,
      (I.words[r46.gtBase + 4 * Q + d.val]?).map Fin.val =
        some (LabelledQuotient.entry ⟨0, hQPos⟩ r13.parent r13.depth d) := by
    intro d
    have hQEqD : Q = dense.length := rfl
    have hdLtD : d.val < dense.length := d.isLt
    have hPosLt : r46.gtBase + 4 * Q + d.val < r46.totalWords := by
      have : 11 * Q < r46.gtLen := by omega
      rw [r46.hTotEq, r46.hDirRelEq]; omega
    have hGtJ : 4 * Q + d.val < r46.gtLen := by omega
    rw [Nat.add_assoc, congrArg (Option.map Fin.val) (hIAt (r46.gtBase + (4 * Q + d.val)) (by omega)),
      r46.hGtSliceMatch (4 * Q + d.val) hGtJ,
      r13.hTreeGtEq (4 * Q + d.val) (by change 4 * Q + d.val < 11 * Q; omega), ← Nat.add_assoc]
    have hE := r13.S.entry_mem d
    rw [r13.hMatches.entry_eq d, PackedStaticLayout.entry_exact r13.S.packedInput r13.S.packedInput_ok d,
      hpFun, hdFun] at hE
    exact hE
  have hStopExact : ∀ d : Fin Q,
      (I.words[r46.gtBase + 5 * Q + d.val]?).map Fin.val =
        some (LabelledQuotient.entry ⟨0, hQPos⟩ r13.parent r13.depth d +
          (LabelledQuotient.dfsSubtree ⟨0, hQPos⟩ r13.parent r13.depth d).length) := by
    intro d
    have hQEqD : Q = dense.length := rfl
    have hdLtD : d.val < dense.length := d.isLt
    have hPosLt : r46.gtBase + 5 * Q + d.val < r46.totalWords := by
      have : 11 * Q < r46.gtLen := by omega
      rw [r46.hTotEq, r46.hDirRelEq]; omega
    have hGtJ : 5 * Q + d.val < r46.gtLen := by omega
    rw [Nat.add_assoc, congrArg (Option.map Fin.val) (hIAt (r46.gtBase + (5 * Q + d.val)) (by omega)),
      r46.hGtSliceMatch (5 * Q + d.val) hGtJ,
      r13.hTreeGtEq (5 * Q + d.val) (by change 5 * Q + d.val < 11 * Q; omega), ← Nat.add_assoc]
    have hE := r13.S.stop_mem d
    rw [r13.hMatches.stop_eq d, PackedStaticLayout.stop_exact r13.S.packedInput r13.S.packedInput_ok d,
      hpFun, hdFun] at hE
    exact hE
  have hDepthExact : ∀ d : Fin Q,
      (I.words[r46.gtBase + Q + d.val]?).map Fin.val = some (r13.depth d) := by
    intro d
    have hQEqD : Q = dense.length := rfl
    have hdLtD : d.val < dense.length := d.isLt
    have hPosLt : r46.gtBase + Q + d.val < r46.totalWords := by
      have : 11 * Q < r46.gtLen := by omega
      rw [r46.hTotEq, r46.hDirRelEq]; omega
    have hGtJ : Q + d.val < r46.gtLen := by omega
    rw [Nat.add_assoc, congrArg (Option.map Fin.val) (hIAt (r46.gtBase + (Q + d.val)) (by omega)),
      r46.hGtSliceMatch (Q + d.val) hGtJ,
      r13.hTreeGtEq (Q + d.val) (by change Q + d.val < 11 * Q; omega), ← Nat.add_assoc]
    have hE := r13.S.domDepth_mem d
    rw [r13.hDepEq] at hE
    exact hE
  exact
    { h24 := h24
      hI := hI
      hWork := hWork
      hV := hV
      hVerts := rfl
      hHdrFit := hHdrFit
      Q := Q
      qPos := hQPos
      qLeBits := hQLtBits
      gDag := gDag
      dagVC := hDagVC
      dagAcyc := hDagAcyc
      denseToOrig := denseToOrig
      origToDense := origToDense
      rootEq := hRootEq
      unreachMap := hUnreachMap
      reachMap := hReachMap
      denseReach := hDenseReach
      dagSurvivingIff := hDagSurv
      parent := r13.parent
      depth := r13.depth
      parentSpec := r13.hParSpec
      tree := r13.hTree
      order := RamTreeRecords.Build.ladderOrder r13.earlier
      width := blockWidth (RamStaticTreeBanks.tourWords Q)
      positive := hWidthPos
      widthFit := hWidthFit
      length := RamStaticTreeBanks.tourWords Q
      nonempty := hLenNonempty
      tourLenFit := hLenFit
      tour := buildEulerColumns r13.hTree
      gtBase := r46.gtBase
      gtSlice := gtSlice
      hGtFits := hGtFits
      gtFit := by
        dsimp only [gtSlice]
        rw [Array.size_extract, Nat.min_eq_left hGtFitI, Nat.add_sub_cancel_left]
        exact hGtFitI
      gtAgree := hGtAgree
      eulerExtra := (blockCount (RamStaticTreeBanks.tourWords Q) (blockWidth (RamStaticTreeBanks.tourWords Q))).log2
      eulerArena := gtSubWorkCapV14 n
      eulerBanks := r46.B.euler
      eulerPayload := hEulRet
      firstBase := r46.B.firstBase
      visitBase := r46.B.visitBase
      eulerCols := hEulCols
      treeHeader := r46.B.header
      levelPayload := hLvlRet
      origToDenseBase := 24
      entryBase := r46.gtBase + 4 * Q
      stopBase := r46.gtBase + 5 * Q
      depthBase := r46.gtBase + Q
      ownerDirBase := r46.dirRel
      ownerCountBase := 24 + n + 2 * Q
      selfSlotBase := 24 + n + Q
      gtBaseW := gtBaseW
      hGT := ⟨hgtBaseW, hgtBaseWVal⟩
      hODBase := ⟨odBaseW, hodBaseW, hodBaseWVal⟩
      hFirstHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrFirstBase
      hVisitHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrVisitBase
      hEulerOwnerHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrEulerOwner
      hMicroHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrMicroBase
      hEulerCtrlHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrEulerCtrl
      hTourDepthHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrTourDepth
      hTreeHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrTreeHeader
      hEntryHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrEntryBase
      hStopHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrStopBase
      hDepthHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrDepthBase
      dirBaseW := dirBaseW
      hOwnerDirHdr := ⟨hdirBaseW, hdirBaseWVal⟩
      hOwnerCntHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrOwnerCnt
      hSelfSlotHdr := hdrWordEx (hHdrLt (by decide)) r46.hHdrSelfSlot
      origToDenseAt := fun v => by
        by_cases hv : g'.InitiallyReachable r' ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩
        · obtain ⟨w, hw, hwv⟩ := word_mem_eq_of_map_val (by
            rw [congrArg (Option.map Fin.val) (hIAt (24 + v.val) (by
              dsimp only [n] at *; rw [r46.hTotEq, r46.hDirRelEq, r46.hGtBaseEq]; omega))]
            exact r46.hOrigToDenseReach ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩ hv)
          exact ⟨w, hw, by dsimp only [origToDense]; rw [ite_eq_left_iff.mpr fun hn => absurd hv hn]; exact hwv⟩
        · obtain ⟨w, hw, hwv⟩ := word_mem_eq_of_map_val (by
            rw [congrArg (Option.map Fin.val) (hIAt (24 + v.val) (by
              dsimp only [n] at *; rw [r46.hTotEq, r46.hDirRelEq, r46.hGtBaseEq]; omega))]
            exact r46.hOrigToDenseUnreach ⟨v.val, Nat.lt_of_lt_of_eq v.isLt r13.hnEq.symm⟩ hv)
          exact ⟨w, hw, by dsimp only [origToDense]; rw [ite_eq_right_iff.mpr fun hp => absurd hp hv]; exact hwv⟩
      entryAt := fun d => word_mem_eq_of_map_val (hEntryExact d)
      stopAt := fun d => word_mem_eq_of_map_val (hStopExact d)
      depthAt := fun d => by
        obtain ⟨w, hw, hwv⟩ := word_mem_eq_of_map_val (hDepthExact d)
        have hDepLt : r13.depth d ≤ d.val := depth_le_val_of_earlier r13.hTree r13.earlier d
        have h1 : w.val + 1 < 2 ^ bits := by
          have : r13.depth d + 1 ≤ masterWorkCapV14 n m := by
            have := d.isLt; dsimp only [Q, n, m] at *; unfold masterWorkCapV14; omega
          rw [hwv]; exact Nat.lt_of_le_of_lt this hBits
        have h2 : w.val + 1 + blockWidth (RamStaticTreeBanks.tourWords Q) < 2 ^ bits := by
          have : r13.depth d + 1 + blockWidth (RamStaticTreeBanks.tourWords Q) ≤ masterWorkCapV14 n m := by
            have := d.isLt; dsimp only [Q, n, m] at *; unfold RamStaticTreeBanks.tourWords masterWorkCapV14 at *; omega
          rw [hwv]; exact Nat.lt_of_le_of_lt this hBits
        exact ⟨w, hw, hwv, h1, h2⟩
      ownerCountAt := fun d => by
        obtain ⟨w, hw, hwv⟩ := word_mem_eq_of_map_val (by
          rw [congrArg (Option.map Fin.val) (hIAt (24 + n + 2 * Q + d.val) (by
            dsimp only [n, Q] at *; rw [r46.hTotEq, r46.hDirRelEq, r46.hGtBaseEq]; omega))]
          exact r46.hOwnerCountAt d.val d.isLt)
        refine ⟨w, hw, fun u v y hpu hpv hpy hud hvd hyd huv hyu hyv => ?_⟩
        have hNz : ∀ z : Fin Q, r13.parent z = d → z ≠ d → z.val ≠ 0 := by
          intro z hpz hzd hz0
          have hzRt : z = ⟨0, hQPos⟩ := Fin.ext hz0
          rw [hzRt, r13.hTree.parent_root] at hpz
          exact hzd (hzRt.trans hpz)
        have huMem : u ∈ r13.S.childSlice d :=
          (r13.S.mem_childSlice_iff d u).mpr ⟨hNz u hpu hud, r13.hParEq.symm ▸ hpu⟩
        have hvMem : v ∈ r13.S.childSlice d :=
          (r13.S.mem_childSlice_iff d v).mpr ⟨hNz v hpv hvd, r13.hParEq.symm ▸ hpv⟩
        have hyMem : y ∈ r13.S.childSlice d :=
          (r13.S.mem_childSlice_iff d y).mpr ⟨hNz y hpy hyd, r13.hParEq.symm ▸ hpy⟩
        obtain ⟨iu, hiu, hiuEq⟩ := List.mem_iff_getElem.mp huMem
        obtain ⟨iv, hiv, hivEq⟩ := List.mem_iff_getElem.mp hvMem
        obtain ⟨iy, hiy, hiyEq⟩ := List.mem_iff_getElem.mp hyMem
        have hne1 : iu ≠ iv := fun e => huv (by rw [← hiuEq, ← hivEq]; subst e; rfl)
        have hne2 : iy ≠ iu := fun e => hyu (by rw [← hiyEq, ← hiuEq]; subst e; rfl)
        have hne3 : iy ≠ iv := fun e => hyv (by rw [← hiyEq, ← hivEq]; subst e; rfl)
        have hLenGe3 : 3 ≤ (r13.S.childSlice d).length := by omega
        have hCs1 : r13.S.childStart d.val = r13.childStart d.val :=
          Option.some.inj ((r13.S.childStart_mem d.val (Nat.le_of_lt d.isLt)).symm.trans
            (r13.hCsAt d.val (Nat.le_of_lt d.isLt)))
        have hCs2 : r13.S.childStart (d.val + 1) = r13.childStart (d.val + 1) :=
          Option.some.inj ((r13.S.childStart_mem (d.val + 1) d.isLt).symm.trans
            (r13.hCsAt (d.val + 1) d.isLt))
        have hSpan : (r13.S.childSlice d).length = r13.childStart (d.val + 1) - r13.childStart d.val := by
          simp [StaticTreeSlice.childSlice, hCs1, hCs2]
        omega
      selfSlotAt := fun d => by
        obtain ⟨w, hw⟩ := r46.hSelfSlotAt d
        refine ⟨w, ?_⟩
        exact (hIAt (24 + n + Q + d.val) (by
          dsimp only [n, Q] at *; rw [r46.hTotEq, r46.hDirRelEq, r46.hGtBaseEq]; omega)).trans hw
      ownerBridge := by
        intro d a b tD u v y uSlotW vSlotW ySlotW huSlot hvSlot hySlot hNab hNba hda hdb hdt htd hta htb
          hlca hua hud hvb hvd hyd hyg huv hyu hyv s hpc hdsz hr0 hr1 hr2 hr3 hr4 hr15
          aW bW haW hbW hsa hsb
        exact r46.hOwnerBridge I.words hI hWork gtBaseW dirBaseW hDagVC
          (fun failed tD => (hDagSurv failed tD).trans (r13.hSurv failed (dense[tD.val]'tD.isLt)).symm)
          hISize hgtBaseWVal hdirBaseWVal hIAt
          huSlot hvSlot hySlot hNab hNba hda hdb hdt htd hta htb hlca hua hud hvb hvd hyd hyg
          huv hyu hyv hpc hdsz hr0 hr1 hr2 hr3 hr4 hr15 haW hbW hsa hsb }

/-- Full builder execution theorem + `ValidGlobalQueryIndexV14` certification for any
reducible flow graph `(g, r)` under `owner` + `ol : OwnerLoopContract owner`. -/
theorem validGlobalQueryIndex_of_sealed (owner : OwnerCodeFactory) (ol : OwnerLoopContract owner)
    {g : Digraph} (r : Fin g.vertexCount) (red : g.IsReducibleFrom r) :
    ∃ b : OracleContract.BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount),
      executeBuilderV14 (v14BuildCode owner ol) g r = some b ∧
      b.operations ≤ 1990000000 * ((g.vertexCount + g.arcCount) * L g.vertexCount) ∧
      b.peakLiveWords ≤ 803000 * (g.vertexCount + g.arcCount) ∧
      b.words.size ≤ b.retainedWords ∧
      b.retainedWords ≤ 302000 * g.vertexCount ∧
      Nonempty (ValidGlobalQueryIndexV14 owner g r (b.index g.vertexCount)) := by
  let n := g.vertexCount
  let m := g.arcCount
  let bits := wordBits oracleWordSlackV14 n m
  let hi := rawDagInputCap_fits_v14 n m
  let hw := masterWorkCapV14_fits n m
  let h32 := masterV14_h32 n m
  let hBits := masterWorkCapV14_lt n m
  let hPrefFit : prefixCapV14 n m ≤ masterWorkCapV14 n m := by
    unfold prefixCapV14 masterWorkCapV14; omega
  let hGtInFit := gtSubInCapV14_fits n m
  let hGtWorkFit := gtSubWorkCapV14_fits n m
  let hGtSlotLt : gtPtrSlotV14 n m < 2 ^ bits :=
    oracle_v14_slack_linear_fits n m 520 (gtPtrSlotV14 n m) (by decide) (by unfold gtPtrSlotV14; omega)
  let L16 := layout16 bits (rawDagInputCap n m) (masterWorkCapV14 n m) hi hw
  let input := rawInputOfDigraph g r hi hw
  let raw : RawDagInput input g r := rawInputOfDigraph_valid g r hi hw
  let s0 : State L16 := SealedBuild.initialState L16
  obtain ⟨r13⟩ := run_v14Stages1to3 r h32 rfl hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt
    input raw red s0 s0.data_size
  obtain ⟨r46⟩ := run_v14Stages4to6 r h32 rfl hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt
    input s0 owner ol raw r13
  let pFront := v14FrontCode (hi := hi) (hw := hw) n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt
  let pBack := v14BackCode (hi := hi) (hw := hw) n m h32 hBits hPrefFit owner ol
  have hpBackPos : 0 < pBack.size := by
    dsimp only [pBack, v14BackCode]
    exact joinHalt_pos_left _ _ (joinHalt_pos_left _ _ (joinHalt_pos_left _ _
      (joinHalt_pos_left _ _ (joinHalt_pos_left _ _ (joinHalt_pos_left _ _
        (joinHalt_pos_left _ _ (stride3Code_pos _ _ _)))))))
  obtain ⟨tBuild, _, _, hBuildData, _, hRunBuild, _, _⟩ :=
    run_joinHalt pFront pBack
      (v14FrontCode_pos n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt)
      (v14FrontCode_last n m h32 hBits hPrefFit hGtInFit hGtWorkFit hGtSlotLt)
      hpBackPos r13.hRun r13.hPc r46.hRun
  have hFuelBuild : r13.stFront + r46.stBack ≤ masterBuildFuelV14 n m := by
    have h1 := r13.stBound
    have h2 := r46.stBackBound
    unfold masterBuildFuelV14
    dsimp only [n, m] at *
    omega
  have hRunFuel : run (v14BuildCode owner ol n m) input (masterBuildFuelV14 n m) s0 =
      some ⟨tBuild, r13.stFront + r46.stBack⟩ :=
    run_mono hRunBuild hFuelBuild
  have hTotLeCap : r46.totalWords ≤ masterWorkCapV14 n m := by
    have := r46.hTotFit; dsimp only [n, m] at *; omega
  let cfg : SealedBuild.SealLayout L16 :=
    ⟨Nat.le_trans (by decide : 16 ≤ 32) h32, r46.totalWords, hTotLeCap⟩
  have hHeadVal : ((tBuild.data[hdrTotalWords]?).map Fin.val).getD 0 = cfg.k := by
    rw [hBuildData, r46.hTotCell]; rfl
  have hObs := observeSealedState_of_run_local (v14BuildCode owner ol n m) cfg hRunFuel hHeadVal
  have hBuildEq : tBuild.data = r46.tBack.data := hBuildData
  let retained := SealedBuild.copyPrefix cfg r46.tBack
  have hCopyEq : SealedBuild.copyPrefix cfg tBuild = retained := by
    simp only [SealedBuild.copyPrefix, retained]
    congr 1; funext i
    exact Option.some.inj (by rw [← Array.getElem?_eq_getElem, ← Array.getElem?_eq_getElem, hBuildEq])
  let b : OracleContract.BuildObservation bits :=
    ⟨retained, (r13.stFront + r46.stBack) + 16 + masterWorkCapV14 n m + retained.size,
      rawDagInputCap n m + 16 + masterWorkCapV14 n m + retained.size,
      retained.size⟩
  have hExec : executeBuilderV14 (v14BuildCode owner ol) g r = some b := by
    change executeSealedState (v14BuildCode owner ol n m) input (masterBuildFuelV14 n m) _ = some b
    rw [executeSealedState, hObs]
    dsimp only [b]
    rw [hCopyEq]
    simp only [input, layout16, rawInputOfDigraph, rawInputWords_size]
    rfl
  have hnPos : 1 ≤ n := r.pos
  have hL : 1 ≤ L n := one_le_L n
  have hNmSum : n + m + 1 ≤ 2 * (n + m) := by omega
  have hRetSz : b.retainedWords = r46.totalWords := by
    simp [b, retained, SealedBuild.copyPrefix, cfg]
  have hOps : b.operations ≤ 1990000000 * ((n + m) * L n) := by
    have h1 := r13.stBound
    have h2 := r46.stBackBound
    have h3 : r46.totalWords ≤ 151000 * n + 1000 := r46.hTotLeBound
    have hW : masterWorkCapV14 n m ≤ 250000 * (n + m + 1) := Nat.le_refl _
    have hRetSize' : retained.size = r46.totalWords := hRetSz
    have hRetB : b.operations ≤ 992000000 * ((n + m + 1) * L n) := by
      have : n + m + 1 ≤ (n + m + 1) * L n := Nat.le_mul_of_pos_right _ hL
      have : 1 ≤ (n + m + 1) * L n := Nat.mul_pos (by omega) hL
      dsimp only [b, n, m] at *; rw [hRetSize']; omega
    have hMul : (n + m + 1) * L n ≤ 2 * ((n + m) * L n) := by
      calc (n + m + 1) * L n ≤ (2 * (n + m)) * L n := Nat.mul_le_mul_right _ hNmSum
        _ = 2 * ((n + m) * L n) := Nat.mul_assoc 2 (n + m) (L n)
    omega
  have hPeak : b.peakLiveWords ≤ 803000 * (n + m) := by
    have h3 : r46.totalWords ≤ 151000 * n + 1000 := r46.hTotLeBound
    have hIn : rawDagInputCap n m ≤ 4 * (n + m + 1) := rawDagInputCap_le n m
    have hW : masterWorkCapV14 n m ≤ 250000 * (n + m + 1) := Nat.le_refl _
    have hRetSize' : retained.size = r46.totalWords := hRetSz
    dsimp only [b]; rw [hRetSize']; omega
  have hRetBnd : b.retainedWords ≤ 302000 * n := by
    have h3 : r46.totalWords ≤ 151000 * n + 1000 := r46.hTotLeBound
    rw [hRetSz]; omega
  refine ⟨b, hExec, hOps, hPeak, Nat.le_refl _, hRetBnd,
    ⟨mkValidGlobalQueryIndex owner ol r13 r46 cfg rfl⟩⟩

/-- **Master Paper B v1.4 Theorem 1.1 Contract**: for any `owner : OwnerCodeFactory`,
`ol : OwnerLoopContract owner`, and `1130 + owner.stepBound ≤ OracleContractV14.masterQueryFuelV14`,
`fixedInterfaceV14 (v14BuildCode owner ol) (v14QueryCode owner)` satisfies
`OracleContractV14`. -/
theorem oracleContractV14_of_owner (owner : OwnerCodeFactory) (ol : OwnerLoopContract owner)
    (hQryFuel : 1130 + owner.stepBound ≤ OracleContractV14.masterQueryFuelV14) :
    OracleContractV14 (fixedInterfaceV14 (v14BuildCode owner ol) (v14QueryCode owner)) := by
  refine ⟨(), (), 1990000000, by decide, fun g r red => ?_⟩
  obtain ⟨b, hBuild, hOps, hPeak, hSize, hRet, ⟨V⟩⟩ :=
    validGlobalQueryIndex_of_sealed owner ol r red
  refine ⟨b, hBuild, hOps, Nat.le_trans hPeak (Nat.mul_le_mul_right _ (by decide)),
    hSize, Nat.le_trans hRet (Nat.mul_le_mul_right _ (by decide)), fun F t => ?_⟩
  obtain ⟨obs, hObs, hQOps, hQAns⟩ :=
    v14QueryProgram_spec V F t OracleContractV14.masterQueryFuelV14 hQryFuel
  have hQExec : executeQueryV14 (v14QueryCode owner) (b.index g.vertexCount) F t =
      some ⟨obs.answer, obs.operations⟩ := by
    dsimp only [executeQueryV14]
    rw [dite_eq_left (⟨V.hI, V.hWork, Nat.lt_trans (by decide : 2 < 24) V.h24, V.hV⟩ :
      (b.index g.vertexCount).words.size ≤ 2 ^ (b.index g.vertexCount).bits ∧
      OracleContractV14.queryWorkCapV14 ≤ 2 ^ (b.index g.vertexCount).bits ∧
      2 < 2 ^ (b.index g.vertexCount).bits ∧
      (b.index g.vertexCount).vertices ≤ 2 ^ (b.index g.vertexCount).bits)]
    change Option.map (fun o : SealedQuery.Observation =>
        (⟨o.answer, o.operations⟩ : OracleContract.QueryObservation)) _ = _
    rw [hObs]
    rfl
  refine ⟨⟨obs.answer, obs.operations⟩, hQExec, ?_, hQAns⟩
  · have : OracleContractV14.masterQueryFuelV14 = 1048576 := rfl
    dsimp only
    omega

end MasterTheorem

end PaperB.RamV14GlobalBuild
