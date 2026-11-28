module

public import PaperB.RamV14Contract
public import PaperB.RamV14QueryDispatch
public import PaperB.RamGlobalStaticTree
public import PaperB.RamQuotientEmitter
public import PaperB.RamStaticReaderBridge
public import PaperB.RamPrefixAndForestLoop
public import PaperB.RamSealedPacker
public import PaperB.RamSealedOracleAssembly

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

/-!
# Packing, Copy Loops, and `StaticTreeSlice` Bridges (`M2a`)

Provides reusable 16-register Word-RAM utility subprograms and semantic bridges
for `PaperB.RamV14GlobalBuild`:
1. Master linear arena offsets (`prefixCapV14`, `filtBaseV14`, `gtPtrSlotV14`,
   `gtArenaBaseV14`, `sealedBaseV14`) and fit bounds inside `masterWorkCapV14`.
2. Generic loop subprograms (`copyRangeCode`, `zeroRangeCode`, `ownerCountCode`,
   `shiftDirCode`) and chained stage gluers (`copyFiltAndClearCode`,
   `prepDenseInCode`, `packFixedHeaderCode`, `shiftDirAndTotalCode`).
3. `denseDigraph` `ParentSpec` / `ValidDepthTree` uniqueness and `StaticTreeSlice`
   + `MatchesPackedLayout` + `IsFlat` constructors from `run_mode_phase3_and_epilogue`.
-/

namespace PaperB.RamV14GlobalPack

open PaperB
open PaperB.Machine (Word)
open PaperB.WordOps (add sub add_no_wrap sub_val)
open PaperB.OracleContract (L wordBits)
open PaperB.OracleContractV14
open PaperB.OracleSealedIndexLayout (hdrTotalWords)
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamDagReach
open PaperB.RamBuildPrefix
open PaperB.RamQuotientEmitter
open PaperB.RamStaticReaderBridge
open PaperB.RamPrefixAndForestLoop
open PaperB.RamSealedOracleAssembly
open PaperB.RamSealedPacker
open PaperB.RamV14QueryDispatch
open PaperB.StaticLookup.RamGlobalStaticTree
open PaperB.StaticLookup.RamStaticTreeBanks
open PaperB.StaticLookup.RamStaticTreeFinish
open PaperB.LabelledQuotient
open PaperB.Digraph

/-! ### 1. Master V14 Arena Layout & Linear Fit Bounds -/

section ArenaLayout

def prefixCapV14 (n m : Nat) : Nat := 512 * (n + m + 1)
def filtBaseV14 (n m : Nat) : Nat := 512 * (n + m + 1)
def gtPtrSlotV14 (n m : Nat) : Nat := 516 * (n + m + 1)
def gtArenaBaseV14 (n m : Nat) : Nat := 517 * (n + m + 1)
def gtSubInCapV14 (n m : Nat) : Nat := 128 * (n + m + 1)
def gtSubWorkCapV14 (n : Nat) : Nat := 772 * (n + 1)
def sealedBaseV14 (n m : Nat) : Nat := 1500 * (n + m + 1)

theorem prefixCapV14_lt (n m : Nat) :
    prefixCapV14 n m < 2 ^ wordBits oracleWordSlackV14 n m :=
  oracle_v14_slack_linear_fits n m 512 (prefixCapV14 n m) (by decide) (Nat.le_refl _)

theorem prefixCapV14_fits (n m : Nat) :
    prefixCapV14 n m ≤ 2 ^ wordBits oracleWordSlackV14 n m :=
  Nat.le_of_lt (prefixCapV14_lt n m)

theorem gtSubInCapV14_fits (n m : Nat) :
    gtSubInCapV14 n m ≤ 2 ^ wordBits oracleWordSlackV14 n m :=
  Nat.le_of_lt (oracle_v14_slack_linear_fits n m 128 (gtSubInCapV14 n m) (by decide) (Nat.le_refl _))

theorem gtSubWorkCapV14_lt (n m : Nat) :
    gtSubWorkCapV14 n < 2 ^ wordBits oracleWordSlackV14 n m :=
  oracle_v14_slack_linear_fits n m 772 (gtSubWorkCapV14 n) (by decide)
    (by unfold gtSubWorkCapV14; omega)

theorem gtSubWorkCapV14_fits (n m : Nat) :
    gtSubWorkCapV14 n ≤ 2 ^ wordBits oracleWordSlackV14 n m :=
  Nat.le_of_lt (gtSubWorkCapV14_lt n m)

theorem gtArenaEnd_le_sealedBase (n m : Nat) :
    gtArenaBaseV14 n m + gtSubWorkCapV14 n ≤ sealedBaseV14 n m := by
  unfold gtArenaBaseV14 gtSubWorkCapV14 sealedBaseV14
  omega

theorem prefixQuarter_prefixCap (n m : Nat) :
    prefixQuarter (prefixCapV14 n m) = 128 * (n + m + 1) := by
  unfold prefixQuarter prefixCapV14
  omega

theorem prefixTreeBase_prefixCap (n m : Nat) :
    prefixTreeBase (prefixCapV14 n m) = 128 * (n + m + 1) := by
  rw [prefixTreeBase, prefixQuarter_prefixCap]

theorem emitBaseOf_prefixCap (n m : Nat) :
    emitBaseOf (prefixCapV14 n m) = 256 * (n + m + 1) := by
  rw [emitBaseOf, prefixQuarter_prefixCap]
  omega

theorem loopBaseOf_prefixCap (n m : Nat) :
    loopBaseOf (prefixCapV14 n m) = 384 * (n + m + 1) := by
  rw [loopBaseOf, prefixQuarter_prefixCap]
  omega

theorem prefixDenseInBase_prefixCap (n m : Nat) :
    prefixDenseInBase (prefixCapV14 n m) = 384 * (n + m + 1) := by
  rw [prefixDenseInBase, prefixQuarter_prefixCap]
  omega

end ArenaLayout

/-! ### 2. Small `step16_imm` & Generic Reusable Loop Subprograms -/

section LoopPrimitives

theorem step16_imm {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)} {k : Nat}
    (hpc : s.pc = k) {dst : Fin 16} {w : Word bits}
    (hAt : code[k]? = some (.imm dst w)) (hFit : k + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = k + 1 ∧
      reg t dst = w ∧ (∀ r : Fin 16, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, ht, hpc', hd, ho, hm⟩ :=
    step_imm16 (code := code) (input := input) (s := s) (by rw [hpc]; exact hAt) (by rw [hpc]; exact hFit)
  exact ⟨t, ht, hpc'.trans (congrArg (· + 1) hpc), hd, ho, hm⟩

private def wOf {bits : Nat} (n : Nat) (hLt : n < 2 ^ bits) : Word bits := ⟨n, hLt⟩

private theorem sub_no_wrap {bits : Nat} (x y : Word bits) (h : y.val ≤ x.val) :
    (sub x y).val = x.val - y.val := by
  rw [sub_val]
  have hx : x.val < 2 ^ bits := x.isLt
  have : (2 ^ bits + x.val - y.val) % (2 ^ bits) = x.val - y.val := by
    rw [show 2 ^ bits + x.val - y.val = (x.val - y.val) + 2 ^ bits by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  exact this

theorem reg_of_regs_eq {bits : Nat} {L : Layout bits} {s₁ s₂ : State L}
    (h : s₁.regs = s₂.regs) (r : Fin L.registerCount) : reg s₁ r = reg s₂ r := by
  simp only [reg, readReg, h]

private theorem mem_set_getElem? {α : Type} (xs : Array α) {k : Nat} (hk : k < xs.size) (v : α) (a : Nat) :
    (xs.set k v hk)[a]? = if a = k then some v else xs[a]? := by
  by_cases ha : a = k
  · subst ha; rw [ite_eq_left rfl, Array.getElem?_set_self hk]
  · rw [ite_eq_right ha, Array.getElem?_set_ne hk (Ne.symm ha)]

/-- 9-instruction loop copying `rLen` words from `data[rSrc ..)` to `data[rDst ..)`.
Index `r13`, addr `r14`, val `r15`. Reads `rZero`, `rOne`, `rSrc`, `rDst`, `rLen`. -/
def copyRangeCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rSrc rDst rLen : Fin 16) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.mov r13 rZero,
    .branchLt r13 rLen 2 8,
    .add r14 rSrc r13,
    .loadData r15 r14,
    .add r14 rDst r13,
    .storeData r14 r15,
    .add r13 r13 rOne,
    .goto 1,
    .halt]

theorem copyRangeCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rSrc rDst rLen : Fin 16) :
    (copyRangeCode (hi := hi) (hw := hw) rSrc rDst rLen).size = 9 := rfl

private theorem copyRange_loop {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {rSrc rDst rLen : Fin 16}
    (hDistinct : rSrc ≠ r13 ∧ rSrc ≠ r14 ∧ rSrc ≠ r15 ∧
      rDst ≠ r13 ∧ rDst ≠ r14 ∧ rDst ≠ r15 ∧
      rLen ≠ r13 ∧ rLen ≠ r14 ∧ rLen ≠ r15 ∧
      rZero ≠ r13 ∧ rZero ≠ r14 ∧ rZero ≠ r15 ∧
      rOne ≠ r13 ∧ rOne ≠ r14 ∧ rOne ≠ r15)
    {srcBase dstBase len : Nat}
    (hSrcFit : srcBase + len ≤ workCap) (hDstFit : dstBase + len ≤ workCap)
    (hDisj : srcBase + len ≤ dstBase ∨ dstBase + len ≤ srcBase) :
    ∀ (rem i : Nat) (s : State (layout16 bits inputCap workCap hi hw)),
      i + rem = len →
      s.pc = 1 →
      s.data.size = workCap →
      (reg s rZero).val = 0 →
      (reg s rOne).val = 1 →
      (reg s rSrc).val = srcBase →
      (reg s rDst).val = dstBase →
      (reg s rLen).val = len →
      (reg s r13).val = i →
      (∀ j < i, s.data[dstBase + j]? = s.data[srcBase + j]?) →
      ∃ t, Steps (copyRangeCode (hi := hi) (hw := hw) rSrc rDst rLen) input (7 * rem + 1) s t ∧
        t.pc = 8 ∧
        t.data.size = workCap ∧
        (∀ r : Fin 16, r ≠ r13 → r ≠ r14 → r ≠ r15 → reg t r = reg s r) ∧
        (∀ j < len, t.data[dstBase + j]? = s.data[srcBase + j]?) ∧
        (∀ addr, (addr < dstBase ∨ dstBase + len ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hiLen hpc hsz hz ho hsrc hdst hlen hr13 hDone
    have hLe : len ≤ i := by omega
    let code := copyRangeCode (hi := hi) (hw := hw) rSrc rDst rLen
    have hSz9 : code.size = 9 := rfl
    have hBr := step16_branchLt_false code input hpc rfl (by rw [hSz9]; decide) (by rw [hlen, hr13]; exact hLe)
    refine ⟨_, Steps.cons hBr (Steps.zero _), rfl, hsz, fun _ _ _ _ => rfl, ?_, fun _ _ => rfl⟩
    intro j hj
    exact hDone j (by omega)
  | succ rem ih =>
    intro i s hiLen hpc hsz hz ho hsrc hdst hlen hr13 hDone
    have hiLt : i < len := by omega
    let code := copyRangeCode (hi := hi) (hw := hw) rSrc rDst rLen
    have hSz9 : code.size = 9 := rfl
    have h2 := step16_branchLt_true code input hpc rfl (by rw [hSz9]; decide) (by rw [hr13, hlen]; exact hiLt)
    have hpc2 : ({ regs := s.regs, data := s.data, pc := 2, regs_size := s.regs_size, data_size := s.data_size } :
        State (layout16 bits inputCap workCap hi hw)).pc = 2 := rfl
    obtain ⟨s3, hs3, hpc3, hr3_14, hr3_other, hd3⟩ :=
      step16_add code input hpc2 rfl (by rw [hSz9]; decide)
    have hr3_14v : (reg s3 r14).val = srcBase + i := by
      have hs : (reg s3 r14).val = (add (reg s rSrc) (reg s r13)).val := congrArg Fin.val hr3_14
      rw [hs, add_no_wrap _ _ (by rw [hsrc, hr13]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hSrcFit hw)),
        hsrc, hr13]
    have hMemSrc : s3.data[(reg s3 r14).val]? = s.data[srcBase + i]? := by
      rw [hd3, hr3_14v]
    have hSrcSome : ∃ w, s.data[srcBase + i]? = some w := by
      have hLt : srcBase + i < s.data.size := by rw [hsz]; omega
      exact ⟨s.data[srcBase + i]'hLt, Array.getElem?_eq_getElem hLt⟩
    obtain ⟨w, hwSrc⟩ := hSrcSome
    have hMemSrc' : s3.data[(reg s3 r14).val]? = some w := by rw [hMemSrc, hwSrc]
    obtain ⟨s4, hs4, hpc4, hr4_15, hr4_other, hd4⟩ :=
      step16_loadData code input hpc3 rfl hMemSrc' (by rw [hSz9]; decide)
    obtain ⟨s5, hs5, hpc5, hr5_14, hr5_other, hd5⟩ :=
      step16_add code input hpc4 rfl (by rw [hSz9]; decide)
    have hr4_dst : reg s4 rDst = reg s rDst := by
      rw [hr4_other rDst hDistinct.2.2.2.2.2.1, hr3_other rDst hDistinct.2.2.2.2.1]; rfl
    have hr4_13 : reg s4 r13 = reg s r13 := by
      rw [hr4_other r13 (by decide), hr3_other r13 (by decide)]; rfl
    have hr5_14v : (reg s5 r14).val = dstBase + i := by
      have hs : (reg s5 r14).val = (add (reg s4 rDst) (reg s4 r13)).val := congrArg Fin.val hr5_14
      rw [hs, hr4_dst, hr4_13,
        add_no_wrap _ _ (by rw [hdst, hr13]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hDstFit hw)),
        hdst, hr13]
    have hDstBnd : (reg s5 r14).val < s5.data.size := by
      rw [hd5, hd4, hd3, hsz, hr5_14v]; omega
    obtain ⟨s6, hs6, hpc6, hr6_regs, hd6⟩ :=
      step16_storeData code input hpc5 rfl (by rw [hSz9]; decide) hDstBnd
    have hs6_keep : ∀ r : Fin 16, r ≠ r13 → r ≠ r14 → r ≠ r15 → reg s6 r = reg s r := by
      intro r hr13n hr14n hr15n
      rw [reg_of_regs_eq hr6_regs r, hr5_other r hr14n, hr4_other r hr15n, hr3_other r hr14n]; rfl
    have hr6_13 : reg s6 r13 = reg s r13 := by
      rw [reg_of_regs_eq hr6_regs r13, hr5_other r13 (by decide), hr4_other r13 (by decide), hr3_other r13 (by decide)]; rfl
    have hr6_15 : reg s6 r15 = w := by
      rw [reg_of_regs_eq hr6_regs r15, hr5_other r15 (by decide), hr4_15]
    have hr6_one : reg s6 rOne = reg s rOne :=
      hs6_keep rOne hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨s7, hs7, hpc7, hr7_13, hr7_other, hd7⟩ :=
      step16_add code input hpc6 rfl (by rw [hSz9]; decide)
    have hG := step16_goto code input hpc7 rfl (by rw [hSz9]; decide)
    let s8 : State (layout16 bits inputCap workCap hi hw) :=
      { regs := s7.regs, data := s7.data, pc := 1, regs_size := s7.regs_size, data_size := s7.data_size }
    have hs8_sz : s8.data.size = workCap := by
      dsimp only [s8]; rw [hd7, hd6, Array.size_set, hd5, hd4, hd3, hsz]
    have hs8_keep : ∀ r : Fin 16, r ≠ r13 → r ≠ r14 → r ≠ r15 → reg s8 r = reg s r := by
      intro r hr13n hr14n hr15n
      have : reg s8 r = reg s7 r := rfl
      rw [this, hr7_other r hr13n]
      exact hs6_keep r hr13n hr14n hr15n
    have hLenLt : len < 2 ^ bits := hlen ▸ (reg s rLen).isLt
    have hr8_13v : (reg s8 r13).val = i + 1 := by
      change (reg s7 r13).val = i + 1
      have hs : (reg s7 r13).val = (add (reg s6 r13) (reg s6 rOne)).val := congrArg Fin.val hr7_13
      have hr6_one_val : (reg s6 rOne).val = 1 := by rw [hr6_one, ho]
      have hr6_13_val : (reg s6 r13).val = i := by rw [hr6_13, hr13]
      rw [hs, add_no_wrap _ _ (by rw [hr6_13_val, hr6_one_val]; omega), hr6_13_val, hr6_one_val]
    have hr5_15 : reg s5 r15 = w := by rw [hr5_other r15 (by decide), hr4_15]
    have hs8_data : ∀ a, s8.data[a]? = if a = dstBase + i then some w else s.data[a]? := by
      intro a
      change s7.data[a]? = _
      rw [hd7, hd6, mem_set_getElem?]
      have hd5Eq : s5.data = s.data := by rw [hd5, hd4, hd3]
      by_cases ha : a = dstBase + i
      · rw [ite_eq_left (by rw [hr5_14v]; exact ha), ite_eq_left ha, hr5_15]
      · rw [ite_eq_right (by rw [hr5_14v]; exact ha), ite_eq_right ha, hd5Eq]
    have hDone' : ∀ j < i + 1, s8.data[dstBase + j]? = s8.data[srcBase + j]? := by
      intro j hj
      have hSrcNe : srcBase + j ≠ dstBase + i := by rcases hDisj with h | h <;> omega
      rw [hs8_data (srcBase + j), ite_eq_right hSrcNe]
      by_cases hji : j = i
      · cases hji; rw [hs8_data (dstBase + i), ite_eq_left rfl, hwSrc]
      · rw [hs8_data (dstBase + j), ite_eq_right (by omega)]
        exact hDone j (by omega)
    obtain ⟨t, hRest, htpc, htsz, htregs, htszDone, htframe⟩ :=
      ih (i + 1) s8 (by omega) rfl hs8_sz
        (by rw [hs8_keep rZero hDistinct.2.2.2.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2.2.2.2.2.1]; exact hz)
        (by rw [hs8_keep rOne hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact ho)
        (by rw [hs8_keep rSrc hDistinct.1 hDistinct.2.1 hDistinct.2.2.1]; exact hsrc)
        (by rw [hs8_keep rDst hDistinct.2.2.2.1 hDistinct.2.2.2.2.1 hDistinct.2.2.2.2.2.1]; exact hdst)
        (by rw [hs8_keep rLen hDistinct.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2.2.1]; exact hlen)
        hr8_13v hDone'
    have hStep7 : Steps code input 7 s s8 :=
      Steps.cons h2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hG (Steps.zero s8)))))))
    have hComb := hStep7.append hRest
    rw [show 7 + (7 * rem + 1) = 7 * (rem + 1) + 1 by omega] at hComb
    refine ⟨t, hComb, htpc, htsz, ?_, ?_, ?_⟩
    · intro r hr13n hr14n hr15n
      rw [htregs r hr13n hr14n hr15n, hs8_keep r hr13n hr14n hr15n]
    · intro j hj
      rw [htszDone j hj, hs8_data (srcBase + j), ite_eq_right (by rcases hDisj with h | h <;> omega)]
    · intro addr hOut
      rw [htframe addr hOut, hs8_data addr, ite_eq_right (by rcases hOut with h | h <;> omega)]

theorem run_copyRange {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {rSrc rDst rLen : Fin 16}
    (hDistinct : rSrc ≠ r13 ∧ rSrc ≠ r14 ∧ rSrc ≠ r15 ∧
      rDst ≠ r13 ∧ rDst ≠ r14 ∧ rDst ≠ r15 ∧
      rLen ≠ r13 ∧ rLen ≠ r14 ∧ rLen ≠ r15 ∧
      rZero ≠ r13 ∧ rZero ≠ r14 ∧ rZero ≠ r15 ∧
      rOne ≠ r13 ∧ rOne ≠ r14 ∧ rOne ≠ r15)
    {srcBase dstBase len : Nat}
    (hSrcFit : srcBase + len ≤ workCap) (hDstFit : dstBase + len ≤ workCap)
    (hDisj : srcBase + len ≤ dstBase ∨ dstBase + len ≤ srcBase)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hz : (reg s rZero).val = 0) (ho : (reg s rOne).val = 1)
    (hsrc : (reg s rSrc).val = srcBase) (hdst : (reg s rDst).val = dstBase)
    (hlen : (reg s rLen).val = len) :
    let code := copyRangeCode (hi := hi) (hw := hw) rSrc rDst rLen
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input (7 * len + 3) (Phase.initial s) = some ⟨t, 7 * len + 3⟩ ∧
      t.pc = 8 ∧
      t.data.size = workCap ∧
      (∀ r : Fin 16, r ≠ r13 → r ≠ r14 → r ≠ r15 → reg t r = reg s r) ∧
      (∀ j < len, t.data[dstBase + j]? = s.data[srcBase + j]?) ∧
      (∀ addr, (addr < dstBase ∨ dstBase + len ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro code
  have hSz9 : code.size = 9 := rfl
  let st0 := Phase.initial s
  have hpc0 : st0.pc = 0 := rfl
  obtain ⟨s1, hs1, hpc1, hr1_13, hr1_other, hd1⟩ := step16_mov code input hpc0 rfl (by rw [hSz9]; decide)
  obtain ⟨t, hLoop, htpc, htsz, htregs, htdone, htframe⟩ :=
    copyRange_loop input hDistinct hSrcFit hDstFit hDisj len 0 s1 (by omega) hpc1
      (by rw [hd1]; exact s.data_size)
      (by rw [hr1_other rZero hDistinct.2.2.2.2.2.2.2.2.2.1]; exact hz)
      (by rw [hr1_other rOne hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ho)
      (by rw [hr1_other rSrc hDistinct.1]; exact hsrc)
      (by rw [hr1_other rDst hDistinct.2.2.2.1]; exact hdst)
      (by rw [hr1_other rLen hDistinct.2.2.2.2.2.2.1]; exact hlen)
      (by rw [hr1_13]; exact hz) (fun j hj => False.elim (Nat.not_lt_zero j hj))
  have hRun := (Steps.cons hs1 hLoop).halts (step_halt_at (by rw [htpc]; rfl))
  rw [show (7 * len + 1) + 1 + 1 = 7 * len + 3 by omega] at hRun
  refine ⟨t, hRun, htpc, htsz, ?_, ?_, ?_⟩
  · intro r hr13n hr14n hr15n
    rw [htregs r hr13n hr14n hr15n, hr1_other r hr13n]; rfl
  · intro j hj; rw [htdone j hj, hd1]; rfl
  · intro addr hOut; rw [htframe addr hOut, hd1]; rfl

/-- 7-instruction loop zeroing `rLen` words at `data[rDst ..)`. Index `r13`, addr `r14`. -/
def zeroRangeCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rDst rLen : Fin 16) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.mov r13 rZero,
    .branchLt r13 rLen 2 6,
    .add r14 rDst r13,
    .storeData r14 rZero,
    .add r13 r13 rOne,
    .goto 1,
    .halt]

private theorem zeroRange_loop {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {rDst rLen : Fin 16}
    (hDistinct : rDst ≠ r13 ∧ rDst ≠ r14 ∧
      rLen ≠ r13 ∧ rLen ≠ r14 ∧
      rZero ≠ r13 ∧ rZero ≠ r14 ∧
      rOne ≠ r13 ∧ rOne ≠ r14)
    {dstBase len : Nat} (hDstFit : dstBase + len ≤ workCap) :
    ∀ (rem i : Nat) (s : State (layout16 bits inputCap workCap hi hw)),
      i + rem = len →
      s.pc = 1 →
      s.data.size = workCap →
      (reg s rZero).val = 0 →
      (reg s rOne).val = 1 →
      (reg s rDst).val = dstBase →
      (reg s rLen).val = len →
      (reg s r13).val = i →
      (∀ j < i, (s.data[dstBase + j]?).map Fin.val = some 0) →
      ∃ t, Steps (zeroRangeCode (hi := hi) (hw := hw) rDst rLen) input (5 * rem + 1) s t ∧
        t.pc = 6 ∧
        t.data.size = workCap ∧
        (∀ r : Fin 16, r ≠ r13 → r ≠ r14 → reg t r = reg s r) ∧
        (∀ j < len, (t.data[dstBase + j]?).map Fin.val = some 0) ∧
        (∀ addr, (addr < dstBase ∨ dstBase + len ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hiLen hpc hsz _ _ _ hlen hr13 hDone
    let code := zeroRangeCode (hi := hi) (hw := hw) rDst rLen
    have hSz7 : code.size = 7 := rfl
    have hBr := step16_branchLt_false code input hpc rfl (by rw [hSz7]; decide) (by rw [hlen, hr13]; omega)
    exact ⟨_, Steps.cons hBr (Steps.zero _), rfl, hsz, fun _ _ _ => rfl, fun j hj => hDone j (by omega), fun _ _ => rfl⟩
  | succ rem ih =>
    intro i s hiLen hpc hsz hz ho hdst hlen hr13 hDone
    have hiLt : i < len := by omega
    let code := zeroRangeCode (hi := hi) (hw := hw) rDst rLen
    have hSz7 : code.size = 7 := rfl
    have h2 := step16_branchLt_true code input hpc rfl (by rw [hSz7]; decide) (by rw [hr13, hlen]; exact hiLt)
    have hpc2 : ({ regs := s.regs, data := s.data, pc := 2, regs_size := s.regs_size, data_size := s.data_size } :
        State (layout16 bits inputCap workCap hi hw)).pc = 2 := rfl
    obtain ⟨s3, hs3, hpc3, hr3_14, hr3_other, hd3⟩ := step16_add code input hpc2 rfl (by rw [hSz7]; decide)
    have hr3_14v : (reg s3 r14).val = dstBase + i := by
      have hs : (reg s3 r14).val = (add (reg s rDst) (reg s r13)).val := congrArg Fin.val hr3_14
      rw [hs, add_no_wrap _ _ (by rw [hdst, hr13]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hDstFit hw)), hdst, hr13]
    have hDstBnd : (reg s3 r14).val < s3.data.size := by rw [hd3, hsz, hr3_14v]; omega
    obtain ⟨s4, hs4, hpc4, hr4_regs, hd4⟩ := step16_storeData code input hpc3 rfl (by rw [hSz7]; decide) hDstBnd
    have hs4_keep : ∀ r : Fin 16, r ≠ r13 → r ≠ r14 → reg s4 r = reg s r := by
      intro r hr13n hr14n
      rw [reg_of_regs_eq hr4_regs r, hr3_other r hr14n]; rfl
    have hr4_13 : reg s4 r13 = reg s r13 := by
      rw [reg_of_regs_eq hr4_regs r13, hr3_other r13 (by decide)]; rfl
    have hr4_zero : reg s4 rZero = reg s rZero := hs4_keep rZero hDistinct.2.2.2.2.1 hDistinct.2.2.2.2.2.1
    have hr4_one : reg s4 rOne = reg s rOne := hs4_keep rOne hDistinct.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2
    obtain ⟨s5, hs5, hpc5, hr5_13, hr5_other, hd5⟩ := step16_add code input hpc4 rfl (by rw [hSz7]; decide)
    have hG := step16_goto code input hpc5 rfl (by rw [hSz7]; decide)
    let s6 : State (layout16 bits inputCap workCap hi hw) :=
      { regs := s5.regs, data := s5.data, pc := 1, regs_size := s5.regs_size, data_size := s5.data_size }
    have hs6_sz : s6.data.size = workCap := by
      dsimp only [s6]; rw [hd5, hd4, Array.size_set, hd3, hsz]
    have hs6_keep : ∀ r : Fin 16, r ≠ r13 → r ≠ r14 → reg s6 r = reg s r := by
      intro r hr13n hr14n
      have : reg s6 r = reg s5 r := rfl
      rw [this, hr5_other r hr13n]
      exact hs4_keep r hr13n hr14n
    have hLenLt : len < 2 ^ bits := hlen ▸ (reg s rLen).isLt
    have hr6_13v : (reg s6 r13).val = i + 1 := by
      change (reg s5 r13).val = i + 1
      have hs : (reg s5 r13).val = (add (reg s4 r13) (reg s4 rOne)).val := congrArg Fin.val hr5_13
      have hr4_one_v : (reg s4 rOne).val = 1 := by rw [hr4_one, ho]
      have hr4_13_v : (reg s4 r13).val = i := by rw [hr4_13, hr13]
      rw [hs, add_no_wrap _ _ (by rw [hr4_13_v, hr4_one_v]; omega), hr4_13_v, hr4_one_v]
    have hs6_data : ∀ a, s6.data[a]? = if a = dstBase + i then some (reg s rZero) else s.data[a]? := by
      intro a
      change s5.data[a]? = _
      rw [hd5, hd4, mem_set_getElem?]
      by_cases ha : a = dstBase + i
      · rw [ite_eq_left (by rw [hr3_14v]; exact ha), ite_eq_left ha, hr3_other rZero hDistinct.2.2.2.2.2.1]; rfl
      · rw [ite_eq_right (by rw [hr3_14v]; exact ha), ite_eq_right ha, hd3]
    have hDone' : ∀ j < i + 1, (s6.data[dstBase + j]?).map Fin.val = some 0 := by
      intro j hj
      by_cases hji : j = i
      · cases hji; rw [hs6_data (dstBase + i), ite_eq_left rfl, Option.map_some, hz]
      · rw [hs6_data (dstBase + j), ite_eq_right (by omega)]; exact hDone j (by omega)
    obtain ⟨t, hRest, htpc, htsz, htregs, htdone, htframe⟩ :=
      ih (i + 1) s6 (by omega) rfl hs6_sz
        (by rw [hs6_keep rZero hDistinct.2.2.2.2.1 hDistinct.2.2.2.2.2.1]; exact hz)
        (by rw [hs6_keep rOne hDistinct.2.2.2.2.2.2.1 hDistinct.2.2.2.2.2.2.2]; exact ho)
        (by rw [hs6_keep rDst hDistinct.1 hDistinct.2.1]; exact hdst)
        (by rw [hs6_keep rLen hDistinct.2.2.1 hDistinct.2.2.2.1]; exact hlen)
        hr6_13v hDone'
    have hStep5 : Steps code input 5 s s6 :=
      Steps.cons h2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.cons hG (Steps.zero s6)))))
    have hComb := hStep5.append hRest
    rw [show 5 + (5 * rem + 1) = 5 * (rem + 1) + 1 by omega] at hComb
    refine ⟨t, hComb, htpc, htsz, ?_, htdone, ?_⟩
    · intro r hr13n hr14n; rw [htregs r hr13n hr14n, hs6_keep r hr13n hr14n]
    · intro addr hOut; rw [htframe addr hOut, hs6_data addr, ite_eq_right (by rcases hOut with h | h <;> omega)]

theorem run_zeroRange {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {rDst rLen : Fin 16}
    (hDistinct : rDst ≠ r13 ∧ rDst ≠ r14 ∧
      rLen ≠ r13 ∧ rLen ≠ r14 ∧
      rZero ≠ r13 ∧ rZero ≠ r14 ∧
      rOne ≠ r13 ∧ rOne ≠ r14)
    {dstBase len : Nat} (hDstFit : dstBase + len ≤ workCap)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hz : (reg s rZero).val = 0) (ho : (reg s rOne).val = 1)
    (hdst : (reg s rDst).val = dstBase) (hlen : (reg s rLen).val = len) :
    let code := zeroRangeCode (hi := hi) (hw := hw) rDst rLen
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input (5 * len + 3) (Phase.initial s) = some ⟨t, 5 * len + 3⟩ ∧
      t.pc = 6 ∧
      t.data.size = workCap ∧
      (∀ r : Fin 16, r ≠ r13 → r ≠ r14 → reg t r = reg s r) ∧
      (∀ j < len, (t.data[dstBase + j]?).map Fin.val = some 0) ∧
      (∀ addr, (addr < dstBase ∨ dstBase + len ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro code
  have hSz7 : code.size = 7 := rfl
  let st0 := Phase.initial s
  have hpc0 : st0.pc = 0 := rfl
  obtain ⟨s1, hs1, hpc1, hr1_13, hr1_other, hd1⟩ := step16_mov code input hpc0 rfl (by rw [hSz7]; decide)
  obtain ⟨t, hLoop, htpc, htsz, htregs, htdone, htframe⟩ :=
    zeroRange_loop input hDistinct hDstFit len 0 s1 (by omega) hpc1
      (by rw [hd1]; exact s.data_size)
      (by rw [hr1_other rZero hDistinct.2.2.2.2.1]; exact hz)
      (by rw [hr1_other rOne hDistinct.2.2.2.2.2.2.1]; exact ho)
      (by rw [hr1_other rDst hDistinct.1]; exact hdst)
      (by rw [hr1_other rLen hDistinct.2.2.1]; exact hlen)
      (by rw [hr1_13]; exact hz) (fun j hj => False.elim (Nat.not_lt_zero j hj))
  have hRun := (Steps.cons hs1 hLoop).halts (step_halt_at (by rw [htpc]; rfl))
  rw [show (5 * len + 1) + 1 + 1 = 5 * len + 3 by omega] at hRun
  refine ⟨t, hRun, htpc, htsz, ?_, htdone, ?_⟩
  · intro r hr13n hr14n; rw [htregs r hr13n hr14n, hr1_other r hr13n]; rfl
  · intro addr hOut; rw [htframe addr hOut, hd1]; rfl

/-- 13-instruction loop computing `ownerCount[d] = 1 + childStart[d+1] - childStart[d]`
for `d < Q` from `data[rCsBase ..)` into `data[rOut ..)`. Scratch `r11..r15`. -/
def ownerCountCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rCsBase rOut rQ : Fin 16) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.mov r13 rZero,
    .branchLt r13 rQ 2 12,
    .add r14 rCsBase r13,
    .loadData r11 r14,
    .add r14 r14 rOne,
    .loadData r12 r14,
    .sub r15 r12 r11,
    .add r15 r15 rOne,
    .add r14 rOut r13,
    .storeData r14 r15,
    .add r13 r13 rOne,
    .goto 1,
    .halt]

private theorem rLt11_ne {r : Fin 16} (hr : r.val < 11) :
    r ≠ r11 ∧ r ≠ r12 ∧ r ≠ r13 ∧ r ≠ r14 ∧ r ≠ r15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact absurd hr (by decide)

private theorem rLt13_ne {r : Fin 16} (hr : r.val < 13) :
    r ≠ r13 ∧ r ≠ r14 ∧ r ≠ r15 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact absurd hr (by decide)

private theorem ownerCount_loop {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {rCsBase rOut rQ : Fin 16}
    (hDistinct : rCsBase.val < 11 ∧ rOut.val < 11 ∧ rQ.val < 11 ∧ rZero.val < 11 ∧ rOne.val < 11)
    {csBase outBase Q : Nat} {childStart : Nat → Nat}
    (hCsFit : csBase + (Q + 1) ≤ workCap) (hOutFit : outBase + Q ≤ workCap)
    (hDisj : csBase + (Q + 1) ≤ outBase ∨ outBase + Q ≤ csBase)
    (hCsMono : ∀ d < Q, childStart d ≤ childStart (d + 1) ∧ childStart (d + 1) ≤ Q - 1) :
    ∀ (rem i : Nat) (s : State (layout16 bits inputCap workCap hi hw)),
      i + rem = Q →
      s.pc = 1 →
      s.data.size = workCap →
      (reg s rZero).val = 0 →
      (reg s rOne).val = 1 →
      (reg s rCsBase).val = csBase →
      (reg s rOut).val = outBase →
      (reg s rQ).val = Q →
      (reg s r13).val = i →
      (∀ d ≤ Q, (s.data[csBase + d]?).map Fin.val = some (childStart d)) →
      (∀ d < i, (s.data[outBase + d]?).map Fin.val = some (1 + (childStart (d + 1) - childStart d))) →
      ∃ t, Steps (ownerCountCode (hi := hi) (hw := hw) rCsBase rOut rQ) input (11 * rem + 1) s t ∧
        t.pc = 12 ∧
        t.data.size = workCap ∧
        (∀ r : Fin 16, r.val < 11 → reg t r = reg s r) ∧
        (∀ d < Q, (t.data[outBase + d]?).map Fin.val = some (1 + (childStart (d + 1) - childStart d))) ∧
        (∀ addr, (addr < outBase ∨ outBase + Q ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hiQ hpc hsz _ _ _ _ hq hr13 _ hDone
    let code := ownerCountCode (hi := hi) (hw := hw) rCsBase rOut rQ
    have hSz13 : code.size = 13 := rfl
    have hBr := step16_branchLt_false code input hpc rfl (by rw [hSz13]; decide) (by rw [hq, hr13]; omega)
    exact ⟨_, Steps.cons hBr (Steps.zero _), rfl, hsz, fun _ _ => rfl, fun d hd => hDone d (by omega), fun _ _ => rfl⟩
  | succ rem ih =>
    intro i s hiQ hpc hsz hz ho hcs hout hq hr13 hCsAt hDone
    have hiLt : i < Q := by omega
    let code := ownerCountCode (hi := hi) (hw := hw) rCsBase rOut rQ
    have hSz13 : code.size = 13 := rfl
    have hrNe11 := @rLt11_ne
    have h2 := step16_branchLt_true code input hpc rfl (by rw [hSz13]; decide) (by rw [hr13, hq]; exact hiLt)
    have hpc2 : ({ regs := s.regs, data := s.data, pc := 2, regs_size := s.regs_size, data_size := s.data_size } :
        State (layout16 bits inputCap workCap hi hw)).pc = 2 := rfl
    obtain ⟨s3, hs3, hpc3, hr3_14, hr3_other, hd3⟩ := step16_add code input hpc2 rfl (by rw [hSz13]; decide)
    have hr3_14v : (reg s3 r14).val = csBase + i := by
      have hs : (reg s3 r14).val = (add (reg s rCsBase) (reg s r13)).val := congrArg Fin.val hr3_14
      rw [hs, add_no_wrap _ _ (by rw [hcs, hr13]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hCsFit hw)), hcs, hr13]
    obtain ⟨w0, hw0, hw0v⟩ : ∃ w0 : Word bits, s.data[csBase + i]? = some w0 ∧ w0.val = childStart i := by
      cases hq0 : s.data[csBase + i]? with
      | none => have h := hCsAt i (Nat.le_of_lt hiLt); rw [hq0] at h; cases h
      | some w => have h := hCsAt i (Nat.le_of_lt hiLt); rw [hq0] at h; exact ⟨w, rfl, Option.some.inj h⟩
    have hMem0 : s3.data[(reg s3 r14).val]? = some w0 := by rw [hd3, hr3_14v, hw0]
    obtain ⟨s4, hs4, hpc4, hr4_11, hr4_other, hd4⟩ := step16_loadData code input hpc3 rfl hMem0 (by rw [hSz13]; decide)
    have hr4_14v : (reg s4 r14).val = csBase + i := by rw [hr4_other r14 (by decide)]; exact hr3_14v
    have hr4_one : reg s4 rOne = reg s rOne := by
      rw [hr4_other rOne (hrNe11 hDistinct.2.2.2.2).1, hr3_other rOne (hrNe11 hDistinct.2.2.2.2).2.2.2.1]; rfl
    obtain ⟨s5, hs5, hpc5, hr5_14, hr5_other, hd5⟩ := step16_add code input hpc4 rfl (by rw [hSz13]; decide)
    have hr5_14v : (reg s5 r14).val = csBase + i + 1 := by
      have hs : (reg s5 r14).val = (add (reg s4 r14) (reg s4 rOne)).val := congrArg Fin.val hr5_14
      have hr4_one_v : (reg s4 rOne).val = 1 := by rw [hr4_one, ho]
      rw [hs, add_no_wrap _ _ (by rw [hr4_14v, hr4_one_v]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hCsFit hw)),
        hr4_14v, hr4_one_v]
    obtain ⟨w1, hw1, hw1v⟩ : ∃ w1 : Word bits, s.data[csBase + (i + 1)]? = some w1 ∧ w1.val = childStart (i + 1) := by
      cases hq1 : s.data[csBase + (i + 1)]? with
      | none => have h := hCsAt (i + 1) hiLt; rw [hq1] at h; cases h
      | some w => have h := hCsAt (i + 1) hiLt; rw [hq1] at h; exact ⟨w, rfl, Option.some.inj h⟩
    have hMem1 : s5.data[(reg s5 r14).val]? = some w1 := by
      rw [hd5, hd4, hd3, hr5_14v, show csBase + i + 1 = csBase + (i + 1) by omega]; exact hw1
    obtain ⟨s6, hs6, hpc6, hr6_12, hr6_other, hd6⟩ := step16_loadData code input hpc5 rfl hMem1 (by rw [hSz13]; decide)
    have hr6_11 : (reg s6 r11).val = childStart i := by
      rw [hr6_other r11 (by decide), hr5_other r11 (by decide), hr4_11, hw0v]
    have hr6_12v : (reg s6 r12).val = childStart (i + 1) := by rw [hr6_12, hw1v]
    have hr6_one : reg s6 rOne = reg s rOne := by
      rw [hr6_other rOne (hrNe11 hDistinct.2.2.2.2).2.1, hr5_other rOne (hrNe11 hDistinct.2.2.2.2).2.2.2.1]; exact hr4_one
    obtain ⟨s7, hs7, hpc7, hr7_15, hr7_other, hd7⟩ := step16_sub code input hpc6 rfl (by rw [hSz13]; decide)
    have hr7_15v : (reg s7 r15).val = childStart (i + 1) - childStart i := by
      have hle : (reg s6 r11).val ≤ (reg s6 r12).val := by rw [hr6_11, hr6_12v]; exact (hCsMono i hiLt).1
      rw [hr7_15, sub_no_wrap _ _ hle, hr6_12v, hr6_11]
    have hr7_one : reg s7 rOne = reg s rOne := by
      rw [hr7_other rOne (hrNe11 hDistinct.2.2.2.2).2.2.2.2]; exact hr6_one
    obtain ⟨s8, hs8, hpc8, hr8_15, hr8_other, hd8⟩ := step16_add code input hpc7 rfl (by rw [hSz13]; decide)
    have hQLt : Q < 2 ^ bits := hq ▸ (reg s rQ).isLt
    have hr8_15v : (reg s8 r15).val = 1 + (childStart (i + 1) - childStart i) := by
      have hs : (reg s8 r15).val = (add (reg s7 r15) (reg s7 rOne)).val := congrArg Fin.val hr8_15
      have hr7_one_v : (reg s7 rOne).val = 1 := by rw [hr7_one, ho]
      have hSmall : (reg s7 r15).val + (reg s7 rOne).val < 2 ^ bits := by
        rw [hr7_15v, hr7_one_v]
        have := (hCsMono i hiLt).2
        omega
      rw [hs, add_no_wrap _ _ hSmall, hr7_15v, hr7_one_v]; omega
    have hs8_low : ∀ r : Fin 16, r.val < 11 → reg s8 r = reg s r := by
      intro r hr
      have hn := hrNe11 hr
      rw [hr8_other r hn.2.2.2.2, hr7_other r hn.2.2.2.2, hr6_other r hn.2.1,
        hr5_other r hn.2.2.2.1, hr4_other r hn.1, hr3_other r hn.2.2.2.1]; rfl
    have hr8_13 : reg s8 r13 = reg s r13 := by
      rw [hr8_other r13 (by decide), hr7_other r13 (by decide), hr6_other r13 (by decide),
        hr5_other r13 (by decide), hr4_other r13 (by decide), hr3_other r13 (by decide)]; rfl
    obtain ⟨s9, hs9, hpc9, hr9_14, hr9_other, hd9⟩ := step16_add code input hpc8 rfl (by rw [hSz13]; decide)
    have hr9_14v : (reg s9 r14).val = outBase + i := by
      have hs : (reg s9 r14).val = (add (reg s8 rOut) (reg s8 r13)).val := congrArg Fin.val hr9_14
      have hr8_out : (reg s8 rOut).val = outBase := by rw [hs8_low rOut hDistinct.2.1, hout]
      have hr8_13_v : (reg s8 r13).val = i := by rw [hr8_13, hr13]
      rw [hs, add_no_wrap _ _ (by rw [hr8_out, hr8_13_v]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hOutFit hw)),
        hr8_out, hr8_13_v]
    have hd9Eq : s9.data = s.data := by rw [hd9, hd8, hd7, hd6, hd5, hd4, hd3]
    have hOutBnd : (reg s9 r14).val < s9.data.size := by rw [hd9Eq, hsz, hr9_14v]; omega
    obtain ⟨s10, hs10, hpc10, hr10_regs, hd10⟩ := step16_storeData code input hpc9 rfl (by rw [hSz13]; decide) hOutBnd
    have hs10_low : ∀ r : Fin 16, r.val < 11 → reg s10 r = reg s r := by
      intro r hr
      rw [reg_of_regs_eq hr10_regs r, hr9_other r (hrNe11 hr).2.2.2.1, hs8_low r hr]
    have hr10_13 : reg s10 r13 = reg s r13 := by
      rw [reg_of_regs_eq hr10_regs r13, hr9_other r13 (by decide), hr8_13]
    have hr10_15 : reg s10 r15 = reg s8 r15 := by
      rw [reg_of_regs_eq hr10_regs r15, hr9_other r15 (by decide)]
    have hr10_one : reg s10 rOne = reg s rOne := hs10_low rOne hDistinct.2.2.2.2
    obtain ⟨s11, hs11, hpc11, hr11_13, hr11_other, hd11⟩ := step16_add code input hpc10 rfl (by rw [hSz13]; decide)
    have hG := step16_goto code input hpc11 rfl (by rw [hSz13]; decide)
    let s12 : State (layout16 bits inputCap workCap hi hw) :=
      { regs := s11.regs, data := s11.data, pc := 1, regs_size := s11.regs_size, data_size := s11.data_size }
    have hs12_sz : s12.data.size = workCap := by dsimp only [s12]; rw [hd11, hd10, Array.size_set, hd9Eq, hsz]
    have hs12_low : ∀ r : Fin 16, r.val < 11 → reg s12 r = reg s r := by
      intro r hr
      have : reg s12 r = reg s11 r := rfl
      rw [this, hr11_other r (hrNe11 hr).2.2.1, hs10_low r hr]
    have hr12_13v : (reg s12 r13).val = i + 1 := by
      change (reg s11 r13).val = i + 1
      have hs : (reg s11 r13).val = (add (reg s10 r13) (reg s10 rOne)).val := congrArg Fin.val hr11_13
      have hr10_one_v : (reg s10 rOne).val = 1 := by rw [hr10_one, ho]
      have hr10_13_v : (reg s10 r13).val = i := by rw [hr10_13, hr13]
      rw [hs, add_no_wrap _ _ (by rw [hr10_13_v, hr10_one_v]; omega), hr10_13_v, hr10_one_v]
    have hr9_15 : reg s9 r15 = reg s8 r15 := by rw [hr9_other r15 (by decide)]
    have hs12_data : ∀ a, s12.data[a]? = if a = outBase + i then some (reg s8 r15) else s.data[a]? := by
      intro a
      change s11.data[a]? = _
      rw [hd11, hd10, mem_set_getElem?]
      by_cases ha : a = outBase + i
      · rw [ite_eq_left (by rw [hr9_14v]; exact ha), ite_eq_left ha, hr9_15]
      · rw [ite_eq_right (by rw [hr9_14v]; exact ha), ite_eq_right ha, hd9Eq]
    have hCsAt' : ∀ d ≤ Q, (s12.data[csBase + d]?).map Fin.val = some (childStart d) := by
      intro d hd
      have hNe : csBase + d ≠ outBase + i := by rcases hDisj with h | h <;> omega
      rw [hs12_data (csBase + d), ite_eq_right hNe]; exact hCsAt d hd
    have hDone' : ∀ d < i + 1, (s12.data[outBase + d]?).map Fin.val = some (1 + (childStart (d + 1) - childStart d)) := by
      intro d hd
      by_cases hdi : d = i
      · cases hdi; rw [hs12_data (outBase + i), ite_eq_left rfl, Option.map_some, hr8_15v]
      · rw [hs12_data (outBase + d), ite_eq_right (by omega)]; exact hDone d (by omega)
    obtain ⟨t, hRest, htpc, htsz, htregs, htdone, htframe⟩ :=
      ih (i + 1) s12 (by omega) rfl hs12_sz
        (by rw [hs12_low rZero hDistinct.2.2.2.1]; exact hz)
        (by rw [hs12_low rOne hDistinct.2.2.2.2]; exact ho)
        (by rw [hs12_low rCsBase hDistinct.1]; exact hcs)
        (by rw [hs12_low rOut hDistinct.2.1]; exact hout)
        (by rw [hs12_low rQ hDistinct.2.2.1]; exact hq)
        hr12_13v hCsAt' hDone'
    have hStep11 : Steps code input 11 s s12 :=
      Steps.cons h2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.cons hs6
        (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10 (Steps.cons hs11 (Steps.cons hG (Steps.zero s12)))))))))))
    have hComb := hStep11.append hRest
    rw [show 11 + (11 * rem + 1) = 11 * (rem + 1) + 1 by omega] at hComb
    refine ⟨t, hComb, htpc, htsz, ?_, htdone, ?_⟩
    · intro r hr; rw [htregs r hr, hs12_low r hr]
    · intro addr hOut; rw [htframe addr hOut, hs12_data addr, ite_eq_right (by rcases hOut with h | h <;> omega)]

theorem run_ownerCount {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {rCsBase rOut rQ : Fin 16}
    (hDistinct : rCsBase.val < 11 ∧ rOut.val < 11 ∧ rQ.val < 11 ∧ rZero.val < 11 ∧ rOne.val < 11)
    {csBase outBase Q : Nat} {childStart : Nat → Nat}
    (hCsFit : csBase + (Q + 1) ≤ workCap) (hOutFit : outBase + Q ≤ workCap)
    (hDisj : csBase + (Q + 1) ≤ outBase ∨ outBase + Q ≤ csBase)
    (hCsMono : ∀ d < Q, childStart d ≤ childStart (d + 1) ∧ childStart (d + 1) ≤ Q - 1)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hz : (reg s rZero).val = 0) (ho : (reg s rOne).val = 1)
    (hcs : (reg s rCsBase).val = csBase) (hout : (reg s rOut).val = outBase)
    (hq : (reg s rQ).val = Q)
    (hCsAt : ∀ d ≤ Q, (s.data[csBase + d]?).map Fin.val = some (childStart d)) :
    let code := ownerCountCode (hi := hi) (hw := hw) rCsBase rOut rQ
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input (11 * Q + 3) (Phase.initial s) = some ⟨t, 11 * Q + 3⟩ ∧
      t.pc = 12 ∧
      t.data.size = workCap ∧
      (∀ r : Fin 16, r.val < 11 → reg t r = reg s r) ∧
      (∀ d < Q, (t.data[outBase + d]?).map Fin.val = some (1 + (childStart (d + 1) - childStart d))) ∧
      (∀ addr, (addr < outBase ∨ outBase + Q ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro code
  have hSz13 : code.size = 13 := rfl
  let st0 := Phase.initial s
  have hpc0 : st0.pc = 0 := rfl
  obtain ⟨s1, hs1, hpc1, hr1_13, hr1_other, hd1⟩ := step16_mov code input hpc0 rfl (by rw [hSz13]; decide)
  obtain ⟨t, hLoop, htpc, htsz, htregs, htdone, htframe⟩ :=
    ownerCount_loop input hDistinct hCsFit hOutFit hDisj hCsMono Q 0 s1 (by omega) hpc1
      (by rw [hd1]; exact s.data_size)
      (by rw [hr1_other rZero (rLt11_ne hDistinct.2.2.2.1).2.2.1]; exact hz)
      (by rw [hr1_other rOne (rLt11_ne hDistinct.2.2.2.2).2.2.1]; exact ho)
      (by rw [hr1_other rCsBase (rLt11_ne hDistinct.1).2.2.1]; exact hcs)
      (by rw [hr1_other rOut (rLt11_ne hDistinct.2.1).2.2.1]; exact hout)
      (by rw [hr1_other rQ (rLt11_ne hDistinct.2.2.1).2.2.1]; exact hq)
      (by rw [hr1_13]; exact hz)
      (by intro d hd; rw [hd1]; exact hCsAt d hd)
      (fun d hd => False.elim (Nat.not_lt_zero d hd))
  have hRun := (Steps.cons hs1 hLoop).halts (step_halt_at (by rw [htpc]; rfl))
  rw [show (11 * Q + 1) + 1 + 1 = 11 * Q + 3 by omega] at hRun
  refine ⟨t, hRun, htpc, htsz, ?_, htdone, ?_⟩
  · intro r hr; rw [htregs r hr, hr1_other r (rLt11_ne hr).2.2.1]; rfl
  · intro addr hOut; rw [htframe addr hOut, hd1]; rfl

private theorem ownerCountCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (rCsBase rOut rQ : Fin 16) :
    (ownerCountCode (hi := hi) (hw := hw) rCsBase rOut rQ).size = 13 := rfl

/-- 11-instruction loop subtracting `rDelta` from every nonzero entry in `data[rDir .. rDir + rCount)`. -/
def shiftDirCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rDir rCount rDelta : Fin 16) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.mov r13 rZero,
    .branchLt r13 rCount 2 10,
    .add r14 rDir r13,
    .loadData r15 r14,
    .branchLt rZero r15 5 8,
    .sub r15 r15 rDelta,
    .storeData r14 r15,
    .goto 8,
    .add r13 r13 rOne,
    .goto 1,
    .halt]

private theorem shiftDir_loop {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {rDir rCount rDelta : Fin 16}
    (hDistinct : rDir.val < 13 ∧ rCount.val < 13 ∧ rDelta.val < 13 ∧ rZero.val < 13 ∧ rOne.val < 13)
    {dirBase count delta : Nat} (hDirFit : dirBase + count ≤ workCap) :
    ∀ (rem i : Nat) (s : State (layout16 bits inputCap workCap hi hw)),
      i + rem = count →
      s.pc = 1 →
      s.data.size = workCap →
      (reg s rZero).val = 0 →
      (reg s rOne).val = 1 →
      (reg s rDir).val = dirBase →
      (reg s rCount).val = count →
      (reg s rDelta).val = delta →
      (reg s r13).val = i →
      (∀ j : Nat, i ≤ j → j < count → ∃ w : Word bits, s.data[dirBase + j]? = some w ∧
        (w.val = 0 ∨ delta ≤ w.val)) →
      ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw)),
        steps ≤ 9 * rem + 1 ∧
        Steps (shiftDirCode (hi := hi) (hw := hw) rDir rCount rDelta) input steps s t ∧
        t.pc = 10 ∧
        t.data.size = workCap ∧
        (∀ r : Fin 16, r.val < 13 → reg t r = reg s r) ∧
        (∀ j : Nat, i ≤ j → j < count → ∃ w₀ w₁ : Word bits,
          s.data[dirBase + j]? = some w₀ ∧ t.data[dirBase + j]? = some w₁ ∧
          w₁.val = if w₀.val = 0 then 0 else w₀.val - delta) ∧
        (∀ addr, (addr < dirBase + i ∨ dirBase + count ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hiC hpc hsz _ _ _ _ _ hr13 _
    let code := shiftDirCode (hi := hi) (hw := hw) rDir rCount rDelta
    have hSz11 : code.size = 11 := rfl
    have hBr := step16_branchLt_false code input hpc rfl (by rw [hSz11]; decide) (by rw [‹(reg s rCount).val = count›, hr13]; omega)
    exact ⟨1, _, Nat.le_refl _, Steps.cons hBr (Steps.zero _), rfl, hsz, fun _ _ => rfl,
      fun j hij hjc => absurd hij (Nat.not_le_of_lt (by omega)), fun _ _ => rfl⟩
  | succ rem ih =>
    intro i s hiC hpc hsz hz ho hdir hcnt hdel hr13 hVals
    have hiLt : i < count := by omega
    let code := shiftDirCode (hi := hi) (hw := hw) rDir rCount rDelta
    have hSz11 : code.size = 11 := rfl
    have hrNe13 := @rLt13_ne
    have h2 := step16_branchLt_true code input hpc rfl (by rw [hSz11]; decide) (by rw [hr13, hcnt]; exact hiLt)
    have hpc2 : ({ regs := s.regs, data := s.data, pc := 2, regs_size := s.regs_size, data_size := s.data_size } :
        State (layout16 bits inputCap workCap hi hw)).pc = 2 := rfl
    obtain ⟨s3, hs3, hpc3, hr3_14, hr3_other, hd3⟩ := step16_add code input hpc2 rfl (by rw [hSz11]; decide)
    have hr3_14v : (reg s3 r14).val = dirBase + i := by
      have hs : (reg s3 r14).val = (add (reg s rDir) (reg s r13)).val := congrArg Fin.val hr3_14
      rw [hs, add_no_wrap _ _ (by rw [hdir, hr13]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hDirFit hw)), hdir, hr13]
    obtain ⟨w, hwAt, hwProp⟩ := hVals i (Nat.le_refl _) hiLt
    have hMem : s3.data[(reg s3 r14).val]? = some w := by rw [hd3, hr3_14v, hwAt]
    obtain ⟨s4, hs4, hpc4, hr4_15, hr4_other, hd4⟩ := step16_loadData code input hpc3 rfl hMem (by rw [hSz11]; decide)
    have hr4_zero : (reg s4 rZero).val = 0 := by
      rw [hr4_other rZero (hrNe13 hDistinct.2.2.2.1).2.2, hr3_other rZero (hrNe13 hDistinct.2.2.2.1).2.1]; exact hz
    have hr4_15v : (reg s4 r15).val = w.val := by rw [hr4_15]
    have hs4_low : ∀ r : Fin 16, r.val < 13 → reg s4 r = reg s r := by
      intro r hr; rw [hr4_other r (hrNe13 hr).2.2, hr3_other r (hrNe13 hr).2.1]; rfl
    have hr4_13 : reg s4 r13 = reg s r13 := by
      rw [hr4_other r13 (by decide), hr3_other r13 (by decide)]; rfl
    have hr4_14v : (reg s4 r14).val = dirBase + i := by rw [hr4_other r14 (by decide)]; exact hr3_14v
    have hd4Eq : s4.data = s.data := by rw [hd4, hd3]
    -- Produce `s8` at `pc = 8` together with step bound `≤ 7` and exact memory update
    obtain ⟨kMid, hkMidLe, s8, hStepsMid, hpc8, hsz8, hs8_low, hr8_13, hs8_data⟩ :
        ∃ (kMid : Nat), kMid ≤ 7 ∧
          ∃ s8, Steps code input kMid s s8 ∧
            s8.pc = 8 ∧ s8.data.size = workCap ∧
            (∀ r : Fin 16, r.val < 13 → reg s8 r = reg s r) ∧
            reg s8 r13 = reg s r13 ∧
            (∀ a, s8.data[a]? = if a = dirBase + i then
              some (if w.val = 0 then w else sub w (reg s rDelta)) else s.data[a]?) := by
      by_cases hw0 : w.val = 0
      · have hBr := step16_branchLt_false code input hpc4 rfl (by rw [hSz11]; decide) (by rw [hr4_zero, hr4_15v, hw0]; decide)
        refine ⟨4, by decide, _, Steps.cons h2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hBr (Steps.zero _)))),
          rfl, by rw [hd4Eq, hsz], hs4_low, hr4_13, ?_⟩
        intro a; rw [hd4Eq]
        by_cases ha : a = dirBase + i
        · rw [ite_eq_left ha, ite_eq_left hw0, ha, hwAt]
        · rw [ite_eq_right ha]
      · have hPos : 0 < w.val := Nat.pos_of_ne_zero hw0
        have hBr := step16_branchLt_true code input hpc4 rfl (by rw [hSz11]; decide) (by rw [hr4_zero, hr4_15v]; exact hPos)
        have hpc5 : ({ regs := s4.regs, data := s4.data, pc := 5, regs_size := s4.regs_size, data_size := s4.data_size } :
            State (layout16 bits inputCap workCap hi hw)).pc = 5 := rfl
        obtain ⟨s6, hs6, hpc6, hr6_15, hr6_other, hd6⟩ := step16_sub code input hpc5 rfl (by rw [hSz11]; decide)
        have hr6_14v : (reg s6 r14).val = dirBase + i := by rw [hr6_other r14 (by decide)]; exact hr4_14v
        have hOutBnd : (reg s6 r14).val < s6.data.size := by rw [hd6, hd4Eq, hsz, hr6_14v]; omega
        obtain ⟨s7, hs7, hpc7, hr7_regs, hd7⟩ := step16_storeData code input hpc6 rfl (by rw [hSz11]; decide) hOutBnd
        have hG7 := step16_goto code input hpc7 rfl (by rw [hSz11]; decide)
        let s8' : State (layout16 bits inputCap workCap hi hw) :=
          { regs := s7.regs, data := s7.data, pc := 8, regs_size := s7.regs_size, data_size := s7.data_size }
        have hs8_low' : ∀ r : Fin 16, r.val < 13 → reg s8' r = reg s r := by
          intro r hr
          change reg s7 r = reg s r
          rw [reg_of_regs_eq hr7_regs r, hr6_other r (hrNe13 hr).2.2]
          exact hs4_low r hr
        have hr8_13' : reg s8' r13 = reg s r13 := by
          change reg s7 r13 = reg s r13
          rw [reg_of_regs_eq hr7_regs r13, hr6_other r13 (by decide)]
          exact hr4_13
        have hr6_15_v : reg s6 r15 = sub w (reg s rDelta) := by
          rw [hr6_15]
          have h515 : reg { regs := s4.regs, data := s4.data, pc := 5, regs_size := s4.regs_size, data_size := s4.data_size } r15 = w := hr4_15
          have h5d : reg { regs := s4.regs, data := s4.data, pc := 5, regs_size := s4.regs_size, data_size := s4.data_size } rDelta = reg s rDelta :=
            hs4_low rDelta hDistinct.2.2.1
          rw [h515, h5d]
        refine ⟨7, by decide, s8',
          Steps.cons h2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hBr
            (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hG7 (Steps.zero s8'))))))),
          rfl, by dsimp only [s8']; rw [hd7, Array.size_set, hd6, hd4Eq, hsz], hs8_low', hr8_13', ?_⟩
        intro a
        change s7.data[a]? = _
        rw [hd7, mem_set_getElem?, ite_eq_right hw0]
        by_cases ha : a = dirBase + i
        · rw [ite_eq_left (by rw [hr6_14v]; exact ha), ite_eq_left ha, hr6_15_v]
        · rw [ite_eq_right (by rw [hr6_14v]; exact ha), ite_eq_right ha, hd6, hd4Eq]
    obtain ⟨s9, hs9, hpc9, hr9_13, hr9_other, hd9⟩ := step16_add code input hpc8 rfl (by rw [hSz11]; decide)
    have hG9 := step16_goto code input hpc9 rfl (by rw [hSz11]; decide)
    let s10 : State (layout16 bits inputCap workCap hi hw) :=
      { regs := s9.regs, data := s9.data, pc := 1, regs_size := s9.regs_size, data_size := s9.data_size }
    have hsz10 : s10.data.size = workCap := by dsimp only [s10]; rw [hd9, hsz8]
    have hs10_low : ∀ r : Fin 16, r.val < 13 → reg s10 r = reg s r := by
      intro r hr; change reg s9 r = reg s r; rw [hr9_other r (hrNe13 hr).1, hs8_low r hr]
    have hCntLt : count < 2 ^ bits := hcnt ▸ (reg s rCount).isLt
    have hr10_13v : (reg s10 r13).val = i + 1 := by
      change (reg s9 r13).val = i + 1
      have hs : (reg s9 r13).val = (add (reg s8 r13) (reg s8 rOne)).val := congrArg Fin.val hr9_13
      have hr8_one : (reg s8 rOne).val = 1 := by rw [hs8_low rOne hDistinct.2.2.2.2, ho]
      have hr8_13_v : (reg s8 r13).val = i := by rw [hr8_13, hr13]
      rw [hs, add_no_wrap _ _ (by rw [hr8_13_v, hr8_one]; omega), hr8_13_v, hr8_one]
    have hVals10 : ∀ j : Nat, i + 1 ≤ j → j < count →
        ∃ w' : Word bits, s10.data[dirBase + j]? = some w' ∧ (w'.val = 0 ∨ delta ≤ w'.val) := by
      intro j hij hjc
      have hds9 : s10.data[dirBase + j]? = s8.data[dirBase + j]? := by change s9.data[dirBase + j]? = _; rw [hd9]
      rw [hds9, hs8_data (dirBase + j), ite_eq_right (by omega)]
      exact hVals j (by omega) hjc
    obtain ⟨kRest, t, hkRestLe, hStepsRest, htpc, htsz, htregs, htdone, htframe⟩ :=
      ih (i + 1) s10 (by omega) rfl hsz10
        (by rw [hs10_low rZero hDistinct.2.2.2.1]; exact hz)
        (by rw [hs10_low rOne hDistinct.2.2.2.2]; exact ho)
        (by rw [hs10_low rDir hDistinct.1]; exact hdir)
        (by rw [hs10_low rCount hDistinct.2.1]; exact hcnt)
        (by rw [hs10_low rDelta hDistinct.2.2.1]; exact hdel)
        hr10_13v hVals10
    have hStep2 : Steps code input 2 s8 s10 := Steps.cons hs9 (Steps.cons hG9 (Steps.zero s10))
    refine ⟨kMid + 2 + kRest, t, by omega, (hStepsMid.append hStep2).append hStepsRest, htpc, htsz, ?_, ?_, ?_⟩
    · intro r hr; rw [htregs r hr, hs10_low r hr]
    · intro j hij hjc
      by_cases hji : j = i
      · cases hji
        refine ⟨w, if w.val = 0 then w else sub w (reg s rDelta), hwAt, ?_, ?_⟩
        · rw [htframe (dirBase + i) (Or.inl (by omega))]
          change s9.data[dirBase + i]? = _; rw [hd9, hs8_data (dirBase + i), ite_eq_left rfl]
        · by_cases hw0 : w.val = 0
          · simp [hw0]
          · have hGe : delta ≤ w.val := hwProp.elim (fun h => absurd h hw0) id
            rw [ite_eq_right hw0, ite_eq_right hw0, sub_no_wrap _ _ (by rw [hdel]; exact hGe), hdel]
      · obtain ⟨w₀, w₁, hw₀, hw₁, hwEq⟩ := htdone j (by omega) hjc
        have hw₀' : s10.data[dirBase + j]? = s.data[dirBase + j]? := by
          change s9.data[dirBase + j]? = _; rw [hd9, hs8_data (dirBase + j), ite_eq_right (by omega)]
        rw [hw₀'] at hw₀
        exact ⟨w₀, w₁, hw₀, hw₁, hwEq⟩
    · intro addr hOut
      have hOut' : addr < dirBase + (i + 1) ∨ dirBase + count ≤ addr := by
        rcases hOut with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
      rw [htframe addr hOut']
      change s9.data[addr]? = _; rw [hd9, hs8_data addr, ite_eq_right (by rcases hOut with h | h <;> omega)]

theorem run_shiftDir {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {rDir rCount rDelta : Fin 16}
    (hDistinct : rDir.val < 13 ∧ rCount.val < 13 ∧ rDelta.val < 13 ∧ rZero.val < 13 ∧ rOne.val < 13)
    {dirBase count delta : Nat} (hDirFit : dirBase + count ≤ workCap)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hz : (reg s rZero).val = 0) (ho : (reg s rOne).val = 1)
    (hdir : (reg s rDir).val = dirBase) (hcnt : (reg s rCount).val = count) (hdel : (reg s rDelta).val = delta)
    (hVals : ∀ j < count, ∃ w : Word bits, s.data[dirBase + j]? = some w ∧ (w.val = 0 ∨ delta ≤ w.val)) :
    let code := shiftDirCode (hi := hi) (hw := hw) rDir rCount rDelta
    ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw)),
      steps ≤ 9 * count + 3 ∧
      run code input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
      t.pc = 10 ∧
      t.data.size = workCap ∧
      (∀ r : Fin 16, r.val < 13 → reg t r = reg s r) ∧
      (∀ j < count, ∃ w₀ w₁ : Word bits,
        s.data[dirBase + j]? = some w₀ ∧ t.data[dirBase + j]? = some w₁ ∧
        w₁.val = if w₀.val = 0 then 0 else w₀.val - delta) ∧
      (∀ addr, (addr < dirBase ∨ dirBase + count ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro code
  have hSz11 : code.size = 11 := rfl
  let st0 := Phase.initial s
  have hpc0 : st0.pc = 0 := rfl
  obtain ⟨s1, hs1, hpc1, hr1_13, hr1_other, hd1⟩ := step16_mov code input hpc0 rfl (by rw [hSz11]; decide)
  obtain ⟨kLoop, t, hkLe, hLoop, htpc, htsz, htregs, htdone, htframe⟩ :=
    shiftDir_loop input hDistinct (delta := delta) hDirFit count 0 s1 (by omega) hpc1
      (by rw [hd1]; exact s.data_size)
      (by rw [hr1_other rZero (rLt13_ne hDistinct.2.2.2.1).1]; exact hz)
      (by rw [hr1_other rOne (rLt13_ne hDistinct.2.2.2.2).1]; exact ho)
      (by rw [hr1_other rDir (rLt13_ne hDistinct.1).1]; exact hdir)
      (by rw [hr1_other rCount (rLt13_ne hDistinct.2.1).1]; exact hcnt)
      (by rw [hr1_other rDelta (rLt13_ne hDistinct.2.2.1).1]; exact hdel)
      (by rw [hr1_13]; exact hz)
      (by intro j _ hjc; rw [hd1]; exact hVals j hjc)
  have hRun := (Steps.cons hs1 hLoop).halts (step_halt_at (by rw [htpc]; rfl))
  have hRun' : run code input (kLoop + 2) (Phase.initial s) = some ⟨t, kLoop + 2⟩ := by
    rw [show kLoop + 2 = kLoop + 1 + 1 by omega]; exact hRun
  refine ⟨kLoop + 2, t, by omega, hRun', htpc, htsz, ?_, ?_, ?_⟩
  · intro r hr; rw [htregs r hr, hr1_other r (rLt13_ne hr).1]; rfl
  · intro j hj; obtain ⟨w₀, w₁, hw₀, hw₁, hwEq⟩ := htdone j (Nat.zero_le _) hj
    rw [hd1] at hw₀
    have hDel0 : (reg st0 rDelta).val = delta := hdel
    refine ⟨w₀, w₁, hw₀, hw₁, ?_⟩; exact hwEq
  · intro addr hOut
    have hOut' : addr < dirBase + 0 ∨ dirBase + count ≤ addr := by
      rcases hOut with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h
    rw [htframe addr hOut', hd1]; rfl

end LoopPrimitives

/-! ### 3. Master Arena Gluers (`joinHalt`, `copyFiltAndClear`, `prepDenseIn`, `packFixedHeader`, `shiftDirAndTotal`) -/

section StageGluers

private abbrev r2 : Fin 16 := ⟨2, by decide⟩
private abbrev r3 : Fin 16 := ⟨3, by decide⟩
private abbrev r4 : Fin 16 := ⟨4, by decide⟩

private theorem word_mem_eq_of_map_val {bits : Nat} {a : Option (Word bits)} {v : Nat}
    (h : a.map Fin.val = some v) : ∃ w : Word bits, a = some w ∧ w.val = v := by
  cases a with
  | none => cases h
  | some w => exact ⟨w, rfl, Option.some.inj h⟩

private theorem word_of_map_val_eq {bits : Nat} {a : Option (Word bits)} {v : Nat}
    (h : a.map Fin.val = some v) (hv : v < 2 ^ bits) : a = some ⟨v, hv⟩ := by
  cases a with
  | none => cases h
  | some w => exact congrArg some (Fin.ext (Option.some.inj h))

def joinHalt {bits : Nat} {L : Layout bits}
    (left right : Program L) (hl : 0 < left.size) : Program L :=
  join left right (left.size - 1) (Nat.sub_lt hl Nat.one_pos)

theorem joinHalt_size {bits : Nat} {L : Layout bits}
    (left right : Program L) (hl : 0 < left.size) :
    (joinHalt left right hl).size = left.size + right.size :=
  join_size left right _

theorem joinHalt_pos {bits : Nat} {L : Layout bits}
    (left right : Program L) (hl : 0 < left.size) (hr : 0 < right.size) :
    0 < (joinHalt left right hl).size :=
  join_pos left right _ hr

theorem joinHalt_last {bits : Nat} {L : Layout bits}
    (left right : Program L) (hl : 0 < left.size) (hr : 0 < right.size)
    (hLast : right[right.size - 1]? = some .halt) :
    (joinHalt left right hl)[(joinHalt left right hl).size - 1]? = some .halt :=
  join_last_halt left right _ hr hLast

theorem run_joinHalt {bits : Nat} {L : Layout bits}
    (left right : Program L) (hl : 0 < left.size)
    (hLeftHalt : left[left.size - 1]? = some .halt) (hr : 0 < right.size)
    {input : Input L} {start t1 t2 : State L} {k1 k2 : Nat}
    (hLeft : run left input k1 (Phase.initial start) = some ⟨t1, k1⟩)
    (hPc1 : t1.pc = left.size - 1)
    (hRight : run right input k2 (Phase.initial t1) = some ⟨t2, k2⟩) :
    let code := joinHalt left right hl
    ∃ t states,
      t.regs = t2.regs ∧
      t.data = t2.data ∧
      t.pc = left.size + t2.pc ∧
      run code input (k1 + k2) (Phase.initial start) = some ⟨t, k1 + k2⟩ ∧
      SuccessfulTrace code input (Phase.initial start) states ⟨t, k1 + k2⟩ ∧
      tracePeakWords input states = footprint L :=
  run_join_at_halt left right (Nat.sub_lt hl Nat.one_pos) hLeftHalt hr hLeft hPc1 hRight

theorem phase_initial_eq {bits : Nat} {L : Layout bits} {s₁ s₂ : State L}
    (hr : s₁.regs = s₂.regs) (hd : s₁.data = s₂.data) :
    Phase.initial s₁ = Phase.initial s₂ := by
  rcases s₁ with ⟨r1, d1, _, rs1, ds1⟩
  rcases s₂ with ⟨r2, d2, _, rs2, ds2⟩
  cases hr; cases hd; rfl

theorem run_joinHalt_end {bits : Nat} {L : Layout bits}
    (left right : Program L) (hl : 0 < left.size) (hr : 0 < right.size)
    (hLeftHalt : left[left.size - 1]? = some .halt)
    (hRightHalt : right[right.size - 1]? = some .halt)
    {input : Input L} {start sMid t1 t2 : State L} {k1 k2 : Nat}
    (hLeft : run left input k1 (Phase.initial start) = some ⟨sMid, k1⟩)
    (hPc1 : sMid.pc = left.size - 1)
    (hRegs1 : sMid.regs = t1.regs) (hData1 : sMid.data = t1.data)
    (hRight : run right input k2 (Phase.initial t1) = some ⟨t2, k2⟩)
    (hPc2 : t2.pc = right.size - 1) :
    let code := joinHalt left right hl
    0 < code.size ∧
    code[code.size - 1]? = some .halt ∧
    ∃ t states,
      t.regs = t2.regs ∧
      t.data = t2.data ∧
      t.pc = code.size - 1 ∧
      run code input (k1 + k2) (Phase.initial start) = some ⟨t, k1 + k2⟩ ∧
      SuccessfulTrace code input (Phase.initial start) states ⟨t, k1 + k2⟩ ∧
      tracePeakWords input states = footprint L := by
  intro code
  have hRight' : run right input k2 (Phase.initial sMid) = some ⟨t2, k2⟩ := by
    rw [phase_initial_eq hRegs1 hData1]; exact hRight
  obtain ⟨t, states, htr, htd, htpc, hrun, htrace, hpeak⟩ :=
    run_joinHalt left right hl hLeftHalt hr hLeft hPc1 hRight'
  refine ⟨joinHalt_pos left right hl hr, joinHalt_last left right hl hr hRightHalt,
    t, states, htr, htd, ?_, hrun, htrace, hpeak⟩
  rw [htpc, hPc2, joinHalt_size]; omega

/-- 8-instruction snippet multiplying `r` by `128` (`7` doublings + `.halt`). -/
def mul128Code {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (r : Fin 16) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r r r, .add r r r, .add r r r, .add r r r,
    .add r r r, .add r r r, .add r r r, .halt]

theorem mul128Code_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (r : Fin 16) :
    (mul128Code (hi := hi) (hw := hw) r).size = 8 := rfl

theorem run_mul128 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (r : Fin 16) (s : State (layout16 bits inputCap workCap hi hw)) {x : Nat}
    (hr : (reg s r).val = x) (hFit : 128 * x < 2 ^ bits) :
    let code := mul128Code (hi := hi) (hw := hw) r
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 8 (Phase.initial s) = some ⟨t, 8⟩ ∧
      t.pc = 7 ∧
      t.data = s.data ∧
      (reg t r).val = 128 * x ∧
      (∀ q : Fin 16, q ≠ r → reg t q = reg s q) := by
  intro code
  have hSz : code.size = 8 := rfl
  let s0 := Phase.initial s
  have hr0 : (reg s0 r).val = x := hr
  have hpc0 : s0.pc = 0 := rfl
  obtain ⟨s1, hs1, pc1, r1, k1, d1⟩ := step16_add code input hpc0 rfl (by rw [hSz]; decide)
  have v1 : (reg s1 r).val = 2 * x := by
    rw [r1, add_no_wrap _ _ (by rw [hr0]; omega), hr0]; omega
  obtain ⟨s2, hs2, pc2, r2, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2 : (reg s2 r).val = 4 * x := by
    rw [r2, add_no_wrap _ _ (by rw [v1]; omega), v1]; omega
  obtain ⟨s3, hs3, pc3, r3, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3 : (reg s3 r).val = 8 * x := by
    rw [r3, add_no_wrap _ _ (by rw [v2]; omega), v2]; omega
  obtain ⟨s4, hs4, pc4, r4, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4 : (reg s4 r).val = 16 * x := by
    rw [r4, add_no_wrap _ _ (by rw [v3]; omega), v3]; omega
  obtain ⟨s5, hs5, pc5, r5, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5 : (reg s5 r).val = 32 * x := by
    rw [r5, add_no_wrap _ _ (by rw [v4]; omega), v4]; omega
  obtain ⟨s6, hs6, pc6, r6, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6 : (reg s6 r).val = 64 * x := by
    rw [r6, add_no_wrap _ _ (by rw [v5]; omega), v5]; omega
  obtain ⟨s7, hs7, pc7, r7, k7, d7⟩ := step16_add code input pc6 rfl (by rw [hSz]; decide)
  have v7 : (reg s7 r).val = 128 * x := by
    rw [r7, add_no_wrap _ _ (by rw [v6]; omega), v6]; omega
  have hSteps : Steps code input 7 s0 s7 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
      (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.zero s7)))))))
  have hRun := hSteps.halts (step_halt_at (by rw [pc7]; rfl))
  refine ⟨s7, hRun, pc7, by rw [d7, d6, d5, d4, d3, d2, d1]; rfl, v7, fun q hq => ?_⟩
  rw [k7 q hq, k6 q hq, k5 q hq, k4 q hq, k3 q hq, k2 q hq, k1 q hq]; rfl

/-- 15-instruction snippet: from `r3 = 128 * x` and `r10 = x`, computes
`r7 = 128 * x`, `r8 = 517 * x`, `r9 = 1500 * x`. Preserves `r0..r6, r10`. -/
def computeMasterBasesCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.mov r7 r3,
    .add r11 r3 r3,
    .add r11 r11 r11,
    .add r12 r10 r10,
    .add r12 r12 r12,
    .add r8 r11 r12,
    .add r8 r8 r10,
    .add r9 r11 r11,
    .add r9 r9 r11,
    .add r11 r12 r12,
    .add r11 r11 r11,
    .add r11 r11 r11,
    .add r11 r11 r12,
    .sub r9 r9 r11,
    .halt]

theorem run_computeMasterBases {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) {x : Nat}
    (hr3 : (reg s r3).val = 128 * x) (hr10 : (reg s r10).val = x)
    (hFit : 1536 * x < 2 ^ bits) :
    let code := computeMasterBasesCode (hi := hi) (hw := hw)
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 15 (Phase.initial s) = some ⟨t, 15⟩ ∧
      t.pc = 14 ∧
      t.data = s.data ∧
      (reg t r7).val = 128 * x ∧
      (reg t r8).val = 517 * x ∧
      (reg t r9).val = 1500 * x ∧
      (∀ q : Fin 16, q.val ≤ 6 ∨ q = r10 → reg t q = reg s q) := by
  intro code
  have hSz : code.size = 15 := rfl
  let s0 := Phase.initial s
  have hpc0 : s0.pc = 0 := rfl
  obtain ⟨s1, hs1, pc1, r1_7, k1, d1⟩ := step16_mov code input hpc0 rfl (by rw [hSz]; decide)
  have v1_7 : (reg s1 r7).val = 128 * x := by rw [r1_7]; exact hr3
  have v1_3 : (reg s1 r3).val = 128 * x := by rw [k1 r3 (by decide)]; exact hr3
  have v1_10 : (reg s1 r10).val = x := by rw [k1 r10 (by decide)]; exact hr10
  obtain ⟨s2, hs2, pc2, r2_11, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_11 : (reg s2 r11).val = 256 * x := by
    rw [r2_11, add_no_wrap _ _ (by rw [v1_3]; omega), v1_3]; omega
  obtain ⟨s3, hs3, pc3, r3_11, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3_11 : (reg s3 r11).val = 512 * x := by
    rw [r3_11, add_no_wrap _ _ (by rw [v2_11]; omega), v2_11]; omega
  have v3_10 : (reg s3 r10).val = x := by rw [k3 r10 (by decide), k2 r10 (by decide)]; exact v1_10
  obtain ⟨s4, hs4, pc4, r4_12, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4_12 : (reg s4 r12).val = 2 * x := by
    rw [r4_12, add_no_wrap _ _ (by rw [v3_10]; omega), v3_10]; omega
  obtain ⟨s5, hs5, pc5, r5_12, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_12 : (reg s5 r12).val = 4 * x := by
    rw [r5_12, add_no_wrap _ _ (by rw [v4_12]; omega), v4_12]; omega
  have v5_11 : (reg s5 r11).val = 512 * x := by rw [k5 r11 (by decide), k4 r11 (by decide)]; exact v3_11
  obtain ⟨s6, hs6, pc6, r6_8, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_8 : (reg s6 r8).val = 516 * x := by
    rw [r6_8, add_no_wrap _ _ (by rw [v5_11, v5_12]; omega), v5_11, v5_12]; omega
  have v6_10 : (reg s6 r10).val = x := by
    rw [k6 r10 (by decide), k5 r10 (by decide), k4 r10 (by decide)]; exact v3_10
  obtain ⟨s7, hs7, pc7, r7_8, k7, d7⟩ := step16_add code input pc6 rfl (by rw [hSz]; decide)
  have v7_8 : (reg s7 r8).val = 517 * x := by
    rw [r7_8, add_no_wrap _ _ (by rw [v6_8, v6_10]; omega), v6_8, v6_10]; omega
  have v7_11 : (reg s7 r11).val = 512 * x := by
    rw [k7 r11 (by decide), k6 r11 (by decide)]; exact v5_11
  obtain ⟨s8, hs8, pc8, r8_9, k8, d8⟩ := step16_add code input pc7 rfl (by rw [hSz]; decide)
  have v8_9 : (reg s8 r9).val = 1024 * x := by
    rw [r8_9, add_no_wrap _ _ (by rw [v7_11]; omega), v7_11]; omega
  have v8_11 : (reg s8 r11).val = 512 * x := by rw [k8 r11 (by decide)]; exact v7_11
  obtain ⟨s9, hs9, pc9, r9_9, k9, d9⟩ := step16_add code input pc8 rfl (by rw [hSz]; decide)
  have v9_9 : (reg s9 r9).val = 1536 * x := by
    rw [r9_9, add_no_wrap _ _ (by rw [v8_9, v8_11]; omega), v8_9, v8_11]; omega
  have v9_12 : (reg s9 r12).val = 4 * x := by
    rw [k9 r12 (by decide), k8 r12 (by decide), k7 r12 (by decide), k6 r12 (by decide)]; exact v5_12
  obtain ⟨s10, hs10, pc10, r10_11, k10, d10⟩ := step16_add code input pc9 rfl (by rw [hSz]; decide)
  have v10_11 : (reg s10 r11).val = 8 * x := by
    rw [r10_11, add_no_wrap _ _ (by rw [v9_12]; omega), v9_12]; omega
  obtain ⟨s11, hs11, pc11, r11_11, k11, d11⟩ := step16_add code input pc10 rfl (by rw [hSz]; decide)
  have v11_11 : (reg s11 r11).val = 16 * x := by
    rw [r11_11, add_no_wrap _ _ (by rw [v10_11]; omega), v10_11]; omega
  obtain ⟨s12, hs12, pc12, r12_11, k12, d12⟩ := step16_add code input pc11 rfl (by rw [hSz]; decide)
  have v12_11 : (reg s12 r11).val = 32 * x := by
    rw [r12_11, add_no_wrap _ _ (by rw [v11_11]; omega), v11_11]; omega
  have v12_12 : (reg s12 r12).val = 4 * x := by
    rw [k12 r12 (by decide), k11 r12 (by decide), k10 r12 (by decide)]; exact v9_12
  obtain ⟨s13, hs13, pc13, r13_11, k13, d13⟩ := step16_add code input pc12 rfl (by rw [hSz]; decide)
  have v13_11 : (reg s13 r11).val = 36 * x := by
    rw [r13_11, add_no_wrap _ _ (by rw [v12_11, v12_12]; omega), v12_11, v12_12]; omega
  have v13_9 : (reg s13 r9).val = 1536 * x := by
    rw [k13 r9 (by decide), k12 r9 (by decide), k11 r9 (by decide), k10 r9 (by decide)]; exact v9_9
  obtain ⟨s14, hs14, pc14, r14_9, k14, d14⟩ :=
    step16_sub code input pc13 rfl (by rw [hSz]; decide)
  have v14_9 : (reg s14 r9).val = 1500 * x := by
    rw [r14_9, sub_no_wrap _ _ (by rw [v13_11, v13_9]; omega), v13_9, v13_11]; omega
  have hSteps : Steps code input 14 s0 s14 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.cons hs14 (Steps.zero s14))))))))))))))
  have hRun := hSteps.halts (step_halt_at (by rw [pc14]; rfl))
  have hKeep : ∀ q : Fin 16, q.val ≤ 6 ∨ q = r10 →
      q ≠ r7 ∧ q ≠ r8 ∧ q ≠ r9 ∧ q ≠ r11 ∧ q ≠ r12 := by
    intro q hq
    rcases hq with hle | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact absurd hle (by decide)
    · decide
  refine ⟨s14, hRun, pc14, by rw [d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]; rfl, ?_, ?_, v14_9, fun q hq => ?_⟩
  · rw [k14 r7 (by decide), k13 r7 (by decide), k12 r7 (by decide), k11 r7 (by decide),
      k10 r7 (by decide), k9 r7 (by decide), k8 r7 (by decide), k7 r7 (by decide),
      k6 r7 (by decide), k5 r7 (by decide), k4 r7 (by decide), k3 r7 (by decide), k2 r7 (by decide)]
    exact v1_7
  · rw [k14 r8 (by decide), k13 r8 (by decide), k12 r8 (by decide), k11 r8 (by decide),
      k10 r8 (by decide), k9 r8 (by decide), k8 r8 (by decide)]
    exact v7_8
  · obtain ⟨n7, n8, n9, n11, n12⟩ := hKeep q hq
    rw [k14 q n9, k13 q n11, k12 q n11, k11 q n11, k10 q n11, k9 q n9, k8 q n9,
      k7 q n8, k6 q n8, k5 q n12, k4 q n12, k3 q n11, k2 q n11, k1 q n7]; rfl

/-! #### Stage 1b: `copyFiltAndClearCode` -/

private def copyFiltSetupCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.imm rZero ⟨0, by omega⟩,
    .imm rOne ⟨1, by omega⟩,
    .loadInput r5 rZero,
    .loadInput r6 rOne,
    .add r2 r5 r5,
    .add r2 r2 r2,
    .add r2 r2 r5,
    .add r7 r2 rOne,
    .loadData r4 r7,
    .add r4 r4 r5,
    .imm r7 ⟨4, by omega⟩,
    .add r4 r4 r7,
    .add r3 r5 r6,
    .add r3 r3 rOne,
    .halt]

private theorem copyFiltSetupCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    (copyFiltSetupCode (hi := hi) (hw := hw) h5).size = 15 := rfl

private def double2R3Code {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r3 r3 r3, .add r3 r3 r3, .halt]

private theorem double2R3Code_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (double2R3Code (hi := hi) (hw := hw)).size = 3 := rfl

private theorem run_double2R3 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) {x : Nat}
    (hr3 : (reg s r3).val = x) (hFit : 4 * x < 2 ^ bits) :
    let code := double2R3Code (hi := hi) (hw := hw)
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      t.pc = 2 ∧
      t.data = s.data ∧
      (reg t r3).val = 4 * x ∧
      (∀ q : Fin 16, q ≠ r3 → reg t q = reg s q) := by
  intro code
  have hSz : code.size = 3 := rfl
  let s0 := Phase.initial s
  have hr0 : (reg s0 r3).val = x := hr3
  obtain ⟨a1, ha1, pca1, ra1, ka1, da1⟩ :=
    step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have va1 : (reg a1 r3).val = 2 * x := by
    rw [ra1, add_no_wrap _ _ (by rw [hr0]; omega), hr0]; omega
  obtain ⟨t, ha2, pct, rt, kt, dt⟩ := step16_add code input pca1 rfl (by rw [hSz]; decide)
  have vt : (reg t r3).val = 4 * x := by
    rw [rt, add_no_wrap _ _ (by rw [va1]; omega), va1]; omega
  have hRun := (Steps.cons ha1 (Steps.cons ha2 (Steps.zero t))).halts (step_halt_at (by rw [pct]; rfl))
  refine ⟨t, hRun, pct, by rw [dt, da1]; rfl, vt, fun q hq => ?_⟩
  rw [kt q hq, ka1 q hq]; rfl

private theorem run_copyFiltSetup {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g g' : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r)
    (hm' : g'.arcCount ≤ g.arcCount)
    (hBits : 517 * (g.vertexCount + g.arcCount + 1) < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hmAt : (s.data[5 * g.vertexCount + 1]?).map Fin.val = some g'.arcCount) :
    let n := g.vertexCount
    let m := g.arcCount
    let cSetup := copyFiltSetupCode (hi := hi) (hw := hw) h5
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run cSetup input 15 (Phase.initial s) = some ⟨t, 15⟩ ∧
      t.pc = 14 ∧
      t.data = s.data ∧
      (reg t rZero).val = 0 ∧
      (reg t rOne).val = 1 ∧
      (reg t r2).val = 5 * n ∧
      (reg t r3).val = n + m + 1 ∧
      (reg t r4).val = rawDagInputCap n g'.arcCount := by
  intro n m cSetup
  have hSz15 : cSetup.size = 15 := rfl
  let s0 := Phase.initial s
  have hpc0 : s0.pc = 0 := rfl
  obtain ⟨wN, hwN, hwNv⟩ := word_mem_eq_of_map_val raw.hdr_n
  obtain ⟨wM, hwM, hwMv⟩ := word_mem_eq_of_map_val raw.hdr_m
  obtain ⟨s1, hs1, pc1, r1_0, k1, d1⟩ := step16_imm cSetup input hpc0 rfl (by rw [hSz15]; decide)
  obtain ⟨s2, hs2, pc2, r2_1, k2, d2⟩ := step16_imm cSetup input pc1 rfl (by rw [hSz15]; decide)
  have v2_0 : (reg s2 rZero).val = 0 := by rw [k2 rZero (by decide), r1_0]
  have v2_1 : (reg s2 rOne).val = 1 := by rw [r2_1]
  obtain ⟨s3, hs3, pc3, r3_5, k3, d3⟩ := step16_loadInput cSetup input pc2 rfl (by rw [v2_0]; exact hwN) (by rw [hSz15]; decide)
  have v3_5 : (reg s3 r5).val = n := by rw [r3_5, hwNv]
  have v3_1 : (reg s3 rOne).val = 1 := by rw [k3 rOne (by decide)]; exact v2_1
  obtain ⟨s4, hs4, pc4, r4_6, k4, d4⟩ := step16_loadInput cSetup input pc3 rfl (by rw [v3_1]; exact hwM) (by rw [hSz15]; decide)
  have v4_6 : (reg s4 r6).val = m := by rw [r4_6, hwMv]
  have v4_5 : (reg s4 r5).val = n := by rw [k4 r5 (by decide)]; exact v3_5
  obtain ⟨s5, hs5, pc5, r5_2, k5, d5⟩ := step16_add cSetup input pc4 rfl (by rw [hSz15]; decide)
  have v5_2 : (reg s5 r2).val = 2 * n := by rw [r5_2, add_no_wrap _ _ (by rw [v4_5]; omega), v4_5]; omega
  obtain ⟨s6, hs6, pc6, r6_2, k6, d6⟩ := step16_add cSetup input pc5 rfl (by rw [hSz15]; decide)
  have v6_2 : (reg s6 r2).val = 4 * n := by rw [r6_2, add_no_wrap _ _ (by rw [v5_2]; omega), v5_2]; omega
  have v6_5 : (reg s6 r5).val = n := by rw [k6 r5 (by decide), k5 r5 (by decide)]; exact v4_5
  obtain ⟨s7, hs7, pc7, r7_2, k7, d7⟩ := step16_add cSetup input pc6 rfl (by rw [hSz15]; decide)
  have v7_2 : (reg s7 r2).val = 5 * n := by rw [r7_2, add_no_wrap _ _ (by rw [v6_2, v6_5]; omega), v6_2, v6_5]; omega
  have v7_1 : (reg s7 rOne).val = 1 := by
    rw [k7 rOne (by decide), k6 rOne (by decide), k5 rOne (by decide), k4 rOne (by decide)]; exact v3_1
  obtain ⟨s8, hs8, pc8, r8_7, k8, d8⟩ := step16_add cSetup input pc7 rfl (by rw [hSz15]; decide)
  have v8_7 : (reg s8 r7).val = 5 * n + 1 := by rw [r8_7, add_no_wrap _ _ (by rw [v7_2, v7_1]; omega), v7_2, v7_1]
  have d8Eq : s8.data = s.data := by rw [d8, d7, d6, d5, d4, d3, d2, d1]; rfl
  obtain ⟨wm', hwm', hwm'v⟩ := word_mem_eq_of_map_val hmAt
  obtain ⟨s9, hs9, pc9, r9_4, k9, d9⟩ := step16_loadData cSetup input pc8 rfl (by rw [d8Eq, v8_7]; exact hwm') (by rw [hSz15]; decide)
  have v9_4 : (reg s9 r4).val = g'.arcCount := by rw [r9_4, hwm'v]
  have v9_5 : (reg s9 r5).val = n := by rw [k9 r5 (by decide), k8 r5 (by decide), k7 r5 (by decide)]; exact v6_5
  obtain ⟨s10, hs10, pc10, r10_4, k10, d10⟩ := step16_add cSetup input pc9 rfl (by rw [hSz15]; decide)
  have v10_4 : (reg s10 r4).val = g'.arcCount + n := by rw [r10_4, add_no_wrap _ _ (by rw [v9_4, v9_5]; omega), v9_4, v9_5]
  obtain ⟨s11, hs11, pc11, r11_7, k11, d11⟩ := step16_imm cSetup input pc10 rfl (by rw [hSz15]; decide)
  have v11_7 : (reg s11 r7).val = 4 := by rw [r11_7]
  have v11_4 : (reg s11 r4).val = g'.arcCount + n := by rw [k11 r4 (by decide)]; exact v10_4
  obtain ⟨s12, hs12, pc12, r12_4, k12, d12⟩ := step16_add cSetup input pc11 rfl (by rw [hSz15]; decide)
  have v12_4 : (reg s12 r4).val = rawDagInputCap n g'.arcCount := by
    rw [r12_4, add_no_wrap _ _ (by rw [v11_4, v11_7]; omega), v11_4, v11_7]; unfold rawDagInputCap; omega
  have v12_5 : (reg s12 r5).val = n := by rw [k12 r5 (by decide), k11 r5 (by decide), k10 r5 (by decide)]; exact v9_5
  have v12_6 : (reg s12 r6).val = m := by
    rw [k12 r6 (by decide), k11 r6 (by decide), k10 r6 (by decide), k9 r6 (by decide),
      k8 r6 (by decide), k7 r6 (by decide), k6 r6 (by decide), k5 r6 (by decide)]; exact v4_6
  obtain ⟨s13, hs13, pc13, r13_3, k13, d13⟩ := step16_add cSetup input pc12 rfl (by rw [hSz15]; decide)
  have v13_3 : (reg s13 r3).val = n + m := by rw [r13_3, add_no_wrap _ _ (by rw [v12_5, v12_6]; omega), v12_5, v12_6]
  have v13_1 : (reg s13 rOne).val = 1 := by
    rw [k13 rOne (by decide), k12 rOne (by decide), k11 rOne (by decide), k10 rOne (by decide),
      k9 rOne (by decide), k8 rOne (by decide)]; exact v7_1
  obtain ⟨s14, hs14, pc14, r14_3, k14, d14⟩ := step16_add cSetup input pc13 rfl (by rw [hSz15]; decide)
  have v14_3 : (reg s14 r3).val = n + m + 1 := by rw [r14_3, add_no_wrap _ _ (by rw [v13_3, v13_1]; omega), v13_3, v13_1]
  have hSteps14 : Steps cSetup input 14 s0 s14 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.cons hs14 (Steps.zero s14))))))))))))))
  refine ⟨s14, hSteps14.halts (step_halt_at (by rw [pc14]; rfl)), pc14, by rw [d14, d13, d12, d11, d10, d9, d8Eq],
    ?_, by rw [k14 rOne (by decide)]; exact v13_1, ?_, v14_3, ?_⟩
  · rw [k14 rZero (by decide), k13 rZero (by decide), k12 rZero (by decide), k11 rZero (by decide),
      k10 rZero (by decide), k9 rZero (by decide), k8 rZero (by decide), k7 rZero (by decide),
      k6 rZero (by decide), k5 rZero (by decide), k4 rZero (by decide), k3 rZero (by decide)]; exact v2_0
  · rw [k14 r2 (by decide), k13 r2 (by decide), k12 r2 (by decide), k11 r2 (by decide),
      k10 r2 (by decide), k9 r2 (by decide), k8 r2 (by decide)]; exact v7_2
  · rw [k14 r4 (by decide), k13 r4 (by decide)]; exact v12_4

private theorem copyFilt_arith_bounds {n m m' workCap bits : Nat}
    (hm' : m' ≤ m) (hCap : 517 * (n + m + 1) ≤ workCap) (hBits : 517 * (n + m + 1) < 2 ^ bits) :
    128 * (n + m + 1) < 2 ^ bits ∧
    4 * (128 * (n + m + 1)) < 2 ^ bits ∧
    5 * n + rawDagInputCap n m' ≤ workCap ∧
    filtBaseV14 n m + rawDagInputCap n m' ≤ workCap ∧
    5 * n + rawDagInputCap n m' ≤ filtBaseV14 n m ∧
    0 + filtBaseV14 n m ≤ workCap ∧
    15 + 8 + 3 + (7 * rawDagInputCap n m' + 3) + (5 * filtBaseV14 n m + 3) ≤ 2600 * (n + m + 1) + 60 := by
  unfold rawDagInputCap filtBaseV14
  omega

private theorem zeroRangeCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (rDst rLen : Fin 16) :
    (zeroRangeCode (hi := hi) (hw := hw) rDst rLen).size = 7 := rfl

def copyFiltAndClearCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  let p1 := joinHalt (copyFiltSetupCode (hi := hi) (hw := hw) h5) (mul128Code r3)
    (by rw [copyFiltSetupCode_size]; decide)
  let p2 := joinHalt p1 double2R3Code
    (joinHalt_pos _ _ (by rw [copyFiltSetupCode_size]; decide) (by rw [mul128Code_size]; decide))
  let p3 := joinHalt p2 (copyRangeCode r2 r3 r4)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [copyFiltSetupCode_size]; decide) (by rw [mul128Code_size]; decide))
      (by rw [double2R3Code_size]; decide))
  joinHalt p3 (zeroRangeCode rZero r3)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [copyFiltSetupCode_size]; decide)
      (by rw [mul128Code_size]; decide)) (by rw [double2R3Code_size]; decide))
      (by rw [copyRangeCode_size]; decide))

theorem run_copyFiltAndClear {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g g' : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r)
    (hm' : g'.arcCount ≤ g.arcCount)
    (hCap : 517 * (g.vertexCount + g.arcCount + 1) ≤ workCap)
    (hBits : 517 * (g.vertexCount + g.arcCount + 1) < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hmAt : (s.data[5 * g.vertexCount + 1]?).map Fin.val = some g'.arcCount) :
    let n := g.vertexCount
    let m := g.arcCount
    let code := copyFiltAndClearCode (hi := hi) (hw := hw) h5
    ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw)) (states : List (State (layout16 bits inputCap workCap hi hw))),
      steps ≤ 2600 * (n + m + 1) + 60 ∧
      run code input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, steps⟩ ∧
      tracePeakWords input states = footprint (layout16 bits inputCap workCap hi hw) ∧
      t.pc = code.size - 1 ∧
      t.data.size = workCap ∧
      (∀ j < rawDagInputCap n g'.arcCount,
        t.data[filtBaseV14 n m + j]? = s.data[5 * n + j]?) ∧
      (∀ addr, (512 * (n + m + 1) ≤ addr) →
        addr < filtBaseV14 n m ∨ filtBaseV14 n m + rawDagInputCap n g'.arcCount ≤ addr →
        t.data[addr]? = s.data[addr]?) := by
  intro n m code
  have ⟨h128, h512, hCopySrcFit, hCopyDstFit, hCopyDisj', hZeroFit, hStepBound⟩ :=
    copyFilt_arith_bounds hm' hCap hBits
  obtain ⟨t1, hRun1, pct1, dt1Eq, v1_0, v1_1, v1_2, v1_3, v1_4⟩ :=
    run_copyFiltSetup h5 input raw hm' hBits s hmAt
  obtain ⟨t2, hRun2, pct2, dt2, vt2_3, kt2⟩ := run_mul128 input r3 t1 v1_3 h128
  obtain ⟨t3, hRun3, pct3, dt3, vt3_3, kt3⟩ := run_double2R3 input t2 vt2_3 h512
  have dt3Eq : t3.data = s.data := dt3.trans (dt2.trans dt1Eq)
  have vt3_filt : (reg t3 r3).val = filtBaseV14 n m := by rw [vt3_3]; unfold filtBaseV14; omega
  have kt3_keep : ∀ q : Fin 16, q ≠ r3 → reg t3 q = reg t1 q := fun q hq => by rw [kt3 q hq, kt2 q hq]
  obtain ⟨t4, hRun4, pct4, dt4sz, kt4, hCopyDone, hCopyFrame⟩ :=
    run_copyRange input (rSrc := r2) (rDst := r3) (rLen := r4) (by decide)
      hCopySrcFit hCopyDstFit (Or.inl hCopyDisj') t3
      (by rw [kt3_keep rZero (by decide)]; exact v1_0)
      (by rw [kt3_keep rOne (by decide)]; exact v1_1)
      (by rw [kt3_keep r2 (by decide)]; exact v1_2)
      vt3_filt
      (by rw [kt3_keep r4 (by decide)]; exact v1_4)
  obtain ⟨t5, hRun5, pct5, dt5sz, _, _, hZeroFrame⟩ :=
    run_zeroRange input (rDst := rZero) (rLen := r3) (by decide) hZeroFit t4
      (by rw [kt4 rZero (by decide) (by decide) (by decide), kt3_keep rZero (by decide)]; exact v1_0)
      (by rw [kt4 rOne (by decide) (by decide) (by decide), kt3_keep rOne (by decide)]; exact v1_1)
      (by rw [kt4 rZero (by decide) (by decide) (by decide), kt3_keep rZero (by decide)]; exact v1_0)
      (by rw [kt4 r3 (by decide) (by decide) (by decide)]; exact vt3_filt)
  have hsSetup : 0 < (copyFiltSetupCode (hi := hi) (hw := hw) h5).size := by rw [copyFiltSetupCode_size]; decide
  have hm128 : 0 < (mul128Code (hi := hi) (hw := hw) r3).size := by rw [mul128Code_size]; decide
  have hcd2 : 0 < (double2R3Code (hi := hi) (hw := hw)).size := by rw [double2R3Code_size]; decide
  have hcp : 0 < (copyRangeCode (hi := hi) (hw := hw) r2 r3 r4).size := by rw [copyRangeCode_size]; decide
  have hzr : 0 < (zeroRangeCode (hi := hi) (hw := hw) rZero r3).size := by rw [zeroRangeCode_size]; decide
  let p1 := joinHalt (copyFiltSetupCode (hi := hi) (hw := hw) h5) (mul128Code r3) hsSetup
  let p2 := joinHalt p1 double2R3Code (joinHalt_pos _ _ hsSetup hm128)
  let p3 := joinHalt p2 (copyRangeCode r2 r3 r4) (joinHalt_pos _ _ (joinHalt_pos _ _ hsSetup hm128) hcd2)
  obtain ⟨hp1, hh1, j1, _, jr1, jd1, jpc1, hjRun1, _, _⟩ :=
    run_joinHalt_end _ _ hsSetup hm128 rfl rfl hRun1 pct1 rfl rfl hRun2 pct2
  obtain ⟨hp2, hh2, j2, _, jr2, jd2, jpc2, hjRun2, _, _⟩ :=
    run_joinHalt_end p1 double2R3Code hp1 hcd2 hh1 rfl hjRun1 jpc1 jr1 jd1 hRun3 pct3
  obtain ⟨hp3, hh3, j3, _, jr3, jd3, jpc3, hjRun3, _, _⟩ :=
    run_joinHalt_end p2 (copyRangeCode r2 r3 r4) hp2 hcp hh2 rfl hjRun2 jpc2 jr2 jd2 hRun4 pct4
  obtain ⟨_, _, t, states, _, jdt, jpct, hRunTot, hTraceTot, hPeakTot⟩ :=
    run_joinHalt_end p3 (zeroRangeCode rZero r3) hp3 hzr hh3 rfl hjRun3 jpc3 jr3 jd3 hRun5 pct5
  refine ⟨15 + 8 + 3 + (7 * rawDagInputCap n g'.arcCount + 3) + (5 * filtBaseV14 n m + 3), t, states,
    hStepBound, hRunTot, hTraceTot, hPeakTot, jpct, ?_, ?_, ?_⟩
  · rw [jdt, dt5sz]
  · intro j hj
    have h0Le : 0 + filtBaseV14 n m ≤ filtBaseV14 n m + j := by
      rw [Nat.zero_add]; exact Nat.le_add_right _ _
    rw [jdt, hZeroFrame (filtBaseV14 n m + j) (Or.inr h0Le), hCopyDone j hj, dt3Eq]
  · intro addr hHi hOut
    have hHi' : addr < 0 ∨ 0 + filtBaseV14 n m ≤ addr := Or.inr (by simpa [filtBaseV14] using hHi)
    rw [jdt, hZeroFrame addr hHi', hCopyFrame addr hOut, dt3Eq]

/-! #### Stage 2b: `prepDenseInCode` -/

private def prepDenseStep1Code {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.imm rZero ⟨0, by omega⟩,
    .imm rOne ⟨1, by omega⟩,
    .loadInput r7 rZero,
    .loadInput r8 rOne,
    .add r10 r7 r8,
    .add r10 r10 rOne,
    .mov r3 r10,
    .halt]

private theorem prepDenseStep1Code_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    (prepDenseStep1Code (hi := hi) (hw := hw) h5).size = 8 := rfl

private theorem run_prepDenseStep1 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g : Digraph} {r : Fin g.vertexCount} (raw : RawDagInput input g r)
    (hBits : 517 * (g.vertexCount + g.arcCount + 1) < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw)) :
    let n := g.vertexCount
    let m := g.arcCount
    let code := prepDenseStep1Code (hi := hi) (hw := hw) h5
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 8 (Phase.initial s) = some ⟨t, 8⟩ ∧
      t.pc = 7 ∧
      t.data = s.data ∧
      (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧
      (reg t r7).val = n ∧ (reg t r10).val = n + m + 1 ∧ (reg t r3).val = n + m + 1 ∧
      reg t r5 = reg s r5 ∧ reg t r6 = reg s r6 := by
  intro n m code
  have hSz : code.size = 8 := rfl
  let s0 := Phase.initial s
  obtain ⟨wN, hwN, hwNv⟩ := word_mem_eq_of_map_val raw.hdr_n
  obtain ⟨wM, hwM, hwMv⟩ := word_mem_eq_of_map_val raw.hdr_m
  obtain ⟨s1, hs1, pc1, r1_0, k1, d1⟩ := step16_imm code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  obtain ⟨s2, hs2, pc2, r2_1, k2, d2⟩ := step16_imm code input pc1 rfl (by rw [hSz]; decide)
  have v2_0 : (reg s2 rZero).val = 0 := by rw [k2 rZero (by decide), r1_0]
  have v2_1 : (reg s2 rOne).val = 1 := by rw [r2_1]
  obtain ⟨s3, hs3, pc3, r3_7, k3, d3⟩ := step16_loadInput code input pc2 rfl (by rw [v2_0]; exact hwN) (by rw [hSz]; decide)
  have v3_7 : (reg s3 r7).val = n := by rw [r3_7, hwNv]
  have v3_1 : (reg s3 rOne).val = 1 := by rw [k3 rOne (by decide)]; exact v2_1
  obtain ⟨s4, hs4, pc4, r4_8, k4, d4⟩ := step16_loadInput code input pc3 rfl (by rw [v3_1]; exact hwM) (by rw [hSz]; decide)
  have v4_8 : (reg s4 r8).val = m := by rw [r4_8, hwMv]
  have v4_7 : (reg s4 r7).val = n := by rw [k4 r7 (by decide)]; exact v3_7
  obtain ⟨s5, hs5, pc5, r5_10, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_10 : (reg s5 r10).val = n + m := by rw [r5_10, add_no_wrap _ _ (by rw [v4_7, v4_8]; omega), v4_7, v4_8]
  have v5_1 : (reg s5 rOne).val = 1 := by rw [k5 rOne (by decide), k4 rOne (by decide)]; exact v3_1
  obtain ⟨s6, hs6, pc6, r6_10, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_10 : (reg s6 r10).val = n + m + 1 := by rw [r6_10, add_no_wrap _ _ (by rw [v5_10, v5_1]; omega), v5_10, v5_1]
  obtain ⟨s7, hs7, pc7, r7_3, k7, d7⟩ := step16_mov code input pc6 rfl (by rw [hSz]; decide)
  have hSteps : Steps code input 7 s0 s7 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
      (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.zero s7)))))))
  refine ⟨s7, hSteps.halts (step_halt_at (by rw [pc7]; rfl)), pc7, by rw [d7, d6, d5, d4, d3, d2, d1]; rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k7 rZero (by decide), k6 rZero (by decide), k5 rZero (by decide), k4 rZero (by decide), k3 rZero (by decide)]; exact v2_0
  · rw [k7 rOne (by decide), k6 rOne (by decide)]; exact v5_1
  · rw [k7 r7 (by decide), k6 r7 (by decide), k5 r7 (by decide)]; exact v4_7
  · rw [k7 r10 (by decide)]; exact v6_10
  · rw [r7_3]; exact v6_10
  · rw [k7 r5 (by decide), k6 r5 (by decide), k5 r5 (by decide), k4 r5 (by decide),
      k3 r5 (by decide), k2 r5 (by decide), k1 r5 (by decide)]; rfl
  · rw [k7 r6 (by decide), k6 r6 (by decide), k5 r6 (by decide), k4 r6 (by decide),
      k3 r6 (by decide), k2 r6 (by decide), k1 r6 (by decide)]; rfl

private def prepDenseStep2Code {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r9 r3 r3,
    .add r9 r9 r3,
    .add r11 r9 r3,
    .add r12 r10 r10,
    .add r12 r12 r12,
    .add r11 r11 r12,
    .add r12 r11 r10,
    .storeData rZero r9,
    .storeData rOne r3,
    .storeData r11 r12,
    .storeData r9 r5,
    .add r11 r9 rOne,
    .storeData r11 r6,
    .add r2 r7 r7,
    .add r2 r2 r7,
    .add r2 r2 r2,
    .add r3 r9 rOne,
    .add r3 r3 rOne,
    .add r4 r5 rOne,
    .halt]

private theorem prepDenseStep2Code_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (prepDenseStep2Code (hi := hi) (hw := hw)).size = 20 := rfl

private theorem prepDenseStep2_arith {n m Q workCap bits : Nat}
    (hQ : Q ≤ n) (hCap : 517 * (n + m + 1) ≤ workCap) (hBits : 517 * (n + m + 1) < 2 ^ bits) :
    let x := n + m + 1
    let denseInBase := 384 * x
    let gtPtr := gtPtrSlotV14 n m
    0 < workCap ∧ 1 < workCap ∧ gtPtr < workCap ∧
    denseInBase < workCap ∧ denseInBase + 1 < workCap ∧
    517 * x < 2 ^ bits ∧ 6 * n < 2 ^ bits ∧ denseInBase + 2 < 2 ^ bits ∧ Q + 1 < 2 ^ bits := by
  unfold gtPtrSlotV14; omega

private theorem run_prepDenseStep2 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {n m Q mReach : Nat} (hQ : Q ≤ n)
    (hCap : 517 * (n + m + 1) ≤ workCap) (hBits : 517 * (n + m + 1) < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1)
    (h3 : (reg s r3).val = 128 * (n + m + 1)) (h5 : (reg s r5).val = Q)
    (h6 : (reg s r6).val = mReach) (h7 : (reg s r7).val = n) (h10 : (reg s r10).val = n + m + 1) :
    let x := n + m + 1
    let denseInBase := 384 * x
    let treeBase := 128 * x
    let gtPtr := gtPtrSlotV14 n m
    let gtArena := gtArenaBaseV14 n m
    let code := prepDenseStep2Code (hi := hi) (hw := hw)
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 20 (Phase.initial s) = some ⟨t, 20⟩ ∧
      t.pc = 19 ∧
      t.data.size = workCap ∧
      (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧
      (reg t r2).val = 6 * n ∧ (reg t r3).val = denseInBase + 2 ∧ (reg t r4).val = Q + 1 ∧
      (reg t r5).val = Q ∧ (reg t r6).val = mReach ∧ (reg t r7).val = n ∧
      t.data[0]? = some ⟨denseInBase, by dsimp only [denseInBase, x]; omega⟩ ∧
      t.data[1]? = some ⟨treeBase, by dsimp only [treeBase, x]; omega⟩ ∧
      t.data[gtPtr]? = some ⟨gtArena, by dsimp only [gtArena, x]; unfold gtArenaBaseV14; omega⟩ ∧
      (t.data[denseInBase]?).map Fin.val = some Q ∧
      (t.data[denseInBase + 1]?).map Fin.val = some mReach ∧
      (∀ addr, addr ≠ 0 → addr ≠ 1 → addr ≠ gtPtr → addr ≠ denseInBase → addr ≠ denseInBase + 1 →
        t.data[addr]? = s.data[addr]?) := by
  intro x denseInBase treeBase gtPtr gtArena code
  have ⟨hb0, hb1, hbGt, hbD0, hbD1, h517, h6n, hd2, hQ1⟩ := prepDenseStep2_arith hQ hCap hBits
  have hSz : code.size = 20 := rfl
  let s0 := Phase.initial s
  have h0_3 : (reg s0 r3).val = 128 * x := h3
  have h0_10 : (reg s0 r10).val = x := h10
  have h0_0 : (reg s0 rZero).val = 0 := h0
  have h0_1 : (reg s0 rOne).val = 1 := h1
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_6 : (reg s0 r6).val = mReach := h6
  have h0_7 : (reg s0 r7).val = n := h7
  have d0sz : s0.data.size = workCap := hsz
  obtain ⟨s1, hs1, pc1, r1_9, k1, d1⟩ := step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_9 : (reg s1 r9).val = 256 * x := by rw [r1_9, add_no_wrap _ _ (by rw [h0_3]; omega), h0_3]; omega
  have v1_3 : (reg s1 r3).val = 128 * x := by rw [k1 r3 (by decide)]; exact h0_3
  obtain ⟨s2, hs2, pc2, r2_9, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_9 : (reg s2 r9).val = denseInBase := by rw [r2_9, add_no_wrap _ _ (by rw [v1_9, v1_3]; omega), v1_9, v1_3]; dsimp only [denseInBase]; omega
  have v2_3 : (reg s2 r3).val = 128 * x := by rw [k2 r3 (by decide)]; exact v1_3
  obtain ⟨s3, hs3, pc3, r3_11, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3_11 : (reg s3 r11).val = 512 * x := by rw [r3_11, add_no_wrap _ _ (by rw [v2_9, v2_3]; dsimp only [denseInBase] at v2_9 ⊢; omega), v2_9, v2_3]; dsimp only [denseInBase]; omega
  have v3_10 : (reg s3 r10).val = x := by rw [k3 r10 (by decide), k2 r10 (by decide), k1 r10 (by decide)]; exact h0_10
  obtain ⟨s4, hs4, pc4, r4_12, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4_12 : (reg s4 r12).val = 2 * x := by rw [r4_12, add_no_wrap _ _ (by rw [v3_10]; omega), v3_10]; omega
  obtain ⟨s5, hs5, pc5, r5_12, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_12 : (reg s5 r12).val = 4 * x := by rw [r5_12, add_no_wrap _ _ (by rw [v4_12]; omega), v4_12]; omega
  have v5_11 : (reg s5 r11).val = 512 * x := by rw [k5 r11 (by decide), k4 r11 (by decide)]; exact v3_11
  obtain ⟨s6, hs6, pc6, r6_11, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_11 : (reg s6 r11).val = gtPtr := by rw [r6_11, add_no_wrap _ _ (by rw [v5_11, v5_12]; omega), v5_11, v5_12]; dsimp only [gtPtr, x]; unfold gtPtrSlotV14; omega
  have v6_10 : (reg s6 r10).val = x := by rw [k6 r10 (by decide), k5 r10 (by decide), k4 r10 (by decide)]; exact v3_10
  obtain ⟨s7, hs7, pc7, r7_12, k7, d7⟩ := step16_add code input pc6 rfl (by rw [hSz]; decide)
  have v7_12 : (reg s7 r12).val = gtArena := by
    rw [r7_12, add_no_wrap _ _ (by rw [v6_11, v6_10]; dsimp only [gtPtr, x] at *; unfold gtPtrSlotV14; omega), v6_11, v6_10]
    dsimp only [gtPtr, gtArena, x]; unfold gtPtrSlotV14 gtArenaBaseV14; omega
  have d7Eq : s7.data = s.data := by rw [d7, d6, d5, d4, d3, d2, d1]; rfl
  have s7_low : ∀ q : Fin 16, q.val ≤ 7 → reg s7 q = reg s0 q := by
    intro q hq
    have hq' : q ≠ r9 ∧ q ≠ r11 ∧ q ≠ r12 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact absurd hq (by decide)
    rw [k7 q hq'.2.2, k6 q hq'.2.1, k5 q hq'.2.2, k4 q hq'.2.2, k3 q hq'.2.1, k2 q hq'.1, k1 q hq'.1]
  have v7_9 : reg s7 r9 = ⟨denseInBase, by dsimp only [denseInBase, x]; omega⟩ := by
    apply Fin.ext; rw [k7 r9 (by decide), k6 r9 (by decide), k5 r9 (by decide), k4 r9 (by decide), k3 r9 (by decide), v2_9]
  have v7_11 : (reg s7 r11).val = gtPtr := by rw [k7 r11 (by decide)]; exact v6_11
  have v7_12_w : reg s7 r12 = ⟨gtArena, by dsimp only [gtArena, x]; unfold gtArenaBaseV14; omega⟩ := Fin.ext v7_12
  have v7_3_w : reg s7 r3 = ⟨treeBase, by dsimp only [treeBase, x]; omega⟩ := Fin.ext (by rw [s7_low r3 (by decide)]; exact h0_3)
  have b7_0 : (reg s7 rZero).val < s7.data.size := by rw [d7Eq, hsz, s7_low rZero (by decide), h0_0]; exact hb0
  obtain ⟨s8, hs8, pc8, kr8, d8⟩ := step16_storeData code input pc7 rfl (by rw [hSz]; decide) b7_0
  have b8_1 : (reg s8 rOne).val < s8.data.size := by rw [d8, Array.size_set, d7Eq, hsz, reg_of_regs_eq kr8 rOne, s7_low rOne (by decide), h0_1]; exact hb1
  obtain ⟨s9, hs9, pc9, kr9, d9⟩ := step16_storeData code input pc8 rfl (by rw [hSz]; decide) b8_1
  have b9_11 : (reg s9 r11).val < s9.data.size := by rw [d9, Array.size_set, d8, Array.size_set, d7Eq, hsz, reg_of_regs_eq kr9 r11, reg_of_regs_eq kr8 r11, v7_11]; exact hbGt
  obtain ⟨s10, hs10, pc10, kr10, d10⟩ := step16_storeData code input pc9 rfl (by rw [hSz]; decide) b9_11
  have b10_9 : (reg s10 r9).val < s10.data.size := by rw [d10, Array.size_set, d9, Array.size_set, d8, Array.size_set, d7Eq, hsz, reg_of_regs_eq kr10 r9, reg_of_regs_eq kr9 r9, reg_of_regs_eq kr8 r9, v7_9]; exact hbD0
  obtain ⟨s11, hs11, pc11, kr11, d11⟩ := step16_storeData code input pc10 rfl (by rw [hSz]; decide) b10_9
  have s11_eq : s11.regs = s7.regs := by rw [kr11, kr10, kr9, kr8]
  have v11_9v : (reg s11 r9).val = denseInBase := by rw [reg_of_regs_eq s11_eq r9, v7_9]
  have v11_1v : (reg s11 rOne).val = 1 := by rw [reg_of_regs_eq s11_eq rOne, s7_low rOne (by decide), h0_1]
  obtain ⟨s12, hs12, pc12, r12_11, k12, d12⟩ := step16_add code input pc11 rfl (by rw [hSz]; decide)
  have v12_11v : (reg s12 r11).val = denseInBase + 1 := by rw [r12_11, add_no_wrap _ _ (by rw [v11_9v, v11_1v]; dsimp only [denseInBase, x] at *; omega), v11_9v, v11_1v]
  have b12_11 : (reg s12 r11).val < s12.data.size := by rw [d12, d11, Array.size_set, d10, Array.size_set, d9, Array.size_set, d8, Array.size_set, d7Eq, hsz, v12_11v]; exact hbD1
  obtain ⟨s13, hs13, pc13, kr13, d13⟩ := step16_storeData code input pc12 rfl (by rw [hSz]; decide) b12_11
  have s13_eq : ∀ q : Fin 16, q ≠ r11 → reg s13 q = reg s7 q := fun q hq => by
    rw [reg_of_regs_eq kr13 q, k12 q hq, reg_of_regs_eq s11_eq q]
  have v13_7 : (reg s13 r7).val = n := by rw [s13_eq r7 (by decide), s7_low r7 (by decide)]; exact h0_7
  obtain ⟨s14, hs14, pc14, r14_2, k14, d14⟩ := step16_add code input pc13 rfl (by rw [hSz]; decide)
  have v14_2 : (reg s14 r2).val = 2 * n := by rw [r14_2, add_no_wrap _ _ (by rw [v13_7]; omega), v13_7]; omega
  have v14_7 : (reg s14 r7).val = n := by rw [k14 r7 (by decide)]; exact v13_7
  obtain ⟨s15, hs15, pc15, r15_2, k15, d15⟩ := step16_add code input pc14 rfl (by rw [hSz]; decide)
  have v15_2 : (reg s15 r2).val = 3 * n := by rw [r15_2, add_no_wrap _ _ (by rw [v14_2, v14_7]; omega), v14_2, v14_7]; omega
  obtain ⟨s16, hs16, pc16, r16_2, k16, d16⟩ := step16_add code input pc15 rfl (by rw [hSz]; decide)
  have v16_2 : (reg s16 r2).val = 6 * n := by rw [r16_2, add_no_wrap _ _ (by rw [v15_2]; omega), v15_2]; omega
  have v16_9 : (reg s16 r9).val = denseInBase := by
    rw [k16 r9 (by decide), k15 r9 (by decide), k14 r9 (by decide), s13_eq r9 (by decide), v7_9]
  have v16_1 : (reg s16 rOne).val = 1 := by
    rw [k16 rOne (by decide), k15 rOne (by decide), k14 rOne (by decide), s13_eq rOne (by decide), s7_low rOne (by decide), h0_1]
  obtain ⟨s17, hs17, pc17, r17_3, k17, d17⟩ := step16_add code input pc16 rfl (by rw [hSz]; decide)
  have v17_3 : (reg s17 r3).val = denseInBase + 1 := by
    rw [r17_3, add_no_wrap _ _ (by rw [v16_9, v16_1]; dsimp only [denseInBase, x] at *; omega), v16_9, v16_1]
  have v17_1 : (reg s17 rOne).val = 1 := by rw [k17 rOne (by decide)]; exact v16_1
  obtain ⟨s18, hs18, pc18, r18_3, k18, d18⟩ := step16_add code input pc17 rfl (by rw [hSz]; decide)
  have v18_3 : (reg s18 r3).val = denseInBase + 2 := by
    rw [r18_3, add_no_wrap _ _ (by rw [v17_3, v17_1]; dsimp only [denseInBase, x] at *; omega), v17_3, v17_1]
  have v18_5 : (reg s18 r5).val = Q := by
    rw [k18 r5 (by decide), k17 r5 (by decide), k16 r5 (by decide), k15 r5 (by decide), k14 r5 (by decide),
      s13_eq r5 (by decide), s7_low r5 (by decide)]; exact h0_5
  have v18_1 : (reg s18 rOne).val = 1 := by rw [k18 rOne (by decide)]; exact v17_1
  obtain ⟨s19, hs19, pc19, r19_4, k19, d19⟩ := step16_add code input pc18 rfl (by rw [hSz]; decide)
  have v19_4 : (reg s19 r4).val = Q + 1 := by rw [r19_4, add_no_wrap _ _ (by rw [v18_5, v18_1]; omega), v18_5, v18_1]
  have hSteps : Steps code input 19 s0 s19 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.cons hs14 (Steps.cons hs15
          (Steps.cons hs16 (Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19 (Steps.zero s19)))))))))))))))))))
  have s19_data_eq : s19.data = s13.data := by rw [d19, d18, d17, d16, d15, d14]
  have hAt : ∀ a, s13.data[a]? =
      if a = denseInBase + 1 then some (reg s7 r6) else
      if a = denseInBase then some (reg s7 r5) else
      if a = gtPtr then some ⟨gtArena, by dsimp only [gtArena, x]; unfold gtArenaBaseV14; omega⟩ else
      if a = 1 then some ⟨treeBase, by dsimp only [treeBase, x]; omega⟩ else
      if a = 0 then some ⟨denseInBase, by dsimp only [denseInBase, x]; omega⟩ else s.data[a]? := by
    intro a
    rw [d13, mem_set_getElem?, d12, d11, mem_set_getElem?, d10, mem_set_getElem?, d9, mem_set_getElem?, d8, mem_set_getElem?, d7Eq]
    have r12_6 : reg s12 r6 = reg s7 r6 := by rw [k12 r6 (by decide), reg_of_regs_eq s11_eq r6]
    have r10_5 : reg s10 r5 = reg s7 r5 := by rw [reg_of_regs_eq kr10 r5, reg_of_regs_eq kr9 r5, reg_of_regs_eq kr8 r5]
    have r9_12 : reg s9 r12 = ⟨gtArena, by dsimp only [gtArena, x]; unfold gtArenaBaseV14; omega⟩ := by
      rw [reg_of_regs_eq kr9 r12, reg_of_regs_eq kr8 r12, v7_12_w]
    have r8_3 : reg s8 r3 = ⟨treeBase, by dsimp only [treeBase, x]; omega⟩ := by rw [reg_of_regs_eq kr8 r3, v7_3_w]
    have h0a : (reg s7 rZero).val = 0 := by rw [s7_low rZero (by decide), h0_0]
    have h1a : (reg s8 rOne).val = 1 := by rw [reg_of_regs_eq kr8 rOne, s7_low rOne (by decide), h0_1]
    have h11a : (reg s9 r11).val = gtPtr := by rw [reg_of_regs_eq kr9 r11, reg_of_regs_eq kr8 r11, v7_11]
    have h9a : (reg s10 r9).val = denseInBase := by rw [reg_of_regs_eq kr10 r9, reg_of_regs_eq kr9 r9, reg_of_regs_eq kr8 r9, v7_9]
    have h9v : reg s7 r9 = ⟨denseInBase, by dsimp only [denseInBase, x]; omega⟩ := v7_9
    rw [v12_11v, r12_6, h9a, r10_5, h11a, r9_12, h1a, r8_3, h0a, h9v]
  have s19_keep : ∀ q : Fin 16, q = rZero ∨ q = rOne ∨ q = r5 ∨ q = r6 ∨ q = r7 → reg s19 q = reg s0 q := by
    intro q hq
    have n4 : q ≠ r4 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    have n3 : q ≠ r3 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    have n2 : q ≠ r2 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    have n11 : q ≠ r11 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    have h7le : q.val ≤ 7 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [k19 q n4, k18 q n3, k17 q n3, k16 q n2, k15 q n2, k14 q n2, s13_eq q n11, s7_low q h7le]
  have hDisj01 : denseInBase ≠ 0 ∧ denseInBase ≠ 1 ∧ gtPtr ≠ 0 ∧ gtPtr ≠ 1 ∧ gtPtr ≠ denseInBase ∧ gtPtr ≠ denseInBase + 1 := by
    unfold denseInBase gtPtr gtPtrSlotV14 x; omega
  refine ⟨s19, hSteps.halts (step_halt_at (by rw [pc19]; rfl)), pc19, ?_,
    by rw [s19_keep rZero (Or.inl rfl), h0_0],
    by rw [s19_keep rOne (Or.inr (Or.inl rfl)), h0_1],
    by rw [k19 r2 (by decide), k18 r2 (by decide), k17 r2 (by decide)]; exact v16_2,
    by rw [k19 r3 (by decide)]; exact v18_3, v19_4,
    by rw [s19_keep r5 (Or.inr (Or.inr (Or.inl rfl))), h0_5],
    by rw [s19_keep r6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h0_6],
    by rw [s19_keep r7 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h0_7],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s19_data_eq, d13, Array.size_set, d12, d11, Array.size_set, d10, Array.size_set,
      d9, Array.size_set, d8, Array.size_set, d7Eq, hsz]
  · rw [s19_data_eq, hAt 0, ite_eq_right (by unfold denseInBase x; omega), ite_eq_right (by unfold denseInBase x; omega),
      ite_eq_right hDisj01.2.2.1.symm, ite_eq_right (by decide), ite_eq_left rfl]
  · rw [s19_data_eq, hAt 1, ite_eq_right (by unfold denseInBase x; omega), ite_eq_right (by unfold denseInBase x; omega),
      ite_eq_right hDisj01.2.2.2.1.symm, ite_eq_left rfl]
  · rw [s19_data_eq, hAt gtPtr, ite_eq_right hDisj01.2.2.2.2.2, ite_eq_right hDisj01.2.2.2.2.1, ite_eq_left rfl]
  · rw [s19_data_eq, hAt denseInBase, ite_eq_right (by omega), ite_eq_left rfl, Option.map_some,
      s7_low r5 (by decide), h0_5]
  · rw [s19_data_eq, hAt (denseInBase + 1), ite_eq_left rfl, Option.map_some, s7_low r6 (by decide), h0_6]
  · intro addr h0' h1' hgt' hd0' hd1'
    rw [s19_data_eq, hAt addr, ite_eq_right hd1', ite_eq_right hd0', ite_eq_right hgt', ite_eq_right h1', ite_eq_right h0']

private def prepDenseStep3Code {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r2 r7 r7,
    .add r2 r2 r2,
    .add r2 r2 r7,
    .add r2 r2 r7,
    .add r2 r2 r7,
    .add r2 r2 rOne,
    .add r3 r3 r4,
    .mov r4 r6,
    .halt]

private theorem prepDenseStep3Code_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (prepDenseStep3Code (hi := hi) (hw := hw)).size = 9 := rfl

private theorem run_prepDenseStep3 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {n m Q mReach : Nat}
    (hBits : 517 * (n + m + 1) < 2 ^ bits) (_hmLe : mReach ≤ m) (hQ : Q ≤ n)
    (s : State (layout16 bits inputCap workCap hi hw))
    (h1 : (reg s rOne).val = 1)
    (h3 : (reg s r3).val = 384 * (n + m + 1) + 2)
    (h4 : (reg s r4).val = Q + 1) (h6 : (reg s r6).val = mReach) (h7 : (reg s r7).val = n) :
    let code := prepDenseStep3Code (hi := hi) (hw := hw)
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 9 (Phase.initial s) = some ⟨t, 9⟩ ∧
      t.pc = 8 ∧ t.data = s.data ∧
      (reg t r2).val = 7 * n + 1 ∧
      (reg t r3).val = 384 * (n + m + 1) + 3 + Q ∧
      (reg t r4).val = mReach ∧
      (∀ q : Fin 16, q ≠ r2 → q ≠ r3 → q ≠ r4 → reg t q = reg s q) := by
  intro code
  have h2nLt : n + n < 2 ^ bits := by omega
  have h4nLt : 2 * n + 2 * n < 2 ^ bits := by omega
  have h5nLt : 4 * n + n < 2 ^ bits := by omega
  have h6nLt : 5 * n + n < 2 ^ bits := by omega
  have h7nLt : 6 * n + n < 2 ^ bits := by omega
  have h7n1Lt : 7 * n + 1 < 2 ^ bits := by omega
  have hd3Lt : 384 * (n + m + 1) + 2 + (Q + 1) < 2 ^ bits := by omega
  have hSz : code.size = 9 := rfl
  let s0 := Phase.initial s
  have h0_1 : (reg s0 rOne).val = 1 := h1
  have h0_3 : (reg s0 r3).val = 384 * (n + m + 1) + 2 := h3
  have h0_4 : (reg s0 r4).val = Q + 1 := h4
  have h0_6 : (reg s0 r6).val = mReach := h6
  have h0_7 : (reg s0 r7).val = n := h7
  obtain ⟨s1, hs1, pc1, r1_2, k1, d1⟩ := step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_2 : (reg s1 r2).val = 2 * n := by rw [r1_2, add_no_wrap _ _ (by rw [h0_7]; exact h2nLt), h0_7]; omega
  have v1_7 : (reg s1 r7).val = n := by rw [k1 r7 (by decide)]; exact h0_7
  obtain ⟨s2, hs2, pc2, r2_2, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_2 : (reg s2 r2).val = 4 * n := by rw [r2_2, add_no_wrap _ _ (by rw [v1_2]; exact h4nLt), v1_2]; omega
  have v2_7 : (reg s2 r7).val = n := by rw [k2 r7 (by decide)]; exact v1_7
  obtain ⟨s3, hs3, pc3, r3_2, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3_2 : (reg s3 r2).val = 5 * n := by rw [r3_2, add_no_wrap _ _ (by rw [v2_2, v2_7]; exact h5nLt), v2_2, v2_7]; omega
  have v3_7 : (reg s3 r7).val = n := by rw [k3 r7 (by decide)]; exact v2_7
  obtain ⟨s4, hs4, pc4, r4_2, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4_2 : (reg s4 r2).val = 6 * n := by rw [r4_2, add_no_wrap _ _ (by rw [v3_2, v3_7]; exact h6nLt), v3_2, v3_7]; omega
  have v4_7 : (reg s4 r7).val = n := by rw [k4 r7 (by decide)]; exact v3_7
  obtain ⟨s5, hs5, pc5, r5_2, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_2 : (reg s5 r2).val = 7 * n := by rw [r5_2, add_no_wrap _ _ (by rw [v4_2, v4_7]; exact h7nLt), v4_2, v4_7]; omega
  have v5_1 : (reg s5 rOne).val = 1 := by
    rw [k5 rOne (by decide), k4 rOne (by decide), k3 rOne (by decide), k2 rOne (by decide), k1 rOne (by decide)]; exact h0_1
  obtain ⟨s6, hs6, pc6, r6_2, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_2 : (reg s6 r2).val = 7 * n + 1 := by rw [r6_2, add_no_wrap _ _ (by rw [v5_2, v5_1]; exact h7n1Lt), v5_2, v5_1]
  have s6_keep : ∀ q : Fin 16, q ≠ r2 → reg s6 q = reg s0 q := fun q hq => by
    rw [k6 q hq, k5 q hq, k4 q hq, k3 q hq, k2 q hq, k1 q hq]
  have v6_3 : (reg s6 r3).val = 384 * (n + m + 1) + 2 := by rw [s6_keep r3 (by decide)]; exact h0_3
  have v6_4 : (reg s6 r4).val = Q + 1 := by rw [s6_keep r4 (by decide)]; exact h0_4
  obtain ⟨s7, hs7, pc7, r7_3, k7, d7⟩ := step16_add code input pc6 rfl (by rw [hSz]; decide)
  have v7_3 : (reg s7 r3).val = 384 * (n + m + 1) + 3 + Q := by
    rw [r7_3, add_no_wrap _ _ (by rw [v6_3, v6_4]; exact hd3Lt), v6_3, v6_4]; omega
  have v7_6 : reg s7 r6 = reg s0 r6 := by rw [k7 r6 (by decide), s6_keep r6 (by decide)]
  obtain ⟨s8, hs8, pc8, r8_4, k8, d8⟩ := step16_mov code input pc7 rfl (by rw [hSz]; decide)
  have hSteps : Steps code input 8 s0 s8 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
      (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.zero s8))))))))
  refine ⟨s8, hSteps.halts (step_halt_at (by rw [pc8]; rfl)), pc8,
    by rw [d8, d7, d6, d5, d4, d3, d2, d1]; rfl,
    by rw [k8 r2 (by decide), k7 r2 (by decide)]; exact v6_2,
    by rw [k8 r3 (by decide)]; exact v7_3,
    by rw [r8_4, v7_6]; exact h0_6, fun q n2 n3 n4 => ?_⟩
  rw [k8 q n4, k7 q n3, s6_keep q n2]; rfl

def prepDenseInCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  let p1 := joinHalt (prepDenseStep1Code (hi := hi) (hw := hw) h5) (mul128Code r3)
    (by rw [prepDenseStep1Code_size]; decide)
  let p2 := joinHalt p1 prepDenseStep2Code
    (joinHalt_pos _ _ (by rw [prepDenseStep1Code_size]; decide) (by rw [mul128Code_size]; decide))
  let p3 := joinHalt p2 (copyRangeCode r2 r3 r4)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [prepDenseStep1Code_size]; decide) (by rw [mul128Code_size]; decide))
      (by rw [prepDenseStep2Code_size]; decide))
  let p4 := joinHalt p3 prepDenseStep3Code
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [prepDenseStep1Code_size]; decide)
      (by rw [mul128Code_size]; decide)) (by rw [prepDenseStep2Code_size]; decide))
      (by rw [copyRangeCode_size]; decide))
  joinHalt p4 (copyRangeCode r2 r3 r4)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [prepDenseStep1Code_size]; decide)
      (by rw [mul128Code_size]; decide)) (by rw [prepDenseStep2Code_size]; decide))
      (by rw [copyRangeCode_size]; decide)) (by rw [prepDenseStep3Code_size]; decide))

private theorem prepDense_arith {n m Q mReach workCap bits : Nat}
    (hQ : Q ≤ n) (hm : mReach ≤ m)
    (hCap : 517 * (n + m + 1) ≤ workCap) (hBits : 517 * (n + m + 1) < 2 ^ bits) :
    let denseInBase := prefixDenseInBase (prefixCapV14 n m)
    denseInBase = 384 * (n + m + 1) ∧
    128 * (n + m + 1) < 2 ^ bits ∧
    6 * n + (Q + 1) ≤ workCap ∧
    denseInBase + 2 + (Q + 1) ≤ workCap ∧
    (6 * n + (Q + 1) ≤ denseInBase + 2 ∨ denseInBase + 2 + (Q + 1) ≤ 6 * n) ∧
    7 * n + 1 + mReach ≤ workCap ∧
    denseInBase + 3 + Q + mReach ≤ workCap ∧
    (7 * n + 1 + mReach ≤ denseInBase + 3 + Q ∨ denseInBase + 3 + Q + mReach ≤ 7 * n + 1) ∧
    8 + 8 + 20 + (7 * (Q + 1) + 3) + 9 + (7 * mReach + 3) ≤ 14 * (n + m + 1) + 60 := by
  have hEq : prefixDenseInBase (prefixCapV14 n m) = 384 * (n + m + 1) := prefixDenseInBase_prefixCap n m
  rw [hEq]
  refine ⟨rfl, ?_, ?_, ?_, Or.inl ?_, ?_, ?_, Or.inl ?_, ?_⟩ <;> omega

private theorem prepDense_src_arith {n m Q mReach : Nat}
    (hn : 0 < n) (hQ : Q ≤ n) (hm : mReach ≤ m) :
    (∀ i ≤ Q, 6 * n + i ≠ 0 ∧ 6 * n + i ≠ 1 ∧ 6 * n + i ≠ gtPtrSlotV14 n m ∧
      6 * n + i ≠ 384 * (n + m + 1) ∧ 6 * n + i ≠ 384 * (n + m + 1) + 1) ∧
    (∀ k < mReach, 7 * n + 1 + k < 384 * (n + m + 1) + 2 ∧
      7 * n + 1 + k ≠ 0 ∧ 7 * n + 1 + k ≠ 1 ∧ 7 * n + 1 + k ≠ gtPtrSlotV14 n m ∧
      7 * n + 1 + k ≠ 384 * (n + m + 1) ∧ 7 * n + 1 + k ≠ 384 * (n + m + 1) + 1) := by
  unfold gtPtrSlotV14
  refine ⟨fun i hiQ => ?_, fun k hk => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem run_prepDenseIn {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5 : 5 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g : Digraph} {r : Fin g.vertexCount} (raw : RawDagInput input g r)
    {Q mReach : Nat} {inStart inSrc : Nat → Nat}
    (hQ : Q ≤ g.vertexCount) (hm : mReach ≤ g.arcCount)
    (hCap : 517 * (g.vertexCount + g.arcCount + 1) ≤ workCap)
    (hBits : 517 * (g.vertexCount + g.arcCount + 1) < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (hr5 : (reg s r5).val = Q) (hr6 : (reg s r6).val = mReach)
    (hInStart : ∀ i ≤ Q, (s.data[6 * g.vertexCount + i]?).map Fin.val = some (inStart i))
    (hInSrc : ∀ k < mReach, (s.data[7 * g.vertexCount + 1 + k]?).map Fin.val = some (inSrc k)) :
    let n := g.vertexCount
    let m := g.arcCount
    let cap := prefixCapV14 n m
    let denseInBase := prefixDenseInBase cap
    let code := prepDenseInCode (hi := hi) (hw := hw) h5
    ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw)) (states : List (State (layout16 bits inputCap workCap hi hw))),
      steps ≤ 14 * (n + m + 1) + 60 ∧
      run code input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, steps⟩ ∧
      tracePeakWords input states = footprint (layout16 bits inputCap workCap hi hw) ∧
      t.pc = code.size - 1 ∧
      t.data.size = workCap ∧
      t.data[0]? = some ⟨denseInBase, by dsimp only [denseInBase, cap]; rw [prefixDenseInBase_prefixCap]; omega⟩ ∧
      t.data[1]? = some ⟨prefixTreeBase cap, by dsimp only [cap]; rw [prefixTreeBase_prefixCap]; omega⟩ ∧
      t.data[gtPtrSlotV14 n m]? = some ⟨gtArenaBaseV14 n m, by unfold gtArenaBaseV14; omega⟩ ∧
      (t.data[denseInBase]?).map Fin.val = some Q ∧
      (t.data[denseInBase + 1]?).map Fin.val = some mReach ∧
      (∀ i ≤ Q, (t.data[denseInBase + 2 + i]?).map Fin.val = some (inStart i)) ∧
      (∀ k < mReach, (t.data[denseInBase + 3 + Q + k]?).map Fin.val = some (inSrc k)) ∧
      (∀ addr, addr ≠ 0 → addr ≠ 1 → addr ≠ gtPtrSlotV14 n m →
        (addr < denseInBase ∨ denseInBase + 3 + Q + mReach ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro n m cap denseInBase code
  obtain ⟨hDInEq, h128, hFit1S, hFit1D, hDisj1, hFit2S, hFit2D, hDisj2, hStBnd⟩ :=
    prepDense_arith hQ hm hCap hBits
  obtain ⟨t1, hRun1, pct1, dt1, v1_0, v1_1, v1_7, v1_10, v1_3, r1_5, r1_6⟩ :=
    run_prepDenseStep1 h5 input raw hBits s
  obtain ⟨t2, hRun2, pct2, dt2, vt2_3, kt2⟩ := run_mul128 input r3 t1 v1_3 h128
  have dt2Eq : t2.data = s.data := dt2.trans dt1
  obtain ⟨t3, hRun3, pct3, dt3sz, v3_0, v3_1, v3_2, v3_3, v3_4, v3_5, v3_6, v3_7,
      h3_0, h3_1, h3_gt, h3_d0, h3_d1, h3_fr⟩ :=
    run_prepDenseStep2 input hQ hCap hBits (mReach := mReach) t2 (by rw [dt2Eq, hsz])
      (by rw [kt2 rZero (by decide)]; exact v1_0)
      (by rw [kt2 rOne (by decide)]; exact v1_1)
      vt2_3
      (by rw [kt2 r5 (by decide), r1_5]; exact hr5)
      (by rw [kt2 r6 (by decide), r1_6]; exact hr6)
      (by rw [kt2 r7 (by decide)]; exact v1_7)
      (by rw [kt2 r10 (by decide)]; exact v1_10)
  have hFit1D' : 384 * (n + m + 1) + 2 + (Q + 1) ≤ workCap := by
    rw [hDInEq] at hFit1D; exact hFit1D
  have hDisj1' : 6 * n + (Q + 1) ≤ 384 * (n + m + 1) + 2 ∨
      384 * (n + m + 1) + 2 + (Q + 1) ≤ 6 * n := by
    rw [hDInEq] at hDisj1; exact hDisj1
  have hFit2D' : 384 * (n + m + 1) + 3 + Q + mReach ≤ workCap := by
    rw [hDInEq] at hFit2D; exact hFit2D
  have hDisj2' : 7 * n + 1 + mReach ≤ 384 * (n + m + 1) + 3 + Q ∨
      384 * (n + m + 1) + 3 + Q + mReach ≤ 7 * n + 1 := by
    rw [hDInEq] at hDisj2; exact hDisj2
  obtain ⟨t4, hRun4, pct4, dt4sz, kt4, hC1, hF1⟩ :=
    run_copyRange input (rSrc := r2) (rDst := r3) (rLen := r4) (by decide)
      hFit1S hFit1D' hDisj1' t3 v3_0 v3_1 v3_2 v3_3 v3_4
  obtain ⟨t5, hRun5, pct5, dt5, v5_2, v5_3, v5_4, kt5⟩ :=
    run_prepDenseStep3 input hBits hm hQ t4
      (by rw [kt4 rOne (by decide) (by decide) (by decide)]; exact v3_1)
      (by rw [kt4 r3 (by decide) (by decide) (by decide)]; exact v3_3)
      (by rw [kt4 r4 (by decide) (by decide) (by decide)]; exact v3_4)
      (by rw [kt4 r6 (by decide) (by decide) (by decide)]; exact v3_6)
      (by rw [kt4 r7 (by decide) (by decide) (by decide)]; exact v3_7)
  have kt5_01 : (reg t5 rZero).val = 0 ∧ (reg t5 rOne).val = 1 :=
    ⟨by rw [kt5 rZero (by decide) (by decide) (by decide), kt4 rZero (by decide) (by decide) (by decide)]; exact v3_0,
     by rw [kt5 rOne (by decide) (by decide) (by decide), kt4 rOne (by decide) (by decide) (by decide)]; exact v3_1⟩
  obtain ⟨t6, hRun6, pct6, dt6sz, _, hC2, hF2⟩ :=
    run_copyRange input (rSrc := r2) (rDst := r3) (rLen := r4) (by decide)
      hFit2S hFit2D' hDisj2' t5 kt5_01.1 kt5_01.2 v5_2 v5_3 v5_4
  have hs1 : 0 < (prepDenseStep1Code (hi := hi) (hw := hw) h5).size := by rw [prepDenseStep1Code_size]; decide
  have hs2 : 0 < (mul128Code (hi := hi) (hw := hw) r3).size := by rw [mul128Code_size]; decide
  have hs3 : 0 < (prepDenseStep2Code (hi := hi) (hw := hw)).size := by rw [prepDenseStep2Code_size]; decide
  have hs4 : 0 < (copyRangeCode (hi := hi) (hw := hw) r2 r3 r4).size := by rw [copyRangeCode_size]; decide
  have hs5 : 0 < (prepDenseStep3Code (hi := hi) (hw := hw)).size := by rw [prepDenseStep3Code_size]; decide
  let p1 := joinHalt (prepDenseStep1Code (hi := hi) (hw := hw) h5) (mul128Code r3) hs1
  let p2 := joinHalt p1 prepDenseStep2Code (joinHalt_pos _ _ hs1 hs2)
  let p3 := joinHalt p2 (copyRangeCode r2 r3 r4) (joinHalt_pos _ _ (joinHalt_pos _ _ hs1 hs2) hs3)
  let p4 := joinHalt p3 prepDenseStep3Code (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hs1 hs2) hs3) hs4)
  obtain ⟨hp1, hh1, j1, _, jr1, jd1, jpc1, hjRun1, _, _⟩ :=
    run_joinHalt_end _ _ hs1 hs2 rfl rfl hRun1 pct1 rfl rfl hRun2 pct2
  obtain ⟨hp2, hh2, j2, _, jr2, jd2, jpc2, hjRun2, _, _⟩ :=
    run_joinHalt_end p1 _ hp1 hs3 hh1 rfl hjRun1 jpc1 jr1 jd1 hRun3 pct3
  obtain ⟨hp3, hh3, j3, _, jr3, jd3, jpc3, hjRun3, _, _⟩ :=
    run_joinHalt_end p2 _ hp2 hs4 hh2 rfl hjRun2 jpc2 jr2 jd2 hRun4 pct4
  obtain ⟨hp4, hh4, j4, _, jr4, jd4, jpc4, hjRun4, _, _⟩ :=
    run_joinHalt_end p3 _ hp3 hs5 hh3 rfl hjRun3 jpc3 jr3 jd3 hRun5 pct5
  obtain ⟨_, _, t, states, _, jdt, jpct, hRunTot, hTraceTot, hPeakTot⟩ :=
    run_joinHalt_end p4 (copyRangeCode r2 r3 r4) hp4 hs4 hh4 rfl hjRun4 jpc4 jr4 jd4 hRun6 pct6
  have hd_gt : 384 * (n + m + 1) + 3 + Q + mReach ≤ gtPtrSlotV14 n m := by
    unfold gtPtrSlotV14; omega
  refine ⟨8 + 8 + 20 + (7 * (Q + 1) + 3) + 9 + (7 * mReach + 3), t, states,
    hStBnd, hRunTot, hTraceTot, hPeakTot, jpct, by rw [jdt, dt6sz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply word_of_map_val_eq
    rw [jdt, hF2 0 (Or.inl (by omega)), dt5, hF1 0 (Or.inl (by omega)), h3_0]
    dsimp only [denseInBase, cap]; rw [hDInEq]; rfl
  · apply word_of_map_val_eq
    rw [jdt, hF2 1 (Or.inl (by omega)), dt5, hF1 1 (Or.inl (by omega)), h3_1]
    dsimp only [cap]; rw [prefixTreeBase_prefixCap]; rfl
  · apply word_of_map_val_eq
    rw [jdt, hF2 (gtPtrSlotV14 n m) (Or.inr hd_gt), dt5,
      hF1 (gtPtrSlotV14 n m) (Or.inr (by unfold gtPtrSlotV14; omega)), h3_gt]
    rfl
  · dsimp only [denseInBase, cap] at *; rw [hDInEq]
    rw [jdt, hF2 (384 * (n + m + 1)) (Or.inl (by omega)), dt5,
      hF1 (384 * (n + m + 1)) (Or.inl (by omega)), h3_d0]
  · dsimp only [denseInBase, cap] at *; rw [hDInEq]
    rw [jdt, hF2 (384 * (n + m + 1) + 1) (Or.inl (by omega)), dt5,
      hF1 (384 * (n + m + 1) + 1) (Or.inl (by omega)), h3_d1]
  · intro i hiQ
    have ⟨hS6, _⟩ := prepDense_src_arith (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hQ hm
    obtain ⟨sa0, sa1, saGt, saD0, saD1⟩ := hS6 i hiQ
    dsimp only [denseInBase, cap] at *; rw [hDInEq]
    have hD : 384 * (n + m + 1) + 2 + i < 384 * (n + m + 1) + 3 + Q := by omega
    rw [jdt, hF2 (384 * (n + m + 1) + 2 + i) (Or.inl hD), dt5,
      show 384 * (n + m + 1) + 2 + i = (384 * (n + m + 1) + 2) + i by omega, hC1 i (by omega)]
    have hSrcEq : t3.data[6 * n + i]? = s.data[6 * n + i]? :=
      (h3_fr (6 * n + i) sa0 sa1 saGt saD0 saD1).trans (by rw [dt2Eq])
    rw [hSrcEq]; exact hInStart i hiQ
  · intro k hk
    have ⟨_, hS7⟩ := prepDense_src_arith (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hQ hm
    obtain ⟨sbLt, sb0, sb1, sbGt, sbD0, sbD1⟩ := hS7 k hk
    dsimp only [denseInBase, cap] at *; rw [hDInEq]
    rw [jdt, show 384 * (n + m + 1) + 3 + Q + k = (384 * (n + m + 1) + 3 + Q) + k by omega,
      hC2 k hk, dt5, hF1 (7 * n + 1 + k) (Or.inl sbLt)]
    have hSrc7 : t3.data[7 * n + 1 + k]? = s.data[7 * n + 1 + k]? :=
      (h3_fr (7 * n + 1 + k) sb0 sb1 sbGt sbD0 sbD1).trans (by rw [dt2Eq])
    rw [hSrc7]; exact hInSrc k hk
  · intro addr h0' h1' hgt' hOut
    have hOut1 : addr < 384 * (n + m + 1) + 2 ∨ 384 * (n + m + 1) + 2 + (Q + 1) ≤ addr := by
      dsimp only [denseInBase, cap] at hOut; rw [hDInEq] at hOut
      rcases hOut with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hOut2 : addr < 384 * (n + m + 1) + 3 + Q ∨ 384 * (n + m + 1) + 3 + Q + mReach ≤ addr := by
      dsimp only [denseInBase, cap] at hOut; rw [hDInEq] at hOut
      rcases hOut with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hOut3a : addr ≠ 384 * (n + m + 1) := by
      dsimp only [denseInBase, cap] at hOut; rw [hDInEq] at hOut; rcases hOut with h | h <;> omega
    have hOut3b : addr ≠ 384 * (n + m + 1) + 1 := by
      dsimp only [denseInBase, cap] at hOut; rw [hDInEq] at hOut; rcases hOut with h | h <;> omega
    rw [jdt, hF2 addr hOut2, dt5, hF1 addr hOut1, h3_fr addr h0' h1' hgt' hOut3a hOut3b, dt2Eq]

/-! ### Stage 6a: `packFixedHeaderCode` -/

private def packHdrBaseCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.loadInput r10 rZero,
    .loadInput r11 rOne,
    .add r10 r10 r11,
    .add r10 r10 rOne,
    .add r11 r10 r10,
    .add r11 r11 r11,
    .add r13 r11 r10,
    .add r12 r13 r13,
    .add r12 r12 r12,
    .add r12 r12 r13,
    .add r13 r12 r12,
    .add r12 r13 r12,
    .add r12 r12 r12,
    .add r13 r12 r12,
    .add r12 r13 r13,
    .add r12 r12 r12,
    .add r9 r12 r13,
    .storeData r9 rN,
    .add r12 r9 rOne,
    .storeData r12 rRoot,
    .add r12 r12 rOne,
    .storeData r12 r5,
    .add r10 rN rN,
    .add r10 r10 rN,
    .imm r12 ⟨24, h24⟩,
    .add r11 r9 r12,
    .mov r12 rN,
    .halt]

private theorem packHdrBaseCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    (packHdrBaseCode (hi := hi) (hw := hw) h24).size = 28 := rfl

private theorem packHdrBase_arith {n m bits workCap : Nat}
    (hCap : 1500 * (n + m + 1) + 24 ≤ workCap)
    (hBits : 1500 * (n + m + 1) + 24 < 2 ^ bits) :
    (sealedBaseV14 n m < workCap ∧ sealedBaseV14 n m + 1 < workCap ∧ sealedBaseV14 n m + 2 < workCap) ∧
    (n + m < 2 ^ bits ∧ n + m + 1 < 2 ^ bits ∧ 1500 * (n + m + 1) < 2 ^ bits ∧
     sealedBaseV14 n m + 1 < 2 ^ bits ∧ sealedBaseV14 n m + 1 + 1 < 2 ^ bits ∧ sealedBaseV14 n m + 24 < 2 ^ bits) ∧
    (300 * (n + m + 1) + 300 * (n + m + 1) < 2 ^ bits ∧ 300 * (n + m + 1) + 300 * (n + m + 1) = 600 * (n + m + 1)) ∧
    (600 * (n + m + 1) + 600 * (n + m + 1) < 2 ^ bits ∧ 600 * (n + m + 1) + 600 * (n + m + 1) = 1200 * (n + m + 1)) ∧
    (1200 * (n + m + 1) + 300 * (n + m + 1) < 2 ^ bits ∧ 1200 * (n + m + 1) + 300 * (n + m + 1) = sealedBaseV14 n m) ∧
    (n + n < 2 ^ bits ∧ n + n = 2 * n) ∧
    (2 * n + n < 2 ^ bits ∧ 2 * n + n = 3 * n) := by
  have hSbEq : sealedBaseV14 n m = 1500 * (n + m + 1) := rfl
  have hK : 1500 * (n + m + 1) < 2 ^ bits := Nat.lt_of_le_of_lt (Nat.le_add_right _ 24) hBits
  have hNMLt : n + m + 1 ≤ 1500 * (n + m + 1) := Nat.le_mul_of_pos_left _ (by decide)
  have hNLt : n ≤ n + m + 1 := Nat.le_trans (Nat.le_add_right n m) (Nat.le_add_right _ 1)
  have h3nLt : 3 * n ≤ 1500 * (n + m + 1) := by
    calc 3 * n ≤ 3 * (n + m + 1) := Nat.mul_le_mul_left 3 hNLt
      _ ≤ 1500 * (n + m + 1) := Nat.mul_le_mul_right _ (by decide)
  have h600Eq : 300 * (n + m + 1) + 300 * (n + m + 1) = 600 * (n + m + 1) := by
    rw [← Nat.add_mul]
  have h1200Eq : 600 * (n + m + 1) + 600 * (n + m + 1) = 1200 * (n + m + 1) := by
    rw [← Nat.add_mul]
  have h1500Eq : 1200 * (n + m + 1) + 300 * (n + m + 1) = sealedBaseV14 n m := by
    rw [← Nat.add_mul, hSbEq]
  have h600Le : 600 * (n + m + 1) ≤ 1500 * (n + m + 1) := Nat.mul_le_mul_right _ (by decide)
  have h1200Le : 1200 * (n + m + 1) ≤ 1500 * (n + m + 1) := Nat.mul_le_mul_right _ (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, hK, ?_, ?_, ?_⟩, ⟨?_, h600Eq⟩, ⟨?_, h1200Eq⟩, ⟨?_, h1500Eq⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hSbEq]; exact Nat.lt_of_lt_of_le (by omega) hCap
  · rw [hSbEq]; exact Nat.lt_of_lt_of_le (by omega) hCap
  · rw [hSbEq]; exact Nat.lt_of_lt_of_le (by omega) hCap
  · exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hK)
  · exact Nat.lt_of_le_of_lt hNMLt hK
  · rw [hSbEq]; exact Nat.lt_of_le_of_lt (by omega) hBits
  · rw [hSbEq]; exact Nat.lt_of_le_of_lt (by omega) hBits
  · rw [hSbEq]; exact hBits
  · rw [h600Eq]; exact Nat.lt_of_le_of_lt h600Le hK
  · rw [h1200Eq]; exact Nat.lt_of_le_of_lt h1200Le hK
  · rw [h1500Eq, hSbEq]; exact hK
  · exact Nat.lt_of_le_of_lt (by omega) hK
  · exact (Nat.two_mul n).symm
  · exact Nat.lt_of_le_of_lt (by omega) hK
  · omega

private theorem run_packHdrBase {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g : Digraph} {r : Fin g.vertexCount} (raw : RawDagInput input g r)
    {m' Q : Nat}
    (hCap : 1500 * (g.vertexCount + g.arcCount + 1) + 24 ≤ workCap)
    (hBits : 1500 * (g.vertexCount + g.arcCount + 1) + 24 < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1)
    (hN : (reg s rN).val = g.vertexCount) (_hM : (reg s rM).val = m')
    (hRoot : (reg s rRoot).val = r.val) (h5 : (reg s r5).val = Q) :
    let n := g.vertexCount
    let sb := sealedBaseV14 n g.arcCount
    let code := packHdrBaseCode (hi := hi) (hw := hw) h24
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 28 (Phase.initial s) = some ⟨t, 28⟩ ∧
      t.pc = 27 ∧ t.data.size = workCap ∧
      (∀ q : Fin 16, q.val < 9 → reg t q = reg s q) ∧
      (reg t r9).val = sb ∧ (reg t r10).val = 3 * n ∧
      (reg t r11).val = sb + 24 ∧ (reg t r12).val = n ∧
      (t.data[sb]?).map Fin.val = some n ∧
      (t.data[sb + 1]?).map Fin.val = some r.val ∧
      (t.data[sb + 2]?).map Fin.val = some Q ∧
      (∀ addr, (addr < sb ∨ sb + 3 ≤ addr) → t.data[addr]? = s.data[addr]?) := by
  intro n sb code
  have ⟨⟨hb0, hb1, hb2⟩, ⟨hnm, hx, _h1500, hSb1Lt, hSb2Lt, h24lt⟩,
      ⟨h600, h600Eq⟩, ⟨h1200, h1200Eq⟩, ⟨h1500Add, hSbEq⟩, ⟨h2nLt, h2nEq⟩, ⟨h3nLt, h3nEq⟩⟩ :=
    packHdrBase_arith hCap hBits
  obtain ⟨wN, hwN, hwNv⟩ := word_mem_eq_of_map_val raw.hdr_n
  obtain ⟨wM, hwM, hwMv⟩ := word_mem_eq_of_map_val raw.hdr_m
  have hSz : code.size = 28 := rfl
  let s0 := Phase.initial s
  have h0_0 : (reg s0 rZero).val = 0 := h0
  have h0_1 : (reg s0 rOne).val = 1 := h1
  have h0_N : (reg s0 rN).val = n := hN
  have h0_R : (reg s0 rRoot).val = r.val := hRoot
  have h0_5 : (reg s0 r5).val = Q := h5
  have hKeep8 : ∀ (q : Fin 16), q.val < 9 → q ≠ r9 ∧ q ≠ r10 ∧ q ≠ r11 ∧ q ≠ r12 ∧ q ≠ r13 := by
    intro q hq; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact absurd hq (by decide)
  obtain ⟨s1, hs1, pc1, r1_10, k1, d1⟩ :=
    step16_loadInput code input (s := s0) (k := 0) rfl rfl (by rw [h0_0]; exact hwN) (by rw [hSz]; decide)
  have v1_10 : (reg s1 r10).val = n := by rw [r1_10, hwNv]
  have v1_1 : (reg s1 rOne).val = 1 := by rw [k1 rOne (by decide)]; exact h0_1
  obtain ⟨s2, hs2, pc2, r2_11, k2, d2⟩ :=
    step16_loadInput code input pc1 rfl (by rw [v1_1]; exact hwM) (by rw [hSz]; decide)
  have v2_11 : (reg s2 r11).val = g.arcCount := by rw [r2_11, hwMv]
  have v2_10 : (reg s2 r10).val = n := by rw [k2 r10 (by decide)]; exact v1_10
  have v2_1 : (reg s2 rOne).val = 1 := by rw [k2 rOne (by decide)]; exact v1_1
  obtain ⟨s3, hs3, pc3, r3_10, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3_10 : (reg s3 r10).val = n + g.arcCount := by
    rw [r3_10, add_no_wrap _ _ (by rw [v2_10, v2_11]; exact hnm), v2_10, v2_11]
  have v3_1 : (reg s3 rOne).val = 1 := by rw [k3 rOne (by decide)]; exact v2_1
  obtain ⟨s4, hs4, pc4, r4_10, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4_10 : (reg s4 r10).val = n + g.arcCount + 1 := by
    rw [r4_10, add_no_wrap _ _ (by rw [v3_10, v3_1]; exact hx), v3_10, v3_1]
  obtain ⟨s5, hs5, pc5, r5_11, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_11 : (reg s5 r11).val = 2 * (n + g.arcCount + 1) := by
    rw [r5_11, add_no_wrap _ _ (by rw [v4_10]; omega), v4_10]; omega
  obtain ⟨s6, hs6, pc6, r6_11, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_11 : (reg s6 r11).val = 4 * (n + g.arcCount + 1) := by
    rw [r6_11, add_no_wrap _ _ (by rw [v5_11]; omega), v5_11]; omega
  have v6_10 : (reg s6 r10).val = n + g.arcCount + 1 := by
    rw [k6 r10 (by decide), k5 r10 (by decide)]; exact v4_10
  obtain ⟨s7, hs7, pc7, r7_13, k7, d7⟩ := step16_add code input pc6 rfl (by rw [hSz]; decide)
  have v7_13 : (reg s7 r13).val = 5 * (n + g.arcCount + 1) := by
    rw [r7_13, add_no_wrap _ _ (by rw [v6_11, v6_10]; omega), v6_11, v6_10]; omega
  obtain ⟨s8, hs8, pc8, r8_12, k8, d8⟩ := step16_add code input pc7 rfl (by rw [hSz]; decide)
  have v8_12 : (reg s8 r12).val = 10 * (n + g.arcCount + 1) := by
    rw [r8_12, add_no_wrap _ _ (by rw [v7_13]; omega), v7_13]; omega
  obtain ⟨s9, hs9, pc9, r9_12, k9, d9⟩ := step16_add code input pc8 rfl (by rw [hSz]; decide)
  have v9_12 : (reg s9 r12).val = 20 * (n + g.arcCount + 1) := by
    rw [r9_12, add_no_wrap _ _ (by rw [v8_12]; omega), v8_12]; omega
  have v9_13 : (reg s9 r13).val = 5 * (n + g.arcCount + 1) := by
    rw [k9 r13 (by decide), k8 r13 (by decide)]; exact v7_13
  obtain ⟨s10, hs10, pc10, r10_12, k10, d10⟩ := step16_add code input pc9 rfl (by rw [hSz]; decide)
  have v10_12 : (reg s10 r12).val = 25 * (n + g.arcCount + 1) := by
    rw [r10_12, add_no_wrap _ _ (by rw [v9_12, v9_13]; omega), v9_12, v9_13]; omega
  obtain ⟨s11, hs11, pc11, r11_13, k11, d11⟩ := step16_add code input pc10 rfl (by rw [hSz]; decide)
  have v11_13 : (reg s11 r13).val = 50 * (n + g.arcCount + 1) := by
    rw [r11_13, add_no_wrap _ _ (by rw [v10_12]; omega), v10_12]; omega
  have v11_12 : (reg s11 r12).val = 25 * (n + g.arcCount + 1) := by
    rw [k11 r12 (by decide)]; exact v10_12
  obtain ⟨s12, hs12, pc12, r12_12, k12, d12⟩ := step16_add code input pc11 rfl (by rw [hSz]; decide)
  have v12_12 : (reg s12 r12).val = 75 * (n + g.arcCount + 1) := by
    rw [r12_12, add_no_wrap _ _ (by rw [v11_13, v11_12]; omega), v11_13, v11_12]; omega
  obtain ⟨s13, hs13, pc13, r13_12, k13, d13⟩ := step16_add code input pc12 rfl (by rw [hSz]; decide)
  have v13_12 : (reg s13 r12).val = 150 * (n + g.arcCount + 1) := by
    rw [r13_12, add_no_wrap _ _ (by rw [v12_12]; omega), v12_12]; omega
  obtain ⟨s14, hs14, pc14, r14_13, k14, d14⟩ := step16_add code input pc13 rfl (by rw [hSz]; decide)
  have v14_13 : (reg s14 r13).val = 300 * (n + g.arcCount + 1) := by
    rw [r14_13, add_no_wrap _ _ (by rw [v13_12]; omega), v13_12]; omega
  obtain ⟨s15, hs15, pc15, r15_12, k15, d15⟩ := step16_add code input pc14 rfl (by rw [hSz]; decide)
  have v15_12 : (reg s15 r12).val = 600 * (n + g.arcCount + 1) := by
    rw [r15_12, add_no_wrap _ _ (by rw [v14_13]; exact h600), v14_13]; exact h600Eq
  obtain ⟨s16, hs16, pc16, r16_12, k16, d16⟩ := step16_add code input pc15 rfl (by rw [hSz]; decide)
  have v16_12 : (reg s16 r12).val = 1200 * (n + g.arcCount + 1) := by
    rw [r16_12, add_no_wrap _ _ (by rw [v15_12]; exact h1200), v15_12]; exact h1200Eq
  have v16_13 : (reg s16 r13).val = 300 * (n + g.arcCount + 1) := by
    rw [k16 r13 (by decide), k15 r13 (by decide)]; exact v14_13
  obtain ⟨s17, hs17, pc17, r17_9, k17, d17⟩ := step16_add code input pc16 rfl (by rw [hSz]; decide)
  have v17_9 : (reg s17 r9).val = sb := by
    rw [r17_9, add_no_wrap _ _ (by rw [v16_12, v16_13]; exact h1500Add), v16_12, v16_13]; exact hSbEq
  have d17Eq : s17.data = s.data := by
    rw [d17, d16, d15, d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]; rfl
  have s17_keep : ∀ q : Fin 16, q.val < 9 → reg s17 q = reg s0 q := fun q hq => by
    have ⟨hn9, hn10, hn11, hn12, hn13⟩ := hKeep8 q hq
    rw [k17 q hn9, k16 q hn12, k15 q hn12, k14 q hn13, k13 q hn12, k12 q hn12,
      k11 q hn13, k10 q hn12, k9 q hn12, k8 q hn12, k7 q hn13, k6 q hn11,
      k5 q hn11, k4 q hn10, k3 q hn10, k2 q hn11, k1 q hn10]
  have b17_9 : (reg s17 r9).val < s17.data.size := by rw [d17Eq, hsz, v17_9]; exact hb0
  obtain ⟨s18, hs18, pc18, kr18, d18⟩ := step16_storeData code input pc17 rfl (by rw [hSz]; decide) b17_9
  have v18_9 : (reg s18 r9).val = sb := by rw [reg_of_regs_eq kr18 r9, v17_9]
  have v18_1 : (reg s18 rOne).val = 1 := by rw [reg_of_regs_eq kr18 rOne, s17_keep rOne (by decide)]; exact h0_1
  obtain ⟨s19, hs19, pc19, r19_12, k19, d19⟩ := step16_add code input pc18 rfl (by rw [hSz]; decide)
  have v19_12 : (reg s19 r12).val = sb + 1 := by
    rw [r19_12, add_no_wrap _ _ (by rw [v18_9, v18_1]; exact hSb1Lt), v18_9, v18_1]
  have b19_12 : (reg s19 r12).val < s19.data.size := by
    rw [d19, d18, Array.size_set, d17Eq, hsz, v19_12]; exact hb1
  obtain ⟨s20, hs20, pc20, kr20, d20⟩ := step16_storeData code input pc19 rfl (by rw [hSz]; decide) b19_12
  have v20_12 : (reg s20 r12).val = sb + 1 := by rw [reg_of_regs_eq kr20 r12, v19_12]
  have v20_1 : (reg s20 rOne).val = 1 := by
    rw [reg_of_regs_eq kr20 rOne, k19 rOne (by decide), v18_1]
  obtain ⟨s21, hs21, pc21, r21_12, k21, d21⟩ := step16_add code input pc20 rfl (by rw [hSz]; decide)
  have v21_12 : (reg s21 r12).val = sb + 2 := by
    rw [r21_12, add_no_wrap _ _ (by rw [v20_12, v20_1]; exact hSb2Lt), v20_12, v20_1]
  have b21_12 : (reg s21 r12).val < s21.data.size := by
    rw [d21, d20, Array.size_set, d19, d18, Array.size_set, d17Eq, hsz, v21_12]; exact hb2
  obtain ⟨s22, hs22, pc22, kr22, d22⟩ := step16_storeData code input pc21 rfl (by rw [hSz]; decide) b21_12
  have s22_low : ∀ q : Fin 16, q.val < 9 → reg s22 q = reg s0 q := fun q hq => by
    have ⟨_, _, _, hn12, _⟩ := hKeep8 q hq
    rw [reg_of_regs_eq kr22 q, k21 q hn12, reg_of_regs_eq kr20 q, k19 q hn12, reg_of_regs_eq kr18 q, s17_keep q hq]
  have v22_N : (reg s22 rN).val = n := by rw [s22_low rN (by decide)]; exact h0_N
  have v22_9 : (reg s22 r9).val = sb := by
    rw [reg_of_regs_eq kr22 r9, k21 r9 (by decide), reg_of_regs_eq kr20 r9, k19 r9 (by decide), v18_9]
  obtain ⟨s23, hs23, pc23, r23_10, k23, d23⟩ := step16_add code input pc22 rfl (by rw [hSz]; decide)
  have v23_10 : (reg s23 r10).val = 2 * n := by
    rw [r23_10, add_no_wrap _ _ (by rw [v22_N]; exact h2nLt), v22_N]; exact h2nEq
  have v23_N : (reg s23 rN).val = n := by rw [k23 rN (by decide)]; exact v22_N
  obtain ⟨s24, hs24, pc24, r24_10, k24, d24⟩ := step16_add code input pc23 rfl (by rw [hSz]; decide)
  have v24_10 : (reg s24 r10).val = 3 * n := by
    rw [r24_10, add_no_wrap _ _ (by rw [v23_10, v23_N]; exact h3nLt), v23_10, v23_N]; exact h3nEq
  obtain ⟨s25, hs25, pc25, r25_12, k25, d25⟩ := step16_imm code input pc24 rfl (by rw [hSz]; decide)
  have v25_12 : (reg s25 r12).val = 24 := by rw [r25_12]
  have v25_9 : (reg s25 r9).val = sb := by
    rw [k25 r9 (by decide), k24 r9 (by decide), k23 r9 (by decide)]; exact v22_9
  obtain ⟨s26, hs26, pc26, r26_11, k26, d26⟩ := step16_add code input pc25 rfl (by rw [hSz]; decide)
  have v26_11 : (reg s26 r11).val = sb + 24 := by
    rw [r26_11, add_no_wrap _ _ (by rw [v25_9, v25_12]; exact h24lt), v25_9, v25_12]
  have v26_N : (reg s26 rN).val = n := by
    rw [k26 rN (by decide), k25 rN (by decide), k24 rN (by decide)]; exact v23_N
  obtain ⟨s27, hs27, pc27, r27_12, k27, d27⟩ := step16_mov code input pc26 rfl (by rw [hSz]; decide)
  have hSteps : Steps code input 27 s0 s27 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.cons hs14 (Steps.cons hs15
          (Steps.cons hs16 (Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19 (Steps.cons hs20
            (Steps.cons hs21 (Steps.cons hs22 (Steps.cons hs23 (Steps.cons hs24 (Steps.cons hs25
              (Steps.cons hs26 (Steps.cons hs27 (Steps.zero s27)))))))))))))))))))))))))))
  have hData27 : s27.data = s22.data := by rw [d27, d26, d25, d24, d23]
  have hAt : ∀ a, s22.data[a]? =
      if a = sb + 2 then some (reg s21 r5) else
      if a = sb + 1 then some (reg s19 rRoot) else
      if a = sb then some (reg s17 rN) else s.data[a]? := by
    intro a
    rw [d22, mem_set_getElem?, d21, d20, mem_set_getElem?, d19, d18, mem_set_getElem?, d17Eq]
    rw [v21_12, v19_12, v17_9]
  have v21_5 : (reg s21 r5).val = Q := by
    rw [k21 r5 (by decide), reg_of_regs_eq kr20 r5, k19 r5 (by decide), reg_of_regs_eq kr18 r5,
      s17_keep r5 (by decide)]; exact h0_5
  have v19_R : (reg s19 rRoot).val = r.val := by
    rw [k19 rRoot (by decide), reg_of_regs_eq kr18 rRoot, s17_keep rRoot (by decide)]; exact h0_R
  have v17_N : (reg s17 rN).val = n := by rw [s17_keep rN (by decide)]; exact h0_N
  refine ⟨s27, hSteps.halts (step_halt_at (by rw [pc27]; rfl)), pc27,
    by rw [hData27, d22, Array.size_set, d21, d20, Array.size_set, d19, d18, Array.size_set, d17Eq, hsz],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have ⟨_, hn10, hn11, hn12, _⟩ := hKeep8 q hq
    rw [k27 q hn12, k26 q hn11, k25 q hn12, k24 q hn10, k23 q hn10]; exact s22_low q hq
  · rw [k27 r9 (by decide), k26 r9 (by decide)]; exact v25_9
  · rw [k27 r10 (by decide), k26 r10 (by decide), k25 r10 (by decide)]; exact v24_10
  · rw [k27 r11 (by decide)]; exact v26_11
  · rw [r27_12]; exact v26_N
  · rw [hData27, hAt sb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      Option.map_some, v17_N]
  · rw [hData27, hAt (sb + 1), ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v19_R]
  · rw [hData27, hAt (sb + 2), ite_eq_left rfl, Option.map_some, v21_5]
  · intro addr hOut
    rw [hData27, hAt addr, ite_eq_right (by rcases hOut with h | h <;> omega),
      ite_eq_right (by rcases hOut with h | h <;> omega),
      ite_eq_right (by rcases hOut with h | h <;> omega)]

private def packHdrCopy2SetupCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r10 r10 r12,
    .add r11 r11 r12,
    .mov r12 r5,
    .halt]

private theorem packHdrCopy2SetupCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (packHdrCopy2SetupCode (hi := hi) (hw := hw)).size = 4 := rfl

private theorem run_packHdrCopy2Setup {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {n sb Q : Nat} (h4nLt : 4 * n < 2 ^ bits) (hSbLt : sb + 24 + n < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (h5 : (reg s r5).val = Q) (h10 : (reg s r10).val = 3 * n)
    (h11 : (reg s r11).val = sb + 24) (h12 : (reg s r12).val = n) :
    let code := packHdrCopy2SetupCode (hi := hi) (hw := hw)
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 4 (Phase.initial s) = some ⟨t, 4⟩ ∧
      t.pc = 3 ∧ t.data = s.data ∧
      (∀ q : Fin 16, q.val < 10 → reg t q = reg s q) ∧
      (reg t r10).val = 4 * n ∧ (reg t r11).val = sb + 24 + n ∧ (reg t r12).val = Q := by
  intro code
  have hSz : code.size = 4 := rfl
  let s0 := Phase.initial s
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_10 : (reg s0 r10).val = 3 * n := h10
  have h0_11 : (reg s0 r11).val = sb + 24 := h11
  have h0_12 : (reg s0 r12).val = n := h12
  have h3n4n : 3 * n + n < 2 ^ bits := by omega
  obtain ⟨s1, hs1, pc1, r1_10, k1, d1⟩ := step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_10 : (reg s1 r10).val = 4 * n := by
    rw [r1_10, add_no_wrap _ _ (by rw [h0_10, h0_12]; exact h3n4n), h0_10, h0_12]; omega
  have v1_11 : (reg s1 r11).val = sb + 24 := by rw [k1 r11 (by decide)]; exact h0_11
  have v1_12 : (reg s1 r12).val = n := by rw [k1 r12 (by decide)]; exact h0_12
  obtain ⟨s2, hs2, pc2, r2_11, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_11 : (reg s2 r11).val = sb + 24 + n := by
    rw [r2_11, add_no_wrap _ _ (by rw [v1_11, v1_12]; exact hSbLt), v1_11, v1_12]
  have v2_5 : reg s2 r5 = reg s0 r5 := by rw [k2 r5 (by decide), k1 r5 (by decide)]
  obtain ⟨s3, hs3, pc3, r3_12, k3, d3⟩ := step16_mov code input pc2 rfl (by rw [hSz]; decide)
  have hSteps : Steps code input 3 s0 s3 := Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.zero s3)))
  refine ⟨s3, hSteps.halts (step_halt_at (by rw [pc3]; rfl)), pc3, by rw [d3, d2, d1]; rfl, ?_,
    by rw [k3 r10 (by decide), k2 r10 (by decide)]; exact v1_10,
    by rw [k3 r11 (by decide)]; exact v2_11,
    by rw [r3_12, v2_5]; exact h0_5⟩
  intro q hq
  have hq' : q ≠ r10 ∧ q ≠ r11 ∧ q ≠ r12 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact absurd hq (by decide)
  rw [k3 q hq'.2.2, k2 q hq'.2.1, k1 q hq'.1]; rfl

private def packHdrCopy3SetupCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.mov r10 r7,
    .add r11 r11 r5,
    .halt]

private theorem packHdrCopy3SetupCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (packHdrCopy3SetupCode (hi := hi) (hw := hw)).size = 3 := rfl

private theorem run_packHdrCopy3Setup {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {emitBase sb n Q : Nat}
    (hSbLt : sb + 24 + n + Q < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (h5 : (reg s r5).val = Q) (h7 : (reg s r7).val = emitBase)
    (h11 : (reg s r11).val = sb + 24 + n) (h12 : (reg s r12).val = Q) :
    let code := packHdrCopy3SetupCode (hi := hi) (hw := hw)
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      t.pc = 2 ∧ t.data = s.data ∧
      (∀ q : Fin 16, q.val < 10 → reg t q = reg s q) ∧
      (reg t r10).val = emitBase ∧ (reg t r11).val = sb + 24 + n + Q ∧ (reg t r12).val = Q := by
  intro code
  have hSz : code.size = 3 := rfl
  let s0 := Phase.initial s
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_7 : (reg s0 r7).val = emitBase := h7
  have h0_11 : (reg s0 r11).val = sb + 24 + n := h11
  have h0_12 : (reg s0 r12).val = Q := h12
  obtain ⟨s1, hs1, pc1, r1_10, k1, d1⟩ := step16_mov code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_10 : (reg s1 r10).val = emitBase := by rw [r1_10, h0_7]
  have v1_11 : (reg s1 r11).val = sb + 24 + n := by rw [k1 r11 (by decide)]; exact h0_11
  have v1_5 : (reg s1 r5).val = Q := by rw [k1 r5 (by decide)]; exact h0_5
  obtain ⟨s2, hs2, pc2, r2_11, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_11 : (reg s2 r11).val = sb + 24 + n + Q := by
    rw [r2_11, add_no_wrap _ _ (by rw [v1_11, v1_5]; exact hSbLt), v1_11, v1_5]
  have hSteps : Steps code input 2 s0 s2 := Steps.cons hs1 (Steps.cons hs2 (Steps.zero s2))
  refine ⟨s2, hSteps.halts (step_halt_at (by rw [pc2]; rfl)), pc2, by rw [d2, d1]; rfl, ?_,
    by rw [k2 r10 (by decide)]; exact v1_10, v2_11,
    by rw [k2 r12 (by decide), k1 r12 (by decide)]; exact h0_12⟩
  intro q hq
  have hq' : q ≠ r10 ∧ q ≠ r11 := ⟨by intro e; subst e; exact absurd hq (by decide),
    by intro e; subst e; exact absurd hq (by decide)⟩
  rw [k2 q hq'.2, k1 q hq'.1]; rfl

private def packHdrCntSetupCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r10 r5 r5,
    .add r10 r10 r5,
    .add r10 r10 r10,
    .add r10 r10 r5,
    .add r10 r6 r10,
    .add r9 r11 r5,
    .halt]

private theorem packHdrCntSetupCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (packHdrCntSetupCode (hi := hi) (hw := hw)).size = 7 := rfl

private theorem run_packHdrCntSetup {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {treeBase sb n Q : Nat}
    (hTreeLt : treeBase + 7 * Q < 2 ^ bits) (hSbLt : sb + 24 + n + 2 * Q < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (h5 : (reg s r5).val = Q) (h6 : (reg s r6).val = treeBase) (h11 : (reg s r11).val = sb + 24 + n + Q) :
    let code := packHdrCntSetupCode (hi := hi) (hw := hw)
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      t.pc = 6 ∧ t.data = s.data ∧
      (∀ q : Fin 16, q.val < 9 → reg t q = reg s q) ∧
      (reg t r9).val = sb + 24 + n + 2 * Q ∧ (reg t r10).val = treeBase + 7 * Q := by
  intro code
  have hSz : code.size = 7 := rfl
  let s0 := Phase.initial s
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_6 : (reg s0 r6).val = treeBase := h6
  have h0_11 : (reg s0 r11).val = sb + 24 + n + Q := h11
  obtain ⟨s1, hs1, pc1, r1_10, k1, d1⟩ := step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_10 : (reg s1 r10).val = 2 * Q := by rw [r1_10, add_no_wrap _ _ (by rw [h0_5]; omega), h0_5]; omega
  have v1_5 : (reg s1 r5).val = Q := by rw [k1 r5 (by decide)]; exact h0_5
  obtain ⟨s2, hs2, pc2, r2_10, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_10 : (reg s2 r10).val = 3 * Q := by rw [r2_10, add_no_wrap _ _ (by rw [v1_10, v1_5]; omega), v1_10, v1_5]; omega
  obtain ⟨s3, hs3, pc3, r3_10, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3_10 : (reg s3 r10).val = 6 * Q := by rw [r3_10, add_no_wrap _ _ (by rw [v2_10]; omega), v2_10]; omega
  have v3_5 : (reg s3 r5).val = Q := by rw [k3 r5 (by decide), k2 r5 (by decide)]; exact v1_5
  obtain ⟨s4, hs4, pc4, r4_10, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4_10 : (reg s4 r10).val = 7 * Q := by rw [r4_10, add_no_wrap _ _ (by rw [v3_10, v3_5]; omega), v3_10, v3_5]; omega
  have v4_6 : (reg s4 r6).val = treeBase := by
    rw [k4 r6 (by decide), k3 r6 (by decide), k2 r6 (by decide), k1 r6 (by decide)]; exact h0_6
  obtain ⟨s5, hs5, pc5, r5_10, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_10 : (reg s5 r10).val = treeBase + 7 * Q := by
    rw [r5_10, add_no_wrap _ _ (by rw [v4_6, v4_10]; exact hTreeLt), v4_6, v4_10]
  have v5_11 : (reg s5 r11).val = sb + 24 + n + Q := by
    rw [k5 r11 (by decide), k4 r11 (by decide), k3 r11 (by decide), k2 r11 (by decide), k1 r11 (by decide)]; exact h0_11
  have v5_5 : (reg s5 r5).val = Q := by rw [k5 r5 (by decide), k4 r5 (by decide)]; exact v3_5
  obtain ⟨s6, hs6, pc6, r6_9, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_9 : (reg s6 r9).val = sb + 24 + n + 2 * Q := by
    rw [r6_9, add_no_wrap _ _ (by rw [v5_11, v5_5]; omega), v5_11, v5_5]; omega
  have hSteps : Steps code input 6 s0 s6 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.cons hs6 (Steps.zero s6))))))
  refine ⟨s6, hSteps.halts (step_halt_at (by rw [pc6]; rfl)), pc6, by rw [d6, d5, d4, d3, d2, d1]; rfl,
    ?_, v6_9, by rw [k6 r10 (by decide)]; exact v5_10⟩
  intro q hq
  have hq' : q ≠ r9 ∧ q ≠ r10 := ⟨by intro e; subst e; exact absurd hq (by decide),
    by intro e; subst e; exact absurd hq (by decide)⟩
  rw [k6 q hq'.1, k5 q hq'.2, k4 q hq'.2, k3 q hq'.2, k2 q hq'.2, k1 q hq'.2]; rfl

private def packHdrGtCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.sub r9 r9 rN,
    .sub r9 r9 r5,
    .sub r9 r9 r5,
    .imm r10 ⟨24, h24⟩,
    .sub r9 r9 r10,
    .loadInput r10 rZero,
    .loadInput r11 rOne,
    .add r10 r10 r11,
    .add r10 r10 rOne,
    .add r11 r10 r10,
    .add r11 r11 r11,
    .add r12 r11 r11,
    .add r12 r12 r12,
    .add r12 r12 r12,
    .add r12 r12 r12,
    .add r12 r12 r12,
    .add r12 r12 r12,
    .add r12 r12 r12,
    .add r11 r12 r11,
    .loadData r10 r11,
    .imm r11 ⟨24, h24⟩,
    .add r11 r11 rN,
    .add r11 r11 r5,
    .add r11 r11 r5,
    .add r11 r11 r5,
    .halt]

private theorem packHdrGtCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    (packHdrGtCode (hi := hi) (hw := hw) h24).size = 26 := rfl

private theorem packHdrGt_arith {n m Q bits : Nat}
    (hQ : Q ≤ n)
    (hBits : 1500 * (n + m + 1) + 24 + n + 3 * Q < 2 ^ bits) :
    let x := n + m + 1
    let sb := sealedBaseV14 n m
    (n ≤ sb + 24 + n + 2 * Q) ∧
    (n + m < 2 ^ bits ∧ x < 2 ^ bits) ∧
    (x + x < 2 ^ bits ∧ 2 * x + 2 * x < 2 ^ bits ∧ 4 * x + 4 * x < 2 ^ bits ∧
     8 * x + 8 * x < 2 ^ bits ∧ 16 * x + 16 * x < 2 ^ bits ∧ 32 * x + 32 * x < 2 ^ bits ∧
     64 * x + 64 * x < 2 ^ bits ∧ 128 * x + 128 * x < 2 ^ bits ∧ 256 * x + 256 * x < 2 ^ bits ∧
     512 * x + 4 * x < 2 ^ bits ∧ 512 * x + 4 * x = gtPtrSlotV14 n m) ∧
    (24 + n < 2 ^ bits ∧ 24 + n + Q < 2 ^ bits ∧ 24 + n + Q + Q < 2 ^ bits ∧ 24 + n + 2 * Q + Q < 2 ^ bits) := by
  dsimp only [sealedBaseV14, gtPtrSlotV14]
  refine ⟨by omega, ⟨by omega, by omega⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

private theorem run_packHdrGt {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g : Digraph} {r : Fin g.vertexCount} (raw : RawDagInput input g r)
    {Q gtArena : Nat}
    (hQ : Q ≤ g.vertexCount)
    (_hCap : 1500 * (g.vertexCount + g.arcCount + 1) + 24 + g.vertexCount + 3 * Q ≤ workCap)
    (hBits : 1500 * (g.vertexCount + g.arcCount + 1) + 24 + g.vertexCount + 3 * Q < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (_hsz : s.data.size = workCap)
    (hGtAt : (s.data[gtPtrSlotV14 g.vertexCount g.arcCount]?).map Fin.val = some gtArena)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1)
    (hN : (reg s rN).val = g.vertexCount) (h5 : (reg s r5).val = Q)
    (h9 : (reg s r9).val = sealedBaseV14 g.vertexCount g.arcCount + 24 + g.vertexCount + 2 * Q) :
    let n := g.vertexCount
    let sb := sealedBaseV14 n g.arcCount
    let code := packHdrGtCode (hi := hi) (hw := hw) h24
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 26 (Phase.initial s) = some ⟨t, 26⟩ ∧
      t.pc = 25 ∧ t.data = s.data ∧
      (∀ q : Fin 16, q.val < 9 → reg t q = reg s q) ∧
      (reg t r9).val = sb ∧ (reg t r10).val = gtArena ∧ (reg t r11).val = 24 + n + 3 * Q := by
  intro n sb code
  have ⟨_hnLe, ⟨hnmLt, hxLt⟩, ⟨h2x, h4x, h8x, h16x, h32x, h64x, h128x, h256x, h512x, h516x, h516Eq⟩,
      ⟨h24n, h24nQ, h24n2Q, h24n3Q⟩⟩ := packHdrGt_arith hQ hBits
  obtain ⟨wN, hwN, hwNv⟩ := word_mem_eq_of_map_val raw.hdr_n
  obtain ⟨wM, hwM, hwMv⟩ := word_mem_eq_of_map_val raw.hdr_m
  obtain ⟨wGt, hwGt, hwGtv⟩ := word_mem_eq_of_map_val hGtAt
  have hSz : code.size = 26 := rfl
  let s0 := Phase.initial s
  have h0_0 : (reg s0 rZero).val = 0 := h0
  have h0_1 : (reg s0 rOne).val = 1 := h1
  have h0_N : (reg s0 rN).val = n := hN
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_9 : (reg s0 r9).val = sb + 24 + n + 2 * Q := h9
  have hKeep8 : ∀ q : Fin 16, q.val < 9 → q ≠ r9 ∧ q ≠ r10 ∧ q ≠ r11 ∧ q ≠ r12 := fun q hq =>
    ⟨by intro e; subst e; exact absurd hq (by decide), by intro e; subst e; exact absurd hq (by decide),
     by intro e; subst e; exact absurd hq (by decide), by intro e; subst e; exact absurd hq (by decide)⟩
  obtain ⟨s1, hs1, pc1, r1_9, k1, d1⟩ := step16_sub code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_9 : (reg s1 r9).val = sb + 24 + 2 * Q := by
    rw [r1_9, sub_no_wrap _ _ (by rw [h0_9, h0_N]; exact _hnLe), h0_9, h0_N]; omega
  have v1_5 : (reg s1 r5).val = Q := by rw [k1 r5 (by decide)]; exact h0_5
  obtain ⟨s2, hs2, pc2, r2_9, k2, d2⟩ := step16_sub code input pc1 rfl (by rw [hSz]; decide)
  have v2_9 : (reg s2 r9).val = sb + 24 + Q := by
    rw [r2_9, sub_no_wrap _ _ (by rw [v1_9, v1_5]; omega), v1_9, v1_5]; omega
  have v2_5 : (reg s2 r5).val = Q := by rw [k2 r5 (by decide)]; exact v1_5
  obtain ⟨s3, hs3, pc3, r3_9, k3, d3⟩ := step16_sub code input pc2 rfl (by rw [hSz]; decide)
  have v3_9 : (reg s3 r9).val = sb + 24 := by
    rw [r3_9, sub_no_wrap _ _ (by rw [v2_9, v2_5]; omega), v2_9, v2_5]; omega
  obtain ⟨s4, hs4, pc4, r4_10, k4, d4⟩ := step16_imm code input pc3 rfl (by rw [hSz]; decide)
  have v4_10 : (reg s4 r10).val = 24 := by rw [r4_10]
  have v4_9 : (reg s4 r9).val = sb + 24 := by rw [k4 r9 (by decide)]; exact v3_9
  obtain ⟨s5, hs5, pc5, r5_9, k5, d5⟩ := step16_sub code input pc4 rfl (by rw [hSz]; decide)
  have v5_9 : (reg s5 r9).val = sb := by
    rw [r5_9, sub_no_wrap _ _ (by rw [v4_9, v4_10]; omega), v4_9, v4_10]; omega
  have s5_low : ∀ q : Fin 16, q.val < 9 → reg s5 q = reg s0 q := fun q hq => by
    have ⟨hn9, hn10, _, _⟩ := hKeep8 q hq
    rw [k5 q hn9, k4 q hn10, k3 q hn9, k2 q hn9, k1 q hn9]
  have v5_0 : (reg s5 rZero).val = 0 := by rw [s5_low rZero (by decide)]; exact h0_0
  obtain ⟨s6, hs6, pc6, r6_10, k6, d6⟩ :=
    step16_loadInput code input pc5 rfl (by rw [v5_0]; exact hwN) (by rw [hSz]; decide)
  have v6_10 : (reg s6 r10).val = n := by rw [r6_10, hwNv]
  have v6_1 : (reg s6 rOne).val = 1 := by rw [k6 rOne (by decide), s5_low rOne (by decide)]; exact h0_1
  obtain ⟨s7, hs7, pc7, r7_11, k7, d7⟩ :=
    step16_loadInput code input pc6 rfl (by rw [v6_1]; exact hwM) (by rw [hSz]; decide)
  have v7_11 : (reg s7 r11).val = g.arcCount := by rw [r7_11, hwMv]
  have v7_10 : (reg s7 r10).val = n := by rw [k7 r10 (by decide)]; exact v6_10
  have v7_1 : (reg s7 rOne).val = 1 := by rw [k7 rOne (by decide)]; exact v6_1
  obtain ⟨s8, hs8, pc8, r8_10, k8, d8⟩ := step16_add code input pc7 rfl (by rw [hSz]; decide)
  have v8_10 : (reg s8 r10).val = n + g.arcCount := by
    rw [r8_10, add_no_wrap _ _ (by rw [v7_10, v7_11]; exact hnmLt), v7_10, v7_11]
  have v8_1 : (reg s8 rOne).val = 1 := by rw [k8 rOne (by decide)]; exact v7_1
  obtain ⟨s9, hs9, pc9, r9_10, k9, d9⟩ := step16_add code input pc8 rfl (by rw [hSz]; decide)
  have v9_10 : (reg s9 r10).val = n + g.arcCount + 1 := by
    rw [r9_10, add_no_wrap _ _ (by rw [v8_10, v8_1]; exact hxLt), v8_10, v8_1]
  obtain ⟨s10, hs10, pc10, r10_11, k10, d10⟩ := step16_add code input pc9 rfl (by rw [hSz]; decide)
  have v10_11 : (reg s10 r11).val = 2 * (n + g.arcCount + 1) := by
    rw [r10_11, add_no_wrap _ _ (by rw [v9_10]; exact h2x), v9_10]; rw [Nat.two_mul]
  obtain ⟨s11, hs11, pc11, r11_11, k11, d11⟩ := step16_add code input pc10 rfl (by rw [hSz]; decide)
  have v11_11 : (reg s11 r11).val = 4 * (n + g.arcCount + 1) := by
    rw [r11_11, add_no_wrap _ _ (by rw [v10_11]; exact h4x), v10_11]; omega
  obtain ⟨s12, hs12, pc12, r12_12, k12, d12⟩ := step16_add code input pc11 rfl (by rw [hSz]; decide)
  have v12_12 : (reg s12 r12).val = 8 * (n + g.arcCount + 1) := by
    rw [r12_12, add_no_wrap _ _ (by rw [v11_11]; exact h8x), v11_11]; omega
  obtain ⟨s13, hs13, pc13, r13_12, k13, d13⟩ := step16_add code input pc12 rfl (by rw [hSz]; decide)
  have v13_12 : (reg s13 r12).val = 16 * (n + g.arcCount + 1) := by
    rw [r13_12, add_no_wrap _ _ (by rw [v12_12]; exact h16x), v12_12]; omega
  obtain ⟨s14, hs14, pc14, r14_12, k14, d14⟩ := step16_add code input pc13 rfl (by rw [hSz]; decide)
  have v14_12 : (reg s14 r12).val = 32 * (n + g.arcCount + 1) := by
    rw [r14_12, add_no_wrap _ _ (by rw [v13_12]; exact h32x), v13_12]; omega
  obtain ⟨s15, hs15, pc15, r15_12, k15, d15⟩ := step16_add code input pc14 rfl (by rw [hSz]; decide)
  have v15_12 : (reg s15 r12).val = 64 * (n + g.arcCount + 1) := by
    rw [r15_12, add_no_wrap _ _ (by rw [v14_12]; exact h64x), v14_12]; omega
  obtain ⟨s16, hs16, pc16, r16_12, k16, d16⟩ := step16_add code input pc15 rfl (by rw [hSz]; decide)
  have v16_12 : (reg s16 r12).val = 128 * (n + g.arcCount + 1) := by
    rw [r16_12, add_no_wrap _ _ (by rw [v15_12]; exact h128x), v15_12]; omega
  obtain ⟨s17, hs17, pc17, r17_12, k17, d17⟩ := step16_add code input pc16 rfl (by rw [hSz]; decide)
  have v17_12 : (reg s17 r12).val = 256 * (n + g.arcCount + 1) := by
    rw [r17_12, add_no_wrap _ _ (by rw [v16_12]; exact h256x), v16_12]; omega
  obtain ⟨s18, hs18, pc18, r18_12, k18, d18⟩ := step16_add code input pc17 rfl (by rw [hSz]; decide)
  have v18_12 : (reg s18 r12).val = 512 * (n + g.arcCount + 1) := by
    rw [r18_12, add_no_wrap _ _ (by rw [v17_12]; exact h512x), v17_12]; omega
  have v18_11 : (reg s18 r11).val = 4 * (n + g.arcCount + 1) := by
    rw [k18 r11 (by decide), k17 r11 (by decide), k16 r11 (by decide), k15 r11 (by decide),
      k14 r11 (by decide), k13 r11 (by decide), k12 r11 (by decide)]; exact v11_11
  obtain ⟨s19, hs19, pc19, r19_11, k19, d19⟩ := step16_add code input pc18 rfl (by rw [hSz]; decide)
  have v19_11 : (reg s19 r11).val = gtPtrSlotV14 n g.arcCount := by
    rw [r19_11, add_no_wrap _ _ (by rw [v18_12, v18_11]; exact h516x), v18_12, v18_11]; exact h516Eq
  have d19Eq : s19.data = s.data := by
    rw [d19, d18, d17, d16, d15, d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]; rfl
  obtain ⟨s20, hs20, pc20, r20_10, k20, d20⟩ :=
    step16_loadData code input pc19 rfl (by rw [d19Eq, v19_11]; exact hwGt) (by rw [hSz]; decide)
  have v20_10 : (reg s20 r10).val = gtArena := by rw [r20_10, hwGtv]
  have s20_low : ∀ q : Fin 16, q.val < 9 → reg s20 q = reg s0 q := fun q hq => by
    have ⟨hn9, hn10, hn11, hn12⟩ := hKeep8 q hq
    rw [k20 q hn10, k19 q hn11, k18 q hn12, k17 q hn12, k16 q hn12, k15 q hn12, k14 q hn12,
      k13 q hn12, k12 q hn12, k11 q hn11, k10 q hn11, k9 q hn10, k8 q hn10, k7 q hn11, k6 q hn10]
    exact s5_low q hq
  have v20_9 : (reg s20 r9).val = sb := by
    rw [k20 r9 (by decide), k19 r9 (by decide), k18 r9 (by decide), k17 r9 (by decide),
      k16 r9 (by decide), k15 r9 (by decide), k14 r9 (by decide), k13 r9 (by decide),
      k12 r9 (by decide), k11 r9 (by decide), k10 r9 (by decide), k9 r9 (by decide),
      k8 r9 (by decide), k7 r9 (by decide), k6 r9 (by decide)]; exact v5_9
  obtain ⟨s21, hs21, pc21, r21_11, k21, d21⟩ := step16_imm code input pc20 rfl (by rw [hSz]; decide)
  have v21_11 : (reg s21 r11).val = 24 := by rw [r21_11]
  have v21_N : (reg s21 rN).val = n := by rw [k21 rN (by decide), s20_low rN (by decide)]; exact h0_N
  obtain ⟨s22, hs22, pc22, r22_11, k22, d22⟩ := step16_add code input pc21 rfl (by rw [hSz]; decide)
  have v22_11 : (reg s22 r11).val = 24 + n := by
    rw [r22_11, add_no_wrap _ _ (by rw [v21_11, v21_N]; exact h24n), v21_11, v21_N]
  have v22_5 : (reg s22 r5).val = Q := by
    rw [k22 r5 (by decide), k21 r5 (by decide), s20_low r5 (by decide)]; exact h0_5
  obtain ⟨s23, hs23, pc23, r23_11, k23, d23⟩ := step16_add code input pc22 rfl (by rw [hSz]; decide)
  have v23_11 : (reg s23 r11).val = 24 + n + Q := by
    rw [r23_11, add_no_wrap _ _ (by rw [v22_11, v22_5]; exact h24nQ), v22_11, v22_5]
  have v23_5 : (reg s23 r5).val = Q := by rw [k23 r5 (by decide)]; exact v22_5
  obtain ⟨s24, hs24, pc24, r24_11, k24, d24⟩ := step16_add code input pc23 rfl (by rw [hSz]; decide)
  have v24_11 : (reg s24 r11).val = 24 + n + 2 * Q := by
    rw [r24_11, add_no_wrap _ _ (by rw [v23_11, v23_5]; exact h24n2Q), v23_11, v23_5]; omega
  have v24_5 : (reg s24 r5).val = Q := by rw [k24 r5 (by decide)]; exact v23_5
  obtain ⟨s25, hs25, pc25, r25_11, k25, d25⟩ := step16_add code input pc24 rfl (by rw [hSz]; decide)
  have v25_11 : (reg s25 r11).val = 24 + n + 3 * Q := by
    rw [r25_11, add_no_wrap _ _ (by rw [v24_11, v24_5]; exact h24n3Q), v24_11, v24_5]; omega
  have hSteps : Steps code input 25 s0 s25 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.cons hs14 (Steps.cons hs15
          (Steps.cons hs16 (Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19 (Steps.cons hs20
            (Steps.cons hs21 (Steps.cons hs22 (Steps.cons hs23 (Steps.cons hs24
              (Steps.cons hs25 (Steps.zero s25)))))))))))))))))))))))))
  refine ⟨s25, hSteps.halts (step_halt_at (by rw [pc25]; rfl)), pc25,
    by rw [d25, d24, d23, d22, d21, d20, d19Eq], ?_, ?_, ?_, v25_11⟩
  · intro q hq
    have hq11 : q ≠ r11 := by intro e; subst e; exact absurd hq (by decide)
    rw [k25 q hq11, k24 q hq11, k23 q hq11, k22 q hq11, k21 q hq11]; exact s20_low q hq
  · rw [k25 r9 (by decide), k24 r9 (by decide), k23 r9 (by decide), k22 r9 (by decide), k21 r9 (by decide)]
    exact v20_9
  · rw [k25 r10 (by decide), k24 r10 (by decide), k23 r10 (by decide), k22 r10 (by decide), k21 r10 (by decide)]
    exact v20_10

private def packHdrWriteStaticCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r12 r5 r5,
    .add r12 r12 r12,
    .add r13 r12 r5,
    .add r12 r12 r12,
    .add r12 r12 r12,
    .add r13 r12 r13,
    .imm r14 ⟨6, Nat.lt_trans (by decide : 6 < 24) h24⟩,
    .add r13 r13 r14,
    .add r13 r10 r13,
    .imm r14 ⟨9, Nat.lt_trans (by decide : 9 < 24) h24⟩,
    .add r14 r13 r14,
    .loadData r14 r14,
    .imm r12 ⟨12, Nat.lt_trans (by decide : 12 < 24) h24⟩,
    .add r12 r14 r12,
    .imm r15 ⟨hdrGlobalTreeBase, Nat.lt_trans (by decide : hdrGlobalTreeBase < 24) h24⟩,
    .add r15 r9 r15,
    .storeData r15 r11,
    .add r15 r15 rOne,
    .storeData r15 r12,
    .add r15 r15 rOne,
    .storeData r15 r14,
    .imm r15 ⟨hdrRetainedWords, Nat.lt_trans (by decide : hdrRetainedWords < 24) h24⟩,
    .add r15 r9 r15,
    .storeData r15 rZero,
    .halt]

private theorem packHdrWriteStaticCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    (packHdrWriteStaticCode (hi := hi) (hw := hw) h24).size = 25 := rfl

private theorem run_packHdrWriteStatic {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {sb gtArena gtBase Q pHdr : Nat}
    (_hGtFit : gtArena + (21 * Q + 6 + 9) < workCap)
    (hGtLt : gtArena + (21 * Q + 6 + 9) < 2 ^ bits)
    (hSbFit : sb + 24 ≤ workCap) (hSbLt : sb + 24 < 2 ^ bits)
    (hLenLt : pHdr + 12 < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (hPHdr : (s.data[gtArena + (21 * Q + 6) + 9]?).map Fin.val = some pHdr)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h5 : (reg s r5).val = Q)
    (h9 : (reg s r9).val = sb) (h10 : (reg s r10).val = gtArena) (h11 : (reg s r11).val = gtBase) :
    let code := packHdrWriteStaticCode (hi := hi) (hw := hw) h24
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 25 (Phase.initial s) = some ⟨t, 25⟩ ∧
      t.pc = 24 ∧ t.data.size = workCap ∧
      (∀ q : Fin 16, q.val < 12 → reg t q = reg s q) ∧
      (reg t r12).val = pHdr + 12 ∧
      (t.data[sb + hdrGlobalTreeBase]?).map Fin.val = some gtBase ∧
      (t.data[sb + hdrGlobalTreeLen]?).map Fin.val = some (pHdr + 12) ∧
      (t.data[sb + hdrTreeHeader]?).map Fin.val = some pHdr ∧
      (t.data[sb + hdrRetainedWords]?).map Fin.val = some 0 ∧
      (∀ addr, addr ≠ sb + 5 → addr ≠ sb + 6 → addr ≠ sb + 7 → addr ≠ sb + 15 →
        t.data[addr]? = s.data[addr]?) := by
  intro code
  obtain ⟨wH, hwH, hwHv⟩ := word_mem_eq_of_map_val hPHdr
  have hSz : code.size = 25 := rfl
  let s0 := Phase.initial s
  have h0_0 : (reg s0 rZero).val = 0 := h0
  have h0_1 : (reg s0 rOne).val = 1 := h1
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_9 : (reg s0 r9).val = sb := h9
  have h0_10 : (reg s0 r10).val = gtArena := h10
  have h0_11 : (reg s0 r11).val = gtBase := h11
  have hKeep11 : ∀ q : Fin 16, q.val < 12 → q ≠ r12 ∧ q ≠ r13 ∧ q ≠ r14 ∧ q ≠ r15 := fun q hq =>
    ⟨by intro e; subst e; exact absurd hq (by decide), by intro e; subst e; exact absurd hq (by decide),
     by intro e; subst e; exact absurd hq (by decide), by intro e; subst e; exact absurd hq (by decide)⟩
  obtain ⟨s1, hs1, pc1, r1_12, k1, d1⟩ := step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_12 : (reg s1 r12).val = 2 * Q := by rw [r1_12, add_no_wrap _ _ (by rw [h0_5]; omega), h0_5]; omega
  obtain ⟨s2, hs2, pc2, r2_12, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_12 : (reg s2 r12).val = 4 * Q := by rw [r2_12, add_no_wrap _ _ (by rw [v1_12]; omega), v1_12]; omega
  have v2_5 : (reg s2 r5).val = Q := by rw [k2 r5 (by decide), k1 r5 (by decide)]; exact h0_5
  obtain ⟨s3, hs3, pc3, r3_13, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3_13 : (reg s3 r13).val = 5 * Q := by rw [r3_13, add_no_wrap _ _ (by rw [v2_12, v2_5]; omega), v2_12, v2_5]; omega
  have v3_12 : (reg s3 r12).val = 4 * Q := by rw [k3 r12 (by decide)]; exact v2_12
  obtain ⟨s4, hs4, pc4, r4_12, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4_12 : (reg s4 r12).val = 8 * Q := by rw [r4_12, add_no_wrap _ _ (by rw [v3_12]; omega), v3_12]; omega
  obtain ⟨s5, hs5, pc5, r5_12, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_12 : (reg s5 r12).val = 16 * Q := by rw [r5_12, add_no_wrap _ _ (by rw [v4_12]; omega), v4_12]; omega
  have v5_13 : (reg s5 r13).val = 5 * Q := by rw [k5 r13 (by decide), k4 r13 (by decide)]; exact v3_13
  obtain ⟨s6, hs6, pc6, r6_13, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_13 : (reg s6 r13).val = 21 * Q := by rw [r6_13, add_no_wrap _ _ (by rw [v5_12, v5_13]; omega), v5_12, v5_13]; omega
  obtain ⟨s7, hs7, pc7, r7_14, k7, d7⟩ := step16_imm code input pc6 rfl (by rw [hSz]; decide)
  have v7_14 : (reg s7 r14).val = 6 := by rw [r7_14]
  have v7_13 : (reg s7 r13).val = 21 * Q := by rw [k7 r13 (by decide)]; exact v6_13
  obtain ⟨s8, hs8, pc8, r8_13, k8, d8⟩ := step16_add code input pc7 rfl (by rw [hSz]; decide)
  have v8_13 : (reg s8 r13).val = 21 * Q + 6 := by
    rw [r8_13, add_no_wrap _ _ (by rw [v7_13, v7_14]; omega), v7_13, v7_14]
  have s8_low : ∀ q : Fin 16, q.val < 12 → reg s8 q = reg s0 q := fun q hq => by
    have ⟨hn12, hn13, hn14, _⟩ := hKeep11 q hq
    rw [k8 q hn13, k7 q hn14, k6 q hn13, k5 q hn12, k4 q hn12, k3 q hn13, k2 q hn12, k1 q hn12]
  have v8_10 : (reg s8 r10).val = gtArena := by rw [s8_low r10 (by decide)]; exact h0_10
  obtain ⟨s9, hs9, pc9, r9_13, k9, d9⟩ := step16_add code input pc8 rfl (by rw [hSz]; decide)
  have v9_13 : (reg s9 r13).val = gtArena + (21 * Q + 6) := by
    rw [r9_13, add_no_wrap _ _ (by rw [v8_10, v8_13]; omega), v8_10, v8_13]
  obtain ⟨s10, hs10, pc10, r10_14, k10, d10⟩ := step16_imm code input pc9 rfl (by rw [hSz]; decide)
  have v10_14 : (reg s10 r14).val = 9 := by rw [r10_14]
  have v10_13 : (reg s10 r13).val = gtArena + (21 * Q + 6) := by rw [k10 r13 (by decide)]; exact v9_13
  obtain ⟨s11, hs11, pc11, r11_14, k11, d11⟩ := step16_add code input pc10 rfl (by rw [hSz]; decide)
  have v11_14 : (reg s11 r14).val = gtArena + (21 * Q + 6) + 9 := by
    rw [r11_14, add_no_wrap _ _ (by rw [v10_13, v10_14]; omega), v10_13, v10_14]
  have d11Eq : s11.data = s.data := by rw [d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]; rfl
  obtain ⟨s12, hs12, pc12, r12_14, k12, d12⟩ :=
    step16_loadData code input pc11 rfl (by rw [d11Eq, v11_14]; exact hwH) (by rw [hSz]; decide)
  have v12_14 : (reg s12 r14).val = pHdr := by rw [r12_14, hwHv]
  obtain ⟨s13, hs13, pc13, r13_12, k13, d13⟩ := step16_imm code input pc12 rfl (by rw [hSz]; decide)
  have v13_12 : (reg s13 r12).val = 12 := by rw [r13_12]
  have v13_14 : (reg s13 r14).val = pHdr := by rw [k13 r14 (by decide)]; exact v12_14
  obtain ⟨s14, hs14, pc14, r14_12, k14, d14⟩ := step16_add code input pc13 rfl (by rw [hSz]; decide)
  have v14_12 : (reg s14 r12).val = pHdr + 12 := by
    rw [r14_12, add_no_wrap _ _ (by rw [v13_14, v13_12]; exact hLenLt), v13_14, v13_12]
  have s14_low : ∀ q : Fin 16, q.val < 12 → reg s14 q = reg s0 q := fun q hq => by
    have ⟨hn12, hn13, hn14, _⟩ := hKeep11 q hq
    rw [k14 q hn12, k13 q hn12, k12 q hn14, k11 q hn14, k10 q hn14, k9 q hn13]; exact s8_low q hq
  have v14_9 : (reg s14 r9).val = sb := by rw [s14_low r9 (by decide)]; exact h0_9
  have v14_14 : (reg s14 r14).val = pHdr := by rw [k14 r14 (by decide)]; exact v13_14
  obtain ⟨s15, hs15, pc15, r15_15, k15, d15⟩ := step16_imm code input pc14 rfl (by rw [hSz]; decide)
  have v15_15 : (reg s15 r15).val = 5 := by rw [r15_15]
  have v15_9 : (reg s15 r9).val = sb := by rw [k15 r9 (by decide)]; exact v14_9
  obtain ⟨s16, hs16, pc16, r16_15, k16, d16⟩ := step16_add code input pc15 rfl (by rw [hSz]; decide)
  have v16_15 : (reg s16 r15).val = sb + 5 := by
    rw [r16_15, add_no_wrap _ _ (by rw [v15_9, v15_15]; omega), v15_9, v15_15]
  have d16Eq : s16.data = s.data := by rw [d16, d15, d14, d13, d12, d11Eq]
  have b16_15 : (reg s16 r15).val < s16.data.size := by rw [d16Eq, hsz, v16_15]; omega
  obtain ⟨s17, hs17, pc17, kr17, d17⟩ := step16_storeData code input pc16 rfl (by rw [hSz]; decide) b16_15
  have v17_15 : (reg s17 r15).val = sb + 5 := by rw [reg_of_regs_eq kr17 r15, v16_15]
  have v17_1 : (reg s17 rOne).val = 1 := by
    rw [reg_of_regs_eq kr17 rOne, k16 rOne (by decide), k15 rOne (by decide), s14_low rOne (by decide)]; exact h0_1
  obtain ⟨s18, hs18, pc18, r18_15, k18, d18⟩ := step16_add code input pc17 rfl (by rw [hSz]; decide)
  have v18_15 : (reg s18 r15).val = sb + 6 := by
    rw [r18_15, add_no_wrap _ _ (by rw [v17_15, v17_1]; omega), v17_15, v17_1]
  have b18_15 : (reg s18 r15).val < s18.data.size := by
    rw [d18, d17, Array.size_set, d16Eq, hsz, v18_15]; omega
  obtain ⟨s19, hs19, pc19, kr19, d19⟩ := step16_storeData code input pc18 rfl (by rw [hSz]; decide) b18_15
  have v19_15 : (reg s19 r15).val = sb + 6 := by rw [reg_of_regs_eq kr19 r15, v18_15]
  have v19_1 : (reg s19 rOne).val = 1 := by rw [reg_of_regs_eq kr19 rOne, k18 rOne (by decide), v17_1]
  obtain ⟨s20, hs20, pc20, r20_15, k20, d20⟩ := step16_add code input pc19 rfl (by rw [hSz]; decide)
  have v20_15 : (reg s20 r15).val = sb + 7 := by
    rw [r20_15, add_no_wrap _ _ (by rw [v19_15, v19_1]; omega), v19_15, v19_1]
  have b20_15 : (reg s20 r15).val < s20.data.size := by
    rw [d20, d19, Array.size_set, d18, d17, Array.size_set, d16Eq, hsz, v20_15]; omega
  obtain ⟨s21, hs21, pc21, kr21, d21⟩ := step16_storeData code input pc20 rfl (by rw [hSz]; decide) b20_15
  obtain ⟨s22, hs22, pc22, r22_15, k22, d22⟩ := step16_imm code input pc21 rfl (by rw [hSz]; decide)
  have v22_15 : (reg s22 r15).val = 15 := by rw [r22_15]
  have v22_9 : (reg s22 r9).val = sb := by
    rw [k22 r9 (by decide), reg_of_regs_eq kr21 r9, k20 r9 (by decide), reg_of_regs_eq kr19 r9,
      k18 r9 (by decide), reg_of_regs_eq kr17 r9, k16 r9 (by decide), v15_9]
  obtain ⟨s23, hs23, pc23, r23_15, k23, d23⟩ := step16_add code input pc22 rfl (by rw [hSz]; decide)
  have v23_15 : (reg s23 r15).val = sb + 15 := by
    rw [r23_15, add_no_wrap _ _ (by rw [v22_9, v22_15]; omega), v22_9, v22_15]
  have b23_15 : (reg s23 r15).val < s23.data.size := by
    rw [d23, d22, d21, Array.size_set, d20, d19, Array.size_set, d18, d17, Array.size_set, d16Eq, hsz, v23_15]; omega
  obtain ⟨s24, hs24, pc24, kr24, d24⟩ := step16_storeData code input pc23 rfl (by rw [hSz]; decide) b23_15
  have hSteps : Steps code input 24 s0 s24 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.cons hs14 (Steps.cons hs15
          (Steps.cons hs16 (Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19 (Steps.cons hs20
            (Steps.cons hs21 (Steps.cons hs22 (Steps.cons hs23 (Steps.cons hs24 (Steps.zero s24))))))))))))))))))))))))
  have s24_keep : ∀ q : Fin 16, q ≠ r15 → reg s24 q = reg s14 q := fun q hq => by
    rw [reg_of_regs_eq kr24 q, k23 q hq, k22 q hq, reg_of_regs_eq kr21 q, k20 q hq,
      reg_of_regs_eq kr19 q, k18 q hq, reg_of_regs_eq kr17 q, k16 q hq, k15 q hq]
  have v16_11 : (reg s16 r11).val = gtBase := by
    rw [k16 r11 (by decide), k15 r11 (by decide), s14_low r11 (by decide)]; exact h0_11
  have v18_12 : (reg s18 r12).val = pHdr + 12 := by
    rw [k18 r12 (by decide), reg_of_regs_eq kr17 r12, k16 r12 (by decide), k15 r12 (by decide)]; exact v14_12
  have v20_14 : (reg s20 r14).val = pHdr := by
    rw [k20 r14 (by decide), reg_of_regs_eq kr19 r14, k18 r14 (by decide), reg_of_regs_eq kr17 r14,
      k16 r14 (by decide), k15 r14 (by decide)]; exact v14_14
  have v23_0 : (reg s23 rZero).val = 0 := by
    rw [k23 rZero (by decide), k22 rZero (by decide), reg_of_regs_eq kr21 rZero, k20 rZero (by decide),
      reg_of_regs_eq kr19 rZero, k18 rZero (by decide), reg_of_regs_eq kr17 rZero, k16 rZero (by decide),
      k15 rZero (by decide), s14_low rZero (by decide)]; exact h0_0
  have hAt : ∀ a, s24.data[a]? =
      if a = sb + 15 then some (reg s23 rZero) else
      if a = sb + 7 then some (reg s20 r14) else
      if a = sb + 6 then some (reg s18 r12) else
      if a = sb + 5 then some (reg s16 r11) else s.data[a]? := by
    intro a
    rw [d24, mem_set_getElem?, d23, d22, d21, mem_set_getElem?, d20, d19, mem_set_getElem?,
      d18, d17, mem_set_getElem?, d16Eq, v23_15, v20_15, v18_15, v16_15]
  refine ⟨s24, hSteps.halts (step_halt_at (by rw [pc24]; rfl)), pc24,
    by rw [d24, Array.size_set, d23, d22, d21, Array.size_set, d20, d19, Array.size_set,
      d18, d17, Array.size_set, d16Eq, hsz],
    ?_, by rw [s24_keep r12 (by decide)]; exact v14_12, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [s24_keep q (by intro e; subst e; exact absurd hq (by decide))]; exact s14_low q hq
  · rw [hAt (sb + 5), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, Option.map_some, v16_11]
  · rw [hAt (sb + 6), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      Option.map_some, v18_12]
  · rw [hAt (sb + 7), ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v20_14]
  · rw [hAt (sb + 15), ite_eq_left rfl, Option.map_some, v23_0]
  · intro addr h5' h6' h7' h15'
    rw [hAt addr, ite_eq_right h15', ite_eq_right h7', ite_eq_right h6', ite_eq_right h5']

private def packHdrWriteSlotsACode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.imm r13 ⟨24, h24⟩,
    .imm r14 ⟨hdrOrigToDense, Nat.lt_trans (by decide : hdrOrigToDense < 24) h24⟩,
    .add r14 r9 r14,
    .storeData r14 r13,
    .add r13 r13 rN,
    .add r14 r14 rOne,
    .storeData r14 r13,
    .add r13 r13 r5,
    .imm r14 ⟨hdrSelfSlot, Nat.lt_trans (by decide : hdrSelfSlot < 24) h24⟩,
    .add r14 r9 r14,
    .storeData r14 r13,
    .add r13 r13 r5,
    .imm r14 ⟨hdrOwnerCountBase, Nat.lt_trans (by decide : hdrOwnerCountBase < 24) h24⟩,
    .add r14 r9 r14,
    .storeData r14 r13,
    .add r13 r11 r5,
    .imm r14 ⟨hdrDepthBase, Nat.lt_trans (by decide : hdrDepthBase < 24) h24⟩,
    .add r14 r9 r14,
    .storeData r14 r13,
    .add r13 r5 r5,
    .add r13 r13 r13,
    .add r13 r11 r13,
    .imm r14 ⟨hdrEntryBase, Nat.lt_trans (by decide : hdrEntryBase < 24) h24⟩,
    .add r14 r9 r14,
    .storeData r14 r13,
    .add r13 r13 r5,
    .add r14 r14 rOne,
    .storeData r14 r13,
    .add r13 r11 r12,
    .imm r14 ⟨hdrOwnerDir, Nat.lt_trans (by decide : hdrOwnerDir < 24) h24⟩,
    .add r14 r9 r14,
    .storeData r14 r13,
    .halt]

private theorem packHdrWriteSlotsACode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    (packHdrWriteSlotsACode (hi := hi) (hw := hw) h24).size = 33 := rfl

private theorem packHdrWriteSlotsA_arith {sb gtBase gtLen n Q workCap bits : Nat}
    (hSbFit : sb + 24 ≤ workCap) (hSbLt : sb + 24 < 2 ^ bits)
    (hValLt : gtBase + gtLen < 2 ^ bits) (hStopLt : gtBase + 5 * Q < 2 ^ bits)
    (hnLt : 24 + n + 2 * Q ≤ gtBase + gtLen) :
    (24 + n < 2 ^ bits ∧ 24 + n + Q < 2 ^ bits ∧ 24 + n + Q + Q < 2 ^ bits) ∧
    (gtBase + Q < 2 ^ bits ∧ gtBase + 4 * Q < 2 ^ bits ∧ gtBase + 4 * Q + Q < 2 ^ bits) ∧
    (sb + 3 < 2 ^ bits ∧ sb + 4 < 2 ^ bits ∧ sb + 14 < 2 ^ bits ∧ sb + 16 < 2 ^ bits ∧
     sb + 17 < 2 ^ bits ∧ sb + 18 < 2 ^ bits ∧ sb + 19 < 2 ^ bits ∧ sb + 20 < 2 ^ bits) ∧
    (sb + 3 < workCap ∧ sb + 4 < workCap ∧ sb + 14 < workCap ∧ sb + 16 < workCap ∧
     sb + 17 < workCap ∧ sb + 18 < workCap ∧ sb + 19 < workCap ∧ sb + 20 < workCap) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega

private theorem run_packHdrWriteSlotsA {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {sb gtBase gtLen n Q : Nat}
    (hSbFit : sb + 24 ≤ workCap) (hSbLt : sb + 24 < 2 ^ bits)
    (hValLt : gtBase + gtLen < 2 ^ bits) (hStopLt : gtBase + 5 * Q < 2 ^ bits)
    (hnLt : 24 + n + 2 * Q ≤ gtBase + gtLen)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (h1 : (reg s rOne).val = 1) (hN : (reg s rN).val = n) (h5 : (reg s r5).val = Q)
    (h9 : (reg s r9).val = sb) (h11 : (reg s r11).val = gtBase) (h12 : (reg s r12).val = gtLen) :
    let code := packHdrWriteSlotsACode (hi := hi) (hw := hw) h24
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 33 (Phase.initial s) = some ⟨t, 33⟩ ∧
      t.pc = 32 ∧ t.data.size = workCap ∧
      (∀ q : Fin 16, q.val < 13 → reg t q = reg s q) ∧
      (t.data[sb + hdrOrigToDense]?).map Fin.val = some 24 ∧
      (t.data[sb + hdrDenseToOrig]?).map Fin.val = some (24 + n) ∧
      (t.data[sb + hdrSelfSlot]?).map Fin.val = some (24 + n + Q) ∧
      (t.data[sb + hdrOwnerCountBase]?).map Fin.val = some (24 + n + 2 * Q) ∧
      (t.data[sb + hdrDepthBase]?).map Fin.val = some (gtBase + Q) ∧
      (t.data[sb + hdrEntryBase]?).map Fin.val = some (gtBase + 4 * Q) ∧
      (t.data[sb + hdrStopBase]?).map Fin.val = some (gtBase + 5 * Q) ∧
      (t.data[sb + hdrOwnerDir]?).map Fin.val = some (gtBase + gtLen) ∧
      (∀ addr, addr ≠ sb + 3 → addr ≠ sb + 4 → addr ≠ sb + 14 → addr ≠ sb + 20 →
        addr ≠ sb + 18 → addr ≠ sb + 16 → addr ≠ sb + 17 → addr ≠ sb + 19 →
        t.data[addr]? = s.data[addr]?) := by
  intro code
  have hSz : code.size = 33 := rfl
  have ⟨⟨hValN, hValNQ, hValN2Q⟩, ⟨hGtQ, hGt4Q, hGt5Q⟩,
      ⟨hSb3Lt, hSb4Lt, hSb14Lt, hSb16Lt, hSb17Lt, hSb18Lt, hSb19Lt, hSb20Lt⟩,
      ⟨hSb3W, hSb4W, hSb14W, hSb16W, hSb17W, hSb18W, hSb19W, hSb20W⟩⟩ :=
    packHdrWriteSlotsA_arith hSbFit hSbLt hValLt hStopLt hnLt
  let s0 := Phase.initial s
  have h0_1 : (reg s0 rOne).val = 1 := h1
  have h0_N : (reg s0 rN).val = n := hN
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_9 : (reg s0 r9).val = sb := h9
  have h0_11 : (reg s0 r11).val = gtBase := h11
  have h0_12 : (reg s0 r12).val = gtLen := h12
  have hKeep12 : ∀ q : Fin 16, q.val < 13 → q ≠ r13 ∧ q ≠ r14 := fun q hq =>
    ⟨by intro e; subst e; exact absurd hq (by decide), by intro e; subst e; exact absurd hq (by decide)⟩
  obtain ⟨s1, hs1, pc1, r1_13, k1, d1⟩ := step16_imm code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_13 : (reg s1 r13).val = 24 := by rw [r1_13]
  obtain ⟨s2, hs2, pc2, r2_14, k2, d2⟩ := step16_imm code input pc1 rfl (by rw [hSz]; decide)
  have v2_14 : (reg s2 r14).val = 3 := by rw [r2_14]
  have v2_9 : (reg s2 r9).val = sb := by rw [k2 r9 (by decide), k1 r9 (by decide)]; exact h0_9
  obtain ⟨s3, hs3, pc3, r3_14, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3_14 : (reg s3 r14).val = sb + 3 := by rw [r3_14, add_no_wrap _ _ (by rw [v2_9, v2_14]; exact hSb3Lt), v2_9, v2_14]
  have d3Eq : s3.data = s.data := by rw [d3, d2, d1]; rfl
  have b3_14 : (reg s3 r14).val < s3.data.size := by rw [d3Eq, hsz, v3_14]; exact hSb3W
  obtain ⟨s4, hs4, pc4, kr4, d4⟩ := step16_storeData code input pc3 rfl (by rw [hSz]; decide) b3_14
  have v4_13 : (reg s4 r13).val = 24 := by
    rw [reg_of_regs_eq kr4 r13, k3 r13 (by decide), k2 r13 (by decide)]; exact v1_13
  have v4_N : (reg s4 rN).val = n := by
    rw [reg_of_regs_eq kr4 rN, k3 rN (by decide), k2 rN (by decide), k1 rN (by decide)]; exact h0_N
  obtain ⟨s5, hs5, pc5, r5_13, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_13 : (reg s5 r13).val = 24 + n := by
    rw [r5_13, add_no_wrap _ _ (by rw [v4_13, v4_N]; exact hValN), v4_13, v4_N]
  have v5_14 : (reg s5 r14).val = sb + 3 := by rw [k5 r14 (by decide), reg_of_regs_eq kr4 r14, v3_14]
  have v5_1 : (reg s5 rOne).val = 1 := by
    rw [k5 rOne (by decide), reg_of_regs_eq kr4 rOne, k3 rOne (by decide), k2 rOne (by decide), k1 rOne (by decide)]; exact h0_1
  obtain ⟨s6, hs6, pc6, r6_14, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_14 : (reg s6 r14).val = sb + 4 := by
    rw [r6_14, add_no_wrap _ _ (by rw [v5_14, v5_1]; exact hSb4Lt), v5_14, v5_1]
  have b6_14 : (reg s6 r14).val < s6.data.size := by
    rw [d6, d5, d4, Array.size_set, d3Eq, hsz, v6_14]; exact hSb4W
  obtain ⟨s7, hs7, pc7, kr7, d7⟩ := step16_storeData code input pc6 rfl (by rw [hSz]; decide) b6_14
  have v7_13 : (reg s7 r13).val = 24 + n := by rw [reg_of_regs_eq kr7 r13, k6 r13 (by decide)]; exact v5_13
  have v7_5 : (reg s7 r5).val = Q := by
    rw [reg_of_regs_eq kr7 r5, k6 r5 (by decide), k5 r5 (by decide), reg_of_regs_eq kr4 r5,
      k3 r5 (by decide), k2 r5 (by decide), k1 r5 (by decide)]; exact h0_5
  obtain ⟨s8, hs8, pc8, r8_13, k8, d8⟩ := step16_add code input pc7 rfl (by rw [hSz]; decide)
  have v8_13 : (reg s8 r13).val = 24 + n + Q := by
    rw [r8_13, add_no_wrap _ _ (by rw [v7_13, v7_5]; exact hValNQ), v7_13, v7_5]
  obtain ⟨s9, hs9, pc9, r9_14, k9, d9⟩ := step16_imm code input pc8 rfl (by rw [hSz]; decide)
  have v9_14 : (reg s9 r14).val = 14 := by rw [r9_14]
  have v9_9 : (reg s9 r9).val = sb := by
    rw [k9 r9 (by decide), k8 r9 (by decide), reg_of_regs_eq kr7 r9, k6 r9 (by decide),
      k5 r9 (by decide), reg_of_regs_eq kr4 r9, k3 r9 (by decide)]; exact v2_9
  obtain ⟨s10, hs10, pc10, r10_14, k10, d10⟩ := step16_add code input pc9 rfl (by rw [hSz]; decide)
  have v10_14 : (reg s10 r14).val = sb + 14 := by
    rw [r10_14, add_no_wrap _ _ (by rw [v9_9, v9_14]; exact hSb14Lt), v9_9, v9_14]
  have b10_14 : (reg s10 r14).val < s10.data.size := by
    rw [d10, d9, d8, d7, Array.size_set, d6, d5, d4, Array.size_set, d3Eq, hsz, v10_14]; exact hSb14W
  obtain ⟨s11, hs11, pc11, kr11, d11⟩ := step16_storeData code input pc10 rfl (by rw [hSz]; decide) b10_14
  have v11_13 : (reg s11 r13).val = 24 + n + Q := by
    rw [reg_of_regs_eq kr11 r13, k10 r13 (by decide), k9 r13 (by decide)]; exact v8_13
  have v11_5 : (reg s11 r5).val = Q := by
    rw [reg_of_regs_eq kr11 r5, k10 r5 (by decide), k9 r5 (by decide), k8 r5 (by decide)]; exact v7_5
  obtain ⟨s12, hs12, pc12, r12_13, k12, d12⟩ := step16_add code input pc11 rfl (by rw [hSz]; decide)
  have v12_13 : (reg s12 r13).val = 24 + n + 2 * Q := by
    rw [r12_13, add_no_wrap _ _ (by rw [v11_13, v11_5]; exact hValN2Q), v11_13, v11_5]; omega
  obtain ⟨s13, hs13, pc13, r13_14, k13, d13⟩ := step16_imm code input pc12 rfl (by rw [hSz]; decide)
  have v13_14 : (reg s13 r14).val = 20 := by rw [r13_14]
  have v13_9 : (reg s13 r9).val = sb := by
    rw [k13 r9 (by decide), k12 r9 (by decide), reg_of_regs_eq kr11 r9, k10 r9 (by decide)]; exact v9_9
  obtain ⟨s14, hs14, pc14, r14_14, k14, d14⟩ := step16_add code input pc13 rfl (by rw [hSz]; decide)
  have v14_14 : (reg s14 r14).val = sb + 20 := by
    rw [r14_14, add_no_wrap _ _ (by rw [v13_9, v13_14]; exact hSb20Lt), v13_9, v13_14]
  have b14_14 : (reg s14 r14).val < s14.data.size := by
    rw [d14, d13, d12, d11, Array.size_set, d10, d9, d8, d7, Array.size_set, d6, d5, d4, Array.size_set, d3Eq, hsz, v14_14]; exact hSb20W
  obtain ⟨s15, hs15, pc15, kr15, d15⟩ := step16_storeData code input pc14 rfl (by rw [hSz]; decide) b14_14
  have s15_low : ∀ q : Fin 16, q.val < 13 → reg s15 q = reg s0 q := fun q hq => by
    have ⟨hn13, hn14⟩ := hKeep12 q hq
    rw [reg_of_regs_eq kr15 q, k14 q hn14, k13 q hn14, k12 q hn13, reg_of_regs_eq kr11 q,
      k10 q hn14, k9 q hn14, k8 q hn13, reg_of_regs_eq kr7 q, k6 q hn14, k5 q hn13,
      reg_of_regs_eq kr4 q, k3 q hn14, k2 q hn14, k1 q hn13]
  have v15_11 : (reg s15 r11).val = gtBase := by rw [s15_low r11 (by decide)]; exact h0_11
  have v15_5 : (reg s15 r5).val = Q := by rw [s15_low r5 (by decide)]; exact h0_5
  have v15_9 : (reg s15 r9).val = sb := by rw [s15_low r9 (by decide)]; exact h0_9
  obtain ⟨s16, hs16, pc16, r16_13, k16, d16⟩ := step16_add code input pc15 rfl (by rw [hSz]; decide)
  have v16_13 : (reg s16 r13).val = gtBase + Q := by
    rw [r16_13, add_no_wrap _ _ (by rw [v15_11, v15_5]; exact hGtQ), v15_11, v15_5]
  obtain ⟨s17, hs17, pc17, r17_14, k17, d17⟩ := step16_imm code input pc16 rfl (by rw [hSz]; decide)
  have v17_14 : (reg s17 r14).val = 18 := by rw [r17_14]
  have v17_9 : (reg s17 r9).val = sb := by rw [k17 r9 (by decide), k16 r9 (by decide)]; exact v15_9
  obtain ⟨s18, hs18, pc18, r18_14, k18, d18⟩ := step16_add code input pc17 rfl (by rw [hSz]; decide)
  have v18_14 : (reg s18 r14).val = sb + 18 := by
    rw [r18_14, add_no_wrap _ _ (by rw [v17_9, v17_14]; exact hSb18Lt), v17_9, v17_14]
  have b18_14 : (reg s18 r14).val < s18.data.size := by
    rw [d18, d17, d16, d15, Array.size_set, d14, d13, d12, d11, Array.size_set, d10, d9, d8,
      d7, Array.size_set, d6, d5, d4, Array.size_set, d3Eq, hsz, v18_14]; exact hSb18W
  obtain ⟨s19, hs19, pc19, kr19, d19⟩ := step16_storeData code input pc18 rfl (by rw [hSz]; decide) b18_14
  have v19_5 : (reg s19 r5).val = Q := by
    rw [reg_of_regs_eq kr19 r5, k18 r5 (by decide), k17 r5 (by decide), k16 r5 (by decide)]; exact v15_5
  obtain ⟨s20, hs20, pc20, r20_13, k20, d20⟩ := step16_add code input pc19 rfl (by rw [hSz]; decide)
  have v20_13 : (reg s20 r13).val = 2 * Q := by rw [r20_13, add_no_wrap _ _ (by rw [v19_5]; omega), v19_5]; omega
  obtain ⟨s21, hs21, pc21, r21_13, k21, d21⟩ := step16_add code input pc20 rfl (by rw [hSz]; decide)
  have v21_13 : (reg s21 r13).val = 4 * Q := by rw [r21_13, add_no_wrap _ _ (by rw [v20_13]; omega), v20_13]; omega
  have v21_11 : (reg s21 r11).val = gtBase := by
    rw [k21 r11 (by decide), k20 r11 (by decide), reg_of_regs_eq kr19 r11, k18 r11 (by decide),
      k17 r11 (by decide), k16 r11 (by decide)]; exact v15_11
  obtain ⟨s22, hs22, pc22, r22_13, k22, d22⟩ := step16_add code input pc21 rfl (by rw [hSz]; decide)
  have v22_13 : (reg s22 r13).val = gtBase + 4 * Q := by
    rw [r22_13, add_no_wrap _ _ (by rw [v21_11, v21_13]; exact hGt4Q), v21_11, v21_13]
  obtain ⟨s23, hs23, pc23, r23_14, k23, d23⟩ := step16_imm code input pc22 rfl (by rw [hSz]; decide)
  have v23_14 : (reg s23 r14).val = 16 := by rw [r23_14]
  have v23_9 : (reg s23 r9).val = sb := by
    rw [k23 r9 (by decide), k22 r9 (by decide), k21 r9 (by decide), k20 r9 (by decide),
      reg_of_regs_eq kr19 r9, k18 r9 (by decide)]; exact v17_9
  obtain ⟨s24, hs24, pc24, r24_14, k24, d24⟩ := step16_add code input pc23 rfl (by rw [hSz]; decide)
  have v24_14 : (reg s24 r14).val = sb + 16 := by
    rw [r24_14, add_no_wrap _ _ (by rw [v23_9, v23_14]; exact hSb16Lt), v23_9, v23_14]
  have b24_14 : (reg s24 r14).val < s24.data.size := by
    rw [d24, d23, d22, d21, d20, d19, Array.size_set, d18, d17, d16, d15, Array.size_set, d14, d13, d12,
      d11, Array.size_set, d10, d9, d8, d7, Array.size_set, d6, d5, d4, Array.size_set, d3Eq, hsz, v24_14]; exact hSb16W
  obtain ⟨s25, hs25, pc25, kr25, d25⟩ := step16_storeData code input pc24 rfl (by rw [hSz]; decide) b24_14
  have v25_13 : (reg s25 r13).val = gtBase + 4 * Q := by
    rw [reg_of_regs_eq kr25 r13, k24 r13 (by decide), k23 r13 (by decide)]; exact v22_13
  have v25_5 : (reg s25 r5).val = Q := by
    rw [reg_of_regs_eq kr25 r5, k24 r5 (by decide), k23 r5 (by decide), k22 r5 (by decide),
      k21 r5 (by decide), k20 r5 (by decide)]; exact v19_5
  obtain ⟨s26, hs26, pc26, r26_13, k26, d26⟩ := step16_add code input pc25 rfl (by rw [hSz]; decide)
  have v26_13 : (reg s26 r13).val = gtBase + 5 * Q := by
    rw [r26_13, add_no_wrap _ _ (by rw [v25_13, v25_5]; exact hGt5Q), v25_13, v25_5]; omega
  have v26_14 : (reg s26 r14).val = sb + 16 := by
    rw [k26 r14 (by decide), reg_of_regs_eq kr25 r14, v24_14]
  have v26_1 : (reg s26 rOne).val = 1 := by
    rw [k26 rOne (by decide), reg_of_regs_eq kr25 rOne, k24 rOne (by decide), k23 rOne (by decide),
      k22 rOne (by decide), k21 rOne (by decide), k20 rOne (by decide), reg_of_regs_eq kr19 rOne,
      k18 rOne (by decide), k17 rOne (by decide), k16 rOne (by decide), s15_low rOne (by decide)]; exact h0_1
  obtain ⟨s27, hs27, pc27, r27_14, k27, d27⟩ := step16_add code input pc26 rfl (by rw [hSz]; decide)
  have v27_14 : (reg s27 r14).val = sb + 17 := by
    rw [r27_14, add_no_wrap _ _ (by rw [v26_14, v26_1]; exact hSb17Lt), v26_14, v26_1]
  have b27_14 : (reg s27 r14).val < s27.data.size := by
    rw [d27, d26, d25, Array.size_set, d24, d23, d22, d21, d20, d19, Array.size_set, d18, d17, d16, d15,
      Array.size_set, d14, d13, d12, d11, Array.size_set, d10, d9, d8, d7, Array.size_set, d6, d5, d4,
      Array.size_set, d3Eq, hsz, v27_14]; exact hSb17W
  obtain ⟨s28, hs28, pc28, kr28, d28⟩ := step16_storeData code input pc27 rfl (by rw [hSz]; decide) b27_14
  have s28_low : ∀ q : Fin 16, q.val < 13 → reg s28 q = reg s0 q := fun q hq => by
    have ⟨hn13, hn14⟩ := hKeep12 q hq
    rw [reg_of_regs_eq kr28 q, k27 q hn14, k26 q hn13, reg_of_regs_eq kr25 q, k24 q hn14, k23 q hn14,
      k22 q hn13, k21 q hn13, k20 q hn13, reg_of_regs_eq kr19 q, k18 q hn14, k17 q hn14, k16 q hn13]
    exact s15_low q hq
  have v28_11 : (reg s28 r11).val = gtBase := by rw [s28_low r11 (by decide)]; exact h0_11
  have v28_12 : (reg s28 r12).val = gtLen := by rw [s28_low r12 (by decide)]; exact h0_12
  have v28_9 : (reg s28 r9).val = sb := by rw [s28_low r9 (by decide)]; exact h0_9
  obtain ⟨s29, hs29, pc29, r29_13, k29, d29⟩ := step16_add code input pc28 rfl (by rw [hSz]; decide)
  have v29_13 : (reg s29 r13).val = gtBase + gtLen := by
    rw [r29_13, add_no_wrap _ _ (by rw [v28_11, v28_12]; exact hValLt), v28_11, v28_12]
  obtain ⟨s30, hs30, pc30, r30_14, k30, d30⟩ := step16_imm code input pc29 rfl (by rw [hSz]; decide)
  have v30_14 : (reg s30 r14).val = 19 := by rw [r30_14]
  have v30_9 : (reg s30 r9).val = sb := by rw [k30 r9 (by decide), k29 r9 (by decide)]; exact v28_9
  obtain ⟨s31, hs31, pc31, r31_14, k31, d31⟩ := step16_add code input pc30 rfl (by rw [hSz]; decide)
  have v31_14 : (reg s31 r14).val = sb + 19 := by
    rw [r31_14, add_no_wrap _ _ (by rw [v30_9, v30_14]; exact hSb19Lt), v30_9, v30_14]
  have b31_14 : (reg s31 r14).val < s31.data.size := by
    rw [d31, d30, d29, d28, Array.size_set, d27, d26, d25, Array.size_set, d24, d23, d22, d21, d20, d19,
      Array.size_set, d18, d17, d16, d15, Array.size_set, d14, d13, d12, d11, Array.size_set, d10, d9, d8,
      d7, Array.size_set, d6, d5, d4, Array.size_set, d3Eq, hsz, v31_14]; exact hSb19W
  obtain ⟨s32, hs32, pc32, kr32, d32⟩ := step16_storeData code input pc31 rfl (by rw [hSz]; decide) b31_14
  have hSteps : Steps code input 32 s0 s32 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.cons hs14 (Steps.cons hs15
          (Steps.cons hs16 (Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19 (Steps.cons hs20
            (Steps.cons hs21 (Steps.cons hs22 (Steps.cons hs23 (Steps.cons hs24 (Steps.cons hs25
              (Steps.cons hs26 (Steps.cons hs27 (Steps.cons hs28 (Steps.cons hs29 (Steps.cons hs30
                (Steps.cons hs31 (Steps.cons hs32 (Steps.zero s32))))))))))))))))))))))))))))))))
  have v31_13 : (reg s31 r13).val = gtBase + gtLen := by
    rw [k31 r13 (by decide), k30 r13 (by decide)]; exact v29_13
  have v27_13 : (reg s27 r13).val = gtBase + 5 * Q := by rw [k27 r13 (by decide)]; exact v26_13
  have v24_13 : (reg s24 r13).val = gtBase + 4 * Q := by rw [k24 r13 (by decide), k23 r13 (by decide)]; exact v22_13
  have v18_13 : (reg s18 r13).val = gtBase + Q := by rw [k18 r13 (by decide), k17 r13 (by decide)]; exact v16_13
  have v14_13 : (reg s14 r13).val = 24 + n + 2 * Q := by rw [k14 r13 (by decide), k13 r13 (by decide)]; exact v12_13
  have v10_13 : (reg s10 r13).val = 24 + n + Q := by rw [k10 r13 (by decide), k9 r13 (by decide)]; exact v8_13
  have v6_13 : (reg s6 r13).val = 24 + n := by rw [k6 r13 (by decide)]; exact v5_13
  have v3_13 : (reg s3 r13).val = 24 := by rw [k3 r13 (by decide), k2 r13 (by decide)]; exact v1_13
  have hAt : ∀ a, s32.data[a]? =
      if a = sb + 19 then some (reg s31 r13) else
      if a = sb + 17 then some (reg s27 r13) else
      if a = sb + 16 then some (reg s24 r13) else
      if a = sb + 18 then some (reg s18 r13) else
      if a = sb + 20 then some (reg s14 r13) else
      if a = sb + 14 then some (reg s10 r13) else
      if a = sb + 4 then some (reg s6 r13) else
      if a = sb + 3 then some (reg s3 r13) else s.data[a]? := by
    intro a
    rw [d32, mem_set_getElem?, d31, d30, d29, d28, mem_set_getElem?, d27, d26, d25, mem_set_getElem?,
      d24, d23, d22, d21, d20, d19, mem_set_getElem?, d18, d17, d16, d15, mem_set_getElem?,
      d14, d13, d12, d11, mem_set_getElem?, d10, d9, d8, d7, mem_set_getElem?, d6, d5, d4, mem_set_getElem?, d3Eq]
    rw [v31_14, v27_14, v24_14, v18_14, v14_14, v10_14, v6_14, v3_14]
  refine ⟨s32, hSteps.halts (step_halt_at (by rw [pc32]; rfl)), pc32,
    by rw [d32, Array.size_set, d31, d30, d29, d28, Array.size_set, d27, d26, d25, Array.size_set,
      d24, d23, d22, d21, d20, d19, Array.size_set, d18, d17, d16, d15, Array.size_set,
      d14, d13, d12, d11, Array.size_set, d10, d9, d8, d7, Array.size_set, d6, d5, d4, Array.size_set, d3Eq, hsz],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have ⟨hn13, hn14⟩ := hKeep12 q hq
    rw [reg_of_regs_eq kr32 q, k31 q hn14, k30 q hn14, k29 q hn13]; exact s28_low q hq
  · rw [hAt (sb + 3), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v3_13]
  · rw [hAt (sb + 4), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, Option.map_some, v6_13]
  · rw [hAt (sb + 14), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v10_13]
  · rw [hAt (sb + 20), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v14_13]
  · rw [hAt (sb + 18), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, Option.map_some, v18_13]
  · rw [hAt (sb + 16), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      Option.map_some, v24_13]
  · rw [hAt (sb + 17), ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v27_13]
  · rw [hAt (sb + 19), ite_eq_left rfl, Option.map_some, v31_13]
  · intro addr ha3 ha4 ha14 ha20 ha18 ha16 ha17 ha19
    rw [hAt addr, ite_eq_right ha19, ite_eq_right ha17, ite_eq_right ha16, ite_eq_right ha18,
      ite_eq_right ha20, ite_eq_right ha14, ite_eq_right ha4, ite_eq_right ha3]

private def packHdrWriteEulerCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r14 r5 r5,
    .add r14 r14 r14,
    .add r13 r14 r5,
    .add r14 r14 r14,
    .add r14 r14 r14,
    .add r13 r14 r13,
    .imm r14 ⟨6, Nat.lt_trans (by decide : 6 < 24) h24⟩,
    .add r13 r13 r14,
    .add r13 r10 r13,
    .imm r14 ⟨2, Nat.lt_trans (by decide : 2 < 24) h24⟩,
    .sub r14 r13 r14,
    .loadData r14 r14,
    .imm r15 ⟨hdrFirstBase, Nat.lt_trans (by decide : hdrFirstBase < 24) h24⟩,
    .add r15 r9 r15,
    .storeData r15 r14,
    .sub r14 r13 rOne,
    .loadData r14 r14,
    .add r15 r15 rOne,
    .storeData r15 r14,
    .loadData r14 r13,
    .imm r15 ⟨hdrTourDepth, Nat.lt_trans (by decide : hdrTourDepth < 24) h24⟩,
    .add r15 r9 r15,
    .storeData r15 r14,
    .add r14 r14 r5,
    .add r14 r14 r5,
    .sub r14 r14 rOne,
    .imm r15 ⟨hdrEulerOwner, Nat.lt_trans (by decide : hdrEulerOwner < 24) h24⟩,
    .add r15 r9 r15,
    .storeData r15 r14,
    .imm r14 ⟨3, Nat.lt_trans (by decide : 3 < 24) h24⟩,
    .add r14 r13 r14,
    .loadData r14 r14,
    .add r15 r15 rOne,
    .storeData r15 r14,
    .imm r14 ⟨2, Nat.lt_trans (by decide : 2 < 24) h24⟩,
    .add r14 r13 r14,
    .loadData r14 r14,
    .imm r13 ⟨7, Nat.lt_trans (by decide : 7 < 24) h24⟩,
    .sub r14 r14 r13,
    .add r15 r15 rOne,
    .storeData r15 r14,
    .add r11 r9 r11,
    .halt]

private theorem packHdrWriteEulerCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    (packHdrWriteEulerCode (hi := hi) (hw := hw) h24).size = 43 := rfl

private theorem packHdrWriteEuler_bounds {sb gtArena Q workCap bits : Nat}
    (hQPos : 1 ≤ Q) (hGtLt : gtArena + (21 * Q + 6 + 11) < 2 ^ bits)
    (hDisj : gtArena + (21 * Q + 6 + 11) < sb)
    (hSbFit : sb + 24 ≤ workCap) (hSbLt : sb + 24 < 2 ^ bits) :
    (sb + 8 < workCap ∧ sb + 9 < workCap ∧ sb + 10 < workCap ∧
     sb + 11 < workCap ∧ sb + 12 < workCap ∧ sb + 13 < workCap) ∧
    (sb + 8 < 2 ^ bits ∧ sb + 9 < 2 ^ bits ∧ sb + 10 < 2 ^ bits ∧
     sb + 11 < 2 ^ bits ∧ sb + 12 < 2 ^ bits ∧ sb + 13 < 2 ^ bits) ∧
    (gtArena + (21 * Q + 6 - 1) ≠ sb + 8) ∧
    (gtArena + (21 * Q + 6) ≠ sb + 8 ∧ gtArena + (21 * Q + 6) ≠ sb + 9) ∧
    (gtArena + (21 * Q + 6) + 3 ≠ sb + 8 ∧ gtArena + (21 * Q + 6) + 3 ≠ sb + 9 ∧
     gtArena + (21 * Q + 6) + 3 ≠ sb + 13 ∧ gtArena + (21 * Q + 6) + 3 ≠ sb + 10) ∧
    (gtArena + (21 * Q + 6) + 2 ≠ sb + 8 ∧ gtArena + (21 * Q + 6) + 2 ≠ sb + 9 ∧
     gtArena + (21 * Q + 6) + 2 ≠ sb + 13 ∧ gtArena + (21 * Q + 6) + 2 ≠ sb + 10 ∧
     gtArena + (21 * Q + 6) + 2 ≠ sb + 11) ∧
    (21 * Q + 6 < 2 ^ bits ∧ gtArena + (21 * Q + 6) < 2 ^ bits ∧
     gtArena + (21 * Q + 6) + 3 < 2 ^ bits ∧ gtArena + (21 * Q + 6) + 2 < 2 ^ bits) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega

private theorem run_packHdrWriteEuler {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {sb gtArena gtBase Q pFirst pVisits pTour pMicro pMacro : Nat}
    (hQPos : 1 ≤ Q)
    (_hGtFit : gtArena + (21 * Q + 6 + 11) < workCap)
    (hGtLt : gtArena + (21 * Q + 6 + 11) < 2 ^ bits)
    (hDisjGtSb : gtArena + (21 * Q + 6 + 11) < sb)
    (hSbFit : sb + 24 ≤ workCap) (hSbLt : sb + 24 < 2 ^ bits)
    (hGtBaseLt : sb + gtBase < 2 ^ bits)
    (hEulerOwnerLt : pTour + (2 * Q) < 2 ^ bits)
    (hMacroGe7 : 7 ≤ pMacro)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (hF : (s.data[gtArena + (21 * Q + 6 - 2)]?).map Fin.val = some pFirst)
    (hV : (s.data[gtArena + (21 * Q + 6 - 1)]?).map Fin.val = some pVisits)
    (hTD : (s.data[gtArena + (21 * Q + 6) + 0]?).map Fin.val = some pTour)
    (hLT : (s.data[gtArena + (21 * Q + 6) + 3]?).map Fin.val = some pMicro)
    (hMC : (s.data[gtArena + (21 * Q + 6) + 2]?).map Fin.val = some pMacro)
    (h1 : (reg s rOne).val = 1) (h5 : (reg s r5).val = Q)
    (h9 : (reg s r9).val = sb) (h10 : (reg s r10).val = gtArena) (h11 : (reg s r11).val = gtBase) :
    let code := packHdrWriteEulerCode (hi := hi) (hw := hw) h24
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 43 (Phase.initial s) = some ⟨t, 43⟩ ∧
      t.pc = 42 ∧ t.data.size = workCap ∧
      (∀ q : Fin 16, q.val < 11 → reg t q = reg s q) ∧
      (reg t r11).val = sb + gtBase ∧
      (∀ q : Fin 16, q = r12 → reg t q = reg s q) ∧
      (t.data[sb + hdrFirstBase]?).map Fin.val = some pFirst ∧
      (t.data[sb + hdrVisitBase]?).map Fin.val = some pVisits ∧
      (t.data[sb + hdrTourDepth]?).map Fin.val = some pTour ∧
      (t.data[sb + hdrEulerOwner]?).map Fin.val = some (pTour + (2 * Q - 1)) ∧
      (t.data[sb + hdrMicroBase]?).map Fin.val = some pMicro ∧
      (t.data[sb + hdrEulerControl]?).map Fin.val = some (pMacro - 7) ∧
      (∀ addr, addr ≠ sb + 8 → addr ≠ sb + 9 → addr ≠ sb + 10 → addr ≠ sb + 11 →
        addr ≠ sb + 12 → addr ≠ sb + 13 → t.data[addr]? = s.data[addr]?) := by
  intro code
  obtain ⟨wF, hwF, hwFv⟩ := word_mem_eq_of_map_val hF
  obtain ⟨wV, hwV, hwVv⟩ := word_mem_eq_of_map_val hV
  obtain ⟨wTD, hwTD, hwTDv⟩ := word_mem_eq_of_map_val hTD
  obtain ⟨wLT, hwLT, hwLTv⟩ := word_mem_eq_of_map_val hLT
  obtain ⟨wMC, hwMC, hwMCv⟩ := word_mem_eq_of_map_val hMC
  have hSz : code.size = 43 := rfl
  have ⟨⟨hSb8W, hSb9W, hSb10W, hSb11W, hSb12W, hSb13W⟩,
      ⟨hSb8Lt, hSb9Lt, hSb10Lt, hSb11Lt, hSb12Lt, hSb13Lt⟩,
      hneV, ⟨hneTD1, hneTD2⟩, ⟨hneLT1, hneLT2, hneLT3, hneLT4⟩,
      ⟨hneMC1, hneMC2, hneMC3, hneMC4, hneMC5⟩,
      ⟨h21Q6Lt, hGtDirLt, hGt4Lt, hGt11Lt⟩⟩ :=
    packHdrWriteEuler_bounds hQPos hGtLt hDisjGtSb hSbFit hSbLt
  let s0 := Phase.initial s
  have h0_1 : (reg s0 rOne).val = 1 := h1
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_9 : (reg s0 r9).val = sb := h9
  have h0_10 : (reg s0 r10).val = gtArena := h10
  have h0_11 : (reg s0 r11).val = gtBase := h11
  have hKeep10 : ∀ q : Fin 16, q.val < 11 → q ≠ r13 ∧ q ≠ r14 ∧ q ≠ r15 := fun q hq =>
    ⟨by intro e; subst e; exact absurd hq (by decide), by intro e; subst e; exact absurd hq (by decide),
     by intro e; subst e; exact absurd hq (by decide)⟩
  obtain ⟨s1, hs1, pc1, r1_14, k1, d1⟩ := step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_14 : (reg s1 r14).val = 2 * Q := by rw [r1_14, add_no_wrap _ _ (by rw [h0_5]; omega), h0_5]; omega
  obtain ⟨s2, hs2, pc2, r2_14, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_14 : (reg s2 r14).val = 4 * Q := by rw [r2_14, add_no_wrap _ _ (by rw [v1_14]; omega), v1_14]; omega
  have v2_5 : (reg s2 r5).val = Q := by rw [k2 r5 (by decide), k1 r5 (by decide)]; exact h0_5
  obtain ⟨s3, hs3, pc3, r3_13, k3, d3⟩ := step16_add code input pc2 rfl (by rw [hSz]; decide)
  have v3_13 : (reg s3 r13).val = 5 * Q := by rw [r3_13, add_no_wrap _ _ (by rw [v2_14, v2_5]; omega), v2_14, v2_5]; omega
  have v3_14 : (reg s3 r14).val = 4 * Q := by rw [k3 r14 (by decide)]; exact v2_14
  obtain ⟨s4, hs4, pc4, r4_14, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4_14 : (reg s4 r14).val = 8 * Q := by rw [r4_14, add_no_wrap _ _ (by rw [v3_14]; omega), v3_14]; omega
  obtain ⟨s5, hs5, pc5, r5_14, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_14 : (reg s5 r14).val = 16 * Q := by rw [r5_14, add_no_wrap _ _ (by rw [v4_14]; omega), v4_14]; omega
  have v5_13 : (reg s5 r13).val = 5 * Q := by rw [k5 r13 (by decide), k4 r13 (by decide)]; exact v3_13
  obtain ⟨s6, hs6, pc6, r6_13, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_13 : (reg s6 r13).val = 21 * Q := by rw [r6_13, add_no_wrap _ _ (by rw [v5_14, v5_13]; omega), v5_14, v5_13]; omega
  obtain ⟨s7, hs7, pc7, r7_14, k7, d7⟩ := step16_imm code input pc6 rfl (by rw [hSz]; decide)
  have v7_14 : (reg s7 r14).val = 6 := by rw [r7_14]
  have v7_13 : (reg s7 r13).val = 21 * Q := by rw [k7 r13 (by decide)]; exact v6_13
  obtain ⟨s8, hs8, pc8, r8_13, k8, d8⟩ := step16_add code input pc7 rfl (by rw [hSz]; decide)
  have v8_13 : (reg s8 r13).val = 21 * Q + 6 := by rw [r8_13, add_no_wrap _ _ (by rw [v7_13, v7_14]; omega), v7_13, v7_14]
  have s8_low : ∀ q : Fin 16, q.val < 13 → reg s8 q = reg s0 q := fun q hq => by
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    have hn14 : q ≠ r14 := by intro e; subst e; exact absurd hq (by decide)
    rw [k8 q hn13, k7 q hn14, k6 q hn13, k5 q hn14, k4 q hn14, k3 q hn13, k2 q hn14, k1 q hn14]
  have v8_10 : (reg s8 r10).val = gtArena := by rw [s8_low r10 (by decide)]; exact h0_10
  obtain ⟨s9, hs9, pc9, r9_13, k9, d9⟩ := step16_add code input pc8 rfl (by rw [hSz]; decide)
  have v9_13 : (reg s9 r13).val = gtArena + (21 * Q + 6) := by
    rw [r9_13, add_no_wrap _ _ (by rw [v8_10, v8_13]; omega), v8_10, v8_13]
  obtain ⟨s10, hs10, pc10, r10_14, k10, d10⟩ := step16_imm code input pc9 rfl (by rw [hSz]; decide)
  have v10_14 : (reg s10 r14).val = 2 := by rw [r10_14]
  have v10_13 : (reg s10 r13).val = gtArena + (21 * Q + 6) := by rw [k10 r13 (by decide)]; exact v9_13
  obtain ⟨s11, hs11, pc11, r11_14, k11, d11⟩ := step16_sub code input pc10 rfl (by rw [hSz]; decide)
  have v11_14 : (reg s11 r14).val = gtArena + (21 * Q + 6 - 2) := by
    rw [r11_14, sub_no_wrap _ _ (by rw [v10_13, v10_14]; omega), v10_13, v10_14]; omega
  have d11Eq : s11.data = s.data := by rw [d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]; rfl
  obtain ⟨s12, hs12, pc12, r12_14, k12, d12⟩ :=
    step16_loadData code input pc11 rfl (by rw [d11Eq, v11_14]; exact hwF) (by rw [hSz]; decide)
  have v12_14 : (reg s12 r14).val = pFirst := by rw [r12_14, hwFv]
  obtain ⟨s13, hs13, pc13, r13_15, k13, d13⟩ := step16_imm code input pc12 rfl (by rw [hSz]; decide)
  have v13_15 : (reg s13 r15).val = 8 := by rw [r13_15]
  have s13_low : ∀ q : Fin 16, q.val < 13 → reg s13 q = reg s0 q := fun q hq => by
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    have hn14 : q ≠ r14 := by intro e; subst e; exact absurd hq (by decide)
    have hn15 : q ≠ r15 := by intro e; subst e; exact absurd hq (by decide)
    rw [k13 q hn15, k12 q hn14, k11 q hn14, k10 q hn14, k9 q hn13]; exact s8_low q hq
  have v13_9 : (reg s13 r9).val = sb := by rw [s13_low r9 (by decide)]; exact h0_9
  obtain ⟨s14, hs14, pc14, r14_15, k14, d14⟩ := step16_add code input pc13 rfl (by rw [hSz]; decide)
  have v14_15 : (reg s14 r15).val = sb + 8 := by
    rw [r14_15, add_no_wrap _ _ (by rw [v13_9, v13_15]; exact hSb8Lt), v13_9, v13_15]
  have d14Eq : s14.data = s.data := by rw [d14, d13, d12, d11Eq]
  have b14_15 : (reg s14 r15).val < s14.data.size := by rw [d14Eq, hsz, v14_15]; exact hSb8W
  obtain ⟨s15, hs15, pc15, kr15, d15⟩ := step16_storeData code input pc14 rfl (by rw [hSz]; decide) b14_15
  have v15_13 : (reg s15 r13).val = gtArena + (21 * Q + 6) := by
    rw [reg_of_regs_eq kr15 r13, k14 r13 (by decide), k13 r13 (by decide), k12 r13 (by decide), k11 r13 (by decide)]
    exact v10_13
  have v15_1 : (reg s15 rOne).val = 1 := by
    rw [reg_of_regs_eq kr15 rOne, k14 rOne (by decide), s13_low rOne (by decide)]; exact h0_1
  obtain ⟨s16, hs16, pc16, r16_14, k16, d16⟩ := step16_sub code input pc15 rfl (by rw [hSz]; decide)
  have v16_14 : (reg s16 r14).val = gtArena + (21 * Q + 6 - 1) := by
    rw [r16_14, sub_no_wrap _ _ (by rw [v15_13, v15_1]; omega), v15_13, v15_1]; omega
  have d16Eq : s16.data = s15.data := by rw [d16]
  have hS16_gtV : s16.data[(reg s16 r14).val]? = some wV := by
    rw [d16Eq, d15, mem_set_getElem?, v14_15, v16_14, ite_eq_right hneV, d14Eq]; exact hwV
  obtain ⟨s17, hs17, pc17, r17_14, k17, d17⟩ :=
    step16_loadData code input pc16 rfl hS16_gtV (by rw [hSz]; decide)
  have v17_14 : (reg s17 r14).val = pVisits := by rw [r17_14, hwVv]
  have v17_15 : (reg s17 r15).val = sb + 8 := by
    rw [k17 r15 (by decide), k16 r15 (by decide), reg_of_regs_eq kr15 r15, v14_15]
  have v17_1 : (reg s17 rOne).val = 1 := by
    rw [k17 rOne (by decide), k16 rOne (by decide)]; exact v15_1
  obtain ⟨s18, hs18, pc18, r18_15, k18, d18⟩ := step16_add code input pc17 rfl (by rw [hSz]; decide)
  have v18_15 : (reg s18 r15).val = sb + 9 := by
    rw [r18_15, add_no_wrap _ _ (by rw [v17_15, v17_1]; exact hSb9Lt), v17_15, v17_1]
  have b18_15 : (reg s18 r15).val < s18.data.size := by
    rw [d18, d17, d16, d15, Array.size_set, d14Eq, hsz, v18_15]; exact hSb9W
  obtain ⟨s19, hs19, pc19, kr19, d19⟩ := step16_storeData code input pc18 rfl (by rw [hSz]; decide) b18_15
  have v19_13 : (reg s19 r13).val = gtArena + (21 * Q + 6) := by
    rw [reg_of_regs_eq kr19 r13, k18 r13 (by decide), k17 r13 (by decide), k16 r13 (by decide)]; exact v15_13
  have hS19_gtTD : s19.data[(reg s19 r13).val]? = some wTD := by
    rw [d19, mem_set_getElem?, v18_15, v19_13, ite_eq_right hneTD2,
      d18, d17, d16, d15, mem_set_getElem?, v14_15, ite_eq_right hneTD1, d14Eq]
    exact hwTD
  obtain ⟨s20, hs20, pc20, r20_14, k20, d20⟩ :=
    step16_loadData code input pc19 rfl hS19_gtTD (by rw [hSz]; decide)
  have v20_14 : (reg s20 r14).val = pTour := by rw [r20_14, hwTDv]
  obtain ⟨s21, hs21, pc21, r21_15, k21, d21⟩ := step16_imm code input pc20 rfl (by rw [hSz]; decide)
  have v21_15 : (reg s21 r15).val = 13 := by rw [r21_15]
  have s21_low : ∀ q : Fin 16, q.val < 13 → reg s21 q = reg s0 q := fun q hq => by
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    have hn14 : q ≠ r14 := by intro e; subst e; exact absurd hq (by decide)
    have hn15 : q ≠ r15 := by intro e; subst e; exact absurd hq (by decide)
    rw [k21 q hn15, k20 q hn14, reg_of_regs_eq kr19 q, k18 q hn15, k17 q hn14, k16 q hn14,
      reg_of_regs_eq kr15 q, k14 q hn15]; exact s13_low q hq
  have v21_9 : (reg s21 r9).val = sb := by rw [s21_low r9 (by decide)]; exact h0_9
  obtain ⟨s22, hs22, pc22, r22_15, k22, d22⟩ := step16_add code input pc21 rfl (by rw [hSz]; decide)
  have v22_15 : (reg s22 r15).val = sb + 13 := by
    rw [r22_15, add_no_wrap _ _ (by rw [v21_9, v21_15]; exact hSb13Lt), v21_9, v21_15]
  have b22_15 : (reg s22 r15).val < s22.data.size := by
    rw [d22, d21, d20, d19, Array.size_set, d18, d17, d16, d15, Array.size_set, d14Eq, hsz, v22_15]; exact hSb13W
  obtain ⟨s23, hs23, pc23, kr23, d23⟩ := step16_storeData code input pc22 rfl (by rw [hSz]; decide) b22_15
  have v23_14 : (reg s23 r14).val = pTour := by
    rw [reg_of_regs_eq kr23 r14, k22 r14 (by decide), k21 r14 (by decide)]; exact v20_14
  have v23_5 : (reg s23 r5).val = Q := by
    rw [reg_of_regs_eq kr23 r5, k22 r5 (by decide), s21_low r5 (by decide)]; exact h0_5
  obtain ⟨s24, hs24, pc24, r24_14, k24, d24⟩ := step16_add code input pc23 rfl (by rw [hSz]; decide)
  have v24_14 : (reg s24 r14).val = pTour + Q := by
    rw [r24_14, add_no_wrap _ _ (by rw [v23_14, v23_5]; omega), v23_14, v23_5]
  have v24_5 : (reg s24 r5).val = Q := by rw [k24 r5 (by decide)]; exact v23_5
  obtain ⟨s25, hs25, pc25, r25_14, k25, d25⟩ := step16_add code input pc24 rfl (by rw [hSz]; decide)
  have v25_14 : (reg s25 r14).val = pTour + 2 * Q := by
    rw [r25_14, add_no_wrap _ _ (by rw [v24_14, v24_5]; omega), v24_14, v24_5]; omega
  have v25_1 : (reg s25 rOne).val = 1 := by
    rw [k25 rOne (by decide), k24 rOne (by decide), reg_of_regs_eq kr23 rOne, k22 rOne (by decide),
      s21_low rOne (by decide)]; exact h0_1
  obtain ⟨s26, hs26, pc26, r26_14, k26, d26⟩ := step16_sub code input pc25 rfl (by rw [hSz]; decide)
  have v26_14 : (reg s26 r14).val = pTour + (2 * Q - 1) := by
    rw [r26_14, sub_no_wrap _ _ (by rw [v25_14, v25_1]; omega), v25_14, v25_1]; omega
  have v26_1 : (reg s26 rOne).val = 1 := by rw [k26 rOne (by decide)]; exact v25_1
  obtain ⟨s27, hs27, pc27, r27_15, k27, d27⟩ := step16_imm code input pc26 rfl (by rw [hSz]; decide)
  have v27_15 : (reg s27 r15).val = 10 := by rw [r27_15]
  have v27_9 : (reg s27 r9).val = sb := by
    rw [k27 r9 (by decide), k26 r9 (by decide), k25 r9 (by decide), k24 r9 (by decide),
      reg_of_regs_eq kr23 r9, k22 r9 (by decide)]; exact v21_9
  obtain ⟨s28, hs28, pc28, r28_15, k28, d28⟩ := step16_add code input pc27 rfl (by rw [hSz]; decide)
  have v28_15 : (reg s28 r15).val = sb + 10 := by
    rw [r28_15, add_no_wrap _ _ (by rw [v27_9, v27_15]; exact hSb10Lt), v27_9, v27_15]
  have b28_15 : (reg s28 r15).val < s28.data.size := by
    rw [d28, d27, d26, d25, d24, d23, Array.size_set, d22, d21, d20, d19, Array.size_set,
      d18, d17, d16, d15, Array.size_set, d14Eq, hsz, v28_15]; exact hSb10W
  obtain ⟨s29, hs29, pc29, kr29, d29⟩ := step16_storeData code input pc28 rfl (by rw [hSz]; decide) b28_15
  obtain ⟨s30, hs30, pc30, r30_14, k30, d30⟩ := step16_imm code input pc29 rfl (by rw [hSz]; decide)
  have v30_14 : (reg s30 r14).val = 3 := by rw [r30_14]
  have v30_13 : (reg s30 r13).val = gtArena + (21 * Q + 6) := by
    rw [k30 r13 (by decide), reg_of_regs_eq kr29 r13, k28 r13 (by decide), k27 r13 (by decide),
      k26 r13 (by decide), k25 r13 (by decide), k24 r13 (by decide), reg_of_regs_eq kr23 r13,
      k22 r13 (by decide), k21 r13 (by decide), k20 r13 (by decide)]; exact v19_13
  obtain ⟨s31, hs31, pc31, r31_14, k31, d31⟩ := step16_add code input pc30 rfl (by rw [hSz]; decide)
  have v31_14 : (reg s31 r14).val = gtArena + (21 * Q + 6) + 3 := by
    rw [r31_14, add_no_wrap _ _ (by rw [v30_13, v30_14]; exact hGt4Lt), v30_13, v30_14]
  have d23_sz : s23.data.size = workCap := by
    rw [d23, Array.size_set, d22, d21, d20, d19, Array.size_set, d18, d17, d16, d15, Array.size_set, d14Eq, hsz]
  have hS31_gt4 : s31.data[(reg s31 r14).val]? = some wLT := by
    rw [d31, d30, d29, mem_set_getElem?, v28_15, v31_14, ite_eq_right hneLT4,
      d28, d27, d26, d25, d24, d23, mem_set_getElem?, v22_15, ite_eq_right hneLT3,
      d22, d21, d20, d19, mem_set_getElem?, v18_15, ite_eq_right hneLT2,
      d18, d17, d16, d15, mem_set_getElem?, v14_15, ite_eq_right hneLT1, d14Eq]
    exact hwLT
  obtain ⟨s32, hs32, pc32, r32_14, k32, d32⟩ :=
    step16_loadData code input pc31 rfl hS31_gt4 (by rw [hSz]; decide)
  have v32_14 : (reg s32 r14).val = pMicro := by rw [r32_14, hwLTv]
  have v32_15 : (reg s32 r15).val = sb + 10 := by
    rw [k32 r15 (by decide), k31 r15 (by decide), k30 r15 (by decide), reg_of_regs_eq kr29 r15, v28_15]
  have v32_1 : (reg s32 rOne).val = 1 := by
    rw [k32 rOne (by decide), k31 rOne (by decide), k30 rOne (by decide), reg_of_regs_eq kr29 rOne,
      k28 rOne (by decide), k27 rOne (by decide)]; exact v26_1
  obtain ⟨s33, hs33, pc33, r33_15, k33, d33⟩ := step16_add code input pc32 rfl (by rw [hSz]; decide)
  have v33_15 : (reg s33 r15).val = sb + 11 := by
    rw [r33_15, add_no_wrap _ _ (by rw [v32_15, v32_1]; exact hSb11Lt), v32_15, v32_1]
  have d29_sz : s29.data.size = workCap := by rw [d29, Array.size_set, d28, d27, d26, d25, d24, d23_sz]
  have b33_15 : (reg s33 r15).val < s33.data.size := by rw [d33, d32, d31, d30, d29_sz, v33_15]; exact hSb11W
  obtain ⟨s34, hs34, pc34, kr34, d34⟩ := step16_storeData code input pc33 rfl (by rw [hSz]; decide) b33_15
  obtain ⟨s35, hs35, pc35, r35_14, k35, d35⟩ := step16_imm code input pc34 rfl (by rw [hSz]; decide)
  have v35_14 : (reg s35 r14).val = 2 := by rw [r35_14]
  have v35_13 : (reg s35 r13).val = gtArena + (21 * Q + 6) := by
    rw [k35 r13 (by decide), reg_of_regs_eq kr34 r13, k33 r13 (by decide), k32 r13 (by decide), k31 r13 (by decide)]
    exact v30_13
  obtain ⟨s36, hs36, pc36, r36_14, k36, d36⟩ := step16_add code input pc35 rfl (by rw [hSz]; decide)
  have v36_14 : (reg s36 r14).val = gtArena + (21 * Q + 6) + 2 := by
    rw [r36_14, add_no_wrap _ _ (by rw [v35_13, v35_14]; exact hGt11Lt), v35_13, v35_14]
  have hS36_gt11 : s36.data[(reg s36 r14).val]? = some wMC := by
    rw [d36, d35, d34, mem_set_getElem?, v33_15, v36_14, ite_eq_right hneMC5,
      d33, d32, d31, d30, d29, mem_set_getElem?, v28_15, ite_eq_right hneMC4,
      d28, d27, d26, d25, d24, d23, mem_set_getElem?, v22_15, ite_eq_right hneMC3,
      d22, d21, d20, d19, mem_set_getElem?, v18_15, ite_eq_right hneMC2,
      d18, d17, d16, d15, mem_set_getElem?, v14_15, ite_eq_right hneMC1, d14Eq]
    exact hwMC
  obtain ⟨s37, hs37, pc37, r37_14, k37, d37⟩ :=
    step16_loadData code input pc36 rfl hS36_gt11 (by rw [hSz]; decide)
  have v37_14 : (reg s37 r14).val = pMacro := by rw [r37_14, hwMCv]
  obtain ⟨s38, hs38, pc38, r38_13, k38, d38⟩ := step16_imm code input pc37 rfl (by rw [hSz]; decide)
  have v38_13 : (reg s38 r13).val = 7 := by rw [r38_13]
  have v38_14 : (reg s38 r14).val = pMacro := by rw [k38 r14 (by decide)]; exact v37_14
  obtain ⟨s39, hs39, pc39, r39_14, k39, d39⟩ := step16_sub code input pc38 rfl (by rw [hSz]; decide)
  have v39_14 : (reg s39 r14).val = pMacro - 7 := by
    rw [r39_14, sub_no_wrap _ _ (by rw [v38_14, v38_13]; exact hMacroGe7), v38_14, v38_13]
  have v39_15 : (reg s39 r15).val = sb + 11 := by
    rw [k39 r15 (by decide), k38 r15 (by decide), k37 r15 (by decide), k36 r15 (by decide), k35 r15 (by decide),
      reg_of_regs_eq kr34 r15, v33_15]
  have v39_1 : (reg s39 rOne).val = 1 := by
    rw [k39 rOne (by decide), k38 rOne (by decide), k37 rOne (by decide), k36 rOne (by decide), k35 rOne (by decide),
      reg_of_regs_eq kr34 rOne, k33 rOne (by decide)]; exact v32_1
  obtain ⟨s40, hs40, pc40, r40_15, k40, d40⟩ := step16_add code input pc39 rfl (by rw [hSz]; decide)
  have v40_15 : (reg s40 r15).val = sb + 12 := by
    rw [r40_15, add_no_wrap _ _ (by rw [v39_15, v39_1]; exact hSb12Lt), v39_15, v39_1]
  have d34_sz : s34.data.size = workCap := by rw [d34, Array.size_set, d33, d32, d31, d30, d29_sz]
  have b40_15 : (reg s40 r15).val < s40.data.size := by rw [d40, d39, d38, d37, d36, d35, d34_sz, v40_15]; exact hSb12W
  obtain ⟨s41, hs41, pc41, kr41, d41⟩ := step16_storeData code input pc40 rfl (by rw [hSz]; decide) b40_15
  have s41_low : ∀ q : Fin 16, q.val < 13 → reg s41 q = reg s0 q := fun q hq => by
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    have hn14 : q ≠ r14 := by intro e; subst e; exact absurd hq (by decide)
    have hn15 : q ≠ r15 := by intro e; subst e; exact absurd hq (by decide)
    rw [reg_of_regs_eq kr41 q, k40 q hn15, k39 q hn14, k38 q hn13, k37 q hn14, k36 q hn14, k35 q hn14,
      reg_of_regs_eq kr34 q, k33 q hn15, k32 q hn14, k31 q hn14, k30 q hn14,
      reg_of_regs_eq kr29 q, k28 q hn15, k27 q hn15, k26 q hn14, k25 q hn14, k24 q hn14,
      reg_of_regs_eq kr23 q, k22 q hn15]; exact s21_low q hq
  have v41_9 : (reg s41 r9).val = sb := by rw [s41_low r9 (by decide)]; exact h0_9
  have v41_11 : (reg s41 r11).val = gtBase := by rw [s41_low r11 (by decide)]; exact h0_11
  obtain ⟨s42, hs42, pc42, r42_11, k42, d42⟩ := step16_add code input pc41 rfl (by rw [hSz]; decide)
  have v42_11 : (reg s42 r11).val = sb + gtBase := by
    rw [r42_11, add_no_wrap _ _ (by rw [v41_9, v41_11]; exact hGtBaseLt), v41_9, v41_11]
  have hSteps : Steps code input 42 s0 s42 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.cons hs14 (Steps.cons hs15
          (Steps.cons hs16 (Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19 (Steps.cons hs20
            (Steps.cons hs21 (Steps.cons hs22 (Steps.cons hs23 (Steps.cons hs24 (Steps.cons hs25
              (Steps.cons hs26 (Steps.cons hs27 (Steps.cons hs28 (Steps.cons hs29 (Steps.cons hs30
                (Steps.cons hs31 (Steps.cons hs32 (Steps.cons hs33 (Steps.cons hs34 (Steps.cons hs35
                  (Steps.cons hs36 (Steps.cons hs37 (Steps.cons hs38 (Steps.cons hs39 (Steps.cons hs40
                    (Steps.cons hs41 (Steps.cons hs42 (Steps.zero s42))))))))))))))))))))))))))))))))))))))))))
  have v14_14 : (reg s14 r14).val = pFirst := by rw [k14 r14 (by decide), k13 r14 (by decide)]; exact v12_14
  have v18_14 : (reg s18 r14).val = pVisits := by rw [k18 r14 (by decide)]; exact v17_14
  have v22_14 : (reg s22 r14).val = pTour := by rw [k22 r14 (by decide), k21 r14 (by decide)]; exact v20_14
  have v28_14 : (reg s28 r14).val = pTour + (2 * Q - 1) := by rw [k28 r14 (by decide), k27 r14 (by decide)]; exact v26_14
  have v33_14 : (reg s33 r14).val = pMicro := by rw [k33 r14 (by decide)]; exact v32_14
  have v40_14 : (reg s40 r14).val = pMacro - 7 := by rw [k40 r14 (by decide)]; exact v39_14
  have hAt : ∀ a, s42.data[a]? =
      if a = sb + 12 then some (reg s40 r14) else
      if a = sb + 11 then some (reg s33 r14) else
      if a = sb + 10 then some (reg s28 r14) else
      if a = sb + 13 then some (reg s22 r14) else
      if a = sb + 9 then some (reg s18 r14) else
      if a = sb + 8 then some (reg s14 r14) else s.data[a]? := by
    intro a
    rw [d42, d41, mem_set_getElem?, d40, d39, d38, d37, d36, d35, d34, mem_set_getElem?, d33, d32, d31, d30,
      d29, mem_set_getElem?, d28, d27, d26, d25, d24, d23, mem_set_getElem?, d22, d21, d20,
      d19, mem_set_getElem?, d18, d17, d16, d15, mem_set_getElem?, d14Eq]
    rw [v40_15, v33_15, v28_15, v22_15, v18_15, v14_15]
  refine ⟨s42, hSteps.halts (step_halt_at (by rw [pc42]; rfl)), pc42,
    by rw [d42, d41, Array.size_set, d40, d39, d38, d37, d36, d35, d34, Array.size_set, d33, d32, d31, d30, d29_sz],
    ?_, v42_11, fun q hq => by rw [k42 q (by rw [hq]; decide)]; exact s41_low q (by rw [hq]; decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [k42 q (by intro e; subst e; exact absurd hq (by decide))]; exact s41_low q (by omega)
  · rw [hAt (sb + 8), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v14_14]
  · rw [hAt (sb + 9), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v18_14]
  · rw [hAt (sb + 13), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, Option.map_some, v22_14]
  · rw [hAt (sb + 10), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      Option.map_some, v28_14]
  · rw [hAt (sb + 11), ite_eq_right (by omega), ite_eq_left rfl, Option.map_some, v33_14]
  · rw [hAt (sb + 12), ite_eq_left rfl, Option.map_some, v40_14]
  · intro addr h8' h9' h10' h11' h12' h13'
    rw [hAt addr, ite_eq_right h12', ite_eq_right h11', ite_eq_right h10', ite_eq_right h13',
      ite_eq_right h9', ite_eq_right h8']

private def packHdrZeroDirSetupCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.add r10 r11 r12,
    .add r11 r5 r5,
    .halt]

private theorem packHdrZeroDirSetupCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} :
    (packHdrZeroDirSetupCode (hi := hi) (hw := hw)).size = 3 := rfl

private theorem run_packHdrZeroDirSetup {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {sb gtBase gtLen Q : Nat}
    (hDirLt : sb + (gtBase + gtLen) < 2 ^ bits) (h2QLt : 2 * Q < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (h5 : (reg s r5).val = Q) (h11 : (reg s r11).val = sb + gtBase) (h12 : (reg s r12).val = gtLen) :
    let code := packHdrZeroDirSetupCode (hi := hi) (hw := hw)
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      t.pc = 2 ∧ t.data = s.data ∧
      (∀ q : Fin 16, q.val < 10 → reg t q = reg s q) ∧
      (reg t r10).val = sb + (gtBase + gtLen) ∧ (reg t r11).val = 2 * Q := by
  intro code
  have hSz : code.size = 3 := rfl
  let s0 := Phase.initial s
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_11 : (reg s0 r11).val = sb + gtBase := h11
  have h0_12 : (reg s0 r12).val = gtLen := h12
  obtain ⟨s1, hs1, pc1, r1_10, k1, d1⟩ := step16_add code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_10 : (reg s1 r10).val = sb + (gtBase + gtLen) := by
    rw [r1_10, add_no_wrap _ _ (by rw [h0_11, h0_12]; omega), h0_11, h0_12]; omega
  have v1_5 : (reg s1 r5).val = Q := by rw [k1 r5 (by decide)]; exact h0_5
  obtain ⟨s2, hs2, pc2, r2_11, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_11 : (reg s2 r11).val = 2 * Q := by rw [r2_11, add_no_wrap _ _ (by rw [v1_5]; omega), v1_5]; omega
  have hSteps : Steps code input 2 s0 s2 := Steps.cons hs1 (Steps.cons hs2 (Steps.zero s2))
  refine ⟨s2, hSteps.halts (step_halt_at (by rw [pc2]; rfl)), pc2, by rw [d2, d1]; rfl, ?_,
    by rw [k2 r10 (by decide)]; exact v1_10, v2_11⟩
  intro q hq
  rw [k2 q (by intro e; subst e; exact absurd hq (by decide)),
    k1 q (by intro e; subst e; exact absurd hq (by decide))]; rfl

def packFixedHeaderCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  let p1 := joinHalt (packHdrBaseCode (hi := hi) (hw := hw) h24) (copyRangeCode r10 r11 r12)
    (by rw [packHdrBaseCode_size]; decide)
  let p2 := joinHalt p1 packHdrCopy2SetupCode
    (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide) (by rw [copyRangeCode_size]; decide))
  let p3 := joinHalt p2 (copyRangeCode r10 r11 r12)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy2SetupCode_size]; decide))
  let p4 := joinHalt p3 packHdrCopy3SetupCode
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide)
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy2SetupCode_size]; decide))
      (by rw [copyRangeCode_size]; decide))
  let p5 := joinHalt p4 (copyRangeCode r10 r11 r12)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide)
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy2SetupCode_size]; decide))
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy3SetupCode_size]; decide))
  let p6 := joinHalt p5 packHdrCntSetupCode
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (by rw [packHdrBaseCode_size]; decide) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy2SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy3SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
  let p7 := joinHalt p6 (ownerCountCode r10 r9 r5)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy2SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy3SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCntSetupCode_size]; decide))
  let p8 := joinHalt p7 (packHdrGtCode h24)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy2SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy3SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCntSetupCode_size]; decide)) (by rw [ownerCountCode_size]; decide))
  let p9 := joinHalt p8 (packHdrWriteStaticCode h24)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide)
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy2SetupCode_size]; decide))
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy3SetupCode_size]; decide))
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCntSetupCode_size]; decide))
      (by rw [ownerCountCode_size]; decide)) (by rw [packHdrGtCode_size]; decide))
  let p10 := joinHalt p9 (packHdrWriteSlotsACode h24)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide)
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy2SetupCode_size]; decide))
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy3SetupCode_size]; decide))
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCntSetupCode_size]; decide))
      (by rw [ownerCountCode_size]; decide)) (by rw [packHdrGtCode_size]; decide))
      (by rw [packHdrWriteStaticCode_size]; decide))
  let p11 := joinHalt p10 (packHdrWriteEulerCode h24)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (by rw [packHdrBaseCode_size]; decide) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy2SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy3SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCntSetupCode_size]; decide)) (by rw [ownerCountCode_size]; decide))
      (by rw [packHdrGtCode_size]; decide)) (by rw [packHdrWriteStaticCode_size]; decide))
      (by rw [packHdrWriteSlotsACode_size]; decide))
  let p12 := joinHalt p11 (copyRangeCode r10 r11 r12)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy2SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy3SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCntSetupCode_size]; decide)) (by rw [ownerCountCode_size]; decide))
      (by rw [packHdrGtCode_size]; decide)) (by rw [packHdrWriteStaticCode_size]; decide))
      (by rw [packHdrWriteSlotsACode_size]; decide)) (by rw [packHdrWriteEulerCode_size]; decide))
  let p13 := joinHalt p12 packHdrZeroDirSetupCode
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy2SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCopy3SetupCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrCntSetupCode_size]; decide)) (by rw [ownerCountCode_size]; decide))
      (by rw [packHdrGtCode_size]; decide)) (by rw [packHdrWriteStaticCode_size]; decide))
      (by rw [packHdrWriteSlotsACode_size]; decide)) (by rw [packHdrWriteEulerCode_size]; decide))
      (by rw [copyRangeCode_size]; decide))
  joinHalt p13 (zeroRangeCode r10 r11)
    (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _
      (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (by rw [packHdrBaseCode_size]; decide)
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy2SetupCode_size]; decide))
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCopy3SetupCode_size]; decide))
      (by rw [copyRangeCode_size]; decide)) (by rw [packHdrCntSetupCode_size]; decide))
      (by rw [ownerCountCode_size]; decide)) (by rw [packHdrGtCode_size]; decide))
      (by rw [packHdrWriteStaticCode_size]; decide)) (by rw [packHdrWriteSlotsACode_size]; decide))
      (by rw [packHdrWriteEulerCode_size]; decide)) (by rw [copyRangeCode_size]; decide))
      (by rw [packHdrZeroDirSetupCode_size]; decide))

private theorem packFixedHeader_arith {n m Q treeBase emitBase gtArena pHdr workCap bits : Nat}
    (hQPos : 1 ≤ Q) (hQLe : Q ≤ n)
    (hGtFit : gtArena + (21 * Q + 6 + 11) < workCap)
    (hGtDisj : gtArena + (pHdr + 12) ≤ sealedBaseV14 n m)
    (hGtMin : 21 * Q + 6 + 12 ≤ pHdr + 12)
    (hDisjOrig : 4 * n + Q ≤ sealedBaseV14 n m)
    (hDisjTree : treeBase + 7 * Q + (Q + 1) ≤ sealedBaseV14 n m)
    (hDisjEmit : emitBase + 2 * n + Q ≤ sealedBaseV14 n m)
    (hSbFit : sealedBaseV14 n m + 24 + n + 3 * Q + (pHdr + 12) + 2 * Q ≤ workCap)
    (hBits : workCap < 2 ^ bits) :
    let sb := sealedBaseV14 n m
    let gtBase := 24 + n + 3 * Q
    let gtLen := pHdr + 12
    (sb + 24 ≤ workCap ∧ sb + 24 < 2 ^ bits) ∧
    (3 * n + n ≤ workCap ∧ sb + 24 + n ≤ workCap ∧ (3 * n + n ≤ sb + 24 ∨ sb + 24 + n ≤ 3 * n)) ∧
    (4 * n < 2 ^ bits ∧ sb + 24 + n < 2 ^ bits) ∧
    (4 * n + Q ≤ workCap ∧ sb + 24 + n + Q ≤ workCap ∧ (4 * n + Q ≤ sb + 24 + n ∨ sb + 24 + n + Q ≤ 4 * n)) ∧
    (emitBase < 2 ^ bits ∧ sb + 24 + n + Q < 2 ^ bits) ∧
    (emitBase + Q ≤ workCap ∧ sb + 24 + n + Q + Q ≤ workCap ∧
      (emitBase + Q ≤ sb + 24 + n + Q ∨ sb + 24 + n + Q + Q ≤ emitBase)) ∧
    (treeBase + 7 * Q < 2 ^ bits ∧ sb + 24 + n + 2 * Q < 2 ^ bits) ∧
    (treeBase + 7 * Q + (Q + 1) ≤ workCap ∧ sb + 24 + n + 2 * Q + Q ≤ workCap ∧
      (treeBase + 7 * Q + (Q + 1) ≤ sb + 24 + n + 2 * Q ∨ sb + 24 + n + 2 * Q + Q ≤ treeBase + 7 * Q)) ∧
    (sb + 24 + n + 3 * Q ≤ workCap ∧ sb + 24 + n + 3 * Q < 2 ^ bits) ∧
    (gtArena + (21 * Q + 6 + 9) < workCap ∧ gtArena + (21 * Q + 6 + 9) < 2 ^ bits ∧
     sb + 24 ≤ workCap ∧ sb + 24 < 2 ^ bits ∧ pHdr + 12 < 2 ^ bits) ∧
    (gtBase + gtLen < 2 ^ bits ∧ gtBase + 5 * Q < 2 ^ bits ∧ 24 + n + 2 * Q ≤ gtBase + gtLen) ∧
    (gtArena + (21 * Q + 6 + 11) < 2 ^ bits ∧ gtArena + (21 * Q + 6 + 11) < sb ∧ sb + gtBase < 2 ^ bits) ∧
    (gtArena + gtLen ≤ workCap ∧ sb + gtBase + gtLen ≤ workCap ∧
      (gtArena + gtLen ≤ sb + gtBase ∨ sb + gtBase + gtLen ≤ gtArena)) ∧
    (sb + (gtBase + gtLen) < 2 ^ bits ∧ 2 * Q < 2 ^ bits ∧ sb + (gtBase + gtLen) + 2 * Q ≤ workCap) ∧
    (28 + (7 * n + 3) + 4 + (7 * Q + 3) + 3 + (7 * Q + 3) + 7 + (11 * Q + 3) +
      26 + 25 + 33 + 43 + (7 * gtLen + 3) + 3 + (5 * (2 * Q) + 3) ≤ 15000 * (n + m + 1) + 400) := by
  dsimp only
  have hSbEq : sealedBaseV14 n m = 1500 * (n + m + 1) := rfl
  have hGtLt : pHdr + 12 ≤ 250000 * (n + m + 1) := by omega
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, Or.inl (by omega)⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega, Or.inl (by omega)⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega, Or.inl (by omega)⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega, Or.inl (by omega)⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, Or.inl (by omega)⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
  omega

private theorem packHdr_lt_of_lt_out {a sb x : Nat} (h : a < sb) : a < sb + x :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right sb x)

private theorem packHdr_lt_of_lt_add2 {a sb x y : Nat} (h : a < sb) : a < sb + x + y :=
  Nat.lt_of_lt_of_le h (by omega)

private theorem packHdr_lt_of_lt_add3 {a sb x y z : Nat} (h : a < sb) : a < sb + x + y + z :=
  Nat.lt_of_lt_of_le h (by omega)

private theorem packHdr_ne_add_of_out24 {a sb k : Nat} (hk : k < 24)
    (h : a < sb ∨ sb + 24 ≤ a) : a ≠ sb + k := by
  rcases h with h | h <;> omega

private theorem packHdr_ne_add_of_lt3 {k j : Nat} (hk : k < 3) (hj : 3 ≤ j) : k ≠ j := by omega

private theorem packHdr_ne_sb_add {a b : Nat} (h : a ≠ b) (sb : Nat) : sb + a ≠ sb + b := by omega

private theorem packHdr_hdr10_ne {k j : Nat} (hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 15)
    (hj : j = 3 ∨ j = 4 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨
      j = 14 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20) : k ≠ j := by
  rcases hk with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem packHdr_hdr11_ne {k j : Nat}
    (hk : k = 3 ∨ k = 4 ∨ k = 14 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20)
    (hj : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13) : k ≠ j := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem packHdr_cs_lt_sb {treeBase Q d sb : Nat} (hd : d ≤ Q)
    (hDisj : treeBase + 7 * Q + (Q + 1) ≤ sb) : treeBase + 7 * Q + d < sb := by omega

private theorem packHdr_gt_disj_lt {gtArena j gtLen sb : Nat} (hj : j < gtLen)
    (hDisj : gtArena + gtLen ≤ sb) : gtArena + j < sb := by omega

private theorem packHdr_gt_slot_lt {gtArena Q k gtLen sb : Nat} (hk : k < 12)
    (hMin : 21 * Q + 6 + 12 ≤ gtLen) (hDisj : gtArena + gtLen ≤ sb) :
    gtArena + (21 * Q + 6) + k < sb := by omega

private theorem packHdr_gt_slot_sub_lt {gtArena Q k gtLen sb : Nat} (hMin : 21 * Q + 6 + 12 ≤ gtLen)
    (hDisj : gtArena + gtLen ≤ sb) : gtArena + (21 * Q + 6 - k) < sb := by omega

private theorem packHdr_hdr012_lt {sb k n Q : Nat} (hk : k < 3) :
    sb + k < sb + 24 ∧ sb + k < sb + 24 + n ∧
    sb + k < sb + 24 + n + Q ∧ sb + k < sb + 24 + n + 2 * Q := by omega

private theorem packHdr_c1_bounds {sb i n Q : Nat} (hi : i < n) (hQ : 1 ≤ Q)
    (hDisjOrig : 4 * n + Q ≤ sb) :
    (sb + 24 ≤ sb + 24 + i ∧ sb + 24 + i < sb + (24 + n + 3 * Q)) ∧
    sb + 24 + i < sb + 24 + n + 2 * Q ∧ sb + 24 + i < sb + 24 + n + Q ∧
    sb + 24 + i < sb + 24 + n ∧ 3 * n + i < sb := by omega

private theorem packHdr_c2_bounds {sb i n Q : Nat} (hi : i < Q) :
    (sb + 24 ≤ sb + 24 + n + i ∧ sb + 24 + n + i < sb + (24 + n + 3 * Q)) ∧
    sb + 24 + n + i < sb + 24 + n + 2 * Q ∧ sb + 24 + n + i < sb + 24 + n + Q := by
  omega

private theorem packHdr_c2_src_lt {sb i n Q : Nat} (hi : i < Q)
    (hDisjOrig : 4 * n + Q ≤ sb) : 4 * n + i < sb + 24 ∧ 4 * n + i < sb := by omega

private theorem packHdr_c3_bounds {sb emitBase i n Q : Nat} (hi : i < Q)
    (hDisjEmit : emitBase + 2 * n + Q ≤ sb) :
    (sb + 24 ≤ sb + 24 + n + Q + i ∧ sb + 24 + n + Q + i < sb + (24 + n + 3 * Q)) ∧
    sb + 24 + n + Q + i < sb + 24 + n + 2 * Q ∧
    sb + 24 + n + Q ≤ sb + 24 + n + Q + i ∧
    emitBase + i < sb + 24 + n ∧ emitBase + i < sb + 24 ∧
    emitBase + i < sb := by omega

private theorem packHdr_cnt_bounds {sb d n Q : Nat} (hd : d < Q) :
    sb + 24 ≤ sb + 24 + n + 2 * Q + d ∧ sb + 24 + n + 2 * Q + d < sb + (24 + n + 3 * Q) := by omega

private theorem packHdr_c4_bounds {sb gtArena j n Q gtLen : Nat} (hj : j < gtLen)
    (hDisjGt : gtArena + gtLen ≤ sb) :
    sb + (24 + n + 3 * Q) + j < sb + ((24 + n + 3 * Q) + gtLen) ∧
    (sb + (24 + n + 3 * Q) + j < sb ∨ sb + 24 ≤ sb + (24 + n + 3 * Q) + j) ∧
    sb + 24 + n + 2 * Q + Q ≤ sb + (24 + n + 3 * Q) + j ∧
    sb + 24 + n + Q + Q ≤ sb + (24 + n + 3 * Q) + j ∧
    sb + 24 + n + Q ≤ sb + (24 + n + 3 * Q) + j ∧
    sb + 24 + n ≤ sb + (24 + n + 3 * Q) + j ∧
    gtArena + j < sb + 24 ∧ gtArena + j < sb := by omega

theorem run_packFixedHeader {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {g : Digraph} {r : Fin g.vertexCount} (raw : RawDagInput input g r)
    {m' Q treeBase emitBase loopBase gtArena pHdr pFirst pVisits pTour pMicro pMacro : Nat}
    {childStart : Nat → Nat}
    (hQPos : 1 ≤ Q) (hQLe : Q ≤ g.vertexCount)
    (hGtFit : gtArena + (21 * Q + 6 + 11) < workCap)
    (hGtDisj : gtArena + (pHdr + 12) ≤ sealedBaseV14 g.vertexCount g.arcCount)
    (hGtMin : 21 * Q + 6 + 12 ≤ pHdr + 12)
    (hDisjOrig : 4 * g.vertexCount + Q ≤ sealedBaseV14 g.vertexCount g.arcCount)
    (hDisjTree : treeBase + 7 * Q + (Q + 1) ≤ sealedBaseV14 g.vertexCount g.arcCount)
    (hDisjEmit : emitBase + 2 * g.vertexCount + Q ≤ sealedBaseV14 g.vertexCount g.arcCount)
    (hSbFit : sealedBaseV14 g.vertexCount g.arcCount + 24 + g.vertexCount + 3 * Q + (pHdr + 12) + 2 * Q ≤ workCap)
    (hBits : workCap < 2 ^ bits)
    (hEulerLt : pTour + 2 * Q < 2 ^ bits)
    (hMacroGe7 : 7 ≤ pMacro)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1)
    (hN : (reg s rN).val = g.vertexCount) (hM : (reg s rM).val = m')
    (hRoot : (reg s rRoot).val = r.val) (h5 : (reg s r5).val = Q)
    (h6 : (reg s r6).val = treeBase) (h7 : (reg s r7).val = emitBase) (_h8 : (reg s r8).val = loopBase)
    (hGtAt : (s.data[gtPtrSlotV14 g.vertexCount g.arcCount]?).map Fin.val = some gtArena)
    (hF : (s.data[gtArena + (21 * Q + 6 - 2)]?).map Fin.val = some pFirst)
    (hV : (s.data[gtArena + (21 * Q + 6 - 1)]?).map Fin.val = some pVisits)
    (hTD : (s.data[gtArena + (21 * Q + 6) + 0]?).map Fin.val = some pTour)
    (hLT : (s.data[gtArena + (21 * Q + 6) + 3]?).map Fin.val = some pMicro)
    (hPHdr : (s.data[gtArena + (21 * Q + 6) + 9]?).map Fin.val = some pHdr)
    (hMC : (s.data[gtArena + (21 * Q + 6) + 2]?).map Fin.val = some pMacro)
    (hCsMono : ∀ d < Q, childStart d ≤ childStart (d + 1) ∧ childStart (d + 1) ≤ Q - 1)
    (hCsAt : ∀ d ≤ Q, (s.data[treeBase + 7 * Q + d]?).map Fin.val = some (childStart d)) :
    let n := g.vertexCount
    let m := g.arcCount
    let sb := sealedBaseV14 n m
    let gtBase := 24 + n + 3 * Q
    let gtLen := pHdr + 12
    let dirRel := gtBase + gtLen
    let code := packFixedHeaderCode (hi := hi) (hw := hw) h24
    ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw))
      (states : List (State (layout16 bits inputCap workCap hi hw))),
      steps ≤ 15000 * (n + m + 1) + 400 ∧
      run code input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, steps⟩ ∧
      tracePeakWords input states = footprint (layout16 bits inputCap workCap hi hw) ∧
      t.pc = code.size - 1 ∧ t.data.size = workCap ∧
      (∀ q : Fin 16, q.val < 9 → reg t q = reg s q) ∧
      (reg t r9).val = sb ∧
      (t.data[sb + hdrOrigN]?).map Fin.val = some n ∧
      (t.data[sb + hdrSourceOrig]?).map Fin.val = some r.val ∧
      (t.data[sb + hdrQ]?).map Fin.val = some Q ∧
      (t.data[sb + hdrOrigToDense]?).map Fin.val = some 24 ∧
      (t.data[sb + hdrDenseToOrig]?).map Fin.val = some (24 + n) ∧
      (t.data[sb + hdrGlobalTreeBase]?).map Fin.val = some gtBase ∧
      (t.data[sb + hdrGlobalTreeLen]?).map Fin.val = some gtLen ∧
      (t.data[sb + hdrTreeHeader]?).map Fin.val = some pHdr ∧
      (t.data[sb + hdrFirstBase]?).map Fin.val = some pFirst ∧
      (t.data[sb + hdrVisitBase]?).map Fin.val = some pVisits ∧
      (t.data[sb + hdrEulerOwner]?).map Fin.val = some (pTour + (2 * Q - 1)) ∧
      (t.data[sb + hdrMicroBase]?).map Fin.val = some pMicro ∧
      (t.data[sb + hdrEulerControl]?).map Fin.val = some (pMacro - 7) ∧
      (t.data[sb + hdrTourDepth]?).map Fin.val = some pTour ∧
      (t.data[sb + hdrSelfSlot]?).map Fin.val = some (24 + n + Q) ∧
      (t.data[sb + hdrRetainedWords]?).map Fin.val = some 0 ∧
      (t.data[sb + hdrEntryBase]?).map Fin.val = some (gtBase + 4 * Q) ∧
      (t.data[sb + hdrStopBase]?).map Fin.val = some (gtBase + 5 * Q) ∧
      (t.data[sb + hdrDepthBase]?).map Fin.val = some (gtBase + Q) ∧
      (t.data[sb + hdrOwnerDir]?).map Fin.val = some dirRel ∧
      (t.data[sb + hdrOwnerCountBase]?).map Fin.val = some (24 + n + 2 * Q) ∧
      (∀ i < n, t.data[sb + 24 + i]? = s.data[3 * n + i]?) ∧
      (∀ i < Q, t.data[sb + 24 + n + i]? = s.data[4 * n + i]?) ∧
      (∀ i < Q, t.data[sb + 24 + n + Q + i]? = s.data[emitBase + i]?) ∧
      (∀ d < Q, (t.data[sb + 24 + n + 2 * Q + d]?).map Fin.val = some (1 + (childStart (d + 1) - childStart d))) ∧
      (∀ j < gtLen, t.data[sb + gtBase + j]? = s.data[gtArena + j]?) ∧
      (∀ j < 2 * Q, (t.data[sb + dirRel + j]?).map Fin.val = some 0) ∧
      (∀ addr, addr < sb → t.data[addr]? = s.data[addr]?) := by
  intro n m sb gtBase gtLen dirRel code
  obtain ⟨⟨hB0f, hB0l⟩, ⟨hC1s, hC1d, hC1dj⟩, ⟨h4nLt, hSb24nLt⟩, ⟨hC2s, hC2d, hC2dj⟩,
      ⟨_hEmLt, hSb24nQLt⟩, ⟨hC3s, hC3d, hC3dj⟩, ⟨hTrLt, hSb24n2QLt⟩, ⟨hCsFit, hCntFit, hCntDj⟩,
      ⟨hGtCap, hGtBits⟩, ⟨hWsGtF, hWsGtL, hWsSbF, hWsSbL, hWsLenL⟩,
      ⟨hSaValL, hSaStopL, hSaNL⟩, ⟨hWeGtL, hWeDjSb, hWeBaseL⟩,
      ⟨hC4s, hC4d, hC4dj⟩, ⟨hZdLt, h2QLt, hZdFit⟩, hStepBnd⟩ :=
    packFixedHeader_arith hQPos hQLe hGtFit hGtDisj hGtMin hDisjOrig hDisjTree hDisjEmit hSbFit hBits
  obtain ⟨t1, hRun1, pct1, dt1sz, kt1, v1_9, v1_10, v1_11, v1_12, d1_0, d1_1, d1_2, d1_fr⟩ :=
    run_packHdrBase h24 input raw hWsSbF hWsSbL s hsz h0 h1 hN hM hRoot h5
  obtain ⟨t2, hRun2, pct2, dt2sz, kt2, hC1, hF1⟩ :=
    run_copyRange input (rSrc := r10) (rDst := r11) (rLen := r12) (by decide)
      hC1s hC1d hC1dj t1 (by rw [kt1 rZero (by decide)]; exact h0) (by rw [kt1 rOne (by decide)]; exact h1) v1_10 v1_11 v1_12
  obtain ⟨t3, hRun3, pct3, dt3, kt3, v3_10, v3_11, v3_12⟩ :=
    run_packHdrCopy2Setup input h4nLt hSb24nLt (Q := Q) t2
      (by rw [kt2 r5 (by decide) (by decide) (by decide), kt1 r5 (by decide)]; exact h5)
      (by rw [kt2 r10 (by decide) (by decide) (by decide)]; exact v1_10)
      (by rw [kt2 r11 (by decide) (by decide) (by decide)]; exact v1_11)
      (by rw [kt2 r12 (by decide) (by decide) (by decide)]; exact v1_12)
  have kt3_low : ∀ q : Fin 16, q.val < 9 → reg t3 q = reg s q := fun q hq => by
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    have hn14 : q ≠ r14 := by intro e; subst e; exact absurd hq (by decide)
    have hn15 : q ≠ r15 := by intro e; subst e; exact absurd hq (by decide)
    rw [kt3 q (Nat.lt_succ_of_lt hq), kt2 q hn13 hn14 hn15]; exact kt1 q hq
  obtain ⟨t4, hRun4, pct4, dt4sz, kt4, hC2, hF2⟩ :=
    run_copyRange input (rSrc := r10) (rDst := r11) (rLen := r12) (by decide)
      hC2s hC2d hC2dj t3
      (by rw [kt3_low rZero (by decide)]; exact h0) (by rw [kt3_low rOne (by decide)]; exact h1) v3_10 v3_11 v3_12
  obtain ⟨t5, hRun5, pct5, dt5, kt5, v5_10, v5_11, v5_12⟩ :=
    run_packHdrCopy3Setup input (emitBase := emitBase) hSb24nQLt t4
      (by rw [kt4 r5 (by decide) (by decide) (by decide), kt3_low r5 (by decide)]; exact h5)
      (by rw [kt4 r7 (by decide) (by decide) (by decide), kt3_low r7 (by decide)]; exact h7)
      (by rw [kt4 r11 (by decide) (by decide) (by decide)]; exact v3_11)
      (by rw [kt4 r12 (by decide) (by decide) (by decide)]; exact v3_12)
  have kt5_low : ∀ q : Fin 16, q.val < 9 → reg t5 q = reg s q := fun q hq => by
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    have hn14 : q ≠ r14 := by intro e; subst e; exact absurd hq (by decide)
    have hn15 : q ≠ r15 := by intro e; subst e; exact absurd hq (by decide)
    rw [kt5 q (Nat.lt_succ_of_lt hq), kt4 q hn13 hn14 hn15]; exact kt3_low q hq
  obtain ⟨t6, hRun6, pct6, dt6sz, kt6, hC3, hF3⟩ :=
    run_copyRange input (rSrc := r10) (rDst := r11) (rLen := r12) (by decide)
      hC3s hC3d hC3dj t5
      (by rw [kt5_low rZero (by decide)]; exact h0) (by rw [kt5_low rOne (by decide)]; exact h1) v5_10 v5_11 v5_12
  obtain ⟨t7, hRun7, pct7, dt7, kt7, v7_9, v7_10⟩ :=
    run_packHdrCntSetup input hTrLt hSb24n2QLt t6
      (by rw [kt6 r5 (by decide) (by decide) (by decide), kt5_low r5 (by decide)]; exact h5)
      (by rw [kt6 r6 (by decide) (by decide) (by decide), kt5_low r6 (by decide)]; exact h6)
      (by rw [kt6 r11 (by decide) (by decide) (by decide)]; exact v5_11)
  have kt7_low : ∀ q : Fin 16, q.val < 9 → reg t7 q = reg s q := fun q hq => by
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    have hn14 : q ≠ r14 := by intro e; subst e; exact absurd hq (by decide)
    have hn15 : q ≠ r15 := by intro e; subst e; exact absurd hq (by decide)
    rw [kt7 q hq, kt6 q hn13 hn14 hn15]; exact kt5_low q hq
  have d7_below : ∀ addr, addr < sb → t7.data[addr]? = s.data[addr]? := by
    intro addr hlt
    rw [dt7,
      hF3 addr (Or.inl (packHdr_lt_of_lt_add3 (x := 24) (y := n) (z := Q) hlt)), dt5,
      hF2 addr (Or.inl (packHdr_lt_of_lt_add2 (x := 24) (y := n) hlt)), dt3,
      hF1 addr (Or.inl (packHdr_lt_of_lt_out hlt)), d1_fr addr (Or.inl hlt)]
  obtain ⟨t8, hRun8, pct8, dt8sz, kt8, hCnt, hF8⟩ :=
    run_ownerCount input (rCsBase := r10) (rOut := r9) (rQ := r5) (by decide)
      hCsFit hCntFit hCntDj hCsMono t7
      (by rw [kt7_low rZero (by decide)]; exact h0)
      (by rw [kt7_low rOne (by decide)]; exact h1)
      v7_10 v7_9
      (by rw [kt7_low r5 (by decide)]; exact h5)
      (fun d hd => by
        rw [d7_below (treeBase + 7 * Q + d) (packHdr_cs_lt_sb hd hDisjTree)]
        exact hCsAt d hd)
  have d8_below : ∀ addr, addr < sb → t8.data[addr]? = s.data[addr]? := fun addr hlt =>
    (hF8 addr (Or.inl (packHdr_lt_of_lt_add3 (x := 24) (y := n) (z := 2 * Q) hlt))).trans (d7_below addr hlt)
  have hGtSlotLtSb : gtPtrSlotV14 n m < sb := by
    dsimp only [sb, n, m]; unfold gtPtrSlotV14 sealedBaseV14; omega
  obtain ⟨t9, hRun9, pct9, dt9, kt9, v9_9, v9_10, v9_11⟩ :=
    run_packHdrGt h24 input raw hQLe hGtCap hGtBits t8 dt8sz
      (by rw [d8_below _ hGtSlotLtSb]; exact hGtAt)
      (by rw [kt8 rZero (by decide), kt7_low rZero (by decide)]; exact h0)
      (by rw [kt8 rOne (by decide), kt7_low rOne (by decide)]; exact h1)
      (by rw [kt8 rN (by decide), kt7_low rN (by decide)]; exact hN)
      (by rw [kt8 r5 (by decide), kt7_low r5 (by decide)]; exact h5)
      (by rw [kt8 r9 (by decide)]; exact v7_9)
  have kt9_low : ∀ q : Fin 16, q.val < 9 → reg t9 q = reg s q := fun q hq => by
    rw [kt9 q hq, kt8 q (Nat.lt_trans hq (by decide))]; exact kt7_low q hq
  have d9_below : ∀ addr, addr < sb → t9.data[addr]? = s.data[addr]? := fun addr hlt =>
    dt9 ▸ d8_below addr hlt
  obtain ⟨t10, hRun10, pct10, dt10sz, kt10, v10_12, d10_5, d10_6, d10_7, d10_15, hF10⟩ :=
    run_packHdrWriteStatic h24 input hWsGtF hWsGtL hWsSbF hWsSbL hWsLenL t9 (by rw [dt9, dt8sz])
      (by rw [d9_below _ (packHdr_gt_slot_lt (k := 9) (by decide) hGtMin hGtDisj)]; exact hPHdr)
      (by rw [kt9_low rZero (by decide)]; exact h0)
      (by rw [kt9_low rOne (by decide)]; exact h1)
      (by rw [kt9_low r5 (by decide)]; exact h5) v9_9 v9_10 v9_11
  have kt10_low : ∀ q : Fin 16, q.val < 9 → reg t10 q = reg s q := fun q hq => by
    rw [kt10 q (Nat.lt_trans hq (by decide))]; exact kt9_low q hq
  have hF10_out : ∀ a, (a < sb ∨ sb + 24 ≤ a) → t10.data[a]? = t9.data[a]? := fun a ha =>
    hF10 a (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
      (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
  have d10_below : ∀ addr, addr < sb → t10.data[addr]? = s.data[addr]? := fun addr hlt =>
    (hF10_out addr (Or.inl hlt)).trans (d9_below addr hlt)
  obtain ⟨t11, hRun11, pct11, dt11sz, kt11, d11_3, d11_4, d11_14, d11_20, d11_18, d11_16, d11_17, d11_19, hF11⟩ :=
    run_packHdrWriteSlotsA h24 input hWsSbF hWsSbL hSaValL hSaStopL hSaNL t10 dt10sz
      (by rw [kt10_low rOne (by decide)]; exact h1)
      (by rw [kt10_low rN (by decide)]; exact hN)
      (by rw [kt10_low r5 (by decide)]; exact h5)
      (by rw [kt10 r9 (by decide)]; exact v9_9)
      (by rw [kt10 r11 (by decide)]; exact v9_11)
      v10_12
  have kt11_low : ∀ q : Fin 16, q.val < 9 → reg t11 q = reg s q := fun q hq => by
    rw [kt11 q (Nat.lt_trans hq (by decide))]; exact kt10_low q hq
  have hF11_out : ∀ a, (a < sb ∨ sb + 24 ≤ a) → t11.data[a]? = t10.data[a]? := fun a ha =>
    hF11 a (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
      (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
      (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
      (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
  have d11_below : ∀ addr, addr < sb → t11.data[addr]? = s.data[addr]? := fun addr hlt =>
    (hF11_out addr (Or.inl hlt)).trans (d10_below addr hlt)
  obtain ⟨t12, hRun12, pct12, dt12sz, kt12, v12_11, kt12_12, d12_8, d12_9, d12_13, d12_10, d12_11, d12_12, hF12⟩ :=
    run_packHdrWriteEuler h24 input hQPos hGtFit hWeGtL hWeDjSb hWsSbF hWsSbL hWeBaseL hEulerLt hMacroGe7
      t11 dt11sz
      (by rw [d11_below _ (packHdr_gt_slot_sub_lt hGtMin hGtDisj)]; exact hF)
      (by rw [d11_below _ (packHdr_gt_slot_sub_lt hGtMin hGtDisj)]; exact hV)
      (by rw [d11_below _ (packHdr_gt_slot_lt (k := 0) (by decide) hGtMin hGtDisj)]; exact hTD)
      (by rw [d11_below _ (packHdr_gt_slot_lt (k := 3) (by decide) hGtMin hGtDisj)]; exact hLT)
      (by rw [d11_below _ (packHdr_gt_slot_lt (k := 2) (by decide) hGtMin hGtDisj)]; exact hMC)
      (by rw [kt11_low rOne (by decide)]; exact h1)
      (by rw [kt11_low r5 (by decide)]; exact h5)
      (by rw [kt11 r9 (by decide), kt10 r9 (by decide)]; exact v9_9)
      (by rw [kt11 r10 (by decide), kt10 r10 (by decide)]; exact v9_10)
      (by rw [kt11 r11 (by decide), kt10 r11 (by decide)]; exact v9_11)
  have kt12_low : ∀ q : Fin 16, q.val < 9 → reg t12 q = reg s q := fun q hq => by
    rw [kt12 q (Nat.lt_trans hq (by decide))]; exact kt11_low q hq
  have v12_9 : (reg t12 r9).val = sb := by
    rw [kt12 r9 (by decide), kt11 r9 (by decide), kt10 r9 (by decide)]; exact v9_9
  have v12_10 : (reg t12 r10).val = gtArena := by
    rw [kt12 r10 (by decide), kt11 r10 (by decide), kt10 r10 (by decide)]; exact v9_10
  have v12_12 : (reg t12 r12).val = gtLen := by
    rw [kt12_12 r12 rfl, kt11 r12 (by decide)]; exact v10_12
  obtain ⟨t13, hRun13, pct13, dt13sz, kt13, hC4, hF13⟩ :=
    run_copyRange input (rSrc := r10) (rDst := r11) (rLen := r12) (by decide)
      hC4s hC4d hC4dj t12
      (by rw [kt12_low rZero (by decide)]; exact h0) (by rw [kt12_low rOne (by decide)]; exact h1)
      v12_10 v12_11 v12_12
  have kt13_low : ∀ q : Fin 16, q.val < 9 → reg t13 q = reg s q := fun q hq => by
    have hn13 : q ≠ r13 := by intro e; subst e; exact absurd hq (by decide)
    have hn14 : q ≠ r14 := by intro e; subst e; exact absurd hq (by decide)
    have hn15 : q ≠ r15 := by intro e; subst e; exact absurd hq (by decide)
    rw [kt13 q hn13 hn14 hn15]; exact kt12_low q hq
  have v13_9 : (reg t13 r9).val = sb := by
    rw [kt13 r9 (by decide) (by decide) (by decide)]; exact v12_9
  obtain ⟨t14, hRun14, pct14, dt14, kt14, v14_10, v14_11⟩ :=
    run_packHdrZeroDirSetup input hZdLt h2QLt t13
      (by rw [kt13_low r5 (by decide)]; exact h5)
      (by rw [kt13 r11 (by decide) (by decide) (by decide)]; exact v12_11)
      (by rw [kt13 r12 (by decide) (by decide) (by decide)]; exact v12_12)
  have kt14_low : ∀ q : Fin 16, q.val < 9 → reg t14 q = reg s q := fun q hq => by
    rw [kt14 q (Nat.lt_trans hq (by decide))]; exact kt13_low q hq
  have v14_9 : (reg t14 r9).val = sb := by rw [kt14 r9 (by decide)]; exact v13_9
  obtain ⟨t15, hRun15, pct15, dt15sz, kt15, hZD, hF15⟩ :=
    run_zeroRange input (rDst := r10) (rLen := r11) (by decide) hZdFit t14
      (by rw [kt14_low rZero (by decide)]; exact h0)
      (by rw [kt14_low rOne (by decide)]; exact h1) v14_10 v14_11
  have hF12_out : ∀ a, (a < sb ∨ sb + 24 ≤ a) → t12.data[a]? = t11.data[a]? := fun a ha =>
    hF12 a (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
      (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
      (packHdr_ne_add_of_out24 (by decide) ha) (packHdr_ne_add_of_out24 (by decide) ha)
  have h24LeGtBase : 24 ≤ gtBase := Nat.le_trans (Nat.le_add_right 24 n) (Nat.le_add_right _ (3 * Q))
  have ht15_below24 : ∀ addr, addr < sb + 24 → t15.data[addr]? = t12.data[addr]? := fun addr hlt => by
    have hLtGt : addr < sb + gtBase := Nat.lt_of_lt_of_le hlt (Nat.add_le_add_left h24LeGtBase sb)
    have hLtDir : addr < sb + (gtBase + gtLen) :=
      Nat.lt_of_lt_of_le hLtGt (Nat.add_assoc sb gtBase gtLen ▸ Nat.le_add_right (sb + gtBase) gtLen)
    rw [hF15 addr (Or.inl hLtDir), dt14, hF13 addr (Or.inl hLtGt)]
  have ht15_belowGt : ∀ addr, addr < sb + gtBase → t15.data[addr]? = t12.data[addr]? := fun addr hlt => by
    have hLtDir : addr < sb + (gtBase + gtLen) :=
      Nat.lt_of_lt_of_le hlt (Nat.add_assoc sb gtBase gtLen ▸ Nat.le_add_right (sb + gtBase) gtLen)
    rw [hF15 addr (Or.inl hLtDir), dt14, hF13 addr (Or.inl hlt)]
  have ht15_ltDir : ∀ addr, addr < sb + dirRel → t15.data[addr]? = t13.data[addr]? := fun addr hlt => by
    have hLtDir : addr < sb + (gtBase + gtLen) := hlt
    rw [hF15 addr (Or.inl hLtDir), dt14]
  have ht15_mid : ∀ a, (a < sb ∨ (sb + 24 ≤ a ∧ a < sb + gtBase)) → t15.data[a]? = t8.data[a]? := by
    intro a ha
    have hLtGt : a < sb + gtBase := ha.elim (fun h => packHdr_lt_of_lt_out h) And.right
    have hOut24 : a < sb ∨ sb + 24 ≤ a := ha.imp_right And.left
    rw [ht15_belowGt a hLtGt, hF12_out a hOut24, hF11_out a hOut24, hF10_out a hOut24, dt9]
  have ht15_hdr012 : ∀ k, k < 3 → t15.data[sb + k]? = t1.data[sb + k]? := fun k hk => by
    have hk24 : k < 24 := Nat.lt_trans hk (by decide)
    have ⟨hkLt24, hkLt24n, hkLt24nQ, hkLt24n2Q⟩ := packHdr_hdr012_lt (sb := sb) (n := n) (Q := Q) hk
    have hNe5 : sb + k ≠ sb + 5 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe6 : sb + k ≠ sb + 6 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe7 : sb + k ≠ sb + 7 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe15 : sb + k ≠ sb + 15 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe3 : sb + k ≠ sb + 3 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe4 : sb + k ≠ sb + 4 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe14 : sb + k ≠ sb + 14 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe20 : sb + k ≠ sb + 20 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe18 : sb + k ≠ sb + 18 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe16 : sb + k ≠ sb + 16 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe17 : sb + k ≠ sb + 17 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe19 : sb + k ≠ sb + 19 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe8 : sb + k ≠ sb + 8 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe9 : sb + k ≠ sb + 9 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe10 : sb + k ≠ sb + 10 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe11 : sb + k ≠ sb + 11 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe12 : sb + k ≠ sb + 12 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    have hNe13 : sb + k ≠ sb + 13 := packHdr_ne_sb_add (packHdr_ne_add_of_lt3 hk (by decide)) sb
    rw [ht15_below24 (sb + k) hkLt24,
      hF12 (sb + k) hNe8 hNe9 hNe10 hNe11 hNe12 hNe13,
      hF11 (sb + k) hNe3 hNe4 hNe14 hNe20 hNe18 hNe16 hNe17 hNe19,
      hF10 (sb + k) hNe5 hNe6 hNe7 hNe15, dt9,
      hF8 (sb + k) (Or.inl hkLt24n2Q), dt7,
      hF3 (sb + k) (Or.inl hkLt24nQ), dt5,
      hF2 (sb + k) (Or.inl hkLt24n), dt3,
      hF1 (sb + k) (Or.inl hkLt24)]
  have ht15_hdr10 : ∀ k, (k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 15) → t15.data[sb + k]? = t10.data[sb + k]? := fun k hk => by
    have hkLt24 : sb + k < sb + 24 := Nat.add_lt_add_left (by rcases hk with rfl | rfl | rfl | rfl <;> decide) sb
    have hNe : ∀ j, (j = 3 ∨ j = 4 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨
        j = 14 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20) → sb + k ≠ sb + j := fun j hj =>
      packHdr_ne_sb_add (packHdr_hdr10_ne hk hj) sb
    rw [ht15_below24 (sb + k) hkLt24,
      hF12 (sb + k) (hNe 8 (by decide)) (hNe 9 (by decide)) (hNe 10 (by decide))
        (hNe 11 (by decide)) (hNe 12 (by decide)) (hNe 13 (by decide)),
      hF11 (sb + k) (hNe 3 (by decide)) (hNe 4 (by decide)) (hNe 14 (by decide)) (hNe 20 (by decide))
        (hNe 18 (by decide)) (hNe 16 (by decide)) (hNe 17 (by decide)) (hNe 19 (by decide))]
  have ht15_hdr11 : ∀ k, (k = 3 ∨ k = 4 ∨ k = 14 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20) →
      t15.data[sb + k]? = t11.data[sb + k]? := fun k hk => by
    have hkLt24 : sb + k < sb + 24 := Nat.add_lt_add_left
      (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) sb
    have hNe : ∀ j, (j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13) → sb + k ≠ sb + j := fun j hj =>
      packHdr_ne_sb_add (packHdr_hdr11_ne hk hj) sb
    rw [ht15_below24 (sb + k) hkLt24,
      hF12 (sb + k) (hNe 8 (by decide)) (hNe 9 (by decide)) (hNe 10 (by decide))
        (hNe 11 (by decide)) (hNe 12 (by decide)) (hNe 13 (by decide))]
  obtain ⟨t, states, jreg, jdt, jpct, hRunTot, hTraceTot, hPeakTot⟩ :
      ∃ (t : State (layout16 bits inputCap workCap hi hw))
        (states : List (State (layout16 bits inputCap workCap hi hw))),
        t.regs = t15.regs ∧ t.data = t15.data ∧ t.pc = code.size - 1 ∧
        run code input (28 + (7 * n + 3) + 4 + (7 * Q + 3) + 3 + (7 * Q + 3) + 7 + (11 * Q + 3) +
          26 + 25 + 33 + 43 + (7 * gtLen + 3) + 3 + (5 * (2 * Q) + 3)) (Phase.initial s) =
          some ⟨t, 28 + (7 * n + 3) + 4 + (7 * Q + 3) + 3 + (7 * Q + 3) + 7 + (11 * Q + 3) +
          26 + 25 + 33 + 43 + (7 * gtLen + 3) + 3 + (5 * (2 * Q) + 3)⟩ ∧
        SuccessfulTrace code input (Phase.initial s) states
          ⟨t, 28 + (7 * n + 3) + 4 + (7 * Q + 3) + 3 + (7 * Q + 3) + 7 + (11 * Q + 3) +
          26 + 25 + 33 + 43 + (7 * gtLen + 3) + 3 + (5 * (2 * Q) + 3)⟩ ∧
        tracePeakWords input states = footprint (layout16 bits inputCap workCap hi hw) := by
    have hsB  : 0 < (packHdrBaseCode (hi := hi) (hw := hw) h24).size := by rw [packHdrBaseCode_size]; decide
    have hsC  : 0 < (copyRangeCode (hi := hi) (hw := hw) r10 r11 r12).size := by rw [copyRangeCode_size]; decide
    have hs2  : 0 < (packHdrCopy2SetupCode (hi := hi) (hw := hw)).size := by rw [packHdrCopy2SetupCode_size]; decide
    have hs3  : 0 < (packHdrCopy3SetupCode (hi := hi) (hw := hw)).size := by rw [packHdrCopy3SetupCode_size]; decide
    have hsCn : 0 < (packHdrCntSetupCode (hi := hi) (hw := hw)).size := by rw [packHdrCntSetupCode_size]; decide
    have hsOc : 0 < (ownerCountCode (hi := hi) (hw := hw) r10 r9 r5).size := by rw [ownerCountCode_size]; decide
    have hsGt : 0 < (packHdrGtCode (hi := hi) (hw := hw) h24).size := by rw [packHdrGtCode_size]; decide
    have hsWs : 0 < (packHdrWriteStaticCode (hi := hi) (hw := hw) h24).size := by rw [packHdrWriteStaticCode_size]; decide
    have hsSa : 0 < (packHdrWriteSlotsACode (hi := hi) (hw := hw) h24).size := by rw [packHdrWriteSlotsACode_size]; decide
    have hsEu : 0 < (packHdrWriteEulerCode (hi := hi) (hw := hw) h24).size := by rw [packHdrWriteEulerCode_size]; decide
    have hsZd : 0 < (packHdrZeroDirSetupCode (hi := hi) (hw := hw)).size := by rw [packHdrZeroDirSetupCode_size]; decide
    have hsZr : 0 < (zeroRangeCode (hi := hi) (hw := hw) r10 r11).size := by rw [zeroRangeCode_size]; decide
    let p1 := joinHalt (packHdrBaseCode (hi := hi) (hw := hw) h24) (copyRangeCode r10 r11 r12) hsB
    let p2 := joinHalt p1 packHdrCopy2SetupCode (joinHalt_pos _ _ hsB hsC)
    let p3 := joinHalt p2 (copyRangeCode r10 r11 r12) (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2)
    let p4 := joinHalt p3 packHdrCopy3SetupCode (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC)
    let p5 := joinHalt p4 (copyRangeCode r10 r11 r12) (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3)
    let p6 := joinHalt p5 packHdrCntSetupCode (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3) hsC)
    let p7 := joinHalt p6 (ownerCountCode r10 r9 r5) (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3) hsC) hsCn)
    let p8 := joinHalt p7 (packHdrGtCode h24) (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3) hsC) hsCn) hsOc)
    let p9 := joinHalt p8 (packHdrWriteStaticCode h24) (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3) hsC) hsCn) hsOc) hsGt)
    let p10 := joinHalt p9 (packHdrWriteSlotsACode h24) (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3) hsC) hsCn) hsOc) hsGt) hsWs)
    let p11 := joinHalt p10 (packHdrWriteEulerCode h24) (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3) hsC) hsCn) hsOc) hsGt) hsWs) hsSa)
    let p12 := joinHalt p11 (copyRangeCode r10 r11 r12) (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3) hsC) hsCn) hsOc) hsGt) hsWs) hsSa) hsEu)
    let p13 := joinHalt p12 packHdrZeroDirSetupCode (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ (joinHalt_pos _ _ hsB hsC) hs2) hsC) hs3) hsC) hsCn) hsOc) hsGt) hsWs) hsSa) hsEu) hsC)
    obtain ⟨hp1, hh1, j1, _, jr1, jd1, jpc1, hjRun1, _, _⟩ := run_joinHalt_end _ _ hsB hsC rfl rfl hRun1 pct1 rfl rfl hRun2 pct2
    obtain ⟨hp2, hh2, j2, _, jr2, jd2, jpc2, hjRun2, _, _⟩ := run_joinHalt_end p1 _ hp1 hs2 hh1 rfl hjRun1 jpc1 jr1 jd1 hRun3 pct3
    obtain ⟨hp3, hh3, j3, _, jr3, jd3, jpc3, hjRun3, _, _⟩ := run_joinHalt_end p2 _ hp2 hsC hh2 rfl hjRun2 jpc2 jr2 jd2 hRun4 pct4
    obtain ⟨hp4, hh4, j4, _, jr4, jd4, jpc4, hjRun4, _, _⟩ := run_joinHalt_end p3 _ hp3 hs3 hh3 rfl hjRun3 jpc3 jr3 jd3 hRun5 pct5
    obtain ⟨hp5, hh5, j5, _, jr5, jd5, jpc5, hjRun5, _, _⟩ := run_joinHalt_end p4 _ hp4 hsC hh4 rfl hjRun4 jpc4 jr4 jd4 hRun6 pct6
    obtain ⟨hp6, hh6, j6, _, jr6, jd6, jpc6, hjRun6, _, _⟩ := run_joinHalt_end p5 _ hp5 hsCn hh5 rfl hjRun5 jpc5 jr5 jd5 hRun7 pct7
    obtain ⟨hp7, hh7, j7, _, jr7, jd7, jpc7, hjRun7, _, _⟩ := run_joinHalt_end p6 _ hp6 hsOc hh6 rfl hjRun6 jpc6 jr6 jd6 hRun8 pct8
    obtain ⟨hp8, hh8, j8, _, jr8, jd8, jpc8, hjRun8, _, _⟩ := run_joinHalt_end p7 _ hp7 hsGt hh7 rfl hjRun7 jpc7 jr7 jd7 hRun9 pct9
    obtain ⟨hp9, hh9, j9, _, jr9, jd9, jpc9, hjRun9, _, _⟩ := run_joinHalt_end p8 _ hp8 hsWs hh8 rfl hjRun8 jpc8 jr8 jd8 hRun10 pct10
    obtain ⟨hp10, hh10, j10, _, jr10, jd10, jpc10, hjRun10, _, _⟩ := run_joinHalt_end p9 _ hp9 hsSa hh9 rfl hjRun9 jpc9 jr9 jd9 hRun11 pct11
    obtain ⟨hp11, hh11, j11, _, jr11, jd11, jpc11, hjRun11, _, _⟩ := run_joinHalt_end p10 _ hp10 hsEu hh10 rfl hjRun10 jpc10 jr10 jd10 hRun12 pct12
    obtain ⟨hp12, hh12, j12, _, jr12, jd12, jpc12, hjRun12, _, _⟩ := run_joinHalt_end p11 _ hp11 hsC hh11 rfl hjRun11 jpc11 jr11 jd11 hRun13 pct13
    obtain ⟨hp13, hh13, j13, _, jr13, jd13, jpc13, hjRun13, _, _⟩ := run_joinHalt_end p12 _ hp12 hsZd hh12 rfl hjRun12 jpc12 jr12 jd12 hRun14 pct14
    obtain ⟨_, _, t, states, jreg, jdt, jpct, hRunTot, hTraceTot, hPeakTot⟩ :=
      run_joinHalt_end p13 (zeroRangeCode r10 r11) hp13 hsZr hh13 rfl hjRun13 jpc13 jr13 jd13 hRun15 pct15
    exact ⟨t, states, jreg, jdt, jpct, hRunTot, hTraceTot, hPeakTot⟩
  refine ⟨_, t, states, hStepBnd, hRunTot, hTraceTot, hPeakTot, jpct, by rw [jdt, dt15sz],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [reg_of_regs_eq jreg q, kt15 q (by intro e; subst e; exact absurd hq (by decide))
      (by intro e; subst e; exact absurd hq (by decide))]; exact kt14_low q hq
  · rw [reg_of_regs_eq jreg r9, kt15 r9 (by decide) (by decide)]; exact v14_9
  · rw [jdt, show sb + hdrOrigN = sb + 0 from rfl, ht15_hdr012 0 (by decide)]; exact d1_0
  · rw [jdt, ht15_hdr012 hdrSourceOrig (by decide)]; exact d1_1
  · rw [jdt, ht15_hdr012 hdrQ (by decide)]; exact d1_2
  · rw [jdt, ht15_hdr11 hdrOrigToDense (Or.inl rfl)]; exact d11_3
  · rw [jdt, ht15_hdr11 hdrDenseToOrig (Or.inr (Or.inl rfl))]; exact d11_4
  · rw [jdt, ht15_hdr10 hdrGlobalTreeBase (Or.inl rfl)]; exact d10_5
  · rw [jdt, ht15_hdr10 hdrGlobalTreeLen (Or.inr (Or.inl rfl))]; exact d10_6
  · rw [jdt, ht15_hdr10 hdrTreeHeader (Or.inr (Or.inr (Or.inl rfl)))]; exact d10_7
  · rw [jdt, ht15_below24 (sb + hdrFirstBase) (Nat.add_lt_add_left (by decide : hdrFirstBase < 24) sb)]; exact d12_8
  · rw [jdt, ht15_below24 (sb + hdrVisitBase) (Nat.add_lt_add_left (by decide : hdrVisitBase < 24) sb)]; exact d12_9
  · rw [jdt, ht15_below24 (sb + hdrEulerOwner) (Nat.add_lt_add_left (by decide : hdrEulerOwner < 24) sb)]; exact d12_10
  · rw [jdt, ht15_below24 (sb + hdrMicroBase) (Nat.add_lt_add_left (by decide : hdrMicroBase < 24) sb)]; exact d12_11
  · rw [jdt, ht15_below24 (sb + hdrEulerControl) (Nat.add_lt_add_left (by decide : hdrEulerControl < 24) sb)]; exact d12_12
  · rw [jdt, ht15_below24 (sb + hdrTourDepth) (Nat.add_lt_add_left (by decide : hdrTourDepth < 24) sb)]; exact d12_13
  · rw [jdt, ht15_hdr11 hdrSelfSlot (Or.inr (Or.inr (Or.inl rfl)))]; exact d11_14
  · rw [jdt, ht15_hdr10 hdrRetainedWords (Or.inr (Or.inr (Or.inr rfl)))]; exact d10_15
  · rw [jdt, ht15_hdr11 hdrEntryBase (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact d11_16
  · rw [jdt, ht15_hdr11 hdrStopBase (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact d11_17
  · rw [jdt, ht15_hdr11 hdrDepthBase (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; exact d11_18
  · rw [jdt, ht15_hdr11 hdrOwnerDir (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]; exact d11_19
  · rw [jdt, ht15_hdr11 hdrOwnerCountBase (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))]; exact d11_20
  · intro i hiN
    have ⟨hMid, hL1, hL2, hL3, hL4⟩ := packHdr_c1_bounds hiN hQPos hDisjOrig
    rw [jdt, ht15_mid (sb + 24 + i) (Or.inr hMid),
      hF8 _ (Or.inl hL1), dt7, hF3 _ (Or.inl hL2), dt5, hF2 _ (Or.inl hL3), dt3,
      hC1 i hiN, d1_fr (3 * n + i) (Or.inl hL4)]
  · intro i hiQ
    have ⟨hMid, hL1, hL2⟩ := packHdr_c2_bounds (sb := sb) (n := n) hiQ
    have ⟨hS1, hS2⟩ := packHdr_c2_src_lt hiQ hDisjOrig
    rw [jdt, ht15_mid (sb + 24 + n + i) (Or.inr hMid),
      hF8 _ (Or.inl hL1), dt7, hF3 _ (Or.inl hL2), dt5, hC2 i hiQ, dt3,
      hF1 (4 * n + i) (Or.inl hS1), d1_fr (4 * n + i) (Or.inl hS2)]
  · intro i hiQ
    have ⟨hMid, hL1, hL2, hS1, hS2, hS3⟩ := packHdr_c3_bounds hiQ hDisjEmit
    rw [jdt, ht15_mid (sb + 24 + n + Q + i) (Or.inr hMid),
      hF8 _ (Or.inl hL1), dt7, hC3 i hiQ, dt5,
      hF2 (emitBase + i) (Or.inl hS1), dt3,
      hF1 (emitBase + i) (Or.inl hS2), d1_fr (emitBase + i) (Or.inl hS3)]
  · intro d hdQ
    rw [jdt, ht15_mid (sb + 24 + n + 2 * Q + d) (Or.inr (packHdr_cnt_bounds hdQ)), hCnt d hdQ]
  · intro j hj
    have ⟨hLtDir, _, _, _, _, _, hS1, hS2⟩ := packHdr_c4_bounds (sb := sb) (n := n) (Q := Q) hj hGtDisj
    rw [jdt, ht15_ltDir (sb + gtBase + j) hLtDir, hC4 j hj,
      hF12_out _ (Or.inl hS2), hF11_out _ (Or.inl hS2), hF10_out _ (Or.inl hS2), dt9,
      hF8 _ (Or.inl (packHdr_lt_of_lt_add3 (x := 24) (y := n) (z := 2 * Q) hS2)), dt7,
      hF3 _ (Or.inl (packHdr_lt_of_lt_add3 (x := 24) (y := n) (z := Q) hS2)), dt5,
      hF2 _ (Or.inl (packHdr_lt_of_lt_add2 (x := 24) (y := n) hS2)), dt3,
      hF1 (gtArena + j) (Or.inl hS1), d1_fr (gtArena + j) (Or.inl hS2)]
  · intro j hj
    rw [jdt, show sb + dirRel + j = sb + (gtBase + gtLen) + j from rfl, hZD j hj]
  · intro addr hlt
    rw [jdt, ht15_mid addr (Or.inl hlt),
      hF8 addr (Or.inl (packHdr_lt_of_lt_add3 (x := 24) (y := n) (z := 2 * Q) hlt)), dt7,
      hF3 addr (Or.inl (packHdr_lt_of_lt_add3 (x := 24) (y := n) (z := Q) hlt)), dt5,
      hF2 addr (Or.inl (packHdr_lt_of_lt_add2 (x := 24) (y := n) hlt)), dt3,
      hF1 addr (Or.inl (packHdr_lt_of_lt_out hlt)), d1_fr addr (Or.inl hlt)]

/-! ### Stage 6c part 1: `shiftDirAndTotalCode` -/

private def shiftDirSetupCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.imm r10 ⟨hdrOwnerDir, Nat.lt_trans (by decide : hdrOwnerDir < 24) h24⟩,
    .add r10 r9 r10,
    .loadData r10 r10,
    .add r11 r5 r5,
    .add r12 r10 r11,
    .add r12 r12 r8,
    .imm r13 ⟨hdrRetainedWords, Nat.lt_trans (by decide : hdrRetainedWords < 24) h24⟩,
    .add r13 r9 r13,
    .storeData r13 r12,
    .add r10 r9 r10,
    .mov r12 r9,
    .mov r7 rZero,
    .mov r8 rZero,
    .halt]

private theorem shiftDirSetupCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    (shiftDirSetupCode (hi := hi) (hw := hw) h24).size = 14 := rfl

private theorem run_shiftDirSetup {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {sb Q dirRel ownerUsed : Nat}
    (hSbFit : sb + 24 ≤ workCap) (hSbLt : sb + 24 < 2 ^ bits)
    (hDirLt : sb + dirRel < 2 ^ bits) (hTotLt : dirRel + 2 * Q + ownerUsed < 2 ^ bits)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (hDirAt : (s.data[sb + hdrOwnerDir]?).map Fin.val = some dirRel)
    (h0 : (reg s rZero).val = 0) (h5 : (reg s r5).val = Q)
    (h8 : (reg s r8).val = ownerUsed) (h9 : (reg s r9).val = sb) :
    let code := shiftDirSetupCode (hi := hi) (hw := hw) h24
    ∃ t : State (layout16 bits inputCap workCap hi hw),
      run code input 14 (Phase.initial s) = some ⟨t, 14⟩ ∧
      t.pc = 13 ∧ t.data.size = workCap ∧
      (∀ q : Fin 16, q.val < 7 → reg t q = reg s q) ∧
      (reg t r7).val = 0 ∧ (reg t r8).val = 0 ∧ (reg t r9).val = sb ∧
      (reg t r10).val = sb + dirRel ∧ (reg t r11).val = 2 * Q ∧ (reg t r12).val = sb ∧
      (t.data[sb + hdrRetainedWords]?).map Fin.val = some (dirRel + 2 * Q + ownerUsed) ∧
      (∀ addr, addr ≠ sb + hdrRetainedWords → t.data[addr]? = s.data[addr]?) := by
  intro code
  obtain ⟨wD, hwD, hwDv⟩ := word_mem_eq_of_map_val hDirAt
  have hSz : code.size = 14 := rfl
  let s0 := Phase.initial s
  have h0_0 : (reg s0 rZero).val = 0 := h0
  have h0_5 : (reg s0 r5).val = Q := h5
  have h0_8 : (reg s0 r8).val = ownerUsed := h8
  have h0_9 : (reg s0 r9).val = sb := h9
  have hKeep6 : ∀ q : Fin 16, q.val < 7 → q ≠ r10 ∧ q ≠ r11 ∧ q ≠ r12 ∧ q ≠ r13 := fun q hq =>
    ⟨by intro e; subst e; exact absurd hq (by decide), by intro e; subst e; exact absurd hq (by decide),
     by intro e; subst e; exact absurd hq (by decide), by intro e; subst e; exact absurd hq (by decide)⟩
  obtain ⟨s1, hs1, pc1, r1_10, k1, d1⟩ := step16_imm code input (s := s0) (k := 0) rfl rfl (by rw [hSz]; decide)
  have v1_10 : (reg s1 r10).val = 19 := by rw [r1_10]
  have v1_9 : (reg s1 r9).val = sb := by rw [k1 r9 (by decide)]; exact h0_9
  obtain ⟨s2, hs2, pc2, r2_10, k2, d2⟩ := step16_add code input pc1 rfl (by rw [hSz]; decide)
  have v2_10 : (reg s2 r10).val = sb + 19 := by
    rw [r2_10, add_no_wrap _ _ (by rw [v1_9, v1_10]; omega), v1_9, v1_10]
  have d2Eq : s2.data = s.data := by rw [d2, d1]; rfl
  obtain ⟨s3, hs3, pc3, r3_10, k3, d3⟩ :=
    step16_loadData code input pc2 rfl (by rw [d2Eq, v2_10]; exact hwD) (by rw [hSz]; decide)
  have v3_10 : (reg s3 r10).val = dirRel := by rw [r3_10, hwDv]
  have v3_5 : (reg s3 r5).val = Q := by rw [k3 r5 (by decide), k2 r5 (by decide), k1 r5 (by decide)]; exact h0_5
  obtain ⟨s4, hs4, pc4, r4_11, k4, d4⟩ := step16_add code input pc3 rfl (by rw [hSz]; decide)
  have v4_11 : (reg s4 r11).val = 2 * Q := by rw [r4_11, add_no_wrap _ _ (by rw [v3_5]; omega), v3_5]; omega
  have v4_10 : (reg s4 r10).val = dirRel := by rw [k4 r10 (by decide)]; exact v3_10
  obtain ⟨s5, hs5, pc5, r5_12, k5, d5⟩ := step16_add code input pc4 rfl (by rw [hSz]; decide)
  have v5_12 : (reg s5 r12).val = dirRel + 2 * Q := by
    rw [r5_12, add_no_wrap _ _ (by rw [v4_10, v4_11]; omega), v4_10, v4_11]
  have v5_8 : (reg s5 r8).val = ownerUsed := by
    rw [k5 r8 (by decide), k4 r8 (by decide), k3 r8 (by decide), k2 r8 (by decide), k1 r8 (by decide)]; exact h0_8
  obtain ⟨s6, hs6, pc6, r6_12, k6, d6⟩ := step16_add code input pc5 rfl (by rw [hSz]; decide)
  have v6_12 : (reg s6 r12).val = dirRel + 2 * Q + ownerUsed := by
    rw [r6_12, add_no_wrap _ _ (by rw [v5_12, v5_8]; exact hTotLt), v5_12, v5_8]
  obtain ⟨s7, hs7, pc7, r7_13, k7, d7⟩ := step16_imm code input pc6 rfl (by rw [hSz]; decide)
  have v7_13 : (reg s7 r13).val = 15 := by rw [r7_13]
  have v7_9 : (reg s7 r9).val = sb := by
    rw [k7 r9 (by decide), k6 r9 (by decide), k5 r9 (by decide), k4 r9 (by decide),
      k3 r9 (by decide), k2 r9 (by decide)]; exact v1_9
  obtain ⟨s8, hs8, pc8, r8_13, k8, d8⟩ := step16_add code input pc7 rfl (by rw [hSz]; decide)
  have v8_13 : (reg s8 r13).val = sb + 15 := by
    rw [r8_13, add_no_wrap _ _ (by rw [v7_9, v7_13]; omega), v7_9, v7_13]
  have d8Eq : s8.data = s.data := by rw [d8, d7, d6, d5, d4, d3, d2Eq]
  have b8_13 : (reg s8 r13).val < s8.data.size := by rw [d8Eq, hsz, v8_13]; omega
  obtain ⟨s9, hs9, pc9, kr9, d9⟩ := step16_storeData code input pc8 rfl (by rw [hSz]; decide) b8_13
  have v9_9 : (reg s9 r9).val = sb := by rw [reg_of_regs_eq kr9 r9, k8 r9 (by decide)]; exact v7_9
  have v9_10 : (reg s9 r10).val = dirRel := by
    rw [reg_of_regs_eq kr9 r10, k8 r10 (by decide), k7 r10 (by decide), k6 r10 (by decide), k5 r10 (by decide)]; exact v4_10
  obtain ⟨s10, hs10, pc10, r10_10, k10, d10⟩ := step16_add code input pc9 rfl (by rw [hSz]; decide)
  have v10_10 : (reg s10 r10).val = sb + dirRel := by
    rw [r10_10, add_no_wrap _ _ (by rw [v9_9, v9_10]; exact hDirLt), v9_9, v9_10]
  have v10_9 : (reg s10 r9).val = sb := by rw [k10 r9 (by decide)]; exact v9_9
  obtain ⟨s11, hs11, pc11, r11_12, k11, d11⟩ := step16_mov code input pc10 rfl (by rw [hSz]; decide)
  have v11_12 : (reg s11 r12).val = sb := by rw [r11_12]; exact v10_9
  have s11_0 : (reg s11 rZero).val = 0 := by
    rw [k11 rZero (by decide), k10 rZero (by decide), reg_of_regs_eq kr9 rZero, k8 rZero (by decide),
      k7 rZero (by decide), k6 rZero (by decide), k5 rZero (by decide), k4 rZero (by decide),
      k3 rZero (by decide), k2 rZero (by decide), k1 rZero (by decide)]; exact h0_0
  obtain ⟨s12, hs12, pc12, r12_7, k12, d12⟩ := step16_mov code input pc11 rfl (by rw [hSz]; decide)
  have v12_7 : (reg s12 r7).val = 0 := by rw [r12_7]; exact s11_0
  have v12_0 : (reg s12 rZero).val = 0 := by rw [k12 rZero (by decide)]; exact s11_0
  obtain ⟨s13, hs13, pc13, r13_8, k13, d13⟩ := step16_mov code input pc12 rfl (by rw [hSz]; decide)
  have hSteps : Steps code input 13 s0 s13 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5
      (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10
        (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.zero s13)))))))))))))
  have hData13 : s13.data = s9.data := by rw [d13, d12, d11, d10]
  have v8_12 : (reg s8 r12).val = dirRel + 2 * Q + ownerUsed := by
    rw [k8 r12 (by decide), k7 r12 (by decide)]; exact v6_12
  refine ⟨s13, hSteps.halts (step_halt_at (by rw [pc13]; rfl)), pc13,
    by rw [hData13, d9, Array.size_set, d8Eq, hsz], ?_,
    by rw [k13 r7 (by decide)]; exact v12_7,
    by rw [r13_8]; exact v12_0,
    by rw [k13 r9 (by decide), k12 r9 (by decide), k11 r9 (by decide)]; exact v10_9,
    by rw [k13 r10 (by decide), k12 r10 (by decide), k11 r10 (by decide)]; exact v10_10,
    by rw [k13 r11 (by decide), k12 r11 (by decide), k11 r11 (by decide), k10 r11 (by decide),
        reg_of_regs_eq kr9 r11, k8 r11 (by decide), k7 r11 (by decide), k6 r11 (by decide), k5 r11 (by decide)]; exact v4_11,
    by rw [k13 r12 (by decide), k12 r12 (by decide)]; exact v11_12, ?_, ?_⟩
  · intro q hq
    have ⟨hn10, hn11, hn12, hn13⟩ := hKeep6 q hq
    have hn7 : q ≠ r7 := by intro e; subst e; exact absurd hq (by decide)
    have hn8 : q ≠ r8 := by intro e; subst e; exact absurd hq (by decide)
    rw [k13 q hn8, k12 q hn7, k11 q hn12, k10 q hn10, reg_of_regs_eq kr9 q,
      k8 q hn13, k7 q hn13, k6 q hn12, k5 q hn12, k4 q hn11, k3 q hn10, k2 q hn10, k1 q hn10]; rfl
  · rw [hData13, d9, mem_set_getElem?, v8_13, ite_eq_left rfl, Option.map_some, v8_12]
  · intro addr hne
    rw [hData13, d9, mem_set_getElem?, v8_13, ite_eq_right hne, d8Eq]

def shiftDirAndTotalCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits) :
    Program (layout16 bits inputCap workCap hi hw) :=
  joinHalt (shiftDirSetupCode (hi := hi) (hw := hw) h24) (shiftDirCode r10 r11 r12)
    (by rw [shiftDirSetupCode_size]; decide)

private theorem shiftDirCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (rDir rCount rDelta : Fin 16) :
    (shiftDirCode (hi := hi) (hw := hw) rDir rCount rDelta).size = 11 := rfl

theorem run_shiftDirAndTotal {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    {n m root Q treeBase sb dirRel ownerUsed : Nat}
    (hSbFit : sb + 24 ≤ workCap) (hSbLt : sb + 24 < 2 ^ bits)
    (hDirFit : sb + dirRel + 2 * Q ≤ workCap) (hDirLt : sb + dirRel < 2 ^ bits)
    (hTotLt : dirRel + 2 * Q + ownerUsed < 2 ^ bits)
    (h24LtDir : 24 ≤ dirRel)
    (s : State (layout16 bits inputCap workCap hi hw))
    (hsz : s.data.size = workCap)
    (hConsts : ConstRegs n m root s)
    (h5 : (reg s r5).val = Q) (h6 : (reg s r6).val = treeBase)
    (h8 : (reg s r8).val = ownerUsed) (h9 : (reg s r9).val = sb)
    (hDirAt : (s.data[sb + hdrOwnerDir]?).map Fin.val = some dirRel)
    (hDirVals : ∀ j < 2 * Q, ∃ w : Word bits, s.data[sb + dirRel + j]? = some w ∧ (w.val = 0 ∨ sb ≤ w.val)) :
    let code := shiftDirAndTotalCode (hi := hi) (hw := hw) h24
    ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw))
      (states : List (State (layout16 bits inputCap workCap hi hw))),
      steps ≤ 18 * Q + 20 ∧
      run code input steps (Phase.initial s) = some ⟨t, steps⟩ ∧
      SuccessfulTrace code input (Phase.initial s) states ⟨t, steps⟩ ∧
      tracePeakWords input states = footprint (layout16 bits inputCap workCap hi hw) ∧
      t.pc = code.size - 1 ∧ t.data.size = workCap ∧
      RamSealedPacker.SealedPackEntryRegs n m root Q treeBase 0 0 sb t ∧
      (t.data[sb + hdrTotalWords]?).map Fin.val = some (dirRel + 2 * Q + ownerUsed) ∧
      (∀ j < 2 * Q, ∃ w₀ w₁ : Word bits,
        s.data[sb + dirRel + j]? = some w₀ ∧ t.data[sb + dirRel + j]? = some w₁ ∧
        w₁.val = if w₀.val = 0 then 0 else w₀.val - sb) ∧
      (∀ addr, addr ≠ sb + hdrTotalWords → (addr < sb + dirRel ∨ sb + dirRel + 2 * Q ≤ addr) →
        t.data[addr]? = s.data[addr]?) := by
  intro code
  have hHdrRet : hdrRetainedWords = 15 := rfl
  have hHdrTot : hdrTotalWords = 15 := rfl
  obtain ⟨t1, hRun1, pct1, dt1sz, kt1, v1_7, v1_8, v1_9, v1_10, v1_11, v1_12, d1_tot, d1_fr⟩ :=
    run_shiftDirSetup h24 input hSbFit hSbLt hDirLt hTotLt s hsz hDirAt hConsts.zero h5 h8 h9
  have hVals1 : ∀ j < 2 * Q, ∃ w : Word bits, t1.data[sb + dirRel + j]? = some w ∧ (w.val = 0 ∨ sb ≤ w.val) := by
    intro j hj
    rw [d1_fr (sb + dirRel + j) (by rw [hHdrRet]; omega)]
    exact hDirVals j hj
  obtain ⟨k2, t2, hk2Bnd, hRun2, pct2, dt2sz, kt2, hShifted, hF2⟩ :=
    run_shiftDir input (rDir := r10) (rCount := r11) (rDelta := r12) (by decide)
      hDirFit t1 (by rw [kt1 rZero (by decide)]; exact hConsts.zero)
      (by rw [kt1 rOne (by decide)]; exact hConsts.one) v1_10 v1_11 v1_12 hVals1
  have hs1 : 0 < (shiftDirSetupCode (hi := hi) (hw := hw) h24).size := by rw [shiftDirSetupCode_size]; decide
  have hs2 : 0 < (shiftDirCode (hi := hi) (hw := hw) r10 r11 r12).size := by rw [shiftDirCode_size]; decide
  obtain ⟨_, _, t, states, jreg, jdt, jpct, hRunTot, hTraceTot, hPeakTot⟩ :=
    run_joinHalt_end _ _ hs1 hs2 rfl rfl hRun1 pct1 rfl rfl hRun2 pct2
  have hConstsT : ConstRegs n m root t :=
    { zero := by rw [reg_of_regs_eq jreg rZero, kt2 rZero (by decide), kt1 rZero (by decide)]; exact hConsts.zero
      one := by rw [reg_of_regs_eq jreg rOne, kt2 rOne (by decide), kt1 rOne (by decide)]; exact hConsts.one
      nVal := by rw [reg_of_regs_eq jreg rN, kt2 rN (by decide), kt1 rN (by decide)]; exact hConsts.nVal
      mVal := by rw [reg_of_regs_eq jreg rM, kt2 rM (by decide), kt1 rM (by decide)]; exact hConsts.mVal
      rootVal := by rw [reg_of_regs_eq jreg rRoot, kt2 rRoot (by decide), kt1 rRoot (by decide)]; exact hConsts.rootVal }
  have hEntryRegs : RamSealedPacker.SealedPackEntryRegs n m root Q treeBase 0 0 sb t :=
    { consts := hConstsT
      qVal := by rw [reg_of_regs_eq jreg r5, kt2 r5 (by decide), kt1 r5 (by decide)]; exact h5
      treeBaseVal := by rw [reg_of_regs_eq jreg r6, kt2 r6 (by decide), kt1 r6 (by decide)]; exact h6
      forestPtrsVal := by rw [reg_of_regs_eq jreg r7, kt2 r7 (by decide)]; exact v1_7
      exitPtrsVal := by rw [reg_of_regs_eq jreg r8, kt2 r8 (by decide)]; exact v1_8
      sealedBaseVal := by rw [reg_of_regs_eq jreg r9, kt2 r9 (by decide)]; exact v1_9 }
  refine ⟨14 + k2, t, states, by omega, hRunTot, hTraceTot, hPeakTot, jpct, by rw [jdt, dt2sz],
    hEntryRegs, ?_, ?_, ?_⟩
  · have hTotEq15 : hdrTotalWords = hdrRetainedWords := rfl
    rw [jdt, hF2 (sb + hdrTotalWords) (Or.inl (by rw [hHdrTot]; omega)), hTotEq15]; exact d1_tot
  · intro j hj
    obtain ⟨w₀, w₁, hw₀, hw₁, hwEq⟩ := hShifted j hj
    rw [d1_fr (sb + dirRel + j) (by rw [hHdrRet]; omega)] at hw₀
    rw [jdt]
    exact ⟨w₀, w₁, hw₀, hw₁, hwEq⟩
  · intro addr hneTot hOut
    rw [jdt, hF2 addr hOut, d1_fr addr hneTot]

end StageGluers

/-! ## Section 4: `ParentSpec` / `ValidDepthTree` Uniqueness and `StaticTreeSlice` Builder -/

section StaticSliceAndUniqueness

open PaperB.Digraph
open PaperB.LabelledQuotient

theorem digraph_parentSpec_unique
    (G : Digraph) (r : Fin G.vertexCount) (rank : Fin G.vertexCount → Nat)
    (progress : ∀ x y : Fin G.vertexCount, G.HasArc x y → rank x < rank y)
    {p₁ p₂ : Fin G.vertexCount → Fin G.vertexCount}
    (h₁ : ParentSpec G r p₁) (h₂ : ParentSpec G r p₂) : p₁ = p₂ := by
  funext v
  by_cases hvr : v = r
  · subst hvr; exact h₁.root.trans h₂.root.symm
  · by_cases hReach : G.InitiallyReachable r v
    · have i1 := h₁.immediate hReach hvr
      have i2 := h₂.immediate hReach hvr
      by_cases he : p₁ v = p₂ v
      · exact he
      · have hd12 : G.Dominates r (p₁ v) (p₂ v) := i2.2.2 (p₁ v) i1.1 i1.2.1
        have hd21 : G.Dominates r (p₂ v) (p₁ v) := i1.2.2 (p₂ v) i2.1 i2.2.1
        have hr1 := rank_lt_of_strict_dominator progress
          (initiallyReachable_of_dominates hReach i2.2.1) hd12 he
        have hr2 := rank_lt_of_strict_dominator progress
          (initiallyReachable_of_dominates hReach i1.2.1) hd21 (Ne.symm he)
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hr1 hr2))
    · rcases h₁.nonroot v hvr with ⟨hr, _⟩ | ⟨_, hp1⟩
      · exact False.elim (hReach hr)
      · rcases h₂.nonroot v hvr with ⟨hr, _⟩ | ⟨_, hp2⟩
        · exact False.elim (hReach hr)
        · exact hp1.trans hp2.symm

theorem validDepthTree_unique {Q : Nat} (hQPos : 1 ≤ Q) (parent : Fin Q → Fin Q)
    (hParLt : ∀ v : Fin Q, 1 ≤ v.val → (parent v).val < v.val)
    {d₁ d₂ : Fin Q → Nat}
    (h₁ : ValidDepthTree ⟨0, hQPos⟩ parent d₁)
    (h₂ : ValidDepthTree ⟨0, hQPos⟩ parent d₂) : d₁ = d₂ := by
  have hAt : ∀ b k : Nat, k ≤ b → (hk : k < Q) → d₁ ⟨k, hk⟩ = d₂ ⟨k, hk⟩ := by
    intro b
    induction b with
    | zero =>
      intro k hkB hk
      have hk0 : k = 0 := Nat.le_zero.mp hkB
      subst hk0
      exact h₁.depth_root.trans h₂.depth_root.symm
    | succ b ih =>
      intro k hkB hk
      cases k with
      | zero => exact h₁.depth_root.trans h₂.depth_root.symm
      | succ k' =>
        let v : Fin Q := ⟨k' + 1, hk⟩
        have hne : v ≠ ⟨0, hQPos⟩ := fun e => by have := congrArg Fin.val e; simp [v] at this
        have hPar : (parent v).val < k' + 1 := hParLt v (by simp [v])
        have hEqPar : d₁ (parent v) = d₂ (parent v) :=
          ih (parent v).val (Nat.le_trans (Nat.le_of_lt_succ hPar) (Nat.le_of_lt_succ hkB)) (parent v).isLt
        rw [h₁.depth_step v hne, h₂.depth_step v hne, hEqPar]
  funext v
  exact hAt v.val v.val (Nat.le_refl _) v.isLt

theorem nodup_getElem_inj_local {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (he : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hNotMem, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
        exact False.elim (hNotMem (he ▸ List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at he
        exact False.elim (hNotMem (he.symm ▸ List.getElem_mem _))
      | succ j' =>
        simp only [List.getElem_cons_succ] at he
        exact congrArg Nat.succ (ih hnd' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) he)

theorem avoidPath_mono_local {V : Type} {edge : V → V → Prop}
    {f₁ f₂ : V → Prop} (hsub : ∀ z, f₂ z → f₁ z) {u v : V}
    (p : AvoidPath edge f₁ u v) : AvoidPath edge f₂ u v := by
  induction p with
  | refl u hal => exact AvoidPath.refl u (fun h => hal (hsub u h))
  | step u w v hal harc _ ih => exact AvoidPath.step u w v (fun h => hal (hsub u h)) harc ih

theorem denseDigraph_survivingPath_to_g_local
    {g : Digraph} {Q : Nat} {dense : List (Fin g.vertexCount)}
    (hlen : Q = dense.length) {inStart inSrc : Nat → Nat}
    (hArc : ∀ u v : Fin Q,
      (RamDomBuild.denseDigraph Q inStart inSrc).HasArc u v ↔
        g.HasArc (dense[u.val]'(hlen ▸ u.isLt)) (dense[v.val]'(hlen ▸ v.isLt)))
    {failed : Fin g.vertexCount → Prop} {a b : Fin Q}
    (p : (RamDomBuild.denseDigraph Q inStart inSrc).SurvivingPath
      (fun z => failed (dense[z.val]'(hlen ▸ z.isLt))) a b) :
    g.SurvivingPath failed (dense[a.val]'(hlen ▸ a.isLt)) (dense[b.val]'(hlen ▸ b.isLt)) := by
  induction p with
  | refl u hal => exact AvoidPath.refl _ hal
  | step u w _ hal harc _ ih =>
    exact AvoidPath.step _ _ _ hal ((hArc u w).mp harc) ih

theorem g_survivingPath_to_denseDigraph_local
    {g : Digraph} {r : Fin g.vertexCount} {order : List (Fin g.vertexCount)}
    {hTopo : g.IsTopologicalList order}
    {inStart inSrc : Nat → Nat}
    (hArc : ∀ u v : Fin (denseVertices g r order hTopo).length,
      (RamDomBuild.denseDigraph (denseVertices g r order hTopo).length inStart inSrc).HasArc u v ↔
        g.HasArc ((denseVertices g r order hTopo)[u.val]'u.isLt)
          ((denseVertices g r order hTopo)[v.val]'v.isLt))
    (hReach : ∀ i (hi : i < (denseVertices g r order hTopo).length),
      g.InitiallyReachable r ((denseVertices g r order hTopo)[i]'hi))
    {failed : Fin g.vertexCount → Prop} {u v : Fin g.vertexCount}
    (p : g.SurvivingPath failed u v) :
    ∀ a : Fin (denseVertices g r order hTopo).length,
      (denseVertices g r order hTopo)[a.val]'a.isLt = u →
      ∃ b : Fin (denseVertices g r order hTopo).length,
        (denseVertices g r order hTopo)[b.val]'b.isLt = v ∧
        (RamDomBuild.denseDigraph (denseVertices g r order hTopo).length inStart inSrc).SurvivingPath
          (fun z => failed ((denseVertices g r order hTopo)[z.val]'z.isLt)) a b := by
  induction p with
  | refl x hal =>
    intro a ha
    refine ⟨a, ha, AvoidPath.refl a (by
      change ¬ failed ((denseVertices g r order hTopo)[a.val]'a.isLt)
      rw [ha]; exact hal)⟩
  | step x w y hal harc _ ih =>
    intro a ha
    have hwReach : g.InitiallyReachable r w :=
      initiallyReachable_extend (ha ▸ hReach a.val a.isLt) harc
    have hwMem : w ∈ denseVertices g r order hTopo :=
      (denseVertices_mem_iff g r order hTopo w).mpr hwReach
    obtain ⟨wi, hwiLt, hwiEq⟩ := List.mem_iff_getElem.mp hwMem
    let aw : Fin (denseVertices g r order hTopo).length := ⟨wi, hwiLt⟩
    obtain ⟨b, hbEq, hRest⟩ := ih aw hwiEq
    have hArcD : (RamDomBuild.denseDigraph (denseVertices g r order hTopo).length inStart inSrc).HasArc a aw :=
      (hArc a aw).mpr (by dsimp only [aw]; rw [ha, hwiEq]; exact harc)
    exact ⟨b, hbEq, AvoidPath.step a aw b (by
      change ¬ failed ((denseVertices g r order hTopo)[a.val]'a.isLt)
      rw [ha]; exact hal) hArcD hRest⟩

private theorem fin_surjective_of_injective_local {Q : Nat} (f : Fin Q → Fin Q)
    (hinj : ∀ a b : Fin Q, f a = f b → a = b) (k : Fin Q) :
    ∃ v : Fin Q, f v = k := by
  refine Classical.byContradiction fun hNo => ?_
  let img := (List.finRange Q).map f
  have hNdImg : img.Nodup :=
    List.Pairwise.map f (fun _ _ hne he => hne (hinj _ _ he)) (List.nodup_finRange Q)
  have hKNotMem : k ∉ img := by
    intro hm
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
    exact hNo ⟨v, hv⟩
  have hNdCons : (k :: img).Nodup := List.nodup_cons.mpr ⟨hKNotMem, hNdImg⟩
  have hLe := hNdCons.length_le_of_subset (fun z _ => List.mem_finRange z)
  simp only [img, List.length_cons, List.length_map, List.length_finRange] at hLe
  exact Nat.not_succ_le_self Q hLe

private theorem ancestor_iff_isForestAncestor_local {n : Nat} (parent : Fin n → Fin n) (a v : Fin n) :
    Digraph.Ancestor parent a v ↔ IsForestAncestor parent a v := by
  constructor
  · intro h
    induction h with
    | refl => exact IsForestAncestor.refl
    | step w _ ih => exact IsForestAncestor.step w ih
  · intro h
    induction h with
    | refl => exact Digraph.Ancestor.refl
    | step w _ ih => exact Digraph.Ancestor.step w ih

def buildStaticTreeSlice {bits : Nat}
    (mem : Array (Word bits)) (treeBase : Nat)
    {g : Digraph} {r : Fin g.vertexCount} (acyc : g.IsAcyclic)
    {order : List (Fin g.vertexCount)} {hTopo : g.IsTopologicalList order}
    (hFit : treeBase + staticTreeWords (denseVertices g r order hTopo).length ≤ mem.size)
    {inStart inSrc : Nat → Nat}
    {parent : Fin (denseVertices g r order hTopo).length → Fin (denseVertices g r order hTopo).length}
    {depth : Fin (denseVertices g r order hTopo).length → Nat}
    (hQPos : 1 ≤ (denseVertices g r order hTopo).length)
    (hDense0 : (denseVertices g r order hTopo)[0]'(denseVertices_length_pos g r order hTopo) = r)
    (hDenseReach : ∀ i (hi : i < (denseVertices g r order hTopo).length),
      g.InitiallyReachable r ((denseVertices g r order hTopo)[i]'hi))
    (hDenseDigraph : ∀ u v : Fin (denseVertices g r order hTopo).length,
      (RamDomBuild.denseDigraph (denseVertices g r order hTopo).length inStart inSrc).HasArc u v ↔
        g.HasArc ((denseVertices g r order hTopo)[u.val]'u.isLt)
          ((denseVertices g r order hTopo)[v.val]'v.isLt))
    (hParSpec : ParentSpec
      (RamDomBuild.denseDigraph (denseVertices g r order hTopo).length inStart inSrc) ⟨0, hQPos⟩ parent)
    (hTree : ValidDepthTree ⟨0, hQPos⟩ parent depth)
    (hParLt : ∀ v : Fin (denseVertices g r order hTopo).length, 1 ≤ v.val → (parent v).val < v.val)
    (hMemPar : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + v.val]?).map Fin.val = some (parent v).val)
    (hMemDep : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + (denseVertices g r order hTopo).length + v.val]?).map Fin.val = some (depth v))
    (hMemHeavy : ∀ u : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + 2 * (denseVertices g r order hTopo).length + u.val]?).map Fin.val =
        some (match (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).packed.heavy.read u with
          | none => (denseVertices g r order hTopo).length
          | some h => h.val))
    (hMemHead : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + 3 * (denseVertices g r order hTopo).length + v.val]?).map Fin.val =
        some ((StaticHeadSweep.tables (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).packed).head v).val)
    (hMemEnt : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + 4 * (denseVertices g r order hTopo).length + v.val]?).map Fin.val =
        some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.entry.read v))
    (hMemStop : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + 5 * (denseVertices g r order hTopo).length + v.val]?).map Fin.val =
        some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.stop.read v))
    (hMemDofE : ∀ v : Fin (denseVertices g r order hTopo).length,
      (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.entry.read v <
        (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.stop.read v ∧
      (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.stop.read v ≤
        (denseVertices g r order hTopo).length ∧
      (mem[treeBase + 6 * (denseVertices g r order hTopo).length +
        (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.entry.read v]?).map Fin.val =
        some v.val)
    (hMemCsr0 : (mem[treeBase + 7 * (denseVertices g r order hTopo).length]?).map Fin.val = some 0)
    (hMemCsrLast : (mem[treeBase + 8 * (denseVertices g r order hTopo).length]?).map Fin.val =
      some ((denseVertices g r order hTopo).length - 1))
    (hMemBuckets : ∀ u : Fin (denseVertices g r order hTopo).length,
      ∃ lo hi : Nat,
        (mem[treeBase + 7 * (denseVertices g r order hTopo).length + u.val]?).map Fin.val = some lo ∧
        (mem[treeBase + 7 * (denseVertices g r order hTopo).length + u.val + 1]?).map Fin.val = some hi ∧
        hi = lo + (bucketChildren ⟨0, hQPos⟩ parent u).length ∧
        hi ≤ (denseVertices g r order hTopo).length - 1 ∧
        (∀ j : Nat, ∀ hj : j < (bucketChildren ⟨0, hQPos⟩ parent u).length,
          let c := (bucketChildren ⟨0, hQPos⟩ parent u)[j]'hj
          (mem[treeBase + 10 * (denseVertices g r order hTopo).length + 1 + lo + j]?).map Fin.val = some c.val ∧
          (mem[treeBase + 8 * (denseVertices g r order hTopo).length + 1 + lo + j]?).map Fin.val =
            some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.entry.read c) ∧
          (mem[treeBase + 9 * (denseVertices g r order hTopo).length + 1 + lo + j]?).map Fin.val =
            some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.stop.read c)) ∧
        (∀ i j : Nat, i < j → j < hi - lo →
          ∃ ei ej : Nat,
            (mem[treeBase + 8 * (denseVertices g r order hTopo).length + 1 + lo + i]?).map Fin.val = some ei ∧
            (mem[treeBase + 8 * (denseVertices g r order hTopo).length + 1 + lo + j]?).map Fin.val = some ej ∧
            ei < ej)) :
    StaticTreeSlice mem treeBase g r (denseVertices g r order hTopo) := by
  let dense := denseVertices g r order hTopo
  let Q := dense.length
  let x := RamDomAndStaticTree.staticInput hQPos parent depth
  let built := PackedStaticLayout.build x
  let tables := StaticHeadSweep.tables built.packed
  let entryFin : Fin Q → Fin Q := fun v =>
    ⟨built.endpoints.entry.read v, Nat.lt_of_lt_of_le (hMemDofE v).1 (hMemDofE v).2.1⟩
  have hEntryInj : ∀ a b : Fin Q, entryFin a = entryFin b → a = b := by
    intro a b hab
    have hEqVal : built.endpoints.entry.read a = built.endpoints.entry.read b := congrArg Fin.val hab
    have ha := (hMemDofE a).2.2
    have hb := (hMemDofE b).2.2
    rw [hEqVal] at ha
    exact Fin.ext (Option.some.inj (ha.symm.trans hb))
  let denseOfEntryFn : Fin Q → Fin Q := fun k =>
    ((List.finRange Q).find? (fun v => decide (built.endpoints.entry.read v = k.val))).getD ⟨0, hQPos⟩
  have hDenseOfEntry_entry : ∀ v : Fin Q, ∀ hv : built.endpoints.entry.read v < Q,
      denseOfEntryFn ⟨built.endpoints.entry.read v, hv⟩ = v := by
    intro v hv
    have hFind : (List.finRange Q).find? (fun w => decide (built.endpoints.entry.read w = built.endpoints.entry.read v)) = some v := by
      have hAux : ∀ xs : List (Fin Q), xs.Nodup → v ∈ xs →
          (∀ w ∈ xs, built.endpoints.entry.read w = built.endpoints.entry.read v → w = v) →
          xs.find? (fun w => decide (built.endpoints.entry.read w = built.endpoints.entry.read v)) = some v := by
        intro xs hnd hmem huniq
        induction xs with
        | nil => cases hmem
        | cons y ys ih =>
          simp only [List.find?]
          by_cases hy : built.endpoints.entry.read y = built.endpoints.entry.read v
          · simp [hy]; exact huniq y List.mem_cons_self hy
          · have hFalse : decide (built.endpoints.entry.read y = built.endpoints.entry.read v) = false := decide_eq_false hy
            rw [hFalse]; dsimp only
            have hvYs : v ∈ ys := by
              rcases List.mem_cons.mp hmem with rfl | hm
              · exact False.elim (hy rfl)
              · exact hm
            exact ih (List.nodup_cons.mp hnd).2 hvYs (fun w hw => huniq w (List.mem_cons.mpr (Or.inr hw)))
      exact hAux (List.finRange Q) (List.nodup_finRange Q) (List.mem_finRange v)
        (fun w _ hwe => hEntryInj w v (Fin.ext hwe))
    simp only [denseOfEntryFn, hFind, Option.getD_some]
  have hDenseOfEntry_mem : ∀ k : Fin Q,
      (mem[treeBase + 6 * Q + k.val]?).map Fin.val = some (denseOfEntryFn k).val := by
    intro k
    obtain ⟨v, hv⟩ := fin_surjective_of_injective_local entryFin hEntryInj k
    have hvLt : built.endpoints.entry.read v < Q :=
      Nat.lt_of_lt_of_le (hMemDofE v).1 (hMemDofE v).2.1
    have hKVal : k.val = built.endpoints.entry.read v := congrArg Fin.val hv.symm
    have hDns : denseOfEntryFn k = v := by rw [← hv]; exact hDenseOfEntry_entry v hvLt
    rw [hDns, hKVal]
    exact (hMemDofE v).2.2
  let childStartFn : Nat → Nat := fun d =>
    if _ : d < Q then ((mem[treeBase + 7 * Q + d]?).map Fin.val).getD 0 else Q - 1
  have hChildStart_mem : ∀ d : Nat, d ≤ Q →
      (mem[treeBase + 7 * Q + d]?).map Fin.val = some (childStartFn d) := by
    intro d hd
    by_cases hlt : d < Q
    · obtain ⟨lo, _, hLo, _, _, _, _, _⟩ := hMemBuckets ⟨d, hlt⟩
      have hVal : childStartFn d = lo := by dsimp only [childStartFn]; rw [dite_eq_left hlt, hLo]; rfl
      rw [hVal]; exact hLo
    · have hdQ : d = Q := by omega
      subst hdQ
      have hVal : childStartFn Q = Q - 1 := by dsimp only [childStartFn]; rw [dite_eq_right (Nat.lt_irrefl Q)]
      rw [hVal, show treeBase + 7 * Q + Q = treeBase + 8 * Q by omega]
      exact hMemCsrLast
  have hChildStart_bucket : ∀ u : Fin Q,
      childStartFn (u.val + 1) = childStartFn u.val + (bucketChildren ⟨0, hQPos⟩ parent u).length ∧
      childStartFn (u.val + 1) ≤ Q - 1 := by
    intro u
    obtain ⟨lo, hiB, hLo, hHi, hLen, hHiLe, _, _⟩ := hMemBuckets u
    have hLoEq : childStartFn u.val = lo :=
      Option.some.inj ((hChildStart_mem u.val (Nat.le_of_lt u.isLt)).symm.trans hLo)
    have hHiEq : childStartFn (u.val + 1) = hiB := by
      have hm := hChildStart_mem (u.val + 1) u.isLt
      have hHi' : (mem[treeBase + 7 * Q + (u.val + 1)]?).map Fin.val = some hiB := by
        rw [show treeBase + 7 * Q + (u.val + 1) = treeBase + 7 * Q + u.val + 1 by omega]; exact hHi
      exact Option.some.inj (hm.symm.trans hHi')
    rw [hLoEq, hHiEq]; exact ⟨hLen, hHiLe⟩
  have hChildStart_mono : ∀ i j : Nat, i ≤ j → j ≤ Q → childStartFn i ≤ childStartFn j := by
    intro i j hij hjQ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have hk1 : childStartFn i ≤ childStartFn (i + k) := ih (by omega) (by omega)
      have hStep := (hChildStart_bucket ⟨i + k, by omega⟩).1
      rw [← Nat.add_assoc]
      exact Nat.le_trans hk1 (by rw [hStep]; exact Nat.le_add_right _ _)
  have hChildStart_zero : childStartFn 0 = 0 := by
    have hm := hChildStart_mem 0 (Nat.zero_le Q)
    simp only [Nat.add_zero] at hm
    exact Option.some.inj (hm.symm.trans hMemCsr0)
  have hChildStart_end : childStartFn Q = Q - 1 := by
    dsimp only [childStartFn]; rw [dite_eq_right (Nat.lt_irrefl Q)]
  have hBucketOfPos : ∀ pos : Nat, pos < Q - 1 →
      ∃ u : Fin Q, childStartFn u.val ≤ pos ∧ pos < childStartFn (u.val + 1) := by
    intro pos hpos
    have aux : ∀ bound : Nat, bound ≤ Q → pos < childStartFn bound →
        ∃ u : Fin Q, childStartFn u.val ≤ pos ∧ pos < childStartFn (u.val + 1) := by
      intro bound
      induction bound with
      | zero => intro _ h0; rw [hChildStart_zero] at h0; omega
      | succ b ih =>
        intro hb hSb
        by_cases hpPrev : pos < childStartFn b
        · exact ih (by omega) hpPrev
        · exact ⟨⟨b, by omega⟩, Nat.not_lt.mp hpPrev, by simpa only [Nat.succ_eq_add_one] using hSb⟩
    exact aux Q (Nat.le_refl _) (by rw [hChildStart_end]; exact hpos)
  let childIdFn : Fin (Q - 1) → Fin Q := fun pos =>
    match mem[treeBase + (10 * Q + 1) + pos.val]? with
    | some w => if hw : w.val < Q then ⟨w.val, hw⟩ else ⟨0, hQPos⟩
    | none => ⟨0, hQPos⟩
  have hChildPosSpec : ∀ (u : Fin Q) (pos : Nat)
      (hlo : childStartFn u.val ≤ pos) (hhi : pos < childStartFn (u.val + 1))
      (hp : pos < Q - 1),
      ∃ hj : pos - childStartFn u.val < (bucketChildren ⟨0, hQPos⟩ parent u).length,
        let c := (bucketChildren ⟨0, hQPos⟩ parent u)[pos - childStartFn u.val]'hj
        childIdFn ⟨pos, hp⟩ = c ∧
        (mem[treeBase + (8 * Q + 1) + pos]?).map Fin.val = some (built.endpoints.entry.read c) ∧
        (mem[treeBase + (9 * Q + 1) + pos]?).map Fin.val = some (built.endpoints.stop.read c) ∧
        (mem[treeBase + (10 * Q + 1) + pos]?).map Fin.val = some c.val := by
    intro u pos hlo hhi hp
    obtain ⟨lo, hiB, hLo, hHi, hLen, _, hKids, _⟩ := hMemBuckets u
    have hLoEq : childStartFn u.val = lo :=
      Option.some.inj ((hChildStart_mem u.val (Nat.le_of_lt u.isLt)).symm.trans hLo)
    have hHiEq : childStartFn (u.val + 1) = hiB := by
      have hm := hChildStart_mem (u.val + 1) u.isLt
      have hHi' : (mem[treeBase + 7 * Q + (u.val + 1)]?).map Fin.val = some hiB := by
        rw [show treeBase + 7 * Q + (u.val + 1) = treeBase + 7 * Q + u.val + 1 by omega]; exact hHi
      exact Option.some.inj (hm.symm.trans hHi')
    have hj : pos - childStartFn u.val < (bucketChildren ⟨0, hQPos⟩ parent u).length := by omega
    obtain ⟨hId, hEn, hSt⟩ := hKids (pos - childStartFn u.val) hj
    have hAddrId : treeBase + 10 * Q + 1 + lo + (pos - childStartFn u.val) = treeBase + (10 * Q + 1) + pos := by omega
    have hAddrEn : treeBase + 8 * Q + 1 + lo + (pos - childStartFn u.val) = treeBase + (8 * Q + 1) + pos := by omega
    have hAddrSt : treeBase + 9 * Q + 1 + lo + (pos - childStartFn u.val) = treeBase + (9 * Q + 1) + pos := by omega
    have hId' : (mem[treeBase + (10 * Q + 1) + pos]?).map Fin.val =
        some ((bucketChildren ⟨0, hQPos⟩ parent u)[pos - childStartFn u.val]'hj).val := by
      rw [← hAddrId]; exact hId
    have hEn' : (mem[treeBase + (8 * Q + 1) + pos]?).map Fin.val =
        some (built.endpoints.entry.read ((bucketChildren ⟨0, hQPos⟩ parent u)[pos - childStartFn u.val]'hj)) := by
      rw [← hAddrEn]; exact hEn
    have hSt' : (mem[treeBase + (9 * Q + 1) + pos]?).map Fin.val =
        some (built.endpoints.stop.read ((bucketChildren ⟨0, hQPos⟩ parent u)[pos - childStartFn u.val]'hj)) := by
      rw [← hAddrSt]; exact hSt
    have hIdEq : childIdFn ⟨pos, hp⟩ = (bucketChildren ⟨0, hQPos⟩ parent u)[pos - childStartFn u.val]'hj := by
      dsimp only [childIdFn]
      cases hq : mem[treeBase + (10 * Q + 1) + pos]? with
      | none => simp [hq] at hId'
      | some w =>
        have hwVal : w.val = ((bucketChildren ⟨0, hQPos⟩ parent u)[pos - childStartFn u.val]'hj).val := by
          simpa [hq] using hId'
        have hwLt : w.val < Q := by rw [hwVal]; exact ((bucketChildren ⟨0, hQPos⟩ parent u)[pos - childStartFn u.val]'hj).isLt
        dsimp only; rw [dite_eq_left hwLt]; exact Fin.ext hwVal
    exact ⟨hj, hIdEq, hEn', hSt', hId'⟩
  have hDReachAll : ∀ v : Fin Q,
      (RamDomBuild.denseDigraph Q inStart inSrc).InitiallyReachable ⟨0, hQPos⟩ v := by
    intro v
    have hRg : g.InitiallyReachable r (dense[v.val]'v.isLt) := hDenseReach v.val v.isLt
    obtain ⟨b, hbEq, hpD⟩ := g_survivingPath_to_denseDigraph_local hDenseDigraph hDenseReach hRg ⟨0, hQPos⟩ hDense0
    have hbV : b = v := Fin.ext (nodup_getElem_inj_local (denseVertices_nodup g r order hTopo) b.isLt v.isLt hbEq)
    rw [← hbV]; exact hpD
  have hDomIffD : ∀ a b : Fin Q,
      (RamDomBuild.denseDigraph Q inStart inSrc).Dominates ⟨0, hQPos⟩ a b ↔
        g.Dominates r (dense[a.val]'a.isLt) (dense[b.val]'b.isLt) := by
    intro a b
    constructor
    · intro hDomD hgPath
      obtain ⟨b', hb'Eq, hdPath⟩ :=
        g_survivingPath_to_denseDigraph_local hDenseDigraph hDenseReach hgPath ⟨0, hQPos⟩ hDense0
      have hb' : b' = b :=
        Fin.ext (nodup_getElem_inj_local (denseVertices_nodup g r order hTopo) b'.isLt b.isLt hb'Eq)
      have hdPath' : (RamDomBuild.denseDigraph Q inStart inSrc).SurvivingPath
          (fun z => z = a) ⟨0, hQPos⟩ b :=
        hb' ▸ avoidPath_mono_local (fun _ hz => hz ▸ rfl) hdPath
      exact hDomD hdPath'
    · intro hDomG hdPath
      have hdPathG : (RamDomBuild.denseDigraph Q inStart inSrc).SurvivingPath
          (fun z : Fin Q => dense[z.val]'z.isLt = dense[a.val]'a.isLt) ⟨0, hQPos⟩ b :=
        avoidPath_mono_local
          (fun z hz => Fin.ext (nodup_getElem_inj_local (denseVertices_nodup g r order hTopo) z.isLt a.isLt hz))
          hdPath
      have hgPath := denseDigraph_survivingPath_to_g_local (Q := Q) (dense := dense) rfl
        (fun u v => hDenseDigraph u v) (failed := fun z => z = dense[a.val]'a.isLt) hdPathG
      rw [hDense0] at hgPath
      exact hDomG hgPath
  have hDAcyc : ∃ qRank : Fin Q → Nat,
      ∀ u v : Fin Q, (RamDomBuild.denseDigraph Q inStart inSrc).HasArc u v → qRank u < qRank v := by
    obtain ⟨rank, progress⟩ := acyc
    exact ⟨fun u => rank (dense[u.val]'u.isLt), fun u v huv => progress _ _ ((hDenseDigraph u v).mp huv)⟩
  refine
    { qPos := hQPos
      nodup := denseVertices_nodup g r order hTopo
      head_eq := hDense0
      reach_mem := hDenseReach
      mem_reach := fun v hv => (denseVertices_mem_iff g r order hTopo v).mpr hv
      domParent := parent
      domDepth := depth
      heavy := fun u => match built.packed.heavy.read u with | none => Q | some h => h.val
      head := tables.head
      entry := built.endpoints.entry.read
      stop := built.endpoints.stop.read
      denseOfEntry := denseOfEntryFn
      childStart := childStartFn
      childIds := childIdFn
      fit := hFit
      domParent_mem := hMemPar
      domDepth_mem := hMemDep
      heavy_mem := hMemHeavy
      head_mem := hMemHead
      entry_mem := hMemEnt
      stop_mem := hMemStop
      denseOfEntry_mem := hDenseOfEntry_mem
      childStart_mem := hChildStart_mem
      childEntries_mem := fun pos => by
        obtain ⟨u, hlo, hhi⟩ := hBucketOfPos pos.val pos.isLt
        obtain ⟨_, hIdEq, hEn, _, _⟩ := hChildPosSpec u pos.val hlo hhi pos.isLt
        rw [hIdEq]; exact hEn
      childStops_mem := fun pos => by
        obtain ⟨u, hlo, hhi⟩ := hBucketOfPos pos.val pos.isLt
        obtain ⟨_, hIdEq, _, hSt, _⟩ := hChildPosSpec u pos.val hlo hhi pos.isLt
        rw [hIdEq]; exact hSt
      childIds_mem := fun pos => by
        obtain ⟨u, hlo, hhi⟩ := hBucketOfPos pos.val pos.isLt
        obtain ⟨_, hIdEq, _, _, hId⟩ := hChildPosSpec u pos.val hlo hhi pos.isLt
        rw [hIdEq]; exact hId
      domParent_root := by rw [hTree.parent_root]
      domParent_lt := fun v hv => hParLt v hv
      domDepth_root := hTree.depth_root
      domDepth_step := fun v hv => hTree.depth_step v (fun e => by rw [e] at hv; exact Nat.lt_irrefl 0 hv)
      domParent_spec := fun v hv => by
        have hvNe : v ≠ ⟨0, hQPos⟩ := fun e => by rw [e] at hv; exact Nat.lt_irrefl 0 hv
        have himmD := hParSpec.immediate (hDReachAll v) hvNe
        refine ⟨fun e => himmD.1 (Fin.ext (nodup_getElem_inj_local (denseVertices_nodup g r order hTopo)
            (parent v).isLt v.isLt e)),
          (hDomIffD (parent v) v).mp himmD.2.1, ?_⟩
        intro a haNe haDom
        have haReach := initiallyReachable_of_dominates (hDenseReach v.val v.isLt) haDom
        obtain ⟨ai, haiLt, haiEq⟩ := List.mem_iff_getElem.mp ((denseVertices_mem_iff g r order hTopo a).mpr haReach)
        let aD : Fin Q := ⟨ai, haiLt⟩
        have haNeD : aD ≠ v := fun e =>
          haNe (haiEq.symm.trans (congrArg (fun z : Fin Q => dense[z.val]'z.isLt) e))
        have haDomD : (RamDomBuild.denseDigraph Q inStart inSrc).Dominates ⟨0, hQPos⟩ aD v :=
          (hDomIffD aD v).mpr (by dsimp only [aD]; rw [haiEq]; exact haDom)
        have hRes := himmD.2.2 aD haNeD haDomD
        rw [← haiEq]
        exact (hDomIffD aD (parent v)).mp hRes
      entry_lt_stop := fun v => ⟨(hMemDofE v).1, (hMemDofE v).2.1⟩
      denseOfEntry_entry := hDenseOfEntry_entry
      dominates_iff_interval := fun a v => by
        obtain ⟨qRank, qProg⟩ := hDAcyc
        have hParSpecQ : ParentSpec (RamDomBuild.denseDigraph Q inStart inSrc) ⟨0, hQPos⟩ parent := hParSpec
        have hAncDom : Ancestor (parent : Fin (RamDomBuild.denseDigraph Q inStart inSrc).vertexCount → _) a v ↔
            (RamDomBuild.denseDigraph Q inStart inSrc).Dominates ⟨0, hQPos⟩ a v :=
          ancestor_iff_dominates (d := a) qProg hParSpecQ (hDReachAll v)
        have hAncFor : Ancestor parent a v ↔ IsForestAncestor parent a v :=
          ancestor_iff_isForestAncestor_local parent a v
        rw [← hDomIffD a v, ← hAncDom]
        change Ancestor parent a v ↔ _
        rw [hAncFor, isForestAncestor_iff_dfsIntervalContains hTree a v]
        have hOk := RamDomAndStaticTree.staticInputOK hQPos hTree
        have hTabRead : ∀ {α : Type} (f : Fin Q → α), (PackedStaticLayout.tabulate f).read = f :=
          fun f => funext (PackedStaticLayout.read_tabulate f)
        have hEntA := PackedStaticLayout.entry_exact x hOk a
        have hEntV := PackedStaticLayout.entry_exact x hOk v
        have hStopA := PackedStaticLayout.stop_exact x hOk a
        simp only [x, RamDomAndStaticTree.staticInput, hTabRead] at hEntA hEntV hStopA
        change dfsIntervalContains ⟨0, hQPos⟩ parent depth a v ↔ _
        unfold dfsIntervalContains
        rw [← hStopA, ← hEntA, ← hEntV]
        rfl
      childStart_zero := hChildStart_zero
      childStart_end := hChildStart_end
      childStart_mono := hChildStart_mono
      childIds_mem_iff := fun d c => by
        constructor
        · rintro ⟨pos, hlo, hhi, hp, hEq⟩
          obtain ⟨_, hIdEq, _, _, _⟩ := hChildPosSpec d pos hlo hhi hp
          have hcMem : c ∈ bucketChildren ⟨0, hQPos⟩ parent d := by
            rw [← hEq, hIdEq]; exact List.getElem_mem _
          have hcProp := (mem_bucketChildren_iff ⟨0, hQPos⟩ parent d c).mp hcMem
          exact ⟨fun e => hcProp.1 (Fin.ext e), hcProp.2⟩
        · rintro ⟨hc0, hpc⟩
          have hcNe : c ≠ ⟨0, hQPos⟩ := fun e => hc0 (congrArg Fin.val e)
          have hcMem : c ∈ bucketChildren ⟨0, hQPos⟩ parent d :=
            (mem_bucketChildren_iff ⟨0, hQPos⟩ parent d c).mpr ⟨hcNe, hpc⟩
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hcMem
          have hStep := hChildStart_bucket d
          let pos := childStartFn d.val + j
          have hlo : childStartFn d.val ≤ pos := Nat.le_add_right _ _
          have hhi : pos < childStartFn (d.val + 1) := by dsimp only [pos]; omega
          have hp : pos < Q - 1 := by dsimp only [pos]; omega
          obtain ⟨hj', hIdEq, _, _, _⟩ := hChildPosSpec d pos hlo hhi hp
          refine ⟨pos, hlo, hhi, hp, ?_⟩
          have hGet : (bucketChildren ⟨0, hQPos⟩ parent d)[pos - childStartFn d.val]'hj' =
              (bucketChildren ⟨0, hQPos⟩ parent d)[j]'hj := by congr 1; exact Nat.add_sub_cancel_left _ _
          exact hIdEq.trans (hGet.trans hjEq)
      childEntries_strict := fun d i j hlo hij hhi hi hj => by
        obtain ⟨lo, hiB, hLo, hHi, _, _, _, hMon⟩ := hMemBuckets d
        have hLoEq : childStartFn d.val = lo :=
          Option.some.inj ((hChildStart_mem d.val (Nat.le_of_lt d.isLt)).symm.trans hLo)
        have hHiEq : childStartFn (d.val + 1) = hiB := by
          have hm := hChildStart_mem (d.val + 1) d.isLt
          have hHi' : (mem[treeBase + 7 * Q + (d.val + 1)]?).map Fin.val = some hiB := by
            rw [show treeBase + 7 * Q + (d.val + 1) = treeBase + 7 * Q + d.val + 1 by omega]; exact hHi
          exact Option.some.inj (hm.symm.trans hHi')
        have hi0 : i - childStartFn d.val < j - childStartFn d.val := by omega
        have hj0 : j - childStartFn d.val < hiB - lo := by omega
        obtain ⟨ei, ej, hei, hej, hlt⟩ := hMon (i - childStartFn d.val) (j - childStartFn d.val) hi0 hj0
        have hAddrI : treeBase + 8 * Q + 1 + lo + (i - childStartFn d.val) = treeBase + (8 * Q + 1) + i := by omega
        have hAddrJ : treeBase + 8 * Q + 1 + lo + (j - childStartFn d.val) = treeBase + (8 * Q + 1) + j := by omega
        obtain ⟨_, hIdI, hEnI, _, _⟩ := hChildPosSpec d i hlo (by omega) hi
        obtain ⟨_, hIdJ, hEnJ, _, _⟩ := hChildPosSpec d j (by omega) hhi hj
        have hEiEq : built.endpoints.entry.read (childIdFn ⟨i, hi⟩) = ei := by
          rw [hIdI]; rw [hAddrI] at hei; exact Option.some.inj (hEnI.symm.trans hei)
        have hEjEq : built.endpoints.entry.read (childIdFn ⟨j, hj⟩) = ej := by
          rw [hIdJ]; rw [hAddrJ] at hej; exact Option.some.inj (hEnJ.symm.trans hej)
        rw [hEiEq, hEjEq]; exact hlt }

theorem buildStaticTreeSlice_matches {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} (acyc : g.IsAcyclic)
    {order : List (Fin g.vertexCount)} {hTopo : g.IsTopologicalList order}
    (hFit : treeBase + staticTreeWords (denseVertices g r order hTopo).length ≤ mem.size)
    {inStart inSrc : Nat → Nat}
    {parent : Fin (denseVertices g r order hTopo).length → Fin (denseVertices g r order hTopo).length}
    {depth : Fin (denseVertices g r order hTopo).length → Nat}
    (hQPos : 1 ≤ (denseVertices g r order hTopo).length)
    (hDense0 : (denseVertices g r order hTopo)[0]'(denseVertices_length_pos g r order hTopo) = r)
    (hDenseReach : ∀ i (hi : i < (denseVertices g r order hTopo).length),
      g.InitiallyReachable r ((denseVertices g r order hTopo)[i]'hi))
    (hDenseDigraph : ∀ u v : Fin (denseVertices g r order hTopo).length,
      (RamDomBuild.denseDigraph (denseVertices g r order hTopo).length inStart inSrc).HasArc u v ↔
        g.HasArc ((denseVertices g r order hTopo)[u.val]'u.isLt)
          ((denseVertices g r order hTopo)[v.val]'v.isLt))
    (hParSpec : ParentSpec
      (RamDomBuild.denseDigraph (denseVertices g r order hTopo).length inStart inSrc) ⟨0, hQPos⟩ parent)
    (hTree : ValidDepthTree ⟨0, hQPos⟩ parent depth)
    (hParLt : ∀ v : Fin (denseVertices g r order hTopo).length, 1 ≤ v.val → (parent v).val < v.val)
    (hMemPar : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + v.val]?).map Fin.val = some (parent v).val)
    (hMemDep : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + (denseVertices g r order hTopo).length + v.val]?).map Fin.val = some (depth v))
    (hMemHeavy : ∀ u : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + 2 * (denseVertices g r order hTopo).length + u.val]?).map Fin.val =
        some (match (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).packed.heavy.read u with
          | none => (denseVertices g r order hTopo).length
          | some h => h.val))
    (hMemHead : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + 3 * (denseVertices g r order hTopo).length + v.val]?).map Fin.val =
        some ((StaticHeadSweep.tables (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).packed).head v).val)
    (hMemEnt : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + 4 * (denseVertices g r order hTopo).length + v.val]?).map Fin.val =
        some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.entry.read v))
    (hMemStop : ∀ v : Fin (denseVertices g r order hTopo).length,
      (mem[treeBase + 5 * (denseVertices g r order hTopo).length + v.val]?).map Fin.val =
        some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.stop.read v))
    (hMemDofE : ∀ v : Fin (denseVertices g r order hTopo).length,
      (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.entry.read v <
        (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.stop.read v ∧
      (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.stop.read v ≤
        (denseVertices g r order hTopo).length ∧
      (mem[treeBase + 6 * (denseVertices g r order hTopo).length +
        (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.entry.read v]?).map Fin.val =
        some v.val)
    (hMemCsr0 : (mem[treeBase + 7 * (denseVertices g r order hTopo).length]?).map Fin.val = some 0)
    (hMemCsrLast : (mem[treeBase + 8 * (denseVertices g r order hTopo).length]?).map Fin.val =
      some ((denseVertices g r order hTopo).length - 1))
    (hMemBuckets : ∀ u : Fin (denseVertices g r order hTopo).length,
      ∃ lo hi : Nat,
        (mem[treeBase + 7 * (denseVertices g r order hTopo).length + u.val]?).map Fin.val = some lo ∧
        (mem[treeBase + 7 * (denseVertices g r order hTopo).length + u.val + 1]?).map Fin.val = some hi ∧
        hi = lo + (bucketChildren ⟨0, hQPos⟩ parent u).length ∧
        hi ≤ (denseVertices g r order hTopo).length - 1 ∧
        (∀ j : Nat, ∀ hj : j < (bucketChildren ⟨0, hQPos⟩ parent u).length,
          let c := (bucketChildren ⟨0, hQPos⟩ parent u)[j]'hj
          (mem[treeBase + 10 * (denseVertices g r order hTopo).length + 1 + lo + j]?).map Fin.val = some c.val ∧
          (mem[treeBase + 8 * (denseVertices g r order hTopo).length + 1 + lo + j]?).map Fin.val =
            some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.entry.read c) ∧
          (mem[treeBase + 9 * (denseVertices g r order hTopo).length + 1 + lo + j]?).map Fin.val =
            some ((PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).endpoints.stop.read c)) ∧
        (∀ i j : Nat, i < j → j < hi - lo →
          ∃ ei ej : Nat,
            (mem[treeBase + 8 * (denseVertices g r order hTopo).length + 1 + lo + i]?).map Fin.val = some ei ∧
            (mem[treeBase + 8 * (denseVertices g r order hTopo).length + 1 + lo + j]?).map Fin.val = some ej ∧
            ei < ej)) :
    let S := buildStaticTreeSlice mem treeBase acyc hFit hQPos hDense0 hDenseReach hDenseDigraph
      hParSpec hTree hParLt hMemPar hMemDep hMemHeavy hMemHead hMemEnt hMemStop hMemDofE
      hMemCsr0 hMemCsrLast hMemBuckets
    MatchesPackedLayout S := by
  intro S
  have hParS : S.domParent = parent := rfl
  have hDepS : S.domDepth = depth := rfl
  have hPk : S.packedInput = RamDomAndStaticTree.staticInput hQPos parent depth := by
    unfold StaticTreeSlice.packedInput RamDomAndStaticTree.staticInput PackedStaticLayout.tabulate
    simp only [hParS, hDepS]
  refine ⟨fun _ => by rw [hPk]; first | rfl | (dsimp only [S]; unfold buildStaticTreeSlice; dsimp only; rfl),
    fun u => by rw [hPk]; dsimp only [S]; unfold buildStaticTreeSlice; dsimp only; cases (PackedStaticLayout.build (RamDomAndStaticTree.staticInput hQPos parent depth)).packed.heavy.read u <;> rfl,
    fun _ => by rw [hPk]; first | rfl | (dsimp only [S]; unfold buildStaticTreeSlice; dsimp only; rfl),
    fun _ => by rw [hPk]; first | rfl | (dsimp only [S]; unfold buildStaticTreeSlice; dsimp only; rfl), ?_⟩
  intro d
  rw [PackedStaticLayout.bucket_read, hPk]
  let Q := (denseVertices g r order hTopo).length
  have hLen : (S.childSlice d).length = (bucketChildren (RamDomAndStaticTree.staticInput hQPos parent depth).root
      (RamDomAndStaticTree.staticInput hQPos parent depth).parent.read d).length := by
    have hTab : (RamDomAndStaticTree.staticInput hQPos parent depth).parent.read = parent :=
      funext (PackedStaticLayout.read_tabulate parent)
    have hRt : (RamDomAndStaticTree.staticInput hQPos parent depth).root = ⟨0, hQPos⟩ := rfl
    rw [hTab, hRt]
    have hLo := S.childStart_mem d.val (Nat.le_of_lt d.isLt)
    have hHi := S.childStart_mem (d.val + 1) d.isLt
    obtain ⟨lo, hiB, hLoB, hHiB, hLenB, _, _, _⟩ := hMemBuckets d
    have hLoEq : S.childStart d.val = lo := Option.some.inj (hLo.symm.trans hLoB)
    have hHi' : (mem[treeBase + 7 * Q + (d.val + 1)]?).map Fin.val = some hiB := by
      rw [show treeBase + 7 * Q + (d.val + 1) = treeBase + 7 * Q + d.val + 1 by omega]; exact hHiB
    have hHiEq : S.childStart (d.val + 1) = hiB := Option.some.inj (hHi.symm.trans hHi')
    simp only [StaticTreeSlice.childSlice, List.length_ofFn]
    omega
  refine List.ext_getElem hLen fun j hjS hjB => ?_
  have hTab : (RamDomAndStaticTree.staticInput hQPos parent depth).parent.read = parent :=
    funext (PackedStaticLayout.read_tabulate parent)
  have hRt : (RamDomAndStaticTree.staticInput hQPos parent depth).root = ⟨0, hQPos⟩ := rfl
  have hjB' : j < (bucketChildren ⟨0, hQPos⟩ parent d).length := by simpa [hTab, hRt] using hjB
  simp only [StaticTreeSlice.childSlice, List.getElem_ofFn]
  have hMono : S.childStart d.val ≤ S.childStart (d.val + 1) :=
    S.childStart_mono d.val (d.val + 1) (Nat.le_succ _) d.isLt
  have hEnd := S.childStart_mono (d.val + 1) Q d.isLt (Nat.le_refl _)
  rw [S.childStart_end] at hEnd
  have hhi : S.childStart d.val + j < S.childStart (d.val + 1) := by
    have hj' : j < S.childStart (d.val + 1) - S.childStart d.val := by
      simpa [StaticTreeSlice.childSlice] using hjS
    omega
  have hp : S.childStart d.val + j < Q - 1 := by omega
  have hMem := S.childIds_mem ⟨S.childStart d.val + j, hp⟩
  obtain ⟨lo, hiB, hLoB, hHiB, _, _, hKids, _⟩ := hMemBuckets d
  have hLoEq : S.childStart d.val = lo :=
    Option.some.inj ((S.childStart_mem d.val (Nat.le_of_lt d.isLt)).symm.trans hLoB)
  obtain ⟨hIdKid, _, _⟩ := hKids j hjB'
  have hAddr : treeBase + (10 * Q + 1) + (S.childStart d.val + j) = treeBase + 10 * Q + 1 + lo + j := by
    rw [hLoEq]; omega
  rw [hAddr] at hMem
  have hEl := Fin.ext (Option.some.inj (hMem.symm.trans hIdKid))
  simp only [hTab, hRt]
  exact hEl

theorem buildStaticTreeSlice_isFlat {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} (_acyc : g.IsAcyclic)
    {order : List (Fin g.vertexCount)} (hlen : order.length = g.vertexCount)
    (hTopo : g.IsTopologicalList order)
    (S : StaticTreeSlice mem treeBase g r (denseVertices g r order hTopo))
    (hPack : MatchesPackedLayout S)
    (d : Fin (denseVertices g r order hTopo).length) :
    (S.ramQuotient d).IsFlat :=
  (StaticReaderBridge.ofSlice g r order hlen hTopo S hPack).ramQuotient_isFlat d

end StaticSliceAndUniqueness

end PaperB.RamV14GlobalPack
