import PaperB.RamOwnerCompleteIter
import PaperB.RamOwnerUniformVM
import PaperB.RamV14GlobalBuild
import PaperB.RamStaticReaderBridge
import PaperB.LastExitIntervals
import PaperB.RamOwnerLookupComplete
import PaperB.RamOwnerRetentionEntry
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-!
# Large-Owner Family Loop (`PaperB.StaticLookup.RamOwnerFamilyLoop`)

Closes M2a (`OwnerLoopContract PaperB.StaticLookup.RamOwnerUniformVM.uniformOwnerLookup`)
by compiling a runtime-relocated VM runner (`compileVM`, stride `10`) for both:
1. the 17-register pre-retain slice (`RamOwnerCompleteIter.run_pre_retain`), and
2. the 16-register lookup builder & serializer (`RamOwnerLookupComplete.buildFromRegisters` +
   `RamOwnerRetentionEntry.retainFromRegisters`),
copying each large owner's 16-word descriptor block and retained payload into `[sb + dirRel + 2Q ..)`
while preserving `[0 .. sb + dirRel)`, and discharging `ownerBridge` via
`RamOwnerUniformVM.uniformOwnerCode_run_bank` + `LastExitTestBranches.properLoss_rankIntervals`.
-/

namespace PaperB.StaticLookup.RamOwnerFamilyLoop

open Machine (Word)
open RamProgram RamProgram.FixedROM
open PaperB.RamDagReach (layout16 ConstRegs rZero rOne rN rM rRoot r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  reg_eq_of_regs_eq)
open RamV14QueryDispatch (LayoutPCs computeLayoutPCs v14QueryArray getElem?_v14_owner)
open RamOwnerUniformVM (uniformOwnerLookup uniformOwnerCode uniformOwnerCodeLen uniformOwnerStepBound
  CodeAt uniformOwnerCode_size uniformOwnerCode_run_bank)
open PaperB.OracleContractV14 (masterWorkCapV14)
open PaperB.RamV14GlobalPack (prefixCapV14 gtPtrSlotV14 gtArenaBaseV14 gtSubWorkCapV14 sealedBaseV14
  copyRangeCode copyRangeCode_size run_copyRange step16_imm)
open PaperB.RamV14GlobalBuild (OwnerLoopContract)
open RamOwnerRetention (Descriptors RetainedView lookupSpans)
open RamQuotientResident (Prepared)
open RamQuotientArena (fromFloor extraWords)
open RamOwnerExitHandoff (payloadSize)
open RamQuotientEmitter (StaticTreeSlice qStartFn step16_mov step16_add step16_sub
  step16_loadData step16_storeData step16_goto step16_branchLt_true step16_branchLt_false)
open RamFamilyForestLoop (countingSortedArcs countingSortedArcs_length ramQuotient_arcCount_eq rawQuotientInput_of_countingSorted)
open RamStaticReaderBridge (MatchesPackedLayout denseRank)
open RamQuotientSeed (opsPhase run_ops image)
open RamLayoutStraight (Op Image Fits eval)
open LabelledQuotient

section RelocateVM

def vmStride : Nat := 10

private abbrev rInBase16 : Fin 16 := ⟨10, by decide⟩
private abbrev rWorkBase16 : Fin 16 := ⟨11, by decide⟩
private abbrev rRegBase16 : Fin 16 := ⟨12, by decide⟩
private abbrev rTmp0 : Fin 16 := ⟨13, by decide⟩
private abbrev rTmp1 : Fin 16 := ⟨14, by decide⟩
private abbrev rTmp2 : Fin 16 := ⟨15, by decide⟩

private def regWord {bits regs : Nat} (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (v : Fin regs) : Word bits :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_trans hregs (by omega : 17 ≤ 2 ^ bits))⟩

/-- Compile one virtual instruction at `k` (placed at `baseOff + vmStride * k`) into `vmStride = 10`
native `16`-register instructions, storing virtual registers at `[rRegBase + v]`, relocating
`.loadInput` by `+ rInBase`, and relocating `.loadData`/`.storeData` by `+ rWorkBase`. -/
def encodeInstrAt {bits regs : Nat} (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17)
    (baseOff exitPC k : Nat) (op : Instr bits regs) (off : Nat) : Instr bits 16 :=
  let next := baseOff + vmStride * (k + 1)
  match op, off with
  | .imm _ w, 0 => .imm rTmp0 w
  | .imm d _, 1 => .imm rTmp1 (regWord h24 hregs d)
  | .imm _ _, 2 => .add rTmp1 rRegBase16 rTmp1
  | .imm _ _, 3 => .storeData rTmp1 rTmp0
  | .imm _ _, _ => .goto next
  | .mov _ s, 0 => .imm rTmp0 (regWord h24 hregs s)
  | .mov _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .mov _ _, 2 => .loadData rTmp0 rTmp0
  | .mov d _, 3 => .imm rTmp1 (regWord h24 hregs d)
  | .mov _ _, 4 => .add rTmp1 rRegBase16 rTmp1
  | .mov _ _, 5 => .storeData rTmp1 rTmp0
  | .mov _ _, _ => .goto next
  | .add _ a _, 0 => .imm rTmp0 (regWord h24 hregs a)
  | .add _ _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .add _ _ _, 2 => .loadData rTmp0 rTmp0
  | .add _ _ b, 3 => .imm rTmp1 (regWord h24 hregs b)
  | .add _ _ _, 4 => .add rTmp1 rRegBase16 rTmp1
  | .add _ _ _, 5 => .loadData rTmp1 rTmp1
  | .add _ _ _, 6 => .add rTmp0 rTmp0 rTmp1
  | .add d _ _, 7 => .imm rTmp2 (regWord h24 hregs d)
  | .add _ _ _, 8 => .add rTmp2 rRegBase16 rTmp2
  | .add _ _ _, _ => .storeData rTmp2 rTmp0
  | .sub _ a _, 0 => .imm rTmp0 (regWord h24 hregs a)
  | .sub _ _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .sub _ _ _, 2 => .loadData rTmp0 rTmp0
  | .sub _ _ b, 3 => .imm rTmp1 (regWord h24 hregs b)
  | .sub _ _ _, 4 => .add rTmp1 rRegBase16 rTmp1
  | .sub _ _ _, 5 => .loadData rTmp1 rTmp1
  | .sub _ _ _, 6 => .sub rTmp0 rTmp0 rTmp1
  | .sub d _ _, 7 => .imm rTmp2 (regWord h24 hregs d)
  | .sub _ _ _, 8 => .add rTmp2 rRegBase16 rTmp2
  | .sub _ _ _, _ => .storeData rTmp2 rTmp0
  | .band _ a _, 0 => .imm rTmp0 (regWord h24 hregs a)
  | .band _ _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .band _ _ _, 2 => .loadData rTmp0 rTmp0
  | .band _ _ b, 3 => .imm rTmp1 (regWord h24 hregs b)
  | .band _ _ _, 4 => .add rTmp1 rRegBase16 rTmp1
  | .band _ _ _, 5 => .loadData rTmp1 rTmp1
  | .band _ _ _, 6 => .band rTmp0 rTmp0 rTmp1
  | .band d _ _, 7 => .imm rTmp2 (regWord h24 hregs d)
  | .band _ _ _, 8 => .add rTmp2 rRegBase16 rTmp2
  | .band _ _ _, _ => .storeData rTmp2 rTmp0
  | .shr1 _ s, 0 => .imm rTmp0 (regWord h24 hregs s)
  | .shr1 _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .shr1 _ _, 2 => .loadData rTmp0 rTmp0
  | .shr1 _ _, 3 => .shr1 rTmp0 rTmp0
  | .shr1 d _, 4 => .imm rTmp1 (regWord h24 hregs d)
  | .shr1 _ _, 5 => .add rTmp1 rRegBase16 rTmp1
  | .shr1 _ _, 6 => .storeData rTmp1 rTmp0
  | .shr1 _ _, _ => .goto next
  | .loadInput _ a, 0 => .imm rTmp0 (regWord h24 hregs a)
  | .loadInput _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .loadInput _ _, 2 => .loadData rTmp0 rTmp0
  | .loadInput _ _, 3 => .add rTmp0 rInBase16 rTmp0
  | .loadInput _ _, 4 => .loadData rTmp0 rTmp0
  | .loadInput d _, 5 => .imm rTmp1 (regWord h24 hregs d)
  | .loadInput _ _, 6 => .add rTmp1 rRegBase16 rTmp1
  | .loadInput _ _, 7 => .storeData rTmp1 rTmp0
  | .loadInput _ _, _ => .goto next
  | .loadData _ a, 0 => .imm rTmp0 (regWord h24 hregs a)
  | .loadData _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .loadData _ _, 2 => .loadData rTmp0 rTmp0
  | .loadData _ _, 3 => .add rTmp0 rWorkBase16 rTmp0
  | .loadData _ _, 4 => .loadData rTmp0 rTmp0
  | .loadData d _, 5 => .imm rTmp1 (regWord h24 hregs d)
  | .loadData _ _, 6 => .add rTmp1 rRegBase16 rTmp1
  | .loadData _ _, 7 => .storeData rTmp1 rTmp0
  | .loadData _ _, _ => .goto next
  | .storeData a _, 0 => .imm rTmp0 (regWord h24 hregs a)
  | .storeData _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .storeData _ _, 2 => .loadData rTmp0 rTmp0
  | .storeData _ _, 3 => .add rTmp0 rWorkBase16 rTmp0
  | .storeData _ s, 4 => .imm rTmp1 (regWord h24 hregs s)
  | .storeData _ _, 5 => .add rTmp1 rRegBase16 rTmp1
  | .storeData _ _, 6 => .loadData rTmp1 rTmp1
  | .storeData _ _, 7 => .storeData rTmp0 rTmp1
  | .storeData _ _, _ => .goto next
  | .branchLt a _ _ _, 0 => .imm rTmp0 (regWord h24 hregs a)
  | .branchLt _ _ _ _, 1 => .add rTmp0 rRegBase16 rTmp0
  | .branchLt _ _ _ _, 2 => .loadData rTmp0 rTmp0
  | .branchLt _ b _ _, 3 => .imm rTmp1 (regWord h24 hregs b)
  | .branchLt _ _ _ _, 4 => .add rTmp1 rRegBase16 rTmp1
  | .branchLt _ _ _ _, 5 => .loadData rTmp1 rTmp1
  | .branchLt _ _ ltPC gePC, _ => .branchLt rTmp0 rTmp1 (baseOff + vmStride * ltPC) (baseOff + vmStride * gePC)
  | .goto target, _ => .goto (baseOff + vmStride * target)
  | .halt, _ => .goto exitPC

def compileVM {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff exitPC : Nat)
    (subCode : Program (Layout.mk regs subIn subWork shi shw)) :
    Program (layout16 bits inCap workCap hi hw) :=
  Array.ofFn fun idx : Fin (vmStride * subCode.size) =>
    let k := idx.val / vmStride
    let off := idx.val % vmStride
    have hk : idx.val / vmStride < subCode.size :=
      Nat.div_lt_of_lt_mul idx.isLt
    encodeInstrAt h24 hregs baseOff exitPC k (subCode[k]'hk) off

theorem compileVM_size {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff exitPC : Nat)
    (subCode : Program (Layout.mk regs subIn subWork shi shw)) :
    (compileVM (hi := hi) (hw := hw) h24 hregs baseOff exitPC subCode).size = vmStride * subCode.size :=
  Array.size_ofFn

theorem compileVM_fetch {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff exitPC : Nat)
    (subCode : Program (Layout.mk regs subIn subWork shi shw))
    {k : Nat} (hk : k < subCode.size) {off : Nat} (hoff : off < vmStride) :
    (compileVM (hi := hi) (hw := hw) h24 hregs baseOff exitPC subCode)[vmStride * k + off]? =
      some (encodeInstrAt h24 hregs baseOff exitPC k (subCode[k]'hk) off) := by
  have hlt : vmStride * k + off < vmStride * subCode.size := by unfold vmStride at *; omega
  rw [Array.getElem?_eq_getElem (by rw [compileVM_size]; exact hlt)]
  simp only [compileVM, Array.getElem_ofFn]
  have hdiv : (vmStride * k + off) / vmStride = k := by unfold vmStride at *; omega
  have hmod : (vmStride * k + off) % vmStride = off := by unfold vmStride at *; omega
  simp [hdiv, hmod]

/-- Placed block of a `compileVM`-compiled program inside an outer `16`-register ROM. -/
def VMPlaced {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff exitPC : Nat)
    (subCode : Program (Layout.mk regs subIn subWork shi shw))
    (code : Program (layout16 bits inCap workCap hi hw)) : Prop :=
  ∀ {k : Nat} (hk : k < subCode.size) {off : Nat} (_hoff : off < vmStride),
    code[baseOff + vmStride * k + off]? =
      some (encodeInstrAt h24 hregs baseOff exitPC k (subCode[k]'hk) off)

/-- Simulation invariant connecting a virtual `regs`-register machine state `sSub`
to a physical `16`-register state `sVM` holding virtual registers at `[regBase .. regBase + regs)`,
virtual input at `[inBase .. inBase + subIn)`, and virtual work at `[workBase .. workBase + subWork)`. -/
def VMStateRel {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (subInput : Input (Layout.mk regs subIn subWork shi shw))
    (inBase workBase regBase baseOff : Nat)
    (sSub : State (Layout.mk regs subIn subWork shi shw))
    (sVM : State (layout16 bits inCap workCap hi hw)) : Prop :=
  sVM.pc = baseOff + vmStride * sSub.pc ∧
  (readReg sVM rInBase16).val = inBase ∧
  (readReg sVM rWorkBase16).val = workBase ∧
  (readReg sVM rRegBase16).val = regBase ∧
  (∀ r : Fin regs, sVM.data[regBase + r.val]? = some (readReg sSub r)) ∧
  (∀ (j : Nat) (hj : j < subIn), sVM.data[inBase + j]? =
    some (subInput.words[j]'(by rw [subInput.size_eq]; exact hj))) ∧
  (∀ (j : Nat) (hj : j < subWork), sVM.data[workBase + j]? =
    some (sSub.data[j]'(by rw [sSub.data_size]; exact hj)))

private theorem reg_write_same {bits : Nat} {L : Layout bits} (s : State L)
    (r : Fin L.registerCount) (w : Word bits) : readReg (writeReg s r w) r = w := by
  simp [readReg, writeReg]

private theorem reg_write_other {bits : Nat} {L : Layout bits} (s : State L)
    (dst r : Fin L.registerCount) (w : Word bits) (h : r ≠ dst) :
    readReg (writeReg s dst w) r = readReg s r := by
  have hv : dst.val ≠ r.val := fun he => h (Fin.ext he.symm)
  simp [readReg, writeReg]
  exact Array.getElem_set_ne _ _ hv

private theorem step_put_pc {bits : Nat} {L : Layout bits} {code : Program L} (input : Input L)
    {s : State L} {pcVal : Nat} {op : Instr bits L.registerCount}
    {dst : Fin L.registerCount} {w : Word bits}
    (hpc : s.pc = pcVal) (_hf : code[pcVal]? = some op)
    (hnext : pcVal + 1 < code.size)
    (hstep : step code input s = advance code (writeReg s dst w) (s.pc + 1)) :
    ∃ t : State L, step code input s = some (.next t) ∧ t.pc = pcVal + 1 ∧
      readReg t dst = w ∧ (∀ r, r ≠ dst → readReg t r = readReg s r) ∧ t.data = s.data := by
  have h1 : s.pc + 1 < code.size := by omega
  let t : State L := { writeReg s dst w with pc := s.pc + 1 }
  have hadv : advance code (writeReg s dst w) (s.pc + 1) = some (.next t) := by
    simp [advance, h1, t]
  exact ⟨t, hstep.trans hadv, by dsimp [t]; omega, reg_write_same s dst w,
    fun r hr => reg_write_other s dst r w hr, rfl⟩

private theorem step_vm_loadData {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inCap workCap hi hw)}
    {input : Input (layout16 bits inCap workCap hi hw)}
    {s : State (layout16 bits inCap workCap hi hw)} {pcVal : Nat}
    {dst addr : Fin 16} {w : Word bits}
    (hpc : s.pc = pcVal) (hf : code[pcVal]? = some (.loadData dst addr))
    (hread : s.data[(readReg s addr).val]? = some w)
    (hnext : pcVal + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = pcVal + 1 ∧
      readReg t dst = w ∧ (∀ r, r ≠ dst → readReg t r = readReg s r) ∧ t.data = s.data := by
  have h1 : s.pc + 1 < code.size := by omega
  let t := { writeReg s dst w with pc := s.pc + 1 }
  have hs : step code input s = some (.next t) := by
    rw [← hpc] at hf
    simp [step, hf, hread, advance, h1, t]
  exact ⟨t, hs, by dsimp [t]; omega, reg_write_same s dst w,
    fun r hr => reg_write_other s dst r w hr, rfl⟩

private theorem step_vm_storeData {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inCap workCap hi hw)}
    {input : Input (layout16 bits inCap workCap hi hw)}
    {s : State (layout16 bits inCap workCap hi hw)} {pcVal : Nat}
    {addr src : Fin 16}
    (hpc : s.pc = pcVal) (hf : code[pcVal]? = some (.storeData addr src))
    (hidx : (readReg s addr).val < s.data.size) (hnext : pcVal + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = pcVal + 1 ∧
      (∀ r, readReg t r = readReg s r) ∧ t.data[(readReg s addr).val]? = some (readReg s src) ∧
      (∀ j, j ≠ (readReg s addr).val → t.data[j]? = s.data[j]?) ∧ t.data.size = s.data.size := by
  have h1 : s.pc + 1 < code.size := by omega
  let t : State (layout16 bits inCap workCap hi hw) :=
    { regs := s.regs, data := s.data.set (readReg s addr).val (readReg s src) hidx,
      pc := s.pc + 1, regs_size := s.regs_size, data_size := by simp [s.data_size] }
  have hs : step code input s = some (.next t) := by
    rw [← hpc] at hf
    simp [step, hf, hidx, advance, h1, t]
  refine ⟨t, hs, by dsimp [t]; omega, fun _ => rfl, ?_, ?_, by simp [t, s.data_size]⟩
  · dsimp [t]; rw [Array.getElem?_set]; simp
  · intro j hj; dsimp [t]; rw [Array.getElem?_set]; simp [Ne.symm hj]

private theorem step_vm_goto {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inCap workCap hi hw)}
    {input : Input (layout16 bits inCap workCap hi hw)}
    {s : State (layout16 bits inCap workCap hi hw)} {pcVal target : Nat}
    (hpc : s.pc = pcVal) (hf : code[pcVal]? = some (.goto target))
    (ht : target < code.size) :
    step code input s = some (.next { s with pc := target }) := by
  rw [← hpc] at hf; simp [step, hf, advance, ht]

private theorem step_vm_branchLt {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inCap workCap hi hw)}
    {input : Input (layout16 bits inCap workCap hi hw)}
    {s : State (layout16 bits inCap workCap hi hw)} {pcVal : Nat}
    {x y : Fin 16} {yesPC noPC : Nat}
    (hpc : s.pc = pcVal) (hf : code[pcVal]? = some (.branchLt x y yesPC noPC))
    (ht : (if WordOps.ltb (readReg s x) (readReg s y) then yesPC else noPC) < code.size) :
    step code input s = some (.next { s with
      pc := if WordOps.ltb (readReg s x) (readReg s y) then yesPC else noPC }) := by
  rw [← hpc] at hf; simp [step, hf, advance, ht]

private theorem readVReg_chain {bits regs inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff k off0 : Nat)
    (code : Program (layout16 bits inCap workCap hi hw))
    (vmIn : Input (layout16 bits inCap workCap hi hw))
    {s : State (layout16 bits inCap workCap hi hw)} {regBase : Nat}
    (tmp : Fin 16) (htmp : 13 ≤ tmp.val) (v : Fin regs) (val : Word bits)
    (hpc : s.pc = baseOff + vmStride * k + off0)
    (hR : (readReg s rRegBase16).val = regBase)
    (hMem : s.data[regBase + v.val]? = some val)
    (hRegFit : regBase + regs < 2 ^ bits)
    (hRoom : baseOff + vmStride * k + off0 + 3 < code.size)
    (hf0 : code[baseOff + vmStride * k + off0]? = some (.imm tmp (regWord h24 hregs v)))
    (hf1 : code[baseOff + vmStride * k + (off0 + 1)]? = some (.add tmp rRegBase16 tmp))
    (hf2 : code[baseOff + vmStride * k + (off0 + 2)]? = some (.loadData tmp tmp)) :
    ∃ t, Steps code vmIn 3 s t ∧ t.pc = baseOff + vmStride * k + (off0 + 3) ∧
      readReg t tmp = val ∧
      (∀ r, r ≠ tmp → readReg t r = readReg s r) ∧ t.data = s.data := by
  have hneReg : rRegBase16 ≠ tmp := fun h => by
    have hv := congrArg Fin.val h
    change 12 = tmp.val at hv
    omega
  have h1 := step_put_pc vmIn hpc hf0 (by omega) (by rw [← hpc] at hf0; simp [step, hf0]; rfl)
  obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ := h1
  have hpc1' : s1.pc = baseOff + vmStride * k + (off0 + 1) := by omega
  have h2 := step_put_pc vmIn hpc1' hf1 (by omega)
    (by rw [← hpc1'] at hf1; simp [step, hf1]; rfl)
  obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ := h2
  have hR1 : (readReg s1 rRegBase16).val = regBase := by rw [hk1 _ hneReg, hR]
  have hr2Val : (readReg s2 tmp).val = regBase + v.val := by
    rw [hr2, WordOps.add_no_wrap]
    · simp [hR1, hr1, regWord]
    · have hv := v.isLt; simp only [hR1, hr1, regWord]; omega
  have hRead : s2.data[(readReg s2 tmp).val]? = some val := by
    rw [hd2, hd1, hr2Val]; exact hMem
  obtain ⟨s3, hs3, hpc3, hr3, hk3, hd3⟩ :=
    step_vm_loadData hpc2 (by rw [Nat.add_assoc]; exact hf2) hRead (by omega)
  refine ⟨s3, Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.zero _))), by omega, hr3, ?_, ?_⟩
  · intro r hr
    rw [hk3 r hr, hk2 r hr, hk1 r hr]
  · rw [hd3, hd2, hd1]

private theorem writeVReg_chain {bits regs inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff k off0 : Nat)
    (code : Program (layout16 bits inCap workCap hi hw))
    (vmIn : Input (layout16 bits inCap workCap hi hw))
    {s : State (layout16 bits inCap workCap hi hw)} {regBase : Nat}
    (tmp valReg : Fin 16) (htmp : 13 ≤ tmp.val) (hneTV : valReg ≠ tmp) (d : Fin regs)
    (hpc : s.pc = baseOff + vmStride * k + off0)
    (hR : (readReg s rRegBase16).val = regBase)
    (hRegFit : regBase + regs ≤ workCap) (hWorkLt : workCap < 2 ^ bits)
    (hRoom : baseOff + vmStride * k + off0 + 3 < code.size)
    (hf0 : code[baseOff + vmStride * k + off0]? = some (.imm tmp (regWord h24 hregs d)))
    (hf1 : code[baseOff + vmStride * k + (off0 + 1)]? = some (.add tmp rRegBase16 tmp))
    (hf2 : code[baseOff + vmStride * k + (off0 + 2)]? = some (.storeData tmp valReg)) :
    ∃ t, Steps code vmIn 3 s t ∧ t.pc = baseOff + vmStride * k + (off0 + 3) ∧
      (∀ r, r ≠ tmp → readReg t r = readReg s r) ∧
      t.data[regBase + d.val]? = some (readReg s valReg) ∧
      (∀ j, j ≠ regBase + d.val → t.data[j]? = s.data[j]?) ∧
      t.data.size = s.data.size := by
  have hneReg : rRegBase16 ≠ tmp := fun h => by
    have hv := congrArg Fin.val h
    change 12 = tmp.val at hv
    omega
  have h1 := step_put_pc vmIn hpc hf0 (by omega) (by rw [← hpc] at hf0; simp [step, hf0]; rfl)
  obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ := h1
  have hpc1' : s1.pc = baseOff + vmStride * k + (off0 + 1) := by omega
  have h2 := step_put_pc vmIn hpc1' hf1 (by omega)
    (by rw [← hpc1'] at hf1; simp [step, hf1]; rfl)
  obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ := h2
  have hR1 : (readReg s1 rRegBase16).val = regBase := by rw [hk1 _ hneReg, hR]
  have hr2Val : (readReg s2 tmp).val = regBase + d.val := by
    rw [hr2, WordOps.add_no_wrap]
    · simp [hR1, hr1, regWord]
    · have hd := d.isLt; simp only [hR1, hr1, regWord]; omega
  have hIdx : (readReg s2 tmp).val < s2.data.size := by
    rw [hr2Val, hd2, hd1, s.data_size]
    exact Nat.lt_of_lt_of_le (by have hd := d.isLt; omega) hRegFit
  obtain ⟨s3, hs3, hpc3, hk3, hW3, hF3, hSz3⟩ :=
    step_vm_storeData hpc2 (by rw [Nat.add_assoc]; exact hf2) hIdx (by omega)
  have hv2 : readReg s2 valReg = readReg s valReg := by rw [hk2 _ hneTV, hk1 _ hneTV]
  refine ⟨s3, Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.zero _))), by omega, ?_, ?_, ?_, ?_⟩
  · intro r hr; rw [hk3 r, hk2 r hr, hk1 r hr]
  · rw [← hv2, ← hr2Val]; exact hW3
  · intro j hj; rw [hF3 j (by omega), hd2, hd1]
  · rw [hSz3, hd2, hd1]

theorem step_compileVM {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff exitPC : Nat)
    {subCode : Program (Layout.mk regs subIn subWork shi shw)}
    {code : Program (layout16 bits inCap workCap hi hw)}
    (hPlaced : VMPlaced h24 hregs baseOff exitPC subCode code)
    (hRoom : baseOff + vmStride * subCode.size ≤ code.size)
    (subInput : Input (Layout.mk regs subIn subWork shi shw))
    (vmIn : Input (layout16 bits inCap workCap hi hw))
    {inBase workBase regBase : Nat}
    (hInFit : inBase + subIn ≤ workCap) (hWorkFit : workBase + subWork ≤ workCap)
    (hRegFit : regBase + regs ≤ workCap) (hWorkLt : workCap < 2 ^ bits)
    (hDisjRW : regBase + regs ≤ workBase ∨ workBase + subWork ≤ regBase)
    (hDisjWI : workBase + subWork ≤ inBase ∨ inBase + subIn ≤ workBase)
    (hDisjRI : regBase + regs ≤ inBase ∨ inBase + subIn ≤ regBase)
    {sSub tSub : State (Layout.mk regs subIn subWork shi shw)}
    {sVM : State (layout16 bits inCap workCap hi hw)}
    (hRel : VMStateRel subInput inBase workBase regBase baseOff sSub sVM)
    (hStep : step subCode subInput sSub = some (.next tSub)) :
    ∃ w tVM, 1 ≤ w ∧ w ≤ vmStride ∧ Steps code vmIn w sVM tVM ∧
      VMStateRel subInput inBase workBase regBase baseOff tSub tVM ∧
      (∀ r : Fin 16, r.val ≤ 12 → readReg tVM r = readReg sVM r) ∧
      (∀ j, (j < regBase ∨ regBase + regs ≤ j) → (j < workBase ∨ workBase + subWork ≤ j) →
        tVM.data[j]? = sVM.data[j]?) := by
  rcases hRel with ⟨hPC, hInB, hWorkB, hRegB, hRegsM, hInM, hWorkM⟩
  have hk_opt : ∃ op, subCode[sSub.pc]? = some op := by
    cases hf : subCode[sSub.pc]? with
    | none => simp [step, hf] at hStep
    | some op => exact ⟨op, rfl⟩
  obtain ⟨op, hFetch⟩ := hk_opt
  have hk : sSub.pc < subCode.size := by
    by_cases h : sSub.pc < subCode.size
    · exact h
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hFetch
  have hOpEq : subCode[sSub.pc]'hk = op :=
    Option.some.inj (by rw [← Array.getElem?_eq_getElem hk, hFetch])
  have hfVM : ∀ {off : Nat} (hoff : off < vmStride),
      code[baseOff + vmStride * sSub.pc + off]? =
        some (encodeInstrAt h24 hregs baseOff exitPC sSub.pc op off) := by
    intro off hoff; rw [← hOpEq]; exact hPlaced hk hoff
  have hRoomK : baseOff + vmStride * sSub.pc + vmStride ≤ code.size := by
    have : sSub.pc + 1 ≤ subCode.size := hk
    unfold vmStride at *; omega
  have hRegLt : regBase + regs < 2 ^ bits := Nat.lt_of_le_of_lt hRegFit hWorkLt
  have hNextPC : ∀ {dst : Fin regs} {w : Word bits},
      step subCode subInput sSub = some (.next tSub) →
      (tSub.pc < subCode.size → baseOff + vmStride * tSub.pc < code.size) := by
    intro _ _ _ hlt; unfold vmStride at *; omega
  have hKeepBase : ∀ {t : State (layout16 bits inCap workCap hi hw)},
      (∀ r : Fin 16, r.val ≤ 12 → readReg t r = readReg sVM r) →
      (readReg t rInBase16).val = inBase ∧
      (readReg t rWorkBase16).val = workBase ∧
      (readReg t rRegBase16).val = regBase := by
    intro t hk12
    exact ⟨by rw [hk12 rInBase16 (by decide), hInB],
      by rw [hk12 rWorkBase16 (by decide), hWorkB],
      by rw [hk12 rRegBase16 (by decide), hRegB]⟩
  cases op with
  | imm dst w =>
    have hadv : advance subCode (writeReg sSub dst w) (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ writeReg sSub dst w with pc := sSub.pc + 1 } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    have hf0 : code[sVM.pc]? = some (.imm rTmp0 w) := by
      rw [hPC]; simpa [encodeInstrAt, Nat.add_zero] using hfVM (by decide : 0 < vmStride)
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      step_put_pc vmIn rfl hf0 (by unfold vmStride at *; omega) (by simp [step, hf0]; rfl)
    have hR1 : (readReg s1 rRegBase16).val = regBase := by
      rw [hk1 rRegBase16 (by simp [rRegBase16, rTmp0]), hRegB]
    obtain ⟨s2, hs2, hpc2, hk2, hW2, hF2, _⟩ :=
      writeVReg_chain h24 hregs baseOff sSub.pc 1 code vmIn rTmp1 rTmp0 (by decide) (by decide) dst
        (by omega) hR1 hRegFit hWorkLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride))
    have hf4 : code[baseOff + vmStride * sSub.pc + 4]? = some (.goto (baseOff + vmStride * (sSub.pc + 1))) := by
      simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride)
    have hNextRoom : baseOff + vmStride * (sSub.pc + 1) < code.size := by unfold vmStride at *; omega
    have hpc2' : s2.pc = baseOff + vmStride * sSub.pc + 4 := by omega
    have hs3 := step_vm_goto (input := vmIn) hpc2' hf4 hNextRoom
    let s5 := { s2 with pc := baseOff + vmStride * (sSub.pc + 1) }
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s5 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      exact (hk2 r hn1).trans (hk1 r hn0)
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨5, s5, by decide, by decide, Steps.cons hs1 (hs2.append (Steps.cons hs3 (Steps.zero _))),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]
    · intro r; rw [← htEq]
      by_cases er : r.val = dst.val
      · have er' : r = dst := Fin.ext er
        rw [er', show s5.data[regBase + dst.val]? = s2.data[regBase + dst.val]? from rfl, hW2, hr1]
        simp [readReg, writeReg]
      · rw [show s5.data[regBase + r.val]? = s2.data[regBase + r.val]? from rfl,
          hF2 _ (by omega), hd1, hRegsM r]
        exact congrArg some (reg_write_other sSub dst r w (fun e => er (congrArg Fin.val e))).symm
    · intro j hj; rw [show s5.data[inBase + j]? = s2.data[inBase + j]? from rfl,
        hF2 _ (by rcases hDisjRI with h | h <;> omega), hd1, hInM j hj]
    · intro j hj; rw [show s5.data[workBase + j]? = s2.data[workBase + j]? from rfl,
        hF2 _ (by rcases hDisjRW with h | h <;> omega), hd1, hWorkM j hj]
      simp [← htEq, writeReg]
    · intro j hnj _; rw [show s5.data[j]? = s2.data[j]? from rfl,
        hF2 _ (by rcases hnj with h | h <;> omega), hd1]
  | mov dst src =>
    have hadv : advance subCode (writeReg sSub dst (readReg sSub src)) (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ writeReg sSub dst (readReg sSub src) with pc := sSub.pc + 1 } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) src (readReg sSub src)
        hPC hRegB (hRegsM src) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hR1 : (readReg s1 rRegBase16).val = regBase := by rw [hk1 rRegBase16 (by decide), hRegB]
    obtain ⟨s2, hs2, hpc2, hk2, hW2, hF2, _⟩ :=
      writeVReg_chain h24 hregs baseOff sSub.pc 3 code vmIn rTmp1 rTmp0 (by decide) (by decide) dst
        hpc1 hR1 hRegFit hWorkLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
    have hf6 : code[baseOff + vmStride * sSub.pc + 6]? = some (.goto (baseOff + vmStride * (sSub.pc + 1))) := by
      simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride)
    have hpc2' : s2.pc = baseOff + vmStride * sSub.pc + 6 := by omega
    have hs3 := step_vm_goto (input := vmIn) hpc2' hf6 (by unfold vmStride at *; omega)
    let s7 := { s2 with pc := baseOff + vmStride * (sSub.pc + 1) }
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s7 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      exact (hk2 r hn1).trans (hk1 r hn0)
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨7, s7, by decide, by decide, hs1.append (hs2.append (Steps.cons hs3 (Steps.zero _))),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]
    · intro r; rw [← htEq]
      by_cases er : r.val = dst.val
      · have er' : r = dst := Fin.ext er
        rw [er', show s7.data[regBase + dst.val]? = s2.data[regBase + dst.val]? from rfl, hW2, hr1]
        simp [readReg, writeReg]
      · rw [show s7.data[regBase + r.val]? = s2.data[regBase + r.val]? from rfl,
          hF2 _ (by omega), hd1, hRegsM r]
        exact congrArg some (reg_write_other sSub dst r _ (fun e => er (congrArg Fin.val e))).symm
    · intro j hj; rw [show s7.data[inBase + j]? = s2.data[inBase + j]? from rfl,
        hF2 _ (by rcases hDisjRI with h | h <;> omega), hd1, hInM j hj]
    · intro j hj; rw [show s7.data[workBase + j]? = s2.data[workBase + j]? from rfl,
        hF2 _ (by rcases hDisjRW with h | h <;> omega), hd1, hWorkM j hj]
      simp [← htEq, writeReg]
    · intro j hnj _; rw [show s7.data[j]? = s2.data[j]? from rfl,
        hF2 _ (by rcases hnj with h | h <;> omega), hd1]
  | add dst a b =>
    have hadv : advance subCode (writeReg sSub dst (WordOps.add (readReg sSub a) (readReg sSub b))) (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ writeReg sSub dst (WordOps.add (readReg sSub a) (readReg sSub b)) with pc := sSub.pc + 1 } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) a (readReg sSub a)
        hPC hRegB (hRegsM a) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hR1 : (readReg s1 rRegBase16).val = regBase := by rw [hk1 rRegBase16 (by decide), hRegB]
    obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 3 code vmIn rTmp1 (by decide) b (readReg sSub b)
        hpc1 hR1 (by rw [hd1]; exact hRegsM b) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
    have hf6 : code[baseOff + vmStride * sSub.pc + 6]? = some (.add rTmp0 rTmp0 rTmp1) := by
      simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride)
    have hpc2' : s2.pc = baseOff + vmStride * sSub.pc + 6 := by omega
    obtain ⟨s3, hs3, hpc3, hr3, hk3, hd3⟩ :=
      step_put_pc vmIn hpc2' hf6 (by unfold vmStride at *; omega)
        (by rw [← hpc2'] at hf6; simp [step, hf6]; rfl)
    have hr3Val : readReg s3 rTmp0 = WordOps.add (readReg sSub a) (readReg sSub b) := by
      rw [hr3, hk2 rTmp0 (by decide), hr1, hr2]
    have hR3 : (readReg s3 rRegBase16).val = regBase := by
      rw [hk3 rRegBase16 (by simp [rRegBase16, rTmp0]), hk2 rRegBase16 (by simp [rRegBase16, rTmp1]), hR1]
    obtain ⟨s4, hs4, hpc4, hk4, hW4, hF4, _⟩ :=
      writeVReg_chain h24 hregs baseOff sSub.pc 7 code vmIn rTmp2 rTmp0 (by decide) (by decide) dst
        (by omega) hR3 hRegFit hWorkLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 7 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 8 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 9 < vmStride))
    have hpcEnd : s4.pc = baseOff + vmStride * (sSub.pc + 1) := by
      unfold vmStride at hpc4 ⊢; omega
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s4 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      have hn2 : r ≠ rTmp2 := fun e => by subst e; simp at hr
      exact (hk4 r hn2).trans ((hk3 r hn0).trans ((hk2 r hn1).trans (hk1 r hn0)))
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨10, s4, by decide, by decide,
      hs1.append (hs2.append (Steps.cons hs3 hs4)),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]; exact hpcEnd
    · intro r; rw [← htEq]
      by_cases er : r.val = dst.val
      · have er' : r = dst := Fin.ext er
        rw [er', hW4, show readReg s3 rTmp0 = WordOps.add (readReg sSub a) (readReg sSub b) from hr3Val]
        simp [readReg, writeReg]
      · rw [hF4 _ (by omega), hd3, hd2, hd1, hRegsM r]
        exact congrArg some (reg_write_other sSub dst r _ (fun e => er (congrArg Fin.val e))).symm
    · intro j hj; rw [hF4 _ (by rcases hDisjRI with h | h <;> omega), hd3, hd2, hd1, hInM j hj]
    · intro j hj; rw [hF4 _ (by rcases hDisjRW with h | h <;> omega), hd3, hd2, hd1, hWorkM j hj]
      simp [← htEq, writeReg]
    · intro j hnj _; rw [hF4 _ (by rcases hnj with h | h <;> omega), hd3, hd2, hd1]
  | sub dst a b =>
    have hadv : advance subCode (writeReg sSub dst (WordOps.sub (readReg sSub a) (readReg sSub b))) (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ writeReg sSub dst (WordOps.sub (readReg sSub a) (readReg sSub b)) with pc := sSub.pc + 1 } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) a (readReg sSub a)
        hPC hRegB (hRegsM a) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hR1 : (readReg s1 rRegBase16).val = regBase := by rw [hk1 rRegBase16 (by decide), hRegB]
    obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 3 code vmIn rTmp1 (by decide) b (readReg sSub b)
        hpc1 hR1 (by rw [hd1]; exact hRegsM b) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
    have hf6 : code[baseOff + vmStride * sSub.pc + 6]? = some (.sub rTmp0 rTmp0 rTmp1) := by
      simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride)
    have hpc2' : s2.pc = baseOff + vmStride * sSub.pc + 6 := by omega
    obtain ⟨s3, hs3, hpc3, hr3, hk3, hd3⟩ :=
      step_put_pc vmIn hpc2' hf6 (by unfold vmStride at *; omega)
        (by rw [← hpc2'] at hf6; simp [step, hf6]; rfl)
    have hr3Val : readReg s3 rTmp0 = WordOps.sub (readReg sSub a) (readReg sSub b) := by
      rw [hr3, hk2 rTmp0 (by decide), hr1, hr2]
    have hR3 : (readReg s3 rRegBase16).val = regBase := by
      rw [hk3 rRegBase16 (by simp [rRegBase16, rTmp0]), hk2 rRegBase16 (by simp [rRegBase16, rTmp1]), hR1]
    obtain ⟨s4, hs4, hpc4, hk4, hW4, hF4, _⟩ :=
      writeVReg_chain h24 hregs baseOff sSub.pc 7 code vmIn rTmp2 rTmp0 (by decide) (by decide) dst
        (by omega) hR3 hRegFit hWorkLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 7 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 8 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 9 < vmStride))
    have hpcEnd : s4.pc = baseOff + vmStride * (sSub.pc + 1) := by
      unfold vmStride at hpc4 ⊢; omega
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s4 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      have hn2 : r ≠ rTmp2 := fun e => by subst e; simp at hr
      exact (hk4 r hn2).trans ((hk3 r hn0).trans ((hk2 r hn1).trans (hk1 r hn0)))
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨10, s4, by decide, by decide,
      hs1.append (hs2.append (Steps.cons hs3 hs4)),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]; exact hpcEnd
    · intro r; rw [← htEq]
      by_cases er : r.val = dst.val
      · have er' : r = dst := Fin.ext er
        rw [er', hW4, hr3Val]
        simp [readReg, writeReg]
      · rw [hF4 _ (by omega), hd3, hd2, hd1, hRegsM r]
        exact congrArg some (reg_write_other sSub dst r _ (fun e => er (congrArg Fin.val e))).symm
    · intro j hj; rw [hF4 _ (by rcases hDisjRI with h | h <;> omega), hd3, hd2, hd1, hInM j hj]
    · intro j hj; rw [hF4 _ (by rcases hDisjRW with h | h <;> omega), hd3, hd2, hd1, hWorkM j hj]
      simp [← htEq, writeReg]
    · intro j hnj _; rw [hF4 _ (by rcases hnj with h | h <;> omega), hd3, hd2, hd1]
  | band dst a b =>
    have hadv : advance subCode (writeReg sSub dst (WordOps.band (readReg sSub a) (readReg sSub b))) (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ writeReg sSub dst (WordOps.band (readReg sSub a) (readReg sSub b)) with pc := sSub.pc + 1 } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) a (readReg sSub a)
        hPC hRegB (hRegsM a) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hR1 : (readReg s1 rRegBase16).val = regBase := by rw [hk1 rRegBase16 (by decide), hRegB]
    obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 3 code vmIn rTmp1 (by decide) b (readReg sSub b)
        hpc1 hR1 (by rw [hd1]; exact hRegsM b) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
    have hf6 : code[baseOff + vmStride * sSub.pc + 6]? = some (.band rTmp0 rTmp0 rTmp1) := by
      simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride)
    have hpc2' : s2.pc = baseOff + vmStride * sSub.pc + 6 := by omega
    obtain ⟨s3, hs3, hpc3, hr3, hk3, hd3⟩ :=
      step_put_pc vmIn hpc2' hf6 (by unfold vmStride at *; omega)
        (by rw [← hpc2'] at hf6; simp [step, hf6]; rfl)
    have hr3Val : readReg s3 rTmp0 = WordOps.band (readReg sSub a) (readReg sSub b) := by
      rw [hr3, hk2 rTmp0 (by decide), hr1, hr2]
    have hR3 : (readReg s3 rRegBase16).val = regBase := by
      rw [hk3 rRegBase16 (by simp [rRegBase16, rTmp0]), hk2 rRegBase16 (by simp [rRegBase16, rTmp1]), hR1]
    obtain ⟨s4, hs4, hpc4, hk4, hW4, hF4, _⟩ :=
      writeVReg_chain h24 hregs baseOff sSub.pc 7 code vmIn rTmp2 rTmp0 (by decide) (by decide) dst
        (by omega) hR3 hRegFit hWorkLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 7 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 8 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 9 < vmStride))
    have hpcEnd : s4.pc = baseOff + vmStride * (sSub.pc + 1) := by
      unfold vmStride at hpc4 ⊢; omega
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s4 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      have hn2 : r ≠ rTmp2 := fun e => by subst e; simp at hr
      exact (hk4 r hn2).trans ((hk3 r hn0).trans ((hk2 r hn1).trans (hk1 r hn0)))
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨10, s4, by decide, by decide,
      hs1.append (hs2.append (Steps.cons hs3 hs4)),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]; exact hpcEnd
    · intro r; rw [← htEq]
      by_cases er : r.val = dst.val
      · have er' : r = dst := Fin.ext er
        rw [er', hW4, hr3Val]
        simp [readReg, writeReg]
      · rw [hF4 _ (by omega), hd3, hd2, hd1, hRegsM r]
        exact congrArg some (reg_write_other sSub dst r _ (fun e => er (congrArg Fin.val e))).symm
    · intro j hj; rw [hF4 _ (by rcases hDisjRI with h | h <;> omega), hd3, hd2, hd1, hInM j hj]
    · intro j hj; rw [hF4 _ (by rcases hDisjRW with h | h <;> omega), hd3, hd2, hd1, hWorkM j hj]
      simp [← htEq, writeReg]
    · intro j hnj _; rw [hF4 _ (by rcases hnj with h | h <;> omega), hd3, hd2, hd1]
  | shr1 dst src =>
    have hadv : advance subCode (writeReg sSub dst (shr1Word (readReg sSub src))) (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ writeReg sSub dst (shr1Word (readReg sSub src)) with pc := sSub.pc + 1 } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) src (readReg sSub src)
        hPC hRegB (hRegsM src) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hf3 : code[baseOff + vmStride * sSub.pc + 3]? = some (.shr1 rTmp0 rTmp0) := by
      simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride)
    have hpc1' : s1.pc = baseOff + vmStride * sSub.pc + 3 := by omega
    obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ :=
      step_put_pc vmIn hpc1' hf3 (by unfold vmStride at *; omega)
        (by rw [← hpc1'] at hf3; simp [step, hf3]; rfl)
    have hr2Val : readReg s2 rTmp0 = shr1Word (readReg sSub src) := by rw [hr2, hr1]
    have hR2 : (readReg s2 rRegBase16).val = regBase := by
      rw [hk2 rRegBase16 (by simp [rRegBase16, rTmp0]), hk1 rRegBase16 (by simp [rRegBase16, rTmp0]), hRegB]
    obtain ⟨s3, hs3, hpc3, hk3, hW3, hF3, _⟩ :=
      writeVReg_chain h24 hregs baseOff sSub.pc 4 code vmIn rTmp1 rTmp0 (by decide) (by decide) dst
        (by omega) hR2 hRegFit hWorkLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride))
    have hf7 : code[baseOff + vmStride * sSub.pc + 7]? = some (.goto (baseOff + vmStride * (sSub.pc + 1))) := by
      simpa [encodeInstrAt] using hfVM (by decide : 7 < vmStride)
    have hpc3' : s3.pc = baseOff + vmStride * sSub.pc + 7 := by omega
    have hs4 := step_vm_goto (input := vmIn) hpc3' hf7 (by unfold vmStride at *; omega)
    let s8 := { s3 with pc := baseOff + vmStride * (sSub.pc + 1) }
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s8 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      exact (hk3 r hn1).trans ((hk2 r hn0).trans (hk1 r hn0))
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨8, s8, by decide, by decide,
      hs1.append (Steps.cons hs2 (hs3.append (Steps.cons hs4 (Steps.zero _)))),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]
    · intro r; rw [← htEq]
      by_cases er : r.val = dst.val
      · have er' : r = dst := Fin.ext er
        rw [er', show s8.data[regBase + dst.val]? = s3.data[regBase + dst.val]? from rfl, hW3, hr2Val]
        simp [readReg, writeReg]
      · rw [show s8.data[regBase + r.val]? = s3.data[regBase + r.val]? from rfl,
          hF3 _ (by omega), hd2, hd1, hRegsM r]
        exact congrArg some (reg_write_other sSub dst r _ (fun e => er (congrArg Fin.val e))).symm
    · intro j hj; rw [show s8.data[inBase + j]? = s3.data[inBase + j]? from rfl,
        hF3 _ (by rcases hDisjRI with h | h <;> omega), hd2, hd1, hInM j hj]
    · intro j hj; rw [show s8.data[workBase + j]? = s3.data[workBase + j]? from rfl,
        hF3 _ (by rcases hDisjRW with h | h <;> omega), hd2, hd1, hWorkM j hj]
      simp [← htEq, writeReg]
    · intro j hnj _; rw [show s8.data[j]? = s3.data[j]? from rfl,
        hF3 _ (by rcases hnj with h | h <;> omega), hd2, hd1]
  | loadInput dst addr =>
    have hIdxLt : (readReg sSub addr).val < subIn := by
      cases hq : subInput.words[(readReg sSub addr).val]? with
      | none => simp [step, hFetch, hq] at hStep
      | some w =>
        have := (Array.getElem?_eq_some_iff.mp hq).1
        rwa [subInput.size_eq] at this
    let w := subInput.words[(readReg sSub addr).val]'(by rw [subInput.size_eq]; exact hIdxLt)
    have hq : subInput.words[(readReg sSub addr).val]? = some w := Array.getElem?_eq_getElem _
    have hadv : advance subCode (writeReg sSub dst w) (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch, hq] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ writeReg sSub dst w with pc := sSub.pc + 1 } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) addr (readReg sSub addr)
        hPC hRegB (hRegsM addr) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hI1 : (readReg s1 rInBase16).val = inBase := by
      rw [hk1 rInBase16 (by simp [rInBase16, rTmp0]), hInB]
    have hR1 : (readReg s1 rRegBase16).val = regBase := by
      rw [hk1 rRegBase16 (by simp [rRegBase16, rTmp0]), hRegB]
    have hf3 : code[baseOff + vmStride * sSub.pc + 3]? = some (.add rTmp0 rInBase16 rTmp0) := by
      simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride)
    have hpc1' : s1.pc = baseOff + vmStride * sSub.pc + 3 := by omega
    obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ :=
      step_put_pc vmIn hpc1' hf3 (by unfold vmStride at *; omega)
        (by rw [← hpc1'] at hf3; simp [step, hf3]; rfl)
    have hr2Val : (readReg s2 rTmp0).val = inBase + (readReg sSub addr).val := by
      rw [hr2, WordOps.add_no_wrap]
      · simp [hI1, hr1]
      · simp only [hI1, hr1]; omega
    have hf4 : code[baseOff + vmStride * sSub.pc + 4]? = some (.loadData rTmp0 rTmp0) := by
      simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride)
    have hpc2' : s2.pc = baseOff + vmStride * sSub.pc + 4 := by omega
    obtain ⟨s3, hs3, hpc3, hr3, hk3, hd3⟩ :=
      step_vm_loadData hpc2' hf4
        (by rw [hd2, hd1, hr2Val]; exact hInM _ hIdxLt) (by unfold vmStride at *; omega)
    have hR3 : (readReg s3 rRegBase16).val = regBase := by
      rw [hk3 rRegBase16 (by simp [rRegBase16, rTmp0]), hk2 rRegBase16 (by simp [rRegBase16, rTmp0]), hR1]
    obtain ⟨s4, hs4, hpc4, hk4, hW4, hF4, _⟩ :=
      writeVReg_chain h24 hregs baseOff sSub.pc 5 code vmIn rTmp1 rTmp0 (by decide) (by decide) dst
        (by omega) hR3 hRegFit hWorkLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 7 < vmStride))
    have hf8 : code[baseOff + vmStride * sSub.pc + 8]? = some (.goto (baseOff + vmStride * (sSub.pc + 1))) := by
      simpa [encodeInstrAt] using hfVM (by decide : 8 < vmStride)
    have hpc4' : s4.pc = baseOff + vmStride * sSub.pc + 8 := by omega
    have hs5 := step_vm_goto (input := vmIn) hpc4' hf8 (by unfold vmStride at *; omega)
    let s9 := { s4 with pc := baseOff + vmStride * (sSub.pc + 1) }
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s9 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      exact (hk4 r hn1).trans ((hk3 r hn0).trans ((hk2 r hn0).trans (hk1 r hn0)))
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨9, s9, by decide, by decide,
      hs1.append (Steps.cons hs2 (Steps.cons hs3 (hs4.append (Steps.cons hs5 (Steps.zero _))))),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]
    · intro r; rw [← htEq]
      by_cases er : r.val = dst.val
      · have er' : r = dst := Fin.ext er
        rw [er', show s9.data[regBase + dst.val]? = s4.data[regBase + dst.val]? from rfl, hW4, hr3]
        exact congrArg some (reg_write_same sSub dst w).symm
      · rw [show s9.data[regBase + r.val]? = s4.data[regBase + r.val]? from rfl,
          hF4 _ (by omega), hd3, hd2, hd1, hRegsM r]
        exact congrArg some (reg_write_other sSub dst r _ (fun e => er (congrArg Fin.val e))).symm
    · intro j hj; rw [show s9.data[inBase + j]? = s4.data[inBase + j]? from rfl,
        hF4 _ (by rcases hDisjRI with h | h <;> omega), hd3, hd2, hd1, hInM j hj]
    · intro j hj; rw [show s9.data[workBase + j]? = s4.data[workBase + j]? from rfl,
        hF4 _ (by rcases hDisjRW with h | h <;> omega), hd3, hd2, hd1, hWorkM j hj]
      simp [← htEq, writeReg]
    · intro j hnj _; rw [show s9.data[j]? = s4.data[j]? from rfl,
        hF4 _ (by rcases hnj with h | h <;> omega), hd3, hd2, hd1]
  | loadData dst addr =>
    have hIdxLt : (readReg sSub addr).val < subWork := by
      cases hq : sSub.data[(readReg sSub addr).val]? with
      | none => simp [step, hFetch, hq] at hStep
      | some w =>
        have := (Array.getElem?_eq_some_iff.mp hq).1
        rwa [sSub.data_size] at this
    let w := sSub.data[(readReg sSub addr).val]'(by rw [sSub.data_size]; exact hIdxLt)
    have hq : sSub.data[(readReg sSub addr).val]? = some w := Array.getElem?_eq_getElem _
    have hadv : advance subCode (writeReg sSub dst w) (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch, hq] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ writeReg sSub dst w with pc := sSub.pc + 1 } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) addr (readReg sSub addr)
        hPC hRegB (hRegsM addr) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hW1 : (readReg s1 rWorkBase16).val = workBase := by
      rw [hk1 rWorkBase16 (by simp [rWorkBase16, rTmp0]), hWorkB]
    have hR1 : (readReg s1 rRegBase16).val = regBase := by
      rw [hk1 rRegBase16 (by simp [rRegBase16, rTmp0]), hRegB]
    have hf3 : code[baseOff + vmStride * sSub.pc + 3]? = some (.add rTmp0 rWorkBase16 rTmp0) := by
      simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride)
    have hpc1' : s1.pc = baseOff + vmStride * sSub.pc + 3 := by omega
    obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ :=
      step_put_pc vmIn hpc1' hf3 (by unfold vmStride at *; omega)
        (by rw [← hpc1'] at hf3; simp [step, hf3]; rfl)
    have hr2Val : (readReg s2 rTmp0).val = workBase + (readReg sSub addr).val := by
      rw [hr2, WordOps.add_no_wrap]
      · simp [hW1, hr1]
      · simp only [hW1, hr1]; omega
    have hf4 : code[baseOff + vmStride * sSub.pc + 4]? = some (.loadData rTmp0 rTmp0) := by
      simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride)
    have hpc2' : s2.pc = baseOff + vmStride * sSub.pc + 4 := by omega
    obtain ⟨s3, hs3, hpc3, hr3, hk3, hd3⟩ :=
      step_vm_loadData hpc2' hf4
        (by rw [hd2, hd1, hr2Val]; exact hWorkM _ hIdxLt) (by unfold vmStride at *; omega)
    have hR3 : (readReg s3 rRegBase16).val = regBase := by
      rw [hk3 rRegBase16 (by simp [rRegBase16, rTmp0]), hk2 rRegBase16 (by simp [rRegBase16, rTmp0]), hR1]
    obtain ⟨s4, hs4, hpc4, hk4, hW4, hF4, _⟩ :=
      writeVReg_chain h24 hregs baseOff sSub.pc 5 code vmIn rTmp1 rTmp0 (by decide) (by decide) dst
        (by omega) hR3 hRegFit hWorkLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 7 < vmStride))
    have hf8 : code[baseOff + vmStride * sSub.pc + 8]? = some (.goto (baseOff + vmStride * (sSub.pc + 1))) := by
      simpa [encodeInstrAt] using hfVM (by decide : 8 < vmStride)
    have hpc4' : s4.pc = baseOff + vmStride * sSub.pc + 8 := by omega
    have hs5 := step_vm_goto (input := vmIn) hpc4' hf8 (by unfold vmStride at *; omega)
    let s9 := { s4 with pc := baseOff + vmStride * (sSub.pc + 1) }
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s9 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      exact (hk4 r hn1).trans ((hk3 r hn0).trans ((hk2 r hn0).trans (hk1 r hn0)))
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨9, s9, by decide, by decide,
      hs1.append (Steps.cons hs2 (Steps.cons hs3 (hs4.append (Steps.cons hs5 (Steps.zero _))))),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]
    · intro r; rw [← htEq]
      by_cases er : r.val = dst.val
      · have er' : r = dst := Fin.ext er
        rw [er', show s9.data[regBase + dst.val]? = s4.data[regBase + dst.val]? from rfl, hW4, hr3]
        exact congrArg some (reg_write_same sSub dst w).symm
      · rw [show s9.data[regBase + r.val]? = s4.data[regBase + r.val]? from rfl,
          hF4 _ (by omega), hd3, hd2, hd1, hRegsM r]
        exact congrArg some (reg_write_other sSub dst r _ (fun e => er (congrArg Fin.val e))).symm
    · intro j hj; rw [show s9.data[inBase + j]? = s4.data[inBase + j]? from rfl,
        hF4 _ (by rcases hDisjRI with h | h <;> omega), hd3, hd2, hd1, hInM j hj]
    · intro j hj; rw [show s9.data[workBase + j]? = s4.data[workBase + j]? from rfl,
        hF4 _ (by rcases hDisjRW with h | h <;> omega), hd3, hd2, hd1, hWorkM j hj]
      simp [← htEq, writeReg]
    · intro j hnj _; rw [show s9.data[j]? = s4.data[j]? from rfl,
        hF4 _ (by rcases hnj with h | h <;> omega), hd3, hd2, hd1]
  | storeData addr src =>
    have hIdxLt : (readReg sSub addr).val < subWork := by
      by_cases h : (readReg sSub addr).val < sSub.data.size
      · rwa [sSub.data_size] at h
      · simp [step, hFetch, h] at hStep
    have hIdxSub : (readReg sSub addr).val < sSub.data.size := by rw [sSub.data_size]; exact hIdxLt
    have hadv : advance subCode { sSub with
        data := sSub.data.set (readReg sSub addr).val (readReg sSub src) hIdxSub
        data_size := by simp only [Array.size_set, sSub.data_size] } (sSub.pc + 1) = some (.next tSub) := by
      simpa [step, hFetch, hIdxSub] using hStep
    have hltSub : sSub.pc + 1 < subCode.size := by
      by_cases h : sSub.pc + 1 < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ sSub with
        data := sSub.data.set (readReg sSub addr).val (readReg sSub src) hIdxSub
        pc := sSub.pc + 1
        data_size := by simp only [Array.size_set, sSub.data_size] } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) addr (readReg sSub addr)
        hPC hRegB (hRegsM addr) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hW1 : (readReg s1 rWorkBase16).val = workBase := by
      rw [hk1 rWorkBase16 (by simp [rWorkBase16, rTmp0]), hWorkB]
    have hR1 : (readReg s1 rRegBase16).val = regBase := by
      rw [hk1 rRegBase16 (by simp [rRegBase16, rTmp0]), hRegB]
    have hf3 : code[baseOff + vmStride * sSub.pc + 3]? = some (.add rTmp0 rWorkBase16 rTmp0) := by
      simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride)
    have hpc1' : s1.pc = baseOff + vmStride * sSub.pc + 3 := by omega
    obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ :=
      step_put_pc vmIn hpc1' hf3 (by unfold vmStride at *; omega)
        (by rw [← hpc1'] at hf3; simp [step, hf3]; rfl)
    have hr2Val : (readReg s2 rTmp0).val = workBase + (readReg sSub addr).val := by
      rw [hr2, WordOps.add_no_wrap]
      · simp [hW1, hr1]
      · simp only [hW1, hr1]; omega
    have hR2 : (readReg s2 rRegBase16).val = regBase := by
      rw [hk2 rRegBase16 (by simp [rRegBase16, rTmp0]), hR1]
    obtain ⟨s3, hs3, hpc3, hr3, hk3, hd3⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 4 code vmIn rTmp1 (by decide) src (readReg sSub src)
        (by omega) hR2 (by rw [hd2, hd1]; exact hRegsM src) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride))
    have hr3_0 : (readReg s3 rTmp0).val = workBase + (readReg sSub addr).val := by
      rw [hk3 rTmp0 (by simp [rTmp0, rTmp1]), hr2Val]
    have hIdx3 : (readReg s3 rTmp0).val < s3.data.size := by
      rw [hr3_0, hd3, hd2, hd1, sVM.data_size]
      exact Nat.lt_of_lt_of_le (by omega) hWorkFit
    have hf7 : code[baseOff + vmStride * sSub.pc + 7]? = some (.storeData rTmp0 rTmp1) := by
      rw [hfVM (by decide : 7 < vmStride)]; rfl
    have hpc3' : s3.pc = baseOff + vmStride * sSub.pc + 7 := by omega
    obtain ⟨s4, hs4, hpc4, hk4, hW4, hF4, _⟩ :=
      step_vm_storeData hpc3' hf7 hIdx3 (by unfold vmStride at *; omega)
    have hf8 : code[baseOff + vmStride * sSub.pc + 8]? = some (.goto (baseOff + vmStride * (sSub.pc + 1))) := by
      rw [hfVM (by decide : 8 < vmStride)]; rfl
    have hpc4' : s4.pc = baseOff + vmStride * sSub.pc + 8 := by omega
    have hs5 := step_vm_goto (input := vmIn) hpc4' hf8 (by unfold vmStride at *; omega)
    let s9 := { s4 with pc := baseOff + vmStride * (sSub.pc + 1) }
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s9 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      exact (hk4 r).trans ((hk3 r hn1).trans ((hk2 r hn0).trans (hk1 r hn0)))
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨9, s9, by decide, by decide,
      hs1.append (Steps.cons hs2 (hs3.append (Steps.cons hs4 (Steps.cons hs5 (Steps.zero _))))),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]
    · intro r; rw [← htEq]
      have hneAddr : regBase + r.val ≠ (readReg s3 rTmp0).val := by
        rw [hr3_0]; have hrlt := r.isLt; rcases hDisjRW with h | h <;> omega
      rw [show s9.data[regBase + r.val]? = s4.data[regBase + r.val]? from rfl,
        hF4 _ hneAddr, hd3, hd2, hd1, hRegsM r]; rfl
    · intro j hj
      have hneAddr : inBase + j ≠ (readReg s3 rTmp0).val := by
        rw [hr3_0]; rcases hDisjWI with h | h <;> omega
      rw [show s9.data[inBase + j]? = s4.data[inBase + j]? from rfl,
        hF4 _ hneAddr, hd3, hd2, hd1, hInM j hj]
    · intro j hj; rw [← htEq]
      by_cases ej : j = (readReg sSub addr).val
      · subst ej
        have heqIdx : workBase + (readReg sSub addr).val = (readReg s3 rTmp0).val := hr3_0.symm
        rw [show s9.data[workBase + (readReg sSub addr).val]? = s4.data[workBase + (readReg sSub addr).val]? from rfl,
          heqIdx, hW4, hr3]
        exact congrArg some (Array.getElem_set_self hIdxSub).symm
      · have hneAddr : workBase + j ≠ (readReg s3 rTmp0).val := by rw [hr3_0]; omega
        rw [show s9.data[workBase + j]? = s4.data[workBase + j]? from rfl,
          hF4 _ hneAddr, hd3, hd2, hd1, hWorkM j hj]
        exact congrArg some (Array.getElem_set_ne hIdxSub (by rw [sSub.data_size]; exact hj) (Ne.symm ej)).symm
    · intro j _ hnj
      change s4.data[j]? = sVM.data[j]?
      rw [hF4 _ (by rw [hr3_0]; rcases hnj with h | h <;> omega), hd3, hd2, hd1]
  | branchLt a b ltPC gePC =>
    let tgt := if WordOps.ltb (readReg sSub a) (readReg sSub b) then ltPC else gePC
    have hadv : advance subCode sSub tgt = some (.next tSub) := by
      simpa [step, hFetch, tgt] using hStep
    have hltSub : tgt < subCode.size := by
      by_cases h : tgt < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ sSub with pc := tgt } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    obtain ⟨s1, hs1, hpc1, hr1, hk1, hd1⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 0 code vmIn rTmp0 (by decide) a (readReg sSub a)
        hPC hRegB (hRegsM a) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 0 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 1 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 2 < vmStride))
    have hR1 : (readReg s1 rRegBase16).val = regBase := by rw [hk1 rRegBase16 (by decide), hRegB]
    obtain ⟨s2, hs2, hpc2, hr2, hk2, hd2⟩ :=
      readVReg_chain h24 hregs baseOff sSub.pc 3 code vmIn rTmp1 (by decide) b (readReg sSub b)
        hpc1 hR1 (by rw [hd1]; exact hRegsM b) hRegLt (by unfold vmStride at *; omega)
        (by simpa [encodeInstrAt] using hfVM (by decide : 3 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 4 < vmStride))
        (by simpa [encodeInstrAt] using hfVM (by decide : 5 < vmStride))
    have hLtbEq : WordOps.ltb (readReg s2 rTmp0) (readReg s2 rTmp1) =
        WordOps.ltb (readReg sSub a) (readReg sSub b) := by
      rw [hk2 rTmp0 (by decide), hr1, hr2]
    have hTgtRoom : (if WordOps.ltb (readReg s2 rTmp0) (readReg s2 rTmp1) then
        baseOff + vmStride * ltPC else baseOff + vmStride * gePC) < code.size := by
      rw [hLtbEq]
      cases hc : WordOps.ltb (readReg sSub a) (readReg sSub b)
      · have hg : gePC < subCode.size := by simp [tgt, hc] at hltSub; exact hltSub
        simp only [Bool.false_eq_true, ↓reduceIte]; unfold vmStride at *; omega
      · have hl : ltPC < subCode.size := by simp [tgt, hc] at hltSub; exact hltSub
        simp only [↓reduceIte]; unfold vmStride at *; omega
    have hf6 : code[baseOff + vmStride * sSub.pc + 6]? =
        some (.branchLt rTmp0 rTmp1 (baseOff + vmStride * ltPC) (baseOff + vmStride * gePC)) := by
      simpa [encodeInstrAt] using hfVM (by decide : 6 < vmStride)
    have hpc2' : s2.pc = baseOff + vmStride * sSub.pc + 6 := by omega
    have hs3 := step_vm_branchLt (input := vmIn) hpc2' hf6 hTgtRoom
    let s7 := { s2 with pc := if WordOps.ltb (readReg s2 rTmp0) (readReg s2 rTmp1) then
      baseOff + vmStride * ltPC else baseOff + vmStride * gePC }
    have hKeepAll : ∀ r : Fin 16, r.val ≤ 12 → readReg s7 r = readReg sVM r := by
      intro r hr
      have hn0 : r ≠ rTmp0 := fun e => by subst e; simp at hr
      have hn1 : r ≠ rTmp1 := fun e => by subst e; simp at hr
      exact (hk2 r hn1).trans (hk1 r hn0)
    obtain ⟨hb1, hb2, hb3⟩ := hKeepBase hKeepAll
    refine ⟨7, s7, by decide, by decide, hs1.append (hs2.append (Steps.cons hs3 (Steps.zero _))),
      ⟨?_, hb1, hb2, hb3, ?_, ?_, ?_⟩, hKeepAll, ?_⟩
    · rw [← htEq]; change s7.pc = baseOff + vmStride * tgt
      dsimp only [s7, tgt]; rw [hLtbEq]
      cases WordOps.ltb (readReg sSub a) (readReg sSub b) <;> rfl
    · intro r; rw [← htEq, show s7.data = sVM.data from hd2.trans hd1]; exact hRegsM r
    · intro j hj; rw [show s7.data = sVM.data from hd2.trans hd1]; exact hInM j hj
    · intro j hj; rw [← htEq, show s7.data = sVM.data from hd2.trans hd1]; exact hWorkM j hj
    · intro j _ _; rw [show s7.data = sVM.data from hd2.trans hd1]
  | goto target =>
    have hadv : advance subCode sSub target = some (.next tSub) := by
      simpa [step, hFetch] using hStep
    have hltSub : target < subCode.size := by
      by_cases h : target < subCode.size
      · exact h
      · simp [advance, h] at hadv
    have htEq : ({ sSub with pc := target } : State _) = tSub := by
      simp [advance, hltSub] at hadv; exact hadv
    have hf0 : code[sVM.pc]? = some (.goto (baseOff + vmStride * target)) := by
      rw [hPC]; simpa [encodeInstrAt, Nat.add_zero] using hfVM (by decide : 0 < vmStride)
    have hs1 := step_vm_goto (input := vmIn) rfl hf0 (by unfold vmStride at *; omega)
    let s1 := { sVM with pc := baseOff + vmStride * target }
    refine ⟨1, s1, by decide, by decide, Steps.cons hs1 (Steps.zero _),
      ⟨by rw [← htEq], hInB, hWorkB, hRegB, ?_, hInM, ?_⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
    · intro r; rw [← htEq]; exact hRegsM r
    · intro j hj; rw [← htEq]; exact hWorkM j hj
  | halt =>
    simp [step, hFetch] at hStep

theorem steps_compileVM {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff exitPC : Nat)
    {subCode : Program (Layout.mk regs subIn subWork shi shw)}
    {code : Program (layout16 bits inCap workCap hi hw)}
    (hPlaced : VMPlaced h24 hregs baseOff exitPC subCode code)
    (hRoom : baseOff + vmStride * subCode.size ≤ code.size)
    (subInput : Input (Layout.mk regs subIn subWork shi shw))
    (vmIn : Input (layout16 bits inCap workCap hi hw))
    {inBase workBase regBase : Nat}
    (hInFit : inBase + subIn ≤ workCap) (hWorkFit : workBase + subWork ≤ workCap)
    (hRegFit : regBase + regs ≤ workCap) (hWorkLt : workCap < 2 ^ bits)
    (hDisjRW : regBase + regs ≤ workBase ∨ workBase + subWork ≤ regBase)
    (hDisjWI : workBase + subWork ≤ inBase ∨ inBase + subIn ≤ workBase)
    (hDisjRI : regBase + regs ≤ inBase ∨ inBase + subIn ≤ regBase)
    {work : Nat} {sSub tSub : State (Layout.mk regs subIn subWork shi shw)}
    {sVM : State (layout16 bits inCap workCap hi hw)}
    (hRel : VMStateRel subInput inBase workBase regBase baseOff sSub sVM)
    (hSteps : Steps subCode subInput work sSub tSub) :
    ∃ wVM tVM, wVM ≤ vmStride * work ∧ Steps code vmIn wVM sVM tVM ∧
      VMStateRel subInput inBase workBase regBase baseOff tSub tVM ∧
      (∀ r : Fin 16, r.val ≤ 12 → readReg tVM r = readReg sVM r) ∧
      (∀ j, (j < regBase ∨ regBase + regs ≤ j) → (j < workBase ∨ workBase + subWork ≤ j) →
        tVM.data[j]? = sVM.data[j]?) := by
  induction hSteps generalizing sVM with
  | zero _ =>
    exact ⟨0, sVM, Nat.zero_le _, Steps.zero _, hRel, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @cons s u t n hstep _ ih =>
    obtain ⟨w1, uVM, _, hw1Le, hs1, hRelU, hk1, hf1⟩ :=
      step_compileVM h24 hregs baseOff exitPC hPlaced hRoom subInput vmIn hInFit hWorkFit hRegFit
        hWorkLt hDisjRW hDisjWI hDisjRI hRel hstep
    obtain ⟨w2, tVM, hw2Le, hs2, hRelT, hk2, hf2⟩ := ih hRelU
    refine ⟨w1 + w2, tVM, ?_, hs1.append hs2, hRelT, ?_, ?_⟩
    · unfold vmStride at *; omega
    · intro r hr; rw [hk2 r hr, hk1 r hr]
    · intro j hjR hjW; rw [hf2 j hjR hjW, hf1 j hjR hjW]

private theorem advance_ne_halt {bits : Nat} {L : Layout bits} (c : Program L)
    (s : State L) (p : Nat) (t : State L) : advance c s p ≠ some (.halted t) := by
  unfold advance
  split <;> simp

theorem run_compileVM {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff exitPC : Nat)
    {subCode : Program (Layout.mk regs subIn subWork shi shw)}
    {code : Program (layout16 bits inCap workCap hi hw)}
    (hPlaced : VMPlaced h24 hregs baseOff exitPC subCode code)
    (hRoom : baseOff + vmStride * subCode.size ≤ code.size)
    (hExit : exitPC < code.size)
    (subInput : Input (Layout.mk regs subIn subWork shi shw))
    (vmIn : Input (layout16 bits inCap workCap hi hw))
    {inBase workBase regBase : Nat}
    (hInFit : inBase + subIn ≤ workCap) (hWorkFit : workBase + subWork ≤ workCap)
    (hRegFit : regBase + regs ≤ workCap) (hWorkLt : workCap < 2 ^ bits)
    (hDisjRW : regBase + regs ≤ workBase ∨ workBase + subWork ≤ regBase)
    (hDisjWI : workBase + subWork ≤ inBase ∨ inBase + subIn ≤ workBase)
    (hDisjRI : regBase + regs ≤ inBase ∨ inBase + subIn ≤ regBase)
    {work : Nat} {sSub tSub : State (Layout.mk regs subIn subWork shi shw)}
    {sVM : State (layout16 bits inCap workCap hi hw)}
    (hRel : VMStateRel subInput inBase workBase regBase baseOff sSub sVM)
    (hRun : run subCode subInput work sSub = some ⟨tSub, work⟩) :
    ∃ wVM tVM, wVM ≤ vmStride * work ∧ Steps code vmIn wVM sVM tVM ∧
      tVM.pc = exitPC ∧
      (∀ r : Fin 16, r.val ≤ 12 → readReg tVM r = readReg sVM r) ∧
      (∀ r : Fin regs, tVM.data[regBase + r.val]? = some (readReg tSub r)) ∧
      (∀ (j : Nat) (hj : j < subIn), tVM.data[inBase + j]? =
        some (subInput.words[j]'(by rw [subInput.size_eq]; exact hj))) ∧
      (∀ (j : Nat) (hj : j < subWork), tVM.data[workBase + j]? =
        some (tSub.data[j]'(by rw [tSub.data_size]; exact hj))) ∧
      (∀ j, (j < regBase ∨ regBase + regs ≤ j) → (j < workBase ∨ workBase + subWork ≤ j) →
        tVM.data[j]? = sVM.data[j]?) := by
  obtain ⟨k, last, hSteps, hHalt, hCost⟩ := run_has_steps_then_halt hRun
  have hSubHalt : subCode[last.pc]? = some .halt ∧ tSub = last := by
    cases hf : subCode[last.pc]? with
    | none => simp [step, hf] at hHalt
    | some op =>
      cases op with
      | halt => simp [step, hf] at hHalt; exact ⟨rfl, hHalt.symm⟩
      | loadInput dst' addr' =>
        simp [step, hf] at hHalt
        cases hq : subInput.words[(readReg last addr').val]? with
        | none => simp [hq] at hHalt
        | some w' => simp [hq] at hHalt; exact absurd hHalt (advance_ne_halt _ _ _ _)
      | loadData dst' addr' =>
        simp [step, hf] at hHalt
        cases hq : last.data[(readReg last addr').val]? with
        | none => simp [hq] at hHalt
        | some w' => simp [hq] at hHalt; exact absurd hHalt (advance_ne_halt _ _ _ _)
      | storeData addr' src' =>
        simp [step, hf] at hHalt
        rcases hHalt with ⟨_, hH⟩
        exact absurd hH (advance_ne_halt _ _ _ _)
      | _ =>
        simp [step, hf] at hHalt
        exact absurd hHalt (advance_ne_halt _ _ _ _)
  rcases hSubHalt with ⟨hFetch, rfl⟩
  have hk : tSub.pc < subCode.size := by
    by_cases h : tSub.pc < subCode.size
    · exact h
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hFetch
  obtain ⟨w1, tVM, hw1Le, hs1, hRelT, hk1, hf1⟩ :=
    steps_compileVM h24 hregs baseOff exitPC hPlaced hRoom subInput vmIn hInFit hWorkFit hRegFit
      hWorkLt hDisjRW hDisjWI hDisjRI hRel hSteps
  have hfVM : code[baseOff + vmStride * tSub.pc + 0]? = some (.goto exitPC) := by
    have h1 := hPlaced hk (by decide : 0 < vmStride)
    have hSubEq : subCode[tSub.pc] = .halt :=
      Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hFetch)
    rw [hSubEq] at h1
    simpa [encodeInstrAt] using h1
  have hsHalt := step_vm_goto (input := vmIn) hRelT.1 hfVM hExit
  let tOut := { tVM with pc := exitPC }
  have hCostEq : work = k + 1 := by simpa using hCost
  refine ⟨w1 + 1, tOut, ?_, hs1.append (Steps.cons hsHalt (Steps.zero _)), rfl, hk1,
    hRelT.2.2.2.2.1, hRelT.2.2.2.2.2.1, hRelT.2.2.2.2.2.2, hf1⟩
  unfold vmStride at *; omega

theorem halt_compileVM {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17) (baseOff exitPC : Nat)
    {subCode : Program (Layout.mk regs subIn subWork shi shw)}
    {code : Program (layout16 bits inCap workCap hi hw)}
    (hPlaced : VMPlaced h24 hregs baseOff exitPC subCode code)
    (hRoom : baseOff + vmStride * subCode.size ≤ code.size)
    (hExit : exitPC < code.size)
    (subInput : Input (Layout.mk regs subIn subWork shi shw))
    (vmIn : Input (layout16 bits inCap workCap hi hw))
    {inBase workBase regBase : Nat}
    (hInFit : inBase + subIn ≤ workCap) (hWorkFit : workBase + subWork ≤ workCap)
    (hRegFit : regBase + regs ≤ workCap) (hWorkLt : workCap < 2 ^ bits)
    (hDisjRW : regBase + regs ≤ workBase ∨ workBase + subWork ≤ regBase)
    (hDisjWI : workBase + subWork ≤ inBase ∨ inBase + subIn ≤ workBase)
    (hDisjRI : regBase + regs ≤ inBase ∨ inBase + subIn ≤ regBase)
    {work : Nat} {sSub tSub : State (Layout.mk regs subIn subWork shi shw)}
    {sVM : State (layout16 bits inCap workCap hi hw)}
    (hRel : VMStateRel subInput inBase workBase regBase baseOff sSub sVM)
    (hSteps : Steps subCode subInput work sSub tSub)
    (hHaltAt : subCode[tSub.pc]? = some .halt) :
    ∃ wVM tVM, wVM ≤ vmStride * (work + 1) ∧ Steps code vmIn wVM sVM tVM ∧
      tVM.pc = exitPC ∧
      (∀ r : Fin 16, r.val ≤ 12 → readReg tVM r = readReg sVM r) ∧
      (∀ r : Fin regs, tVM.data[regBase + r.val]? = some (readReg tSub r)) ∧
      (∀ (j : Nat) (hj : j < subIn), tVM.data[inBase + j]? =
        some (subInput.words[j]'(by rw [subInput.size_eq]; exact hj))) ∧
      (∀ (j : Nat) (hj : j < subWork), tVM.data[workBase + j]? =
        some (tSub.data[j]'(by rw [tSub.data_size]; exact hj))) ∧
      (∀ j, (j < regBase ∨ regBase + regs ≤ j) → (j < workBase ∨ workBase + subWork ≤ j) →
        tVM.data[j]? = sVM.data[j]?) := by
  have hk : tSub.pc < subCode.size := by
    by_cases h : tSub.pc < subCode.size
    · exact h
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hHaltAt
  obtain ⟨w1, tVM, hw1Le, hs1, hRelT, hk1, hf1⟩ :=
    steps_compileVM h24 hregs baseOff exitPC hPlaced hRoom subInput vmIn hInFit hWorkFit hRegFit
      hWorkLt hDisjRW hDisjWI hDisjRI hRel hSteps
  have hfVM : code[baseOff + vmStride * tSub.pc + 0]? = some (.goto exitPC) := by
    have h1 := hPlaced hk (by decide : 0 < vmStride)
    have hSubEq : subCode[tSub.pc] = .halt :=
      Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hHaltAt)
    rw [hSubEq] at h1
    simpa [encodeInstrAt] using h1
  have hsHalt := step_vm_goto (input := vmIn) hRelT.1 hfVM hExit
  let tOut := { tVM with pc := exitPC }
  refine ⟨w1 + 1, tOut, ?_, hs1.append (Steps.cons hsHalt (Steps.zero _)), rfl, hk1,
    hRelT.2.2.2.2.1, hRelT.2.2.2.2.2.1, hRelT.2.2.2.2.2.2, hf1⟩
  unfold vmStride at *; omega

end RelocateVM

section SubBlock

/-- Relocate a subprogram's internal branch/jump targets by `+ off` and redirect `.halt` to `exitPC`. -/
def relocateExit {bits : Nat} {L : Layout bits} (off exitPC : Nat) :
    Instr bits L.registerCount → Instr bits L.registerCount
  | .branchLt a b t f => .branchLt a b (off + t) (off + f)
  | .goto t => .goto (off + t)
  | .halt => .goto exitPC
  | i => i

def subBlock {bits : Nat} {L : Layout bits} (off exitPC : Nat) (sub : Program L) : Program L :=
  sub.map (relocateExit off exitPC)

@[simp] theorem subBlock_size {bits : Nat} {L : Layout bits} (off exitPC : Nat) (sub : Program L) :
    (subBlock off exitPC sub).size = sub.size :=
  Array.size_map

def PlacedBlock {bits : Nat} {L : Layout bits} (code sub : Program L) (off : Nat) : Prop :=
  ∀ i (hi : i < sub.size), code[off + i]? = some (sub[i]'hi)

theorem placedBlock_self {bits : Nat} {L : Layout bits} (sub : Program L) :
    PlacedBlock sub sub 0 := by
  intro i hi
  rw [Nat.zero_add, Array.getElem?_eq_getElem hi]

theorem placedBlock_append_left {bits : Nat} {L : Layout bits}
    {a b sub : Program L} {off : Nat} (h : PlacedBlock a sub off) (hfit : off + sub.size ≤ a.size) :
    PlacedBlock (a ++ b) sub off := by
  intro i hi
  rw [Array.getElem?_append_left (by omega)]
  exact h i hi

theorem placedBlock_append_right {bits : Nat} {L : Layout bits}
    {a b sub : Program L} {off : Nat} (h : PlacedBlock b sub off) :
    PlacedBlock (a ++ b) sub (a.size + off) := by
  intro i hi
  rw [Nat.add_assoc, Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact h i hi

theorem vmPlaced_append_left {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    {h24 : 24 < 2 ^ bits} {hregs : regs ≤ 17} {baseOff exitPC : Nat}
    {subCode : Program (Layout.mk regs subIn subWork shi shw)}
    {a b : Program (layout16 bits inCap workCap hi hw)}
    (h : VMPlaced h24 hregs baseOff exitPC subCode a)
    (hfit : baseOff + vmStride * subCode.size ≤ a.size) :
    VMPlaced h24 hregs baseOff exitPC subCode (a ++ b) := by
  intro k hk off hoff
  rw [Array.getElem?_append_left (by unfold vmStride at *; omega)]
  exact h hk hoff

theorem vmPlaced_append_compile {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {shi : subIn ≤ 2 ^ bits} {shw : subWork ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) (hregs : regs ≤ 17)
    (a : Program (layout16 bits inCap workCap hi hw)) (exitPC : Nat)
    (subCode : Program (Layout.mk regs subIn subWork shi shw)) :
    VMPlaced h24 hregs a.size exitPC subCode (a ++ compileVM h24 hregs a.size exitPC subCode) := by
  intro k hk off hoff
  rw [show a.size + vmStride * k + off = a.size + (vmStride * k + off) by omega,
    Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact compileVM_fetch h24 hregs a.size exitPC subCode hk hoff

private theorem step_subBlock {bits : Nat} {L : Layout bits}
    (sub code : Program L) (input : Input L) (off exitPC : Nat)
    (hAt : PlacedBlock code (subBlock off exitPC sub) off)
    {s t : State L} (hStep : step sub input s = some (.next t))
    (hTgt : off + t.pc < code.size) :
    step code input { s with pc := off + s.pc } = some (.next { t with pc := off + t.pc }) := by
  have hk_opt : ∃ op, sub[s.pc]? = some op := by
    cases hf : sub[s.pc]? with
    | none => simp [step, hf] at hStep
    | some op => exact ⟨op, rfl⟩
  obtain ⟨op, hFetch⟩ := hk_opt
  have hk : s.pc < sub.size := by
    by_cases h : s.pc < sub.size
    · exact h
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hFetch
  have hSubOp : sub[s.pc]'hk = op := Option.some.inj (by rw [← Array.getElem?_eq_getElem hk, hFetch])
  have hfCode : code[off + s.pc]? = some (relocateExit off exitPC op) := by
    have h1 := hAt s.pc (by rw [subBlock_size]; exact hk)
    simpa [subBlock, hSubOp] using h1
  cases op with
  | imm dst w =>
    simp [step, hFetch, advance] at hStep
    rcases hStep with ⟨_, rfl⟩
    simp [step, hfCode, relocateExit, advance, writeReg, Nat.add_assoc, hTgt]
  | mov dst src =>
    simp [step, hFetch, advance] at hStep
    rcases hStep with ⟨_, rfl⟩
    simp [step, hfCode, relocateExit, advance, readReg, writeReg, Nat.add_assoc, hTgt]
  | add dst a b =>
    simp [step, hFetch, advance] at hStep
    rcases hStep with ⟨_, rfl⟩
    simp [step, hfCode, relocateExit, advance, readReg, writeReg, Nat.add_assoc, hTgt]
  | sub dst a b =>
    simp [step, hFetch, advance] at hStep
    rcases hStep with ⟨_, rfl⟩
    simp [step, hfCode, relocateExit, advance, readReg, writeReg, Nat.add_assoc, hTgt]
  | band dst a b =>
    simp [step, hFetch, advance] at hStep
    rcases hStep with ⟨_, rfl⟩
    simp [step, hfCode, relocateExit, advance, readReg, writeReg, Nat.add_assoc, hTgt]
  | shr1 dst src =>
    simp [step, hFetch, advance] at hStep
    rcases hStep with ⟨_, rfl⟩
    simp [step, hfCode, relocateExit, advance, readReg, writeReg, Nat.add_assoc, hTgt]
  | loadInput dst addr =>
    simp [step, hFetch] at hStep
    cases hq : input.words[(readReg s addr).val]? with
    | none => simp [hq] at hStep
    | some w =>
      simp [hq, advance] at hStep
      rcases hStep with ⟨_, rfl⟩
      have hq' : input.words[(readReg { s with pc := off + s.pc } addr).val]? = some w := hq
      simp [step, hfCode, relocateExit, advance, writeReg, Nat.add_assoc, hq', hTgt]
  | loadData dst addr =>
    simp [step, hFetch] at hStep
    cases hq : s.data[(readReg s addr).val]? with
    | none => simp [hq] at hStep
    | some w =>
      simp [hq, advance] at hStep
      rcases hStep with ⟨_, rfl⟩
      have hq' : ({ s with pc := off + s.pc }).data[(readReg { s with pc := off + s.pc } addr).val]? = some w := hq
      simp [step, hfCode, relocateExit, advance, writeReg, Nat.add_assoc, hq', hTgt]
  | storeData addr src =>
    simp [step, hFetch] at hStep
    rcases hStep with ⟨hInB, hAdv⟩
    simp [advance] at hAdv
    rcases hAdv with ⟨_, rfl⟩
    have hInB' : (readReg { s with pc := off + s.pc } addr).val < ({ s with pc := off + s.pc }).data.size := hInB
    simp [step, hfCode, relocateExit, advance, readReg, Nat.add_assoc]
    exact ⟨hInB', hTgt⟩
  | branchLt a b ltPC gePC =>
    by_cases hlt : WordOps.ltb (readReg s a) (readReg s b) = true
    · simp [step, hFetch, hlt, advance] at hStep
      rcases hStep with ⟨_, rfl⟩
      have hlt' : WordOps.ltb (readReg { s with pc := off + s.pc } a) (readReg { s with pc := off + s.pc } b) = true := hlt
      simp [step, hfCode, relocateExit, hlt', advance, hTgt]
    · simp [step, hFetch, hlt, advance] at hStep
      rcases hStep with ⟨_, rfl⟩
      have hlt' : WordOps.ltb (readReg { s with pc := off + s.pc } a) (readReg { s with pc := off + s.pc } b) ≠ true := hlt
      simp [step, hfCode, relocateExit, hlt', advance, hTgt]
  | goto tgt =>
    simp [step, hFetch, advance] at hStep
    rcases hStep with ⟨_, rfl⟩
    simp [step, hfCode, relocateExit, advance, hTgt]
  | halt => simp [step, hFetch] at hStep

theorem steps_subBlock {bits : Nat} {L : Layout bits}
    (sub code : Program L) (input : Input L) (off exitPC : Nat)
    (hAt : PlacedBlock code (subBlock off exitPC sub) off)
    (hFit : off + sub.size ≤ code.size) :
    ∀ {k : Nat} {s t : State L}, Steps sub input k s t →
      Steps code input k { s with pc := off + s.pc } { t with pc := off + t.pc }
  | _, s, t, hSteps => by
    cases hSteps with
    | zero => exact .zero _
    | cons h1 hrest =>
      have hTgt : ∀ {v : State L}, step sub input s = some (.next v) → off + v.pc < code.size := by
        intro v hv
        cases hf : sub[s.pc]? with
        | none => simp [step, hf] at hv
        | some op =>
          cases op with
          | branchLt a b ltPC gePC =>
            by_cases hlt : WordOps.ltb (readReg s a) (readReg s b) = true
            · simp [step, hf, hlt, advance] at hv; rcases hv with ⟨_, rfl⟩; dsimp; omega
            · simp [step, hf, hlt, advance] at hv; rcases hv with ⟨_, rfl⟩; dsimp; omega
          | goto tgt =>
            simp [step, hf, advance] at hv; rcases hv with ⟨_, rfl⟩; dsimp; omega
          | halt => simp [step, hf] at hv
          | loadInput _ addr =>
            simp [step, hf] at hv
            cases hq : input.words[(readReg s addr).val]? with
            | none => simp [hq] at hv
            | some w => simp [hq, advance] at hv; rcases hv with ⟨_, rfl⟩; dsimp; omega
          | loadData _ addr =>
            simp [step, hf] at hv
            cases hq : s.data[(readReg s addr).val]? with
            | none => simp [hq] at hv
            | some w => simp [hq, advance] at hv; rcases hv with ⟨_, rfl⟩; dsimp; omega
          | storeData _ _ =>
            simp [step, hf] at hv; rcases hv with ⟨_, hAdv⟩
            simp [advance] at hAdv; rcases hAdv with ⟨_, rfl⟩; dsimp; omega
          | _ =>
            simp [step, hf, advance] at hv; rcases hv with ⟨_, rfl⟩; dsimp; omega
      exact Steps.cons (step_subBlock sub code input off exitPC hAt h1 (hTgt h1))
        (steps_subBlock sub code input off exitPC hAt hFit hrest)

theorem run_subBlock {bits : Nat} {L : Layout bits}
    (sub code : Program L) (input : Input L) (off exitPC : Nat)
    (hAt : PlacedBlock code (subBlock off exitPC sub) off)
    (hFit : off + sub.size ≤ code.size) (hExit : exitPC < code.size)
    {k : Nat} {s t : State L} (hRun : run sub input k s = some ⟨t, k⟩) :
    Steps code input k { s with pc := off + s.pc } { t with pc := exitPC } := by
  obtain ⟨k', last, hSteps, hHalt, hCost⟩ := run_has_steps_then_halt hRun
  have hSubHalt : sub[last.pc]? = some .halt ∧ t = last := by
    cases hf : sub[last.pc]? with
    | none => simp [step, hf] at hHalt
    | some op =>
      cases op with
      | halt => simp [step, hf] at hHalt; exact ⟨rfl, hHalt.symm⟩
      | loadInput dst' addr' =>
        simp [step, hf] at hHalt
        cases hq : input.words[(readReg last addr').val]? with
        | none => simp [hq] at hHalt
        | some w' => simp [hq] at hHalt; exact absurd hHalt (advance_ne_halt _ _ _ _)
      | loadData dst' addr' =>
        simp [step, hf] at hHalt
        cases hq : last.data[(readReg last addr').val]? with
        | none => simp [hq] at hHalt
        | some w' => simp [hq] at hHalt; exact absurd hHalt (advance_ne_halt _ _ _ _)
      | storeData addr' src' =>
        simp [step, hf] at hHalt
        rcases hHalt with ⟨_, hH⟩
        exact absurd hH (advance_ne_halt _ _ _ _)
      | _ => simp [step, hf] at hHalt; exact absurd hHalt (advance_ne_halt _ _ _ _)
  rcases hSubHalt with ⟨hFetch, rfl⟩
  have hk : t.pc < sub.size := by
    by_cases h : t.pc < sub.size; exact h
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hFetch
  have hfCode : code[off + t.pc]? = some (.goto exitPC) := by
    have h1 := hAt t.pc (by rw [subBlock_size]; exact hk)
    have hEq : sub[t.pc]'hk = .halt := Option.some.inj (by rw [← Array.getElem?_eq_getElem hk, hFetch])
    simpa [subBlock, hEq, relocateExit] using h1
  have hExitStep : step code input { t with pc := off + t.pc } = some (.next { t with pc := exitPC }) := by
    simp [step, hfCode, advance, hExit]
  have hAll := (steps_subBlock sub code input off exitPC hAt hFit hSteps).append
    (Steps.cons hExitStep (Steps.zero _))
  have hCostEq : k' + 1 = k := hCost.symm
  rwa [hCostEq] at hAll

theorem opsPhase_code_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (ops : List (Op bits)) :
    (opsPhase (hi := hi) (hw := hw) ops).code.size = ops.length + 1 := by
  change (embedProgram _ (RamLayoutStraight.phase ops).code).size = _
  rw [size_embedProgram]
  simp [RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase]

end SubBlock

section OwnerProgram

private def vSb (workCap : Nat) : Nat := 3 * (workCap / 500)
private def vOuterIn (workCap : Nat) : Nat := 3 * (workCap / 500)
private def vOuterCap (workCap : Nat) : Nat := 60 * vSb workCap
private def vOwnerIn (workCap : Nat) : Nat := 3 * (workCap / 500)
private def vOwnerCap (workCap : Nat) : Nat := 56 * vSb workCap
private def vExitCap (workCap : Nat) : Nat := 3 * vSb workCap

private theorem v_caps_lt {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (_hW5k : 5000 ≤ workCap) :
    vOuterIn workCap ≤ 2 ^ bits ∧ vOuterCap workCap < 2 ^ bits ∧
    vOwnerIn workCap ≤ 2 ^ bits ∧ vOwnerCap workCap ≤ 2 ^ bits ∧
    vExitCap workCap ≤ 2 ^ bits ∧ vExitCap workCap < 2 ^ bits := by
  unfold vOuterIn vOuterCap vOwnerIn vOwnerCap vExitCap vSb
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem v_outer_ge58 {workCap : Nat} (hW5k : 5000 ≤ workCap) :
    58 ≤ vOuterCap workCap := by
  unfold vOuterCap vSb; omega

private def vCtrl (workCap : Nat) (hW5k : 5000 ≤ workCap) : RamOwnerExitEntry.Control (vOuterCap workCap) :=
  ⟨10, by have := v_outer_ge58 hW5k; omega⟩

private def vRow (workCap : Nat) (hW5k : 5000 ≤ workCap) : RamOwnerCallEntry.LookupResumeRow (vOuterCap workCap) :=
  ⟨13, by have := v_outer_ge58 hW5k; omega⟩

private def vIt (workCap : Nat) (hW5k : 5000 ≤ workCap) : RamOwnerCompleteIter.IterSlots (vOuterCap workCap) :=
  ⟨19, by have := v_outer_ge58 hW5k; omega⟩

private def vPins {bits : Nat} (hWide : 5969 < 2 ^ bits) : RamOwnerExitEntry.Pins bits :=
  ⟨⟨45, by omega⟩, ⟨46, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩

private def vSlots {bits : Nat} (workCap : Nat) (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    RamOwnerCallEntry.Slots bits (vOuterCap workCap) :=
  ⟨⟨45, by omega⟩, ⟨46, by omega⟩, 47, by dsimp; omega, by dsimp; omega, by have := v_outer_ge58 hW5k; omega⟩

private def vPreCode {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    Program (Layout.mk 17 (vOuterIn workCap) (vOuterCap workCap)
      (v_caps_lt hw hWide hW5k).1 (Nat.le_of_lt (v_caps_lt hw hWide hW5k).2.1)) :=
  RamOwnerCompleteIter.preProgram (oi := (v_caps_lt hw hWide hW5k).1)
    (ow := Nat.le_of_lt (v_caps_lt hw hWide hW5k).2.1)
    (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
    (hn := (v_caps_lt hw hWide hW5k).2.2.2.2.1)
    #[] (vIt workCap hW5k) (vCtrl workCap hW5k) (vRow workCap hW5k) (vRow workCap hW5k)
    (vSlots workCap hWide hW5k) (vPins hWide)
    ⟨workCap / 64, Nat.lt_of_le_of_lt (by unfold vExitCap vSb; omega)
      (v_caps_lt hw hWide hW5k).2.2.2.2.2⟩
    (v_caps_lt hw hWide hW5k).2.1 hWide #[.halt]

private theorem phase_link_size {bits : Nat} {L : Layout bits} (a b : Phase L) :
    (a.link b).code.size = a.code.size + b.code.size := by
  simp [Phase.link, join]

private theorem join_size' {bits : Nat} {L : Layout bits} (a b : Program L) {hPC : Nat} (h : hPC < a.size) :
    (join a b hPC h).size = a.size + b.size := by
  simp [join]

private theorem ops_size' {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (ops : List (Op bits)) :
    (opsPhase (hi := hi) (hw := hw) ops).code.size = ops.length + 1 :=
  opsPhase_code_size ops

private theorem array_mk_size {α : Type _} (l : List α) : (Array.mk l).size = l.length := rfl
private theorem list_toArray_size {α : Type _} (l : List α) : (List.toArray l).size = l.length := List.size_toArray

private theorem returningBlock_size {bits : Nat} {L : Layout bits} (body : Program L) (b c : Nat) :
    (RamOwnerReturn.returningBlock body b c).size = body.size := by
  simp [RamOwnerReturn.returningBlock]

section MetaSize
open Lean Elab Tactic Meta

private def foldNatAdd (a b : Expr) : Expr :=
  match a.nat?, b.nat? with | some x, some y => mkNatLit (x + y) | _, _ => mkNatAdd a b

private def foldNatSub (a b : Expr) : Expr :=
  match a.nat?, b.nat? with | some x, some y => mkNatLit (x - y) | _, _ => mkApp2 (mkConst ``Nat.sub) a b

private def foldNatMul (a b : Expr) : Expr :=
  match a.nat?, b.nat? with | some x, some y => mkNatLit (x * y) | _, _ => mkNatMul a b

private def foldNatMin (a b : Expr) : MetaM Expr := do
  match a.nat?, b.nat? with
  | some x, some y => return mkNatLit (min x y)
  | _, _ => mkAppM ``Min.min #[a, b]

mutual
private partial def natExprProof (e : Expr) : MetaM (Expr × Expr) := do
  let e' ← whnfCore e
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  match fn.constName? with
  | some ``Array.size => progSizeProof e'
  | some ``List.length => listLenProof e'
  | some ``Nat.add =>
    let (lVal, lPf) ← natExprProof args[0]!
    let (rVal, rPf) ← natExprProof args[1]!
    return (foldNatAdd lVal rVal, ← mkCongr (← mkCongrArg (mkConst ``Nat.add) lPf) rPf)
  | some ``HAdd.hAdd =>
    let (lVal, lPf) ← natExprProof args[4]!
    let (rVal, rPf) ← natExprProof args[5]!
    return (foldNatAdd lVal rVal, ← mkCongr (← mkCongrArg (mkConst ``Nat.add) lPf) rPf)
  | some ``Nat.mul =>
    let (lVal, lPf) ← natExprProof args[0]!
    let (rVal, rPf) ← natExprProof args[1]!
    return (foldNatMul lVal rVal, ← mkCongr (← mkCongrArg (mkConst ``Nat.mul) lPf) rPf)
  | some ``HMul.hMul =>
    let (lVal, lPf) ← natExprProof args[4]!
    let (rVal, rPf) ← natExprProof args[5]!
    return (foldNatMul lVal rVal, ← mkCongr (← mkCongrArg (mkConst ``Nat.mul) lPf) rPf)
  | some ``Nat.sub =>
    let (lVal, lPf) ← natExprProof args[0]!
    let (rVal, rPf) ← natExprProof args[1]!
    return (foldNatSub lVal rVal, ← mkCongr (← mkCongrArg (mkConst ``Nat.sub) lPf) rPf)
  | some ``HSub.hSub =>
    let (lVal, lPf) ← natExprProof args[4]!
    let (rVal, rPf) ← natExprProof args[5]!
    return (foldNatSub lVal rVal, ← mkCongr (← mkCongrArg (mkConst ``Nat.sub) lPf) rPf)
  | _ => return (e', ← mkEqRefl e')

private partial def listLenProof (lenExpr : Expr) : MetaM (Expr × Expr) := do
  let some (_, lst) := lenExpr.app2? ``List.length | throwError "expected List.length: {lenExpr}"
  let lst ← whnfCore lst
  let fn := lst.getAppFn
  let args := lst.getAppArgs
  match fn.constName? with
  | some ``List.nil =>
    return (mkNatLit 0, ← mkAppOptM ``List.length_nil #[some args[0]!])
  | some ``List.cons =>
    let (tVal, tPf) ← listLenProof (← mkAppM ``List.length #[args[2]!])
    let cEq ← mkAppOptM ``List.length_cons #[some args[0]!, some args[1]!, some args[2]!]
    let sPf ← mkCongrArg (mkConst ``Nat.succ) tPf
    return (foldNatAdd tVal (mkNatLit 1), ← mkEqTrans cEq sPf)
  | some ``List.append =>
    let (lVal, lPf) ← listLenProof (← mkAppM ``List.length #[args[1]!])
    let (rVal, rPf) ← listLenProof (← mkAppM ``List.length #[args[2]!])
    let aEq ← mkAppOptM ``List.length_append #[some args[0]!, some args[1]!, some args[2]!]
    let addPf ← mkCongr (← mkCongrArg (mkConst ``Nat.add) lPf) rPf
    return (foldNatAdd lVal rVal, ← mkEqTrans aEq addPf)
  | some ``List.map =>
    let (subVal, subPf) ← listLenProof (← mkAppM ``List.length #[args[3]!])
    let mEq ← mkAppOptM ``List.length_map #[some args[0]!, some args[1]!, some args[3]!, some args[2]!]
    return (subVal, ← mkEqTrans mEq subPf)
  | some ``List.replicate =>
    let rEq ← mkAppOptM ``List.length_replicate #[some args[0]!, some args[1]!, some args[2]!]
    return (args[1]!, rEq)
  | some ``Array.toList =>
    let (subVal, subPf) ← progSizeProof (← mkAppM ``Array.size #[args[1]!])
    let tEq ← mkAppOptM ``Array.length_toList #[some args[0]!, some args[1]!]
    return (subVal, ← mkEqTrans tEq subPf)
  | _ =>
    if let some lst' ← unfoldDefinition? lst then
      return ← listLenProof (← mkAppM ``List.length #[lst'])
    else
      return (lenExpr, ← mkEqRefl lenExpr)

private partial def progSizeProof (sizeExpr : Expr) : MetaM (Expr × Expr) := do
  let some (_, arr) := sizeExpr.app2? ``Array.size | throwError "expected Array.size: {sizeExpr}"
  let arr ← whnfCore arr
  let fn := arr.getAppFn
  let args := arr.getAppArgs
  match fn.constName? with
  | some ``PaperB.RamProgram.FixedROM.join =>
    let (lVal, lPf) ← progSizeProof (← mkAppM ``Array.size #[args[2]!])
    let (rVal, rPf) ← progSizeProof (← mkAppM ``Array.size #[args[3]!])
    let jEq ← mkAppOptM ``join_size' #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some args[5]!]
    let addPf ← mkCongr (← mkCongrArg (mkConst ``Nat.add) lPf) rPf
    return (foldNatAdd lVal rVal, ← mkEqTrans jEq addPf)
  | some ``PaperB.RamProgram.embedProgram =>
    let (subVal, subPf) ← progSizeProof (← mkAppM ``Array.size #[args[4]!])
    let eEq ← mkAppOptM ``size_embedProgram #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!]
    return (subVal, ← mkEqTrans eEq subPf)
  | some ``PaperB.StaticLookup.RamOwnerReturn.returningBlock =>
    let (subVal, subPf) ← progSizeProof (← mkAppM ``Array.size #[args[2]!])
    let rEq ← mkAppOptM ``returningBlock_size #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!]
    return (subVal, ← mkEqTrans rEq subPf)
  | some ``PaperB.RamDataSliceAdapter.liftCode =>
    let (subVal, subPf) ← progSizeProof (← mkAppM ``Array.size #[args[4]!])
    let lEq ← mkAppOptM ``PaperB.RamDataSliceAdapter.liftCode_size
      #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!]
    let mulPf ← mkCongrArg (mkApp (mkConst ``Nat.mul) (mkNatLit 4)) subPf
    let pf ← mkEqTrans lEq (← mkCongrArg (mkConst ``Nat.succ) mulPf)
    return (foldNatAdd (foldNatMul (mkNatLit 4) subVal) (mkNatLit 1), pf)
  | some ``PaperB.RamDataSliceAdapter.liftProgram =>
    let (subVal, subPf) ← progSizeProof (← mkAppM ``Array.size #[args[9]!])
    let lEq ← mkAppOptM ``PaperB.RamDataSliceAdapter.liftProgram_size
      #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!,
        some args[5]!, some args[6]!, some args[7]!, some args[8]!, some args[9]!]
    let mulPf ← mkCongrArg (mkApp (mkConst ``Nat.mul) (mkNatLit 4)) subPf
    let pf ← mkEqTrans lEq (← mkCongrArg (mkConst ``Nat.succ) mulPf)
    return (foldNatAdd (foldNatMul (mkNatLit 4) subVal) (mkNatLit 1), pf)
  | some ``Array.append =>
    let (lVal, lPf) ← progSizeProof (← mkAppM ``Array.size #[args[1]!])
    let (rVal, rPf) ← progSizeProof (← mkAppM ``Array.size #[args[2]!])
    let aEq ← mkAppOptM ``Array.size_append #[some args[0]!, some args[1]!, some args[2]!]
    let addPf ← mkCongr (← mkCongrArg (mkConst ``Nat.add) lPf) rPf
    return (foldNatAdd lVal rVal, ← mkEqTrans aEq addPf)
  | some ``Array.map =>
    let (subVal, subPf) ← progSizeProof (← mkAppM ``Array.size #[args[3]!])
    let mEq ← mkAppOptM ``Array.size_map #[some args[0]!, some args[1]!, some args[2]!, some args[3]!]
    return (subVal, ← mkEqTrans mEq subPf)
  | some ``Array.set =>
    let (subVal, subPf) ← progSizeProof (← mkAppM ``Array.size #[args[1]!])
    let sEq ← mkAppOptM ``Array.size_set #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!]
    return (subVal, ← mkEqTrans sEq subPf)
  | some ``Array.extract =>
    let (subVal, subPf) ← progSizeProof (← mkAppM ``Array.size #[args[1]!])
    let (stopVal, stopPf) ← natExprProof args[3]!
    let (startVal, startPf) ← natExprProof args[2]!
    let eEq ← mkAppOptM ``Array.size_extract #[some args[0]!, some args[1]!, some args[2]!, some args[3]!]
    let minHead ← mkAppOptM ``Min.min #[some (mkConst ``Nat), none]
    let minPf ← mkCongr (← mkCongrArg minHead stopPf) subPf
    let subPfAll ← mkCongr (← mkCongrArg (mkConst ``Nat.sub) minPf) startPf
    let pf ← mkEqTrans eEq subPfAll
    let mExpr ← foldNatMin stopVal subVal
    return (foldNatSub mExpr startVal, pf)
  | some ``Array.ofFn =>
    let oEq ← mkAppOptM ``Array.size_ofFn #[some args[0]!, some args[1]!, some args[2]!]
    return (args[1]!, oEq)
  | some ``Array.mk =>
    let mEq ← mkAppOptM ``array_mk_size #[some args[0]!, some args[1]!]
    let (lVal, lPf) ← listLenProof (← mkAppM ``List.length #[args[1]!])
    return (lVal, ← mkEqTrans mEq lPf)
  | some ``List.toArray =>
    let mEq ← mkAppOptM ``list_toArray_size #[some args[0]!, some args[1]!]
    let (lVal, lPf) ← listLenProof (← mkAppM ``List.length #[args[1]!])
    return (lVal, ← mkEqTrans mEq lPf)
  | some ``PaperB.RamProgram.FixedROM.Phase.code =>
    let ph ← whnfCore args[2]!
    match ph.getAppFn.constName? with
    | some ``PaperB.RamProgram.FixedROM.Phase.mk =>
      let pargs := ph.getAppArgs
      return ← progSizeProof (← mkAppM ``Array.size #[pargs[2]!])
    | some ``PaperB.RamProgram.FixedROM.Phase.link =>
      let pargs := ph.getAppArgs
      let (lVal, lPf) ← progSizeProof (← mkAppM ``Array.size #[← mkAppM ``PaperB.RamProgram.FixedROM.Phase.code #[pargs[2]!]])
      let (rVal, rPf) ← progSizeProof (← mkAppM ``Array.size #[← mkAppM ``PaperB.RamProgram.FixedROM.Phase.code #[pargs[3]!]])
      let lEq ← mkAppOptM ``phase_link_size #[some pargs[0]!, some pargs[1]!, some pargs[2]!, some pargs[3]!]
      let addPf ← mkCongr (← mkCongrArg (mkConst ``Nat.add) lPf) rPf
      return (foldNatAdd lVal rVal, ← mkEqTrans lEq addPf)
    | some ``PaperB.StaticLookup.RamQuotientSeed.opsPhase =>
      let pargs := ph.getAppArgs
      let opEq ← mkAppOptM ``ops_size' #[some pargs[0]!, some pargs[1]!, some pargs[2]!, some pargs[3]!, some pargs[4]!, some pargs[5]!]
      let (lVal, lPf) ← listLenProof (← mkAppM ``List.length #[pargs[5]!])
      let add1Pf ← mkCongrArg (mkConst ``Nat.succ) lPf
      return (foldNatAdd lVal (mkNatLit 1), ← mkEqTrans opEq add1Pf)
    | _ =>
      if let some ph' ← unfoldDefinition? ph then
        let newArr ← mkAppM ``PaperB.RamProgram.FixedROM.Phase.code #[ph']
        return ← progSizeProof (← mkAppM ``Array.size #[newArr])
      else
        return (sizeExpr, ← mkEqRefl sizeExpr)
  | _ =>
    if let some arr' ← unfoldDefinition? arr then
      return ← progSizeProof (← mkAppM ``Array.size #[arr'])
    else
      return (sizeExpr, ← mkEqRefl sizeExpr)
end

open Lean Elab Tactic Meta in
elab "reduce_prog_size" : tactic => do
  let g ← getMainGoal
  let t ← g.getType
  let some (_, lhs, rhs) := t.eq? | throwError "expected equality"
  let (lhs', pfL) ← progSizeProof lhs
  if rhs.isAppOf ``Array.size then
    let (rhs', pfR) ← progSizeProof rhs
    let newGoal ← mkFreshExprMVar (← mkEq lhs' rhs')
    g.assign (← mkEqTrans pfL (← mkEqTrans newGoal (← mkEqSymm pfR)))
    replaceMainGoal [newGoal.mvarId!]
  else
    let newGoal ← mkFreshExprMVar (← mkEq lhs' rhs)
    g.assign (← mkEqTrans pfL newGoal)
    replaceMainGoal [newGoal.mvarId!]

end MetaSize

private theorem vRetain_size_const {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (h5950 : 5950 < 2 ^ bits) :
    (RamOwnerRetention.retainFromRegisters (hi := hi) (hw := hw) h5950).code.size = 218 := by
  reduce_prog_size; rfl

private theorem vBuild_size_const {bits inputCap cap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : cap ≤ 2 ^ bits} (h2500 : 2500 < 2 ^ bits) :
    (RamOwnerLookupComplete.buildFromRegisters (hi := hi) (hw := hw) h2500).size = 25131 := by
  reduce_prog_size; rfl

private theorem vPreCode_size_const {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (vPreCode hw hWide hW5k).size = 41746 := by
  reduce_prog_size; rfl

private def opsPhaseCode {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (ops : List (Op bits)) : Program (layout16 bits inCap workCap hi hw) :=
  (opsPhase (hi := hi) (hw := hw) ops).code

private theorem opsPhaseCode_size {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (ops : List (Op bits)) :
    (opsPhaseCode (hi := hi) (hw := hw) ops).size = ops.length + 1 :=
  opsPhase_code_size ops

private def mulConstOpsAux {bits : Nat} : Nat → Fin 15 → Fin 15 → Nat → List (Op bits)
  | 0, dst, _, _ => [.subtract dst dst dst]
  | fuel + 1, dst, src, c =>
    if c = 0 then [.subtract dst dst dst]
    else if c = 1 then [.copy dst src]
    else
      let half := mulConstOpsAux fuel dst src (c / 2)
      if c % 2 = 0 then half ++ [.add dst dst dst]
      else half ++ [.add dst dst dst, .add dst dst src]

/-- Constant-multiplier `Op` sequence (`dst := c * src`, `c < 2^16`) with no large literals (`dst ≠ src`). -/
private def mulConstOps {bits : Nat} (dst src : Fin 15) (c : Nat) : List (Op bits) :=
  mulConstOpsAux 16 dst src c

/-- Load `[baseReg + off]` into `dst` using `tmp` (`tmp ≠ baseReg`). -/
private def loadOffOps {bits : Nat} (hWide : 5969 < 2 ^ bits) (baseReg dst tmp : Fin 15)
    (off : Nat) (hoff : off ≤ 5969) : List (Op bits) :=
  [.constant tmp ⟨off, by omega⟩, .add tmp baseReg tmp, .read dst tmp]

/-- Store `valReg` to `[baseReg + off]` using `tmp` (`tmp ≠ baseReg`, `tmp ≠ valReg`). -/
private def storeOffOps {bits : Nat} (hWide : 5969 < 2 ^ bits) (baseReg valReg tmp : Fin 15)
    (off : Nat) (hoff : off ≤ 5969) : List (Op bits) :=
  [.constant tmp ⟨off, by omega⟩, .add tmp baseReg tmp, .store tmp valReg]

private abbrev scN : Nat := 0
private abbrev scM : Nat := 1
private abbrev scRoot : Nat := 2
private abbrev scQ : Nat := 3
private abbrev scTreeBase : Nat := 4
private abbrev scEmitBase : Nat := 5
private abbrev scLoopBase : Nat := 6
private abbrev scSb : Nat := 7
private abbrev scD : Nat := 8
private abbrev scDirPtr : Nat := 9
private abbrev scRetBase : Nat := 10
private abbrev scRetCur : Nat := 11
private abbrev scND : Nat := 12
private abbrev scMD : Nat := 13
private abbrev scQStart : Nat := 14
private abbrev scTable : Nat := 15
private abbrev scDst : Nat := 16
private abbrev scPayWords : Nat := 17
private abbrev scInBaseVM : Nat := 18
private abbrev scWorkBaseVM : Nat := 19
private abbrev scRegBaseVM : Nat := 20

private def initOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  mulConstOps 10 9 64 ++
  [.copy 11 10,
   .store 11 2, .add 11 11 1,
   .store 11 3, .add 11 11 1,
   .store 11 4, .add 11 11 1,
   .store 11 5, .add 11 11 1,
   .store 11 6, .add 11 11 1,
   .store 11 7, .add 11 11 1,
   .store 11 8, .add 11 11 1,
   .store 11 9, .add 11 11 1,
   .store 11 0, .add 11 11 1,
   .constant 14 ⟨19, by omega⟩, .add 14 9 14, .read 13 14, .add 13 9 13,
   .store 11 13, .add 11 11 1,
   .add 13 13 5, .add 13 13 5,
   .store 11 13, .add 11 11 1,
   .store 11 13,
   .add 13 10 9] ++
  storeOffOps hWide 10 13 14 scInBaseVM (by decide) ++
  [.add 13 13 9] ++
  [.constant 14 ⟨100, by omega⟩, .add 12 13 14] ++
  storeOffOps hWide 10 12 14 scRegBaseVM (by decide) ++
  [.add 13 13 9] ++
  storeOffOps hWide 10 13 14 scWorkBaseVM (by decide) ++
  [.copy 2 10]

private def iterCheckBlock {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits) (prepPC epiPC : Nat) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.imm r13 ⟨scD, Nat.lt_trans (by decide) hWide⟩, .add r13 rN r13, .loadData rM r13,
    .imm r14 ⟨scQ, Nat.lt_trans (by decide) hWide⟩, .add r14 rN r14, .loadData rRoot r14,
    .branchLt rM rRoot prepPC epiPC]

private def prepOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 3 14 scD (by decide) ++
  loadOffOps hWide 2 4 14 scN (by decide) ++
  loadOffOps hWide 2 5 14 scQ (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  [.constant 14 ⟨24, by omega⟩, .add 8 6 14, .add 8 8 4, .add 8 8 5, .add 8 8 5, .add 8 8 3,
   .read 9 8] ++
  storeOffOps hWide 2 9 14 scND (by decide) ++
  [.add 8 7 4, .add 8 8 4, .add 8 8 3,
   .read 10 8, .add 8 8 1, .read 11 8, .subtract 11 11 10] ++
  storeOffOps hWide 2 11 14 scMD (by decide) ++
  storeOffOps hWide 2 10 14 scQStart (by decide)

private def largeCheckBlock {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits) (nextIterPC bodyPC : Nat) :
    Program (layout16 bits inputCap workCap hi hw) :=
  #[.imm r13 ⟨scND, Nat.lt_trans (by decide) hWide⟩, .add r13 rN r13, .loadData rM r13,
    .imm rRoot ⟨3, by omega⟩,
    .branchLt rM rRoot nextIterPC bodyPC]

private def zeroRegLoopOps {bits : Nat} : List (Op bits) :=
  (List.replicate 17 ([.store 11 0, .add 11 11 1] : List (Op bits))).flatten

private def setupPreP1 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scRegBaseVM (by decide) ++
  zeroRegLoopOps ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 4 14 scND (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide)

private def setupPreP2 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  mulConstOps 7 4 32 ++
  mulConstOps 13 5 7 ++
  [.add 7 7 13, .constant 14 ⟨17, by omega⟩, .add 7 7 14] ++
  mulConstOps 8 4 25 ++
  [.add 8 8 13, .constant 14 ⟨13, by omega⟩, .add 8 8 14] ++
  mulConstOps 10 6 60 ++
  mulConstOps 12 6 56 ++
  [.add 13 6 6, .constant 14 ⟨60, by omega⟩, .add 13 13 14]

private def setupPreP3 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  storeOffOps hWide 11 10 14 13 (by decide) ++
  storeOffOps hWide 11 12 14 14 (by decide) ++
  storeOffOps hWide 11 13 14 18 (by decide) ++
  storeOffOps hWide 11 13 14 45 (by decide) ++
  [.subtract 9 10 12] ++
  storeOffOps hWide 11 9 14 46 (by decide) ++
  storeOffOps hWide 11 9 14 19 (by decide) ++
  [.add 10 13 6] ++
  storeOffOps hWide 11 10 14 20 (by decide) ++
  [.add 10 10 5] ++
  storeOffOps hWide 11 10 14 21 (by decide) ++
  [.add 10 10 5] ++
  storeOffOps hWide 11 10 14 22 (by decide) ++
  storeOffOps hWide 11 4 14 23 (by decide) ++
  storeOffOps hWide 11 5 14 24 (by decide)

private def setupPreP4 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  [.add 8 9 8] ++
  storeOffOps hWide 11 8 14 25 (by decide) ++
  [.add 8 9 7] ++
  storeOffOps hWide 11 8 14 26 (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  storeOffOps hWide 11 8 14 27 (by decide) ++
  loadOffOps hWide 2 8 14 scD (by decide) ++
  storeOffOps hWide 11 8 14 28 (by decide) ++
  [.constant 8 ⟨58, by omega⟩] ++
  storeOffOps hWide 11 8 14 29 (by decide) ++
  storeOffOps hWide 11 7 14 30 (by decide) ++
  storeOffOps hWide 11 0 14 31 (by decide) ++
  [.add 13 11 13,
   .store 13 4, .add 13 13 1,
   .store 13 5, .add 13 13 1,
   .store 13 0] ++
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  loadOffOps hWide 2 9 14 scQStart (by decide) ++
  [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 1, .add 3 3 9,
   .add 4 11 6, .add 4 4 6, .add 4 4 6, .constant 14 ⟨60, by omega⟩, .add 4 4 14]

private def setupPreOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  setupPreP1 hWide ++ setupPreP2 hWide ++ setupPreP3 hWide ++ setupPreP4 hWide

private def prepHeadCopyOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  loadOffOps hWide 2 9 14 scM (by decide) ++
  loadOffOps hWide 2 10 14 scQStart (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide) ++
  [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 9, .add 3 3 1, .add 3 3 10,
   .add 4 11 6, .add 4 4 6, .add 4 4 6, .constant 14 ⟨60, by omega⟩, .add 4 4 14, .add 4 4 5]

private def prepTailCopyOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  loadOffOps hWide 2 9 14 scM (by decide) ++
  loadOffOps hWide 2 10 14 scQStart (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide) ++
  [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 9, .add 3 3 9, .add 3 3 1, .add 3 3 10,
   .add 4 11 6, .add 4 4 6, .add 4 4 6, .constant 14 ⟨60, by omega⟩, .add 4 4 14,
   .add 4 4 5, .add 4 4 5]

private def prepRawSrcOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  loadOffOps hWide 2 10 14 scQStart (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide) ++
  [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 1, .add 3 3 10,
   .add 4 11 6, .add 4 4 6, .constant 14 ⟨63, by omega⟩, .add 4 4 14]

private def prepRawHeadOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  loadOffOps hWide 2 9 14 scM (by decide) ++
  loadOffOps hWide 2 10 14 scQStart (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide) ++
  [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 9, .add 3 3 1, .add 3 3 10,
   .add 4 11 6, .add 4 4 6, .constant 14 ⟨63, by omega⟩, .add 4 4 14, .add 4 4 5]

private def finishPreSetupOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 10 14 scInBaseVM (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 12 14 scRegBaseVM (by decide)

private def setupLookupOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 12 14 scRegBaseVM (by decide) ++
  loadOffOps hWide 11 3 14 51 (by decide) ++
  [.store 12 3] ++
  loadOffOps hWide 11 3 14 52 (by decide) ++
  storeOffOps hWide 12 3 14 1 (by decide) ++
  loadOffOps hWide 11 3 14 54 (by decide) ++
  storeOffOps hWide 12 3 14 2 (by decide) ++
  loadOffOps hWide 11 3 14 53 (by decide) ++
  storeOffOps hWide 12 3 14 3 (by decide) ++
  loadOffOps hWide 11 3 14 55 (by decide) ++
  storeOffOps hWide 12 3 14 4 (by decide) ++
  [.add 10 11 6, .add 10 10 6, .constant 14 ⟨60, by omega⟩, .add 10 10 14,
   .add 11 11 6, .add 11 11 6, .add 11 11 6, .add 11 11 6]

private def setupRetainP1 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 12 14 scRegBaseVM (by decide) ++
  loadOffOps hWide 11 4 14 48 (by decide) ++
  loadOffOps hWide 11 5 14 50 (by decide) ++
  loadOffOps hWide 11 7 14 51 (by decide) ++
  loadOffOps hWide 11 8 14 52 (by decide) ++
  loadOffOps hWide 11 13 14 53 (by decide)

private def setupRetainP2 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  mulConstOps 9 7 16021 ++
  [.constant 14 ⟨5950, Nat.lt_trans (by decide : 5950 < 5969) hWide⟩, .add 9 9 14, .add 9 8 9,
   .constant 14 ⟨16, Nat.lt_trans (by decide : 16 < 5969) hWide⟩, .add 10 9 14] ++
  storeOffOps hWide 2 9 14 scTable (by decide) ++
  storeOffOps hWide 2 10 14 scDst (by decide) ++
  [.store 12 9] ++
  storeOffOps hWide 12 4 14 1 (by decide) ++
  storeOffOps hWide 12 10 14 2 (by decide) ++
  storeOffOps hWide 12 5 14 3 (by decide) ++
  storeOffOps hWide 12 7 14 4 (by decide) ++
  storeOffOps hWide 12 8 14 5 (by decide) ++
  storeOffOps hWide 12 13 14 6 (by decide)

private def setupRetainP3 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  mulConstOps 9 7 16026 ++
  mulConstOps 13 4 8 ++
  [.add 9 9 13, .constant 14 ⟨5969, hWide⟩, .add 9 9 14] ++
  storeOffOps hWide 2 9 14 scPayWords (by decide) ++
  [.add 10 11 6, .add 10 10 6, .constant 14 ⟨60, Nat.lt_trans (by decide : 60 < 5969) hWide⟩, .add 10 10 14,
   .add 11 11 6, .add 11 11 6, .add 11 11 6, .add 11 11 6]

private def setupRetainOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  setupRetainP1 hWide ++ setupRetainP2 hWide ++ setupRetainP3 hWide

private def prepDescCopyOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 7 14 scTable (by decide) ++
  loadOffOps hWide 2 4 14 scRetCur (by decide) ++
  [.add 3 11 6, .add 3 3 6, .add 3 3 6, .add 3 3 6, .add 3 3 7,
   .constant 5 ⟨16, by omega⟩]

private def prepPayCopyOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 7 14 scDst (by decide) ++
  loadOffOps hWide 2 4 14 scRetCur (by decide) ++
  loadOffOps hWide 2 5 14 scPayWords (by decide) ++
  [.add 3 11 6, .add 3 3 6, .add 3 3 6, .add 3 3 6, .add 3 3 7,
   .constant 14 ⟨16, by omega⟩, .add 4 4 14]

private def dirUpdateOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 3 14 scRetCur (by decide) ++
  loadOffOps hWide 2 4 14 scDirPtr (by decide) ++
  loadOffOps hWide 2 5 14 scPayWords (by decide) ++
  [.store 4 3, .add 4 4 1,
   .constant 14 ⟨16, by omega⟩, .add 6 3 14,
   .store 4 6,
   .add 6 6 5] ++
  storeOffOps hWide 2 6 14 scRetCur (by decide)

private def nextIterOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 3 14 scD (by decide) ++
  loadOffOps hWide 2 4 14 scDirPtr (by decide) ++
  [.add 3 3 1, .add 4 4 1, .add 4 4 1] ++
  storeOffOps hWide 2 3 14 scD (by decide) ++
  storeOffOps hWide 2 4 14 scDirPtr (by decide)

private def epiOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 3 14 scM (by decide) ++
  loadOffOps hWide 2 4 14 scRoot (by decide) ++
  loadOffOps hWide 2 5 14 scQ (by decide) ++
  loadOffOps hWide 2 6 14 scTreeBase (by decide) ++
  loadOffOps hWide 2 9 14 scSb (by decide) ++
  loadOffOps hWide 2 10 14 scRetBase (by decide) ++
  loadOffOps hWide 2 11 14 scRetCur (by decide) ++
  [.subtract 8 11 10] ++
  loadOffOps hWide 2 2 14 scN (by decide)

private def offIter (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := (initOps (bits := bits) hWide).length + 1
private def offPrep (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offIter bits hWide + 7
private def offLarge (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrep bits hWide + (prepOps (bits := bits) hWide).length + 1
private def offSetupPre (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offLarge bits hWide + 5
private def offCopySrc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offSetupPre bits hWide + (setupPreOps (bits := bits) hWide).length + 1
private def offPrepHead (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopySrc bits hWide + 9
private def offCopyHead (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepHead bits hWide + (prepHeadCopyOps (bits := bits) hWide).length + 1
private def offPrepTail (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyHead bits hWide + 9
private def offCopyTail (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepTail bits hWide + (prepTailCopyOps (bits := bits) hWide).length + 1
private def offPrepRawSrc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyTail bits hWide + 9
private def offCopyRawSrc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepRawSrc bits hWide + (prepRawSrcOps (bits := bits) hWide).length + 1
private def offPrepRawHead (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyRawSrc bits hWide + 9
private def offCopyRawHead (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepRawHead bits hWide + (prepRawHeadOps (bits := bits) hWide).length + 1
private def offFinPre (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyRawHead bits hWide + 9
private def offVMPre (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offFinPre bits hWide + (finishPreSetupOps (bits := bits) hWide).length + 1
private def offSetupLookup (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offVMPre bits hWide + vmStride * 41746
private def offVMLookup (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offSetupLookup bits hWide + (setupLookupOps (bits := bits) hWide).length + 1
private def offSetupRetain (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offVMLookup bits hWide + vmStride * 25131
private def offVMRetain (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offSetupRetain bits hWide + (setupRetainOps (bits := bits) hWide).length + 1
private def offPrepDesc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offVMRetain bits hWide + vmStride * 218
private def offCopyDesc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepDesc bits hWide + (prepDescCopyOps (bits := bits) hWide).length + 1
private def offPrepPay (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyDesc bits hWide + 9
private def offCopyPay (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepPay bits hWide + (prepPayCopyOps (bits := bits) hWide).length + 1
private def offDirUpd (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyPay bits hWide + 9
private def offNextIter (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offDirUpd bits hWide + (dirUpdateOps (bits := bits) hWide).length + 1
private def offEpi (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offNextIter bits hWide + (nextIterOps (bits := bits) hWide).length + 1
private def offHalt (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offEpi bits hWide + (epiOps (bits := bits) hWide).length + 1

private def vBuildCode {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    Program (Layout.mk 16 (vOwnerIn workCap) (vOwnerCap workCap)
      (v_caps_lt hw hWide hW5k).2.2.1 (v_caps_lt hw hWide hW5k).2.2.2.1) :=
  RamOwnerLookupComplete.buildFromRegisters
    (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
    (Nat.lt_trans (by decide : 2500 < 5969) hWide)

private def vRetainCode {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    Program (Layout.mk 16 (vOwnerIn workCap) (vOwnerCap workCap)
      (v_caps_lt hw hWide hW5k).2.2.1 (v_caps_lt hw hWide hW5k).2.2.2.1) :=
  (RamOwnerRetention.retainFromRegisters
    (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
    (Nat.lt_trans (by decide : 5950 < 5969) hWide)).code

private theorem vBuildCode_size_const {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (vBuildCode hw hWide hW5k).size = 25131 :=
  vBuild_size_const _

private theorem vRetainCode_size_const {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (vRetainCode hw hWide hW5k).size = 218 :=
  vRetain_size_const _

private theorem vBuildCode_eq {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    vBuildCode hw hWide hW5k =
      RamOwnerLookupComplete.buildFromRegisters
        (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
        (Nat.lt_trans (by decide : 2500 < 5969) hWide) := rfl

private theorem vRetainCode_eq {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    vRetainCode hw hWide hW5k =
      (RamOwnerRetention.retainFromRegisters
        (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
        (Nat.lt_trans (by decide : 5950 < 5969) hWide)).code := rfl

private def realOwnerCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    Program (layout16 bits inputCap workCap hi hw) :=
  let h24 : 24 < 2 ^ bits := Nat.lt_trans (by decide : 24 < 5969) hWide
  let blk (off exitPC : Nat) (ops : List (Op bits)) :
      Program (layout16 bits inputCap workCap hi hw) :=
    subBlock off exitPC (opsPhaseCode (hi := hi) (hw := hw) ops)
  let cpy (off exitPC : Nat) : Program (layout16 bits inputCap workCap hi hw) :=
    subBlock off exitPC (copyRangeCode (hi := hi) (hw := hw) rM rRoot r5)
  blk 0 (offIter bits hWide) (initOps hWide) ++
  iterCheckBlock hWide (offPrep bits hWide) (offEpi bits hWide) ++
  blk (offPrep bits hWide) (offLarge bits hWide) (prepOps hWide) ++
  largeCheckBlock hWide (offNextIter bits hWide) (offSetupPre bits hWide) ++
  blk (offSetupPre bits hWide) (offCopySrc bits hWide) (setupPreOps hWide) ++
  cpy (offCopySrc bits hWide) (offPrepHead bits hWide) ++
  blk (offPrepHead bits hWide) (offCopyHead bits hWide) (prepHeadCopyOps hWide) ++
  cpy (offCopyHead bits hWide) (offPrepTail bits hWide) ++
  blk (offPrepTail bits hWide) (offCopyTail bits hWide) (prepTailCopyOps hWide) ++
  cpy (offCopyTail bits hWide) (offPrepRawSrc bits hWide) ++
  blk (offPrepRawSrc bits hWide) (offCopyRawSrc bits hWide) (prepRawSrcOps hWide) ++
  cpy (offCopyRawSrc bits hWide) (offPrepRawHead bits hWide) ++
  blk (offPrepRawHead bits hWide) (offCopyRawHead bits hWide) (prepRawHeadOps hWide) ++
  cpy (offCopyRawHead bits hWide) (offFinPre bits hWide) ++
  blk (offFinPre bits hWide) (offVMPre bits hWide) (finishPreSetupOps hWide) ++
  compileVM h24 (by decide) (offVMPre bits hWide) (offSetupLookup bits hWide) (vPreCode hw hWide hW5k) ++
  blk (offSetupLookup bits hWide) (offVMLookup bits hWide) (setupLookupOps hWide) ++
  compileVM h24 (by decide) (offVMLookup bits hWide) (offSetupRetain bits hWide)
    (vBuildCode hw hWide hW5k) ++
  blk (offSetupRetain bits hWide) (offVMRetain bits hWide) (setupRetainOps hWide) ++
  compileVM h24 (by decide) (offVMRetain bits hWide) (offPrepDesc bits hWide)
    (vRetainCode hw hWide hW5k) ++
  blk (offPrepDesc bits hWide) (offCopyDesc bits hWide) (prepDescCopyOps hWide) ++
  cpy (offCopyDesc bits hWide) (offPrepPay bits hWide) ++
  blk (offPrepPay bits hWide) (offCopyPay bits hWide) (prepPayCopyOps hWide) ++
  cpy (offCopyPay bits hWide) (offDirUpd bits hWide) ++
  blk (offDirUpd bits hWide) (offNextIter bits hWide) (dirUpdateOps hWide) ++
  blk (offNextIter bits hWide) (offIter bits hWide) (nextIterOps hWide) ++
  blk (offEpi bits hWide) (offHalt bits hWide) (epiOps hWide) ++
  #[.halt]

private theorem list_len_loadOffOps {bits : Nat} (hWide : 5969 < 2 ^ bits)
    (b d t : Fin 15) (o : Nat) (ho : o ≤ 5969) :
    (loadOffOps hWide b d t o ho).length = 3 := rfl

private theorem list_len_storeOffOps {bits : Nat} (hWide : 5969 < 2 ^ bits)
    (b v t : Fin 15) (o : Nat) (ho : o ≤ 5969) :
    (storeOffOps hWide b v t o ho).length = 3 := rfl

private theorem list_len_zeroRegLoopOps {bits : Nat} :
    (zeroRegLoopOps (bits := bits)).length = 34 := rfl

private theorem append_size_add {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (a b : Program (layout16 bits inCap workCap hi hw)) :
    (a ++ b).size = a.size + b.size := Array.size_append

private theorem subBlock_ops_size {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (off exitPC : Nat) (ops : List (Op bits)) :
    (subBlock (L := layout16 bits inCap workCap hi hw) off exitPC
      (opsPhaseCode (hi := hi) (hw := hw) ops)).size = ops.length + 1 := by
  rw [subBlock_size, opsPhaseCode_size]

private theorem subBlock_copy_size {bits inCap workCap : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (off exitPC : Nat) (rSrc rDst rLen : Fin 16) :
    (subBlock (L := layout16 bits inCap workCap hi hw) off exitPC
      (copyRangeCode (hi := hi) (hw := hw) rSrc rDst rLen)).size = 9 := by
  rw [subBlock_size, copyRangeCode_size]

private theorem mulConstOpsAux_len_zero {bits : Nat} (fuel : Nat) (dst src : Fin 15) (c : Nat) :
    (mulConstOpsAux (bits := bits) fuel dst src c).length =
      (mulConstOpsAux (bits := 20) fuel 0 1 c).length := by
  induction fuel generalizing c with
  | zero => rfl
  | succ f ih =>
    unfold mulConstOpsAux
    by_cases h0 : c = 0
    · simp [h0]
    · by_cases h1 : c = 1
      · simp [h1]
      · by_cases hev : c % 2 = 0
        · simp only [h0, h1, hev, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
          rw [ih (c / 2)]
        · simp only [h0, h1, hev, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
          rw [ih (c / 2)]

private theorem mulConstOps_len_zero {bits : Nat} (dst src : Fin 15) (c : Nat) :
    (mulConstOps (bits := bits) dst src c).length =
      (mulConstOps (bits := 20) 0 1 c).length :=
  mulConstOpsAux_len_zero 16 dst src c

private theorem mcLen64 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 64).length = 7 :=
  (mulConstOps_len_zero d s 64).trans (by decide)
private theorem mcLen32 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 32).length = 6 :=
  (mulConstOps_len_zero d s 32).trans (by decide)
private theorem mcLen7 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 7).length = 5 :=
  (mulConstOps_len_zero d s 7).trans (by decide)
private theorem mcLen25 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 25).length = 7 :=
  (mulConstOps_len_zero d s 25).trans (by decide)
private theorem mcLen60 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 60).length = 9 :=
  (mulConstOps_len_zero d s 60).trans (by decide)
private theorem mcLen56 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 56).length = 8 :=
  (mulConstOps_len_zero d s 56).trans (by decide)
private theorem mcLen16021 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 16021).length = 22 :=
  (mulConstOps_len_zero d s 16021).trans (by decide)
private theorem mcLen16026 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 16026).length = 22 :=
  (mulConstOps_len_zero d s 16026).trans (by decide)
private theorem mcLen8 {bits : Nat} (d s : Fin 15) : (mulConstOps (bits := bits) d s 8).length = 4 :=
  (mulConstOps_len_zero d s 8).trans (by decide)

private theorem realOwnerCode_size_eq_offHalt {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (realOwnerCode (hi := hi) hw hWide hW5k).size = offHalt bits hWide + 1 := by
  unfold realOwnerCode
  dsimp only
  repeat rw [Array.size_append]
  repeat rw [subBlock_size]
  repeat rw [opsPhaseCode_size]
  repeat rw [copyRangeCode_size]
  repeat rw [compileVM_size]
  rw [vPreCode_size_const, vBuildCode_size_const, vRetainCode_size_const]
  have h1 : (iterCheckBlock (hi := hi) (hw := hw) hWide (offPrep bits hWide) (offEpi bits hWide)).size = 7 := rfl
  have h2 : (largeCheckBlock (hi := hi) (hw := hw) hWide (offNextIter bits hWide) (offSetupPre bits hWide)).size = 5 := rfl
  have h3 : (#[.halt] : Program (layout16 bits inputCap workCap hi hw)).size = 1 := rfl
  rw [h1, h2, h3]
  unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc offPrepDesc
    offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
    offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
    offCopySrc offSetupPre offLarge offPrep offIter
  omega

private theorem initOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (initOps (bits := bits) hWide).length = (initOps (bits := 20) (by decide)).length := by
  simp only [initOps, List.length_append, List.length_cons, List.length_nil,
    list_len_storeOffOps, mcLen64]
private theorem prepOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepOps (bits := bits) hWide).length = (prepOps (bits := 20) (by decide)).length := by
  simp only [prepOps, List.length_append, List.length_cons, List.length_nil,
    list_len_loadOffOps, list_len_storeOffOps]
private theorem setupPreOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupPreOps (bits := bits) hWide).length = (setupPreOps (bits := 20) (by decide)).length := by
  unfold setupPreOps setupPreP1 setupPreP2 setupPreP3 setupPreP4
  repeat rw [List.length_append]
  simp only [list_len_loadOffOps, list_len_storeOffOps, list_len_zeroRegLoopOps,
    mcLen32, mcLen7, mcLen25, mcLen60, mcLen56, List.length_cons, List.length_nil]
private theorem prepHeadCopyOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepHeadCopyOps (bits := bits) hWide).length = (prepHeadCopyOps (bits := 20) (by decide)).length := by
  simp only [prepHeadCopyOps, List.length_append, List.length_cons, List.length_nil, list_len_loadOffOps]
private theorem prepTailCopyOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepTailCopyOps (bits := bits) hWide).length = (prepTailCopyOps (bits := 20) (by decide)).length := by
  simp only [prepTailCopyOps, List.length_append, List.length_cons, List.length_nil, list_len_loadOffOps]
private theorem prepRawSrcOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepRawSrcOps (bits := bits) hWide).length = (prepRawSrcOps (bits := 20) (by decide)).length := by
  simp only [prepRawSrcOps, List.length_append, List.length_cons, List.length_nil, list_len_loadOffOps]
private theorem prepRawHeadOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepRawHeadOps (bits := bits) hWide).length = (prepRawHeadOps (bits := 20) (by decide)).length := by
  simp only [prepRawHeadOps, List.length_append, List.length_cons, List.length_nil, list_len_loadOffOps]
private theorem finishPreSetupOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (finishPreSetupOps (bits := bits) hWide).length = (finishPreSetupOps (bits := 20) (by decide)).length := by
  simp only [finishPreSetupOps, List.length_append, list_len_loadOffOps]
private theorem setupLookupOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupLookupOps (bits := bits) hWide).length = (setupLookupOps (bits := 20) (by decide)).length := by
  simp only [setupLookupOps, List.length_append, List.length_cons, List.length_nil,
    list_len_loadOffOps, list_len_storeOffOps]
private theorem setupRetainOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupRetainOps (bits := bits) hWide).length = (setupRetainOps (bits := 20) (by decide)).length := by
  unfold setupRetainOps setupRetainP1 setupRetainP2 setupRetainP3
  repeat rw [List.length_append]
  simp only [list_len_loadOffOps, list_len_storeOffOps, mcLen16021, mcLen16026, mcLen8,
    List.length_cons, List.length_nil]
private theorem prepDescCopyOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepDescCopyOps (bits := bits) hWide).length = (prepDescCopyOps (bits := 20) (by decide)).length := by
  simp only [prepDescCopyOps, List.length_append, List.length_cons, List.length_nil, list_len_loadOffOps]
private theorem prepPayCopyOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepPayCopyOps (bits := bits) hWide).length = (prepPayCopyOps (bits := 20) (by decide)).length := by
  simp only [prepPayCopyOps, List.length_append, List.length_cons, List.length_nil, list_len_loadOffOps]
private theorem dirUpdateOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (dirUpdateOps (bits := bits) hWide).length = (dirUpdateOps (bits := 20) (by decide)).length := by
  simp only [dirUpdateOps, List.length_append, List.length_cons, List.length_nil,
    list_len_loadOffOps, list_len_storeOffOps]
private theorem nextIterOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (nextIterOps (bits := bits) hWide).length = (nextIterOps (bits := 20) (by decide)).length := by
  simp only [nextIterOps, List.length_append, List.length_cons, List.length_nil,
    list_len_loadOffOps, list_len_storeOffOps]
private theorem epiOps_len {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (epiOps (bits := bits) hWide).length = (epiOps (bits := 20) (by decide)).length := by
  simp only [epiOps, List.length_append, List.length_cons, List.length_nil, list_len_loadOffOps]

private theorem offHalt_const {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    offHalt bits hWide = offHalt 20 (by decide) := by
  unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc offPrepDesc
    offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
    offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
    offCopySrc offSetupPre offLarge offPrep offIter
  rw [initOps_len hWide, prepOps_len hWide, setupPreOps_len hWide, prepHeadCopyOps_len hWide,
    prepTailCopyOps_len hWide, prepRawSrcOps_len hWide, prepRawHeadOps_len hWide,
    finishPreSetupOps_len hWide, setupLookupOps_len hWide, setupRetainOps_len hWide,
    prepDescCopyOps_len hWide, prepPayCopyOps_len hWide, dirUpdateOps_len hWide,
    nextIterOps_len hWide, epiOps_len hWide]

private theorem realOwnerCode_size_const {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (realOwnerCode (hi := hi) hw hWide hW5k).size =
      (realOwnerCode (bits := 20) (inputCap := 0) (workCap := 5000)
        (hi := by decide) (hw := by decide) (by decide) (by decide)).size := by
  rw [realOwnerCode_size_eq_offHalt hw hWide hW5k,
    realOwnerCode_size_eq_offHalt (by decide) (by decide) (by decide), offHalt_const hWide]

def ownerCodeLen : Nat :=
  (realOwnerCode (bits := 20) (inputCap := 0) (workCap := 5000)
    (hi := by decide) (hw := by decide) (by decide) (by decide)).size

theorem ownerCodeLen_pos : 0 < ownerCodeLen := by
  unfold ownerCodeLen realOwnerCode
  rw [Array.size_append]
  have h1 : (#[Instr.halt] : Program (layout16 20 0 5000 (by decide) (by decide))).size = 1 := rfl
  omega

def ownerCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (_h24 : 24 < 2 ^ bits) : Program (layout16 bits inputCap workCap hi hw) :=
  if h : 5969 < 2 ^ bits ∧ 5000 ≤ workCap then
    realOwnerCode hw h.1 h.2
  else
    Array.replicate ownerCodeLen .halt

theorem ownerCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) :
    (ownerCode (hi := hi) (hw := hw) h24).size = ownerCodeLen := by
  unfold ownerCode
  by_cases h : 5969 < 2 ^ bits ∧ 5000 ≤ workCap
  · rw [dite_eq_left h]; exact realOwnerCode_size_const hw h.1 h.2
  · rw [dite_eq_right h]; simp

private theorem realOwnerCode_halt_at {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (realOwnerCode (hi := hi) hw hWide hW5k)[(realOwnerCode (hi := hi) hw hWide hW5k).size - 1]? =
      some .halt := by
  unfold realOwnerCode
  rw [Array.size_append]
  have hh : (#[Instr.halt] : Program (layout16 bits inputCap workCap hi hw)).size = 1 := rfl
  rw [hh, Nat.add_sub_cancel, Array.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem ownerCode_halt_at {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) :
    (ownerCode (hi := hi) (hw := hw) h24)[ownerCodeLen - 1]? = some .halt := by
  unfold ownerCode
  by_cases h : 5969 < 2 ^ bits ∧ 5000 ≤ workCap
  · rw [dite_eq_left h]
    rw [show ownerCodeLen = (realOwnerCode (hi := hi) hw h.1 h.2).size from
      (realOwnerCode_size_const hw h.1 h.2).symm]
    exact realOwnerCode_halt_at hw h.1 h.2
  · rw [dite_eq_right h]
    have hp : ownerCodeLen - 1 < ownerCodeLen := Nat.sub_lt ownerCodeLen_pos Nat.one_pos
    rw [Array.getElem?_eq_getElem (by simpa using hp)]
    simp

end OwnerProgram

/-! ### 3. Loop Execution, `OwnerInv`, `run_ownerCode`, `ownerBridge`, & `OwnerLoopContract` -/

section OwnerExecution

private theorem copyRangeCode_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (rSrc rDst rLen : Fin 16) :
    (copyRangeCode (hi := hi) (hw := hw) rSrc rDst rLen).size = 9 := by
  rfl

private theorem copyRangeCode_halt {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} (rSrc rDst rLen : Fin 16) :
    (copyRangeCode (hi := hi) (hw := hw) rSrc rDst rLen)[8]? = some .halt := by
  rfl

private structure OwnerPlacements {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap)
    (h24 : 24 < 2 ^ bits)
    (code : Program (layout16 bits inputCap workCap hi hw)) : Prop where
  code_size : code.size = offHalt bits hWide + 1
  halt_end : code[offHalt bits hWide]? = some .halt
  pInit : PlacedBlock code (subBlock 0 (offIter bits hWide) (opsPhaseCode (initOps hWide))) 0
  pIterCheck : PlacedBlock code (iterCheckBlock hWide (offPrep bits hWide) (offEpi bits hWide)) (offIter bits hWide)
  pPrep : PlacedBlock code (subBlock (offPrep bits hWide) (offLarge bits hWide) (opsPhaseCode (prepOps hWide))) (offPrep bits hWide)
  pLargeCheck : PlacedBlock code (largeCheckBlock hWide (offNextIter bits hWide) (offSetupPre bits hWide)) (offLarge bits hWide)
  pSetupPre : PlacedBlock code (subBlock (offSetupPre bits hWide) (offCopySrc bits hWide) (opsPhaseCode (setupPreOps hWide))) (offSetupPre bits hWide)
  pCopySrc : PlacedBlock code (subBlock (offCopySrc bits hWide) (offPrepHead bits hWide) (copyRangeCode rM rRoot r5)) (offCopySrc bits hWide)
  pPrepHead : PlacedBlock code (subBlock (offPrepHead bits hWide) (offCopyHead bits hWide) (opsPhaseCode (prepHeadCopyOps hWide))) (offPrepHead bits hWide)
  pCopyHead : PlacedBlock code (subBlock (offCopyHead bits hWide) (offPrepTail bits hWide) (copyRangeCode rM rRoot r5)) (offCopyHead bits hWide)
  pPrepTail : PlacedBlock code (subBlock (offPrepTail bits hWide) (offCopyTail bits hWide) (opsPhaseCode (prepTailCopyOps hWide))) (offPrepTail bits hWide)
  pCopyTail : PlacedBlock code (subBlock (offCopyTail bits hWide) (offPrepRawSrc bits hWide) (copyRangeCode rM rRoot r5)) (offCopyTail bits hWide)
  pPrepRawSrc : PlacedBlock code (subBlock (offPrepRawSrc bits hWide) (offCopyRawSrc bits hWide) (opsPhaseCode (prepRawSrcOps hWide))) (offPrepRawSrc bits hWide)
  pCopyRawSrc : PlacedBlock code (subBlock (offCopyRawSrc bits hWide) (offPrepRawHead bits hWide) (copyRangeCode rM rRoot r5)) (offCopyRawSrc bits hWide)
  pPrepRawHead : PlacedBlock code (subBlock (offPrepRawHead bits hWide) (offCopyRawHead bits hWide) (opsPhaseCode (prepRawHeadOps hWide))) (offPrepRawHead bits hWide)
  pCopyRawHead : PlacedBlock code (subBlock (offCopyRawHead bits hWide) (offFinPre bits hWide) (copyRangeCode rM rRoot r5)) (offCopyRawHead bits hWide)
  pFinPre : PlacedBlock code (subBlock (offFinPre bits hWide) (offVMPre bits hWide) (opsPhaseCode (finishPreSetupOps hWide))) (offFinPre bits hWide)
  vPre : VMPlaced h24 (by decide : 17 ≤ 17) (offVMPre bits hWide) (offSetupLookup bits hWide) (vPreCode hw hWide hW5k) code
  pSetupLookup : PlacedBlock code (subBlock (offSetupLookup bits hWide) (offVMLookup bits hWide) (opsPhaseCode (setupLookupOps hWide))) (offSetupLookup bits hWide)
  vBuild : VMPlaced h24 (by decide : 16 ≤ 17) (offVMLookup bits hWide) (offSetupRetain bits hWide) (vBuildCode hw hWide hW5k) code
  pSetupRetain : PlacedBlock code (subBlock (offSetupRetain bits hWide) (offVMRetain bits hWide) (opsPhaseCode (setupRetainOps hWide))) (offSetupRetain bits hWide)
  vRetain : VMPlaced h24 (by decide : 16 ≤ 17) (offVMRetain bits hWide) (offPrepDesc bits hWide) (vRetainCode hw hWide hW5k) code
  pPrepDesc : PlacedBlock code (subBlock (offPrepDesc bits hWide) (offCopyDesc bits hWide) (opsPhaseCode (prepDescCopyOps hWide))) (offPrepDesc bits hWide)
  pCopyDesc : PlacedBlock code (subBlock (offCopyDesc bits hWide) (offPrepPay bits hWide) (copyRangeCode rM rRoot r5)) (offCopyDesc bits hWide)
  pPrepPay : PlacedBlock code (subBlock (offPrepPay bits hWide) (offCopyPay bits hWide) (opsPhaseCode (prepPayCopyOps hWide))) (offPrepPay bits hWide)
  pCopyPay : PlacedBlock code (subBlock (offCopyPay bits hWide) (offDirUpd bits hWide) (copyRangeCode rM rRoot r5)) (offCopyPay bits hWide)
  pDirUpd : PlacedBlock code (subBlock (offDirUpd bits hWide) (offNextIter bits hWide) (opsPhaseCode (dirUpdateOps hWide))) (offDirUpd bits hWide)
  pNextIter : PlacedBlock code (subBlock (offNextIter bits hWide) (offIter bits hWide) (opsPhaseCode (nextIterOps hWide))) (offNextIter bits hWide)
  pEpi : PlacedBlock code (subBlock (offEpi bits hWide) (offHalt bits hWide) (opsPhaseCode (epiOps hWide))) (offEpi bits hWide)

private theorem placedBlock_split {bits : Nat} {L : Layout bits}
    {code pfx mid sfx : Program L} {off : Nat}
    (hEq : code = (pfx ++ mid) ++ sfx) (hSz : pfx.size = off) :
    PlacedBlock code mid off := by
  subst hEq; subst hSz
  have hMid : PlacedBlock (pfx ++ mid) mid pfx.size := by
    simpa [Nat.add_zero] using placedBlock_append_right (a := pfx) (placedBlock_self mid)
  exact placedBlock_append_left hMid (by rw [Array.size_append]; exact Nat.le_refl _)

private theorem vmPlaced_split {bits regs inCap workCap subIn subWork : Nat}
    {hi : inCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiSub : subIn ≤ 2 ^ bits} {hwSub : subWork ≤ 2 ^ bits}
    {h24 : 24 < 2 ^ bits} {hregs : regs ≤ 17} {baseOff exitPC : Nat}
    {subCode : Program (Layout.mk regs subIn subWork hiSub hwSub)}
    {code pfx sfx : Program (layout16 bits inCap workCap hi hw)}
    (hEq : code = (pfx ++ compileVM h24 hregs baseOff exitPC subCode) ++ sfx)
    (hSz : pfx.size = baseOff) :
    VMPlaced h24 hregs baseOff exitPC subCode code := by
  subst hEq; subst hSz
  exact vmPlaced_append_left (vmPlaced_append_compile h24 hregs pfx exitPC subCode)
    (by rw [Array.size_append, compileVM_size]; exact Nat.le_refl _)

private theorem iterCheckBlock_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits) (prepPC epiPC : Nat) :
    (iterCheckBlock (hi := hi) (hw := hw) hWide prepPC epiPC).size = 7 := rfl

private theorem largeCheckBlock_size {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits) (nextIterPC bodyPC : Nat) :
    (largeCheckBlock (hi := hi) (hw := hw) hWide nextIterPC bodyPC).size = 5 := rfl

private theorem mkOwnerPlacements {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    OwnerPlacements (hi := hi) (hw := hw) hWide hW5k
      (Nat.lt_trans (by decide : 24 < 5969) hWide)
      (realOwnerCode (hi := hi) hw hWide hW5k) := by
  have h24 : 24 < 2 ^ bits := Nat.lt_trans (by decide : 24 < 5969) hWide
  let L := layout16 bits inputCap workCap hi hw
  let s0 : Program L := subBlock 0 (offIter bits hWide) (opsPhaseCode (initOps hWide))
  let s1 : Program L := iterCheckBlock hWide (offPrep bits hWide) (offEpi bits hWide)
  let s2 : Program L := subBlock (offPrep bits hWide) (offLarge bits hWide) (opsPhaseCode (prepOps hWide))
  let s3 : Program L := largeCheckBlock hWide (offNextIter bits hWide) (offSetupPre bits hWide)
  let s4 : Program L := subBlock (offSetupPre bits hWide) (offCopySrc bits hWide) (opsPhaseCode (setupPreOps hWide))
  let s5 : Program L := subBlock (offCopySrc bits hWide) (offPrepHead bits hWide) (copyRangeCode rM rRoot r5)
  let s6 : Program L := subBlock (offPrepHead bits hWide) (offCopyHead bits hWide) (opsPhaseCode (prepHeadCopyOps hWide))
  let s7 : Program L := subBlock (offCopyHead bits hWide) (offPrepTail bits hWide) (copyRangeCode rM rRoot r5)
  let s8 : Program L := subBlock (offPrepTail bits hWide) (offCopyTail bits hWide) (opsPhaseCode (prepTailCopyOps hWide))
  let s9 : Program L := subBlock (offCopyTail bits hWide) (offPrepRawSrc bits hWide) (copyRangeCode rM rRoot r5)
  let s10 : Program L := subBlock (offPrepRawSrc bits hWide) (offCopyRawSrc bits hWide) (opsPhaseCode (prepRawSrcOps hWide))
  let s11 : Program L := subBlock (offCopyRawSrc bits hWide) (offPrepRawHead bits hWide) (copyRangeCode rM rRoot r5)
  let s12 : Program L := subBlock (offPrepRawHead bits hWide) (offCopyRawHead bits hWide) (opsPhaseCode (prepRawHeadOps hWide))
  let s13 : Program L := subBlock (offCopyRawHead bits hWide) (offFinPre bits hWide) (copyRangeCode rM rRoot r5)
  let s14 : Program L := subBlock (offFinPre bits hWide) (offVMPre bits hWide) (opsPhaseCode (finishPreSetupOps hWide))
  let s15 : Program L := compileVM h24 (by decide : 17 ≤ 17) (offVMPre bits hWide) (offSetupLookup bits hWide) (vPreCode hw hWide hW5k)
  let s16 : Program L := subBlock (offSetupLookup bits hWide) (offVMLookup bits hWide) (opsPhaseCode (setupLookupOps hWide))
  let s17 : Program L := compileVM h24 (by decide : 16 ≤ 17) (offVMLookup bits hWide) (offSetupRetain bits hWide) (vBuildCode hw hWide hW5k)
  let s18 : Program L := subBlock (offSetupRetain bits hWide) (offVMRetain bits hWide) (opsPhaseCode (setupRetainOps hWide))
  let s19 : Program L := compileVM h24 (by decide : 16 ≤ 17) (offVMRetain bits hWide) (offPrepDesc bits hWide) (vRetainCode hw hWide hW5k)
  let s20 : Program L := subBlock (offPrepDesc bits hWide) (offCopyDesc bits hWide) (opsPhaseCode (prepDescCopyOps hWide))
  let s21 : Program L := subBlock (offCopyDesc bits hWide) (offPrepPay bits hWide) (copyRangeCode rM rRoot r5)
  let s22 : Program L := subBlock (offPrepPay bits hWide) (offCopyPay bits hWide) (opsPhaseCode (prepPayCopyOps hWide))
  let s23 : Program L := subBlock (offCopyPay bits hWide) (offDirUpd bits hWide) (copyRangeCode rM rRoot r5)
  let s24 : Program L := subBlock (offDirUpd bits hWide) (offNextIter bits hWide) (opsPhaseCode (dirUpdateOps hWide))
  let s25 : Program L := subBlock (offNextIter bits hWide) (offIter bits hWide) (opsPhaseCode (nextIterOps hWide))
  let s26 : Program L := subBlock (offEpi bits hWide) (offHalt bits hWide) (opsPhaseCode (epiOps hWide))
  let p0 := s0; let p1 := p0 ++ s1; let p2 := p1 ++ s2; let p3 := p2 ++ s3; let p4 := p3 ++ s4
  let p5 := p4 ++ s5; let p6 := p5 ++ s6; let p7 := p6 ++ s7; let p8 := p7 ++ s8; let p9 := p8 ++ s9
  let p10 := p9 ++ s10; let p11 := p10 ++ s11; let p12 := p11 ++ s12; let p13 := p12 ++ s13; let p14 := p13 ++ s14
  let p15 := p14 ++ s15; let p16 := p15 ++ s16; let p17 := p16 ++ s17; let p18 := p17 ++ s18; let p19 := p18 ++ s19
  let p20 := p19 ++ s20; let p21 := p20 ++ s21; let p22 := p21 ++ s22; let p23 := p22 ++ s23; let p24 := p23 ++ s24
  let p25 := p24 ++ s25; let p26 := p25 ++ s26
  have z0 : p0.size = offIter bits hWide := by
    dsimp only [p0, s0]; rw [subBlock_size, opsPhaseCode_size]; rfl
  have z1 : p1.size = offPrep bits hWide := by
    dsimp only [p1]; rw [Array.size_append, z0]; rfl
  have z2 : p2.size = offLarge bits hWide := by
    dsimp only [p2, s2, offLarge]; rw [Array.size_append, z1, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z3 : p3.size = offSetupPre bits hWide := by
    dsimp only [p3, s3, offSetupPre]; rw [Array.size_append, z2, largeCheckBlock_size]
  have z4 : p4.size = offCopySrc bits hWide := by
    dsimp only [p4, s4, offCopySrc]; rw [Array.size_append, z3, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z5 : p5.size = offPrepHead bits hWide := by
    dsimp only [p5, s5, offPrepHead]; rw [Array.size_append, z4, subBlock_size, copyRangeCode_size]
  have z6 : p6.size = offCopyHead bits hWide := by
    dsimp only [p6, s6, offCopyHead]; rw [Array.size_append, z5, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z7 : p7.size = offPrepTail bits hWide := by
    dsimp only [p7, s7, offPrepTail]; rw [Array.size_append, z6, subBlock_size, copyRangeCode_size]
  have z8 : p8.size = offCopyTail bits hWide := by
    dsimp only [p8, s8, offCopyTail]; rw [Array.size_append, z7, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z9 : p9.size = offPrepRawSrc bits hWide := by
    dsimp only [p9, s9, offPrepRawSrc]; rw [Array.size_append, z8, subBlock_size, copyRangeCode_size]
  have z10 : p10.size = offCopyRawSrc bits hWide := by
    dsimp only [p10, s10, offCopyRawSrc]; rw [Array.size_append, z9, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z11 : p11.size = offPrepRawHead bits hWide := by
    dsimp only [p11, s11, offPrepRawHead]; rw [Array.size_append, z10, subBlock_size, copyRangeCode_size]
  have z12 : p12.size = offCopyRawHead bits hWide := by
    dsimp only [p12, s12, offCopyRawHead]; rw [Array.size_append, z11, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z13 : p13.size = offFinPre bits hWide := by
    dsimp only [p13, s13, offFinPre]; rw [Array.size_append, z12, subBlock_size, copyRangeCode_size]
  have z14 : p14.size = offVMPre bits hWide := by
    dsimp only [p14, s14, offVMPre]; rw [Array.size_append, z13, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z15 : p15.size = offSetupLookup bits hWide := by
    dsimp only [p15, s15, offSetupLookup]; rw [Array.size_append, z14, compileVM_size, vPreCode_size_const]
  have z16 : p16.size = offVMLookup bits hWide := by
    dsimp only [p16, s16, offVMLookup]; rw [Array.size_append, z15, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z17 : p17.size = offSetupRetain bits hWide := by
    dsimp only [p17, s17, offSetupRetain]
    rw [Array.size_append, z16]; erw [compileVM_size]; dsimp only [vBuildCode]; erw [vBuild_size_const]
  have z18 : p18.size = offVMRetain bits hWide := by
    dsimp only [p18, s18, offVMRetain]; rw [Array.size_append, z17, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z19 : p19.size = offPrepDesc bits hWide := by
    dsimp only [p19, s19, offPrepDesc]
    rw [Array.size_append, z18]; erw [compileVM_size]; dsimp only [vRetainCode]; erw [vRetain_size_const]
  have z20 : p20.size = offCopyDesc bits hWide := by
    dsimp only [p20, s20, offCopyDesc]; rw [Array.size_append, z19, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z21 : p21.size = offPrepPay bits hWide := by
    dsimp only [p21, s21, offPrepPay]; rw [Array.size_append, z20, subBlock_size, copyRangeCode_size]
  have z22 : p22.size = offCopyPay bits hWide := by
    dsimp only [p22, s22, offCopyPay]; rw [Array.size_append, z21, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z23 : p23.size = offDirUpd bits hWide := by
    dsimp only [p23, s23, offDirUpd]; rw [Array.size_append, z22, subBlock_size, copyRangeCode_size]
  have z24 : p24.size = offNextIter bits hWide := by
    dsimp only [p24, s24, offNextIter]; rw [Array.size_append, z23, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z25 : p25.size = offEpi bits hWide := by
    dsimp only [p25, s25, offEpi]; rw [Array.size_append, z24, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  have z26 : p26.size = offHalt bits hWide := by
    dsimp only [p26, s26, offHalt]; rw [Array.size_append, z25, subBlock_size, opsPhaseCode_size, Nat.add_assoc]
  let T26 : Program L := #[.halt]
  let T25 := s26 ++ T26; let T24 := s25 ++ T25; let T23 := s24 ++ T24; let T22 := s23 ++ T23
  let T21 := s22 ++ T22; let T20 := s21 ++ T21; let T19 := s20 ++ T20; let T18 := s19 ++ T19
  let T17 := s18 ++ T18; let T16 := s17 ++ T17; let T15 := s16 ++ T16; let T14 := s15 ++ T15
  let T13 := s14 ++ T14; let T12 := s13 ++ T13; let T11 := s12 ++ T12; let T10 := s11 ++ T11
  let T9 := s10 ++ T10; let T8 := s9 ++ T9; let T7 := s8 ++ T8; let T6 := s7 ++ T7
  let T5 := s6 ++ T6; let T4 := s5 ++ T5; let T3 := s4 ++ T4; let T2 := s3 ++ T3
  let T1 := s2 ++ T2; let T0 := s1 ++ T1
  have e26 : realOwnerCode (hi := hi) hw hWide hW5k = (p25 ++ s26) ++ T26 := rfl
  have e25 : realOwnerCode (hi := hi) hw hWide hW5k = (p24 ++ s25) ++ T25 := by rw [e26]; exact Array.append_assoc
  have e24 : realOwnerCode (hi := hi) hw hWide hW5k = (p23 ++ s24) ++ T24 := by rw [e25]; exact Array.append_assoc
  have e23 : realOwnerCode (hi := hi) hw hWide hW5k = (p22 ++ s23) ++ T23 := by rw [e24]; exact Array.append_assoc
  have e22 : realOwnerCode (hi := hi) hw hWide hW5k = (p21 ++ s22) ++ T22 := by rw [e23]; exact Array.append_assoc
  have e21 : realOwnerCode (hi := hi) hw hWide hW5k = (p20 ++ s21) ++ T21 := by rw [e22]; exact Array.append_assoc
  have e20 : realOwnerCode (hi := hi) hw hWide hW5k = (p19 ++ s20) ++ T20 := by rw [e21]; exact Array.append_assoc
  have e19 : realOwnerCode (hi := hi) hw hWide hW5k = (p18 ++ s19) ++ T19 := by rw [e20]; exact Array.append_assoc
  have e18 : realOwnerCode (hi := hi) hw hWide hW5k = (p17 ++ s18) ++ T18 := by rw [e19]; exact Array.append_assoc
  have e17 : realOwnerCode (hi := hi) hw hWide hW5k = (p16 ++ s17) ++ T17 := by rw [e18]; exact Array.append_assoc
  have e16 : realOwnerCode (hi := hi) hw hWide hW5k = (p15 ++ s16) ++ T16 := by rw [e17]; exact Array.append_assoc
  have e15 : realOwnerCode (hi := hi) hw hWide hW5k = (p14 ++ s15) ++ T15 := by rw [e16]; exact Array.append_assoc
  have e14 : realOwnerCode (hi := hi) hw hWide hW5k = (p13 ++ s14) ++ T14 := by rw [e15]; exact Array.append_assoc
  have e13 : realOwnerCode (hi := hi) hw hWide hW5k = (p12 ++ s13) ++ T13 := by rw [e14]; exact Array.append_assoc
  have e12 : realOwnerCode (hi := hi) hw hWide hW5k = (p11 ++ s12) ++ T12 := by rw [e13]; exact Array.append_assoc
  have e11 : realOwnerCode (hi := hi) hw hWide hW5k = (p10 ++ s11) ++ T11 := by rw [e12]; exact Array.append_assoc
  have e10 : realOwnerCode (hi := hi) hw hWide hW5k = (p9 ++ s10) ++ T10 := by rw [e11]; exact Array.append_assoc
  have e9 : realOwnerCode (hi := hi) hw hWide hW5k = (p8 ++ s9) ++ T9 := by rw [e10]; exact Array.append_assoc
  have e8 : realOwnerCode (hi := hi) hw hWide hW5k = (p7 ++ s8) ++ T8 := by rw [e9]; exact Array.append_assoc
  have e7 : realOwnerCode (hi := hi) hw hWide hW5k = (p6 ++ s7) ++ T7 := by rw [e8]; exact Array.append_assoc
  have e6 : realOwnerCode (hi := hi) hw hWide hW5k = (p5 ++ s6) ++ T6 := by rw [e7]; exact Array.append_assoc
  have e5 : realOwnerCode (hi := hi) hw hWide hW5k = (p4 ++ s5) ++ T5 := by rw [e6]; exact Array.append_assoc
  have e4 : realOwnerCode (hi := hi) hw hWide hW5k = (p3 ++ s4) ++ T4 := by rw [e5]; exact Array.append_assoc
  have e3 : realOwnerCode (hi := hi) hw hWide hW5k = (p2 ++ s3) ++ T3 := by rw [e4]; exact Array.append_assoc
  have e2 : realOwnerCode (hi := hi) hw hWide hW5k = (p1 ++ s2) ++ T2 := by rw [e3]; exact Array.append_assoc
  have e1 : realOwnerCode (hi := hi) hw hWide hW5k = (p0 ++ s1) ++ T1 := by rw [e2]; exact Array.append_assoc
  have e0 : realOwnerCode (hi := hi) hw hWide hW5k = ((#[] ++ s0) ++ T0) := by
    rw [e1]; simp only [p0, Array.empty_append]; exact Array.append_assoc
  have _ := z26
  have hSz : (realOwnerCode (hi := hi) hw hWide hW5k).size = offHalt bits hWide + 1 :=
    realOwnerCode_size_eq_offHalt hw hWide hW5k
  have hHalt := realOwnerCode_halt_at (hi := hi) hw hWide hW5k
  rw [hSz, Nat.add_sub_cancel] at hHalt
  refine
    { code_size := hSz
      halt_end := hHalt
      pInit := placedBlock_split e0 (by rfl)
      pIterCheck := placedBlock_split e1 z0
      pPrep := placedBlock_split e2 z1
      pLargeCheck := placedBlock_split e3 z2
      pSetupPre := placedBlock_split e4 z3
      pCopySrc := placedBlock_split e5 z4
      pPrepHead := placedBlock_split e6 z5
      pCopyHead := placedBlock_split e7 z6
      pPrepTail := placedBlock_split e8 z7
      pCopyTail := placedBlock_split e9 z8
      pPrepRawSrc := placedBlock_split e10 z9
      pCopyRawSrc := placedBlock_split e11 z10
      pPrepRawHead := placedBlock_split e12 z11
      pCopyRawHead := placedBlock_split e13 z12
      pFinPre := placedBlock_split e14 z13
      vPre := vmPlaced_split e15 z14
      pSetupLookup := placedBlock_split e16 z15
      vBuild := vmPlaced_split e17 z16
      pSetupRetain := placedBlock_split e18 z17
      vRetain := vmPlaced_split e19 z18
      pPrepDesc := placedBlock_split e20 z19
      pCopyDesc := placedBlock_split e21 z20
      pPrepPay := placedBlock_split e22 z21
      pCopyPay := placedBlock_split e23 z22
      pDirUpd := placedBlock_split e24 z23
      pNextIter := placedBlock_split e25 z24
      pEpi := placedBlock_split e26 z25 }

private theorem steps_opsBlock {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {off exitPC : Nat} {ops : List (Op bits)}
    (hPlaced : PlacedBlock code (subBlock off exitPC (opsPhaseCode ops)) off)
    (hFit : off + (ops.length + 1) ≤ code.size)
    (hExit : exitPC < code.size)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = off)
    (hFits : Fits workCap ops (image s)) :
    ∃ t, Steps code input (ops.length + 1) s t ∧ t.pc = exitPC ∧ t.data.size = s.data.size ∧
      image t = eval ops (image s) := by
  let s0 : State (layout16 bits inputCap workCap hi hw) := { s with pc := 0 }
  have hs0Img : image s0 = image s := rfl
  obtain ⟨t, hRun, hImg⟩ := run_ops input s0 ops (by simpa [hs0Img] using hFits)
  have hSubSteps := run_subBlock (opsPhaseCode (hi := hi) (hw := hw) ops) code input off exitPC
    hPlaced (by rw [opsPhaseCode_size]; exact hFit) hExit hRun
  have hS : ({ Phase.initial s0 with pc := off + (Phase.initial s0).pc } :
      State (layout16 bits inputCap workCap hi hw)) = s := by
    cases s; dsimp at hpc; subst hpc; rfl
  change Steps code input (ops.length + 1)
    { Phase.initial s0 with pc := off + (Phase.initial s0).pc } { t with pc := exitPC } at hSubSteps
  rw [hS] at hSubSteps
  have hPreserve := RamProgram.run_preserves_lengths hRun
  refine ⟨{ t with pc := exitPC }, hSubSteps, rfl, ?_, hImg⟩
  simpa [s0, Phase.initial] using hPreserve.1

private theorem steps_copyBlock {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {off exitPC : Nat}
    (hPlaced : PlacedBlock code (subBlock off exitPC (copyRangeCode rM rRoot r5)) off)
    (hFit : off + 9 ≤ code.size)
    (hExit : exitPC < code.size)
    {srcBase dstBase len : Nat}
    (hSrcFit : srcBase + len ≤ workCap)
    (hDstFit : dstBase + len ≤ workCap)
    (hDisj : srcBase + len ≤ dstBase ∨ dstBase + len ≤ srcBase)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = off)
    (hZero : (reg s rZero).val = 0)
    (hOne : (reg s rOne).val = 1)
    (hSrc : (reg s rM).val = srcBase)
    (hDst : (reg s rRoot).val = dstBase)
    (hLen : (reg s r5).val = len) :
    ∃ t, Steps code input (7 * len + 3) s t ∧ t.pc = exitPC ∧ t.data.size = workCap ∧
      (∀ r : Fin 16, r ≠ r13 → r ≠ r14 → r ≠ r15 → reg t r = reg s r) ∧
      (∀ j, j < len → t.data[dstBase + j]? = s.data[srcBase + j]?) ∧
      (∀ addr, addr < dstBase ∨ dstBase + len ≤ addr → t.data[addr]? = s.data[addr]?) := by
  let s0 : State (layout16 bits inputCap workCap hi hw) := { s with pc := 0 }
  have hDistinct :
      rM ≠ r13 ∧ rM ≠ r14 ∧ rM ≠ r15 ∧
      rRoot ≠ r13 ∧ rRoot ≠ r14 ∧ rRoot ≠ r15 ∧
      r5 ≠ r13 ∧ r5 ≠ r14 ∧ r5 ≠ r15 ∧
      rZero ≠ r13 ∧ rZero ≠ r14 ∧ rZero ≠ r15 ∧
      rOne ≠ r13 ∧ rOne ≠ r14 ∧ rOne ≠ r15 := by decide
  obtain ⟨t, hRun, _, hSz, hRegs, hCopy, hFrame⟩ :=
    RamV14GlobalPack.run_copyRange input hDistinct hSrcFit hDstFit hDisj s0 hZero hOne hSrc hDst hLen
  have hSubSteps := run_subBlock (copyRangeCode (hi := hi) (hw := hw) rM rRoot r5) code input off exitPC
    hPlaced (by rw [copyRangeCode_size]; exact hFit) hExit hRun
  have hS : ({ Phase.initial s0 with pc := off + (Phase.initial s0).pc } :
      State (layout16 bits inputCap workCap hi hw)) = s := by
    cases s; dsimp at hpc; subst hpc; rfl
  change Steps code input (7 * len + 3)
    { Phase.initial s0 with pc := off + (Phase.initial s0).pc } { t with pc := exitPC } at hSubSteps
  rw [hS] at hSubSteps
  exact ⟨{ t with pc := exitPC }, hSubSteps, rfl, hSz, hRegs, hCopy, hFrame⟩

private theorem step_iterCheck_lt {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits)
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {prepPC epiPC scratchBase d Q : Nat}
    (hPlaced : PlacedBlock code (iterCheckBlock hWide prepPC epiPC) (offIter bits hWide))
    (hBound : offIter bits hWide + 7 ≤ code.size)
    (hPrep : prepPC < code.size)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = offIter bits hWide)
    (hZero : (reg s rZero).val = 0)
    (hOne : (reg s rOne).val = 1)
    (hScr : (reg s rN).val = scratchBase)
    (hD : (s.data[scratchBase + scD]?).map Fin.val = some d)
    (hQ : (s.data[scratchBase + scQ]?).map Fin.val = some Q)
    (hScrFits : scratchBase + scD < 2 ^ bits)
    (hLt : d < Q) :
    ∃ t, Steps code input 7 s t ∧ t.pc = prepPC ∧ t.data = s.data ∧
      (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧ (reg t rN).val = scratchBase := by
  have hAt : ∀ j (hj : j < 7), code[offIter bits hWide + j]? =
      some ((iterCheckBlock (hi := hi) (hw := hw) hWide prepPC epiPC)[j]'hj) :=
    fun j hj => hPlaced j hj
  obtain ⟨s1, hs1, pc1, r1_13, k1, d1⟩ :=
    RamV14GlobalPack.step16_imm code input hpc (hAt 0 (by decide)) (by omega)
  have kr1_0 : reg s1 rZero = reg s rZero := k1 rZero (by decide)
  have kr1_1 : reg s1 rOne = reg s rOne := k1 rOne (by decide)
  have kr1_N : reg s1 rN = reg s rN := k1 rN (by decide)
  obtain ⟨s2, hs2, pc2, r2_13, k2, d2⟩ :=
    step16_add code input pc1 (hAt 1 (by decide)) (by omega)
  have kr2_0 : reg s2 rZero = reg s rZero := by rw [k2 rZero (by decide), kr1_0]
  have kr2_1 : reg s2 rOne = reg s rOne := by rw [k2 rOne (by decide), kr1_1]
  have kr2_N : reg s2 rN = reg s rN := by rw [k2 rN (by decide), kr1_N]
  have hD2 : (s2.data[scratchBase + scD]?).map Fin.val = some d := by rw [d2, d1]; exact hD
  obtain ⟨wd, hwd, hwdV⟩ := Option.map_eq_some_iff.mp hD2
  have hr2_13' : (reg s2 r13).val = scratchBase + scD := by
    rw [r2_13]; change ((reg s1 rN).val + (reg s1 r13).val) % 2 ^ bits = scratchBase + scD
    rw [kr1_N, hScr, r1_13, Fin.val_mk, Nat.mod_eq_of_lt (by unfold scD scQ at *; omega)]
  obtain ⟨s3, hs3, pc3, r3_M, k3, d3⟩ :=
    step16_loadData code input pc2 (hAt 2 (by decide)) (by rw [hr2_13']; exact hwd) (by omega)
  have kr3_0 : reg s3 rZero = reg s rZero := by rw [k3 rZero (by decide), kr2_0]
  have kr3_1 : reg s3 rOne = reg s rOne := by rw [k3 rOne (by decide), kr2_1]
  have kr3_N : reg s3 rN = reg s rN := by rw [k3 rN (by decide), kr2_N]
  obtain ⟨s4, hs4, pc4, r4_14, k4, d4⟩ :=
    RamV14GlobalPack.step16_imm code input pc3 (hAt 3 (by decide)) (by omega)
  have kr4_0 : reg s4 rZero = reg s rZero := by rw [k4 rZero (by decide), kr3_0]
  have kr4_1 : reg s4 rOne = reg s rOne := by rw [k4 rOne (by decide), kr3_1]
  have kr4_N : reg s4 rN = reg s rN := by rw [k4 rN (by decide), kr3_N]
  have kr4_M : reg s4 rM = reg s3 rM := k4 rM (by decide)
  obtain ⟨s5, hs5, pc5, r5_14, k5, d5⟩ :=
    step16_add code input pc4 (hAt 4 (by decide)) (by omega)
  have kr5_0 : reg s5 rZero = reg s rZero := by rw [k5 rZero (by decide), kr4_0]
  have kr5_1 : reg s5 rOne = reg s rOne := by rw [k5 rOne (by decide), kr4_1]
  have kr5_N : reg s5 rN = reg s rN := by rw [k5 rN (by decide), kr4_N]
  have kr5_M : reg s5 rM = reg s3 rM := by rw [k5 rM (by decide), kr4_M]
  have hQ5 : (s5.data[scratchBase + scQ]?).map Fin.val = some Q := by
    rw [d5, d4, d3, d2, d1]; exact hQ
  obtain ⟨wq, hwq, hwqV⟩ := Option.map_eq_some_iff.mp hQ5
  have hr5_14' : (reg s5 r14).val = scratchBase + scQ := by
    rw [r5_14]; change ((reg s4 rN).val + (reg s4 r14).val) % 2 ^ bits = scratchBase + scQ
    rw [kr4_N, hScr, r4_14, Fin.val_mk, Nat.mod_eq_of_lt (by unfold scD scQ at *; omega)]
  obtain ⟨s6, hs6, pc6, r6_Root, k6, d6⟩ :=
    step16_loadData code input pc5 (hAt 5 (by decide)) (by rw [hr5_14']; exact hwq) (by omega)
  have kr6_0 : reg s6 rZero = reg s rZero := by rw [k6 rZero (by decide), kr5_0]
  have kr6_1 : reg s6 rOne = reg s rOne := by rw [k6 rOne (by decide), kr5_1]
  have kr6_N : reg s6 rN = reg s rN := by rw [k6 rN (by decide), kr5_N]
  have kr6_M : reg s6 rM = reg s3 rM := by rw [k6 rM (by decide), kr5_M]
  have hBrCond : (reg s6 rM).val < (reg s6 rRoot).val := by
    rw [kr6_M, r3_M, hwdV, r6_Root, hwqV]; exact hLt
  have hs7 := step16_branchLt_true code input pc6 (hAt 6 (by decide)) hPrep hBrCond
  refine ⟨_, Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
    (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.zero _))))))),
    rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [d6, d5, d4, d3, d2, d1]
  · change (reg s6 rZero).val = 0; rw [kr6_0, hZero]
  · change (reg s6 rOne).val = 1; rw [kr6_1, hOne]
  · change (reg s6 rN).val = scratchBase; rw [kr6_N, hScr]

private theorem step_iterCheck_ge {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits)
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {prepPC epiPC scratchBase d Q : Nat}
    (hPlaced : PlacedBlock code (iterCheckBlock hWide prepPC epiPC) (offIter bits hWide))
    (hBound : offIter bits hWide + 7 ≤ code.size)
    (hEpi : epiPC < code.size)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = offIter bits hWide)
    (hZero : (reg s rZero).val = 0)
    (hOne : (reg s rOne).val = 1)
    (hScr : (reg s rN).val = scratchBase)
    (hD : (s.data[scratchBase + scD]?).map Fin.val = some d)
    (hQ : (s.data[scratchBase + scQ]?).map Fin.val = some Q)
    (hScrFits : scratchBase + scD < 2 ^ bits)
    (hGe : Q ≤ d) :
    ∃ t, Steps code input 7 s t ∧ t.pc = epiPC ∧ t.data = s.data ∧
      (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧ (reg t rN).val = scratchBase := by
  have hAt : ∀ j (hj : j < 7), code[offIter bits hWide + j]? =
      some ((iterCheckBlock (hi := hi) (hw := hw) hWide prepPC epiPC)[j]'hj) :=
    fun j hj => hPlaced j hj
  obtain ⟨s1, hs1, pc1, r1_13, k1, d1⟩ :=
    RamV14GlobalPack.step16_imm code input hpc (hAt 0 (by decide)) (by omega)
  have kr1_0 := k1 rZero (by decide)
  have kr1_1 := k1 rOne (by decide)
  have kr1_N := k1 rN (by decide)
  obtain ⟨s2, hs2, pc2, r2_13, k2, d2⟩ :=
    step16_add code input pc1 (hAt 1 (by decide)) (by omega)
  have kr2_0 : reg s2 rZero = reg s rZero := by rw [k2 rZero (by decide), kr1_0]
  have kr2_1 : reg s2 rOne = reg s rOne := by rw [k2 rOne (by decide), kr1_1]
  have kr2_N : reg s2 rN = reg s rN := by rw [k2 rN (by decide), kr1_N]
  have hD2 : (s2.data[scratchBase + scD]?).map Fin.val = some d := by rw [d2, d1]; exact hD
  obtain ⟨wd, hwd, hwdV⟩ := Option.map_eq_some_iff.mp hD2
  have hr2_13' : (reg s2 r13).val = scratchBase + scD := by
    rw [r2_13]; change ((reg s1 rN).val + (reg s1 r13).val) % 2 ^ bits = scratchBase + scD
    rw [kr1_N, hScr, r1_13, Fin.val_mk, Nat.mod_eq_of_lt (by unfold scD scQ at *; omega)]
  obtain ⟨s3, hs3, pc3, r3_M, k3, d3⟩ :=
    step16_loadData code input pc2 (hAt 2 (by decide)) (by rw [hr2_13']; exact hwd) (by omega)
  have kr3_0 : reg s3 rZero = reg s rZero := by rw [k3 rZero (by decide), kr2_0]
  have kr3_1 : reg s3 rOne = reg s rOne := by rw [k3 rOne (by decide), kr2_1]
  have kr3_N : reg s3 rN = reg s rN := by rw [k3 rN (by decide), kr2_N]
  obtain ⟨s4, hs4, pc4, r4_14, k4, d4⟩ :=
    RamV14GlobalPack.step16_imm code input pc3 (hAt 3 (by decide)) (by omega)
  have kr4_0 : reg s4 rZero = reg s rZero := by rw [k4 rZero (by decide), kr3_0]
  have kr4_1 : reg s4 rOne = reg s rOne := by rw [k4 rOne (by decide), kr3_1]
  have kr4_N : reg s4 rN = reg s rN := by rw [k4 rN (by decide), kr3_N]
  have kr4_M : reg s4 rM = reg s3 rM := k4 rM (by decide)
  obtain ⟨s5, hs5, pc5, r5_14, k5, d5⟩ :=
    step16_add code input pc4 (hAt 4 (by decide)) (by omega)
  have kr5_0 : reg s5 rZero = reg s rZero := by rw [k5 rZero (by decide), kr4_0]
  have kr5_1 : reg s5 rOne = reg s rOne := by rw [k5 rOne (by decide), kr4_1]
  have kr5_N : reg s5 rN = reg s rN := by rw [k5 rN (by decide), kr4_N]
  have kr5_M : reg s5 rM = reg s3 rM := by rw [k5 rM (by decide), kr4_M]
  have hQ5 : (s5.data[scratchBase + scQ]?).map Fin.val = some Q := by
    rw [d5, d4, d3, d2, d1]; exact hQ
  obtain ⟨wq, hwq, hwqV⟩ := Option.map_eq_some_iff.mp hQ5
  have hr5_14' : (reg s5 r14).val = scratchBase + scQ := by
    rw [r5_14]; change ((reg s4 rN).val + (reg s4 r14).val) % 2 ^ bits = scratchBase + scQ
    rw [kr4_N, hScr, r4_14, Fin.val_mk, Nat.mod_eq_of_lt (by unfold scD scQ at *; omega)]
  obtain ⟨s6, hs6, pc6, r6_Root, k6, d6⟩ :=
    step16_loadData code input pc5 (hAt 5 (by decide)) (by rw [hr5_14']; exact hwq) (by omega)
  have kr6_0 : reg s6 rZero = reg s rZero := by rw [k6 rZero (by decide), kr5_0]
  have kr6_1 : reg s6 rOne = reg s rOne := by rw [k6 rOne (by decide), kr5_1]
  have kr6_N : reg s6 rN = reg s rN := by rw [k6 rN (by decide), kr5_N]
  have kr6_M : reg s6 rM = reg s3 rM := by rw [k6 rM (by decide), kr5_M]
  have hBrCond : (reg s6 rRoot).val ≤ (reg s6 rM).val := by
    rw [kr6_M, r3_M, hwdV, r6_Root, hwqV]; exact hGe
  have hs7 := step16_branchLt_false code input pc6 (hAt 6 (by decide)) hEpi hBrCond
  refine ⟨_, Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
    (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.zero _))))))),
    rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [d6, d5, d4, d3, d2, d1]
  · change (reg s6 rZero).val = 0; rw [kr6_0, hZero]
  · change (reg s6 rOne).val = 1; rw [kr6_1, hOne]
  · change (reg s6 rN).val = scratchBase; rw [kr6_N, hScr]

private theorem step_largeCheck_lt {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits)
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {nextIterPC bodyPC scratchBase nD : Nat}
    (hPlaced : PlacedBlock code (largeCheckBlock hWide nextIterPC bodyPC) (offLarge bits hWide))
    (hBound : offLarge bits hWide + 5 ≤ code.size)
    (hNext : nextIterPC < code.size)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = offLarge bits hWide)
    (hZero : (reg s rZero).val = 0)
    (hOne : (reg s rOne).val = 1)
    (hScr : (reg s rN).val = scratchBase)
    (hND : (s.data[scratchBase + scND]?).map Fin.val = some nD)
    (hScrFits : scratchBase + scND < 2 ^ bits)
    (hLt : nD < 3) :
    ∃ t, Steps code input 5 s t ∧ t.pc = nextIterPC ∧ t.data = s.data ∧
      (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧ (reg t rN).val = scratchBase := by
  have hAt : ∀ j (hj : j < 5), code[offLarge bits hWide + j]? =
      some ((largeCheckBlock (hi := hi) (hw := hw) hWide nextIterPC bodyPC)[j]'hj) :=
    fun j hj => hPlaced j hj
  obtain ⟨s1, hs1, pc1, r1_13, k1, d1⟩ :=
    RamV14GlobalPack.step16_imm code input hpc (hAt 0 (by decide)) (by omega)
  have kr1_0 := k1 rZero (by decide)
  have kr1_1 := k1 rOne (by decide)
  have kr1_N := k1 rN (by decide)
  obtain ⟨s2, hs2, pc2, r2_13, k2, d2⟩ :=
    step16_add code input pc1 (hAt 1 (by decide)) (by omega)
  have kr2_0 : reg s2 rZero = reg s rZero := by rw [k2 rZero (by decide), kr1_0]
  have kr2_1 : reg s2 rOne = reg s rOne := by rw [k2 rOne (by decide), kr1_1]
  have kr2_N : reg s2 rN = reg s rN := by rw [k2 rN (by decide), kr1_N]
  have hND2 : (s2.data[scratchBase + scND]?).map Fin.val = some nD := by rw [d2, d1]; exact hND
  obtain ⟨wnd, hwnd, hwndV⟩ := Option.map_eq_some_iff.mp hND2
  have hr2_13' : (reg s2 r13).val = scratchBase + scND := by
    rw [r2_13]; change ((reg s1 rN).val + (reg s1 r13).val) % 2 ^ bits = scratchBase + scND
    rw [kr1_N, hScr, r1_13, Fin.val_mk, Nat.mod_eq_of_lt hScrFits]
  obtain ⟨s3, hs3, pc3, r3_M, k3, d3⟩ :=
    step16_loadData code input pc2 (hAt 2 (by decide)) (by rw [hr2_13']; exact hwnd) (by omega)
  have kr3_0 : reg s3 rZero = reg s rZero := by rw [k3 rZero (by decide), kr2_0]
  have kr3_1 : reg s3 rOne = reg s rOne := by rw [k3 rOne (by decide), kr2_1]
  have kr3_N : reg s3 rN = reg s rN := by rw [k3 rN (by decide), kr2_N]
  obtain ⟨s4, hs4, pc4, r4_Root, k4, d4⟩ :=
    RamV14GlobalPack.step16_imm code input pc3 (hAt 3 (by decide)) (by omega)
  have kr4_0 : reg s4 rZero = reg s rZero := by rw [k4 rZero (by decide), kr3_0]
  have kr4_1 : reg s4 rOne = reg s rOne := by rw [k4 rOne (by decide), kr3_1]
  have kr4_N : reg s4 rN = reg s rN := by rw [k4 rN (by decide), kr3_N]
  have kr4_M : reg s4 rM = reg s3 rM := k4 rM (by decide)
  have hBrCond : (reg s4 rM).val < (reg s4 rRoot).val := by
    rw [kr4_M, r3_M, hwndV, r4_Root, Fin.val_mk]; exact hLt
  have hs5 := step16_branchLt_true code input pc4 (hAt 4 (by decide)) hNext hBrCond
  refine ⟨_, Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.zero _))))),
    rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [d4, d3, d2, d1]
  · change (reg s4 rZero).val = 0; rw [kr4_0, hZero]
  · change (reg s4 rOne).val = 1; rw [kr4_1, hOne]
  · change (reg s4 rN).val = scratchBase; rw [kr4_N, hScr]

private theorem step_largeCheck_ge {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWide : 5969 < 2 ^ bits)
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {nextIterPC bodyPC scratchBase nD : Nat}
    (hPlaced : PlacedBlock code (largeCheckBlock hWide nextIterPC bodyPC) (offLarge bits hWide))
    (hBound : offLarge bits hWide + 5 ≤ code.size)
    (hBody : bodyPC < code.size)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = offLarge bits hWide)
    (hZero : (reg s rZero).val = 0)
    (hOne : (reg s rOne).val = 1)
    (hScr : (reg s rN).val = scratchBase)
    (hND : (s.data[scratchBase + scND]?).map Fin.val = some nD)
    (hScrFits : scratchBase + scND < 2 ^ bits)
    (hGe : 3 ≤ nD) :
    ∃ t, Steps code input 5 s t ∧ t.pc = bodyPC ∧ t.data = s.data ∧
      (reg t rZero).val = 0 ∧ (reg t rOne).val = 1 ∧ (reg t rN).val = scratchBase := by
  have hAt : ∀ j (hj : j < 5), code[offLarge bits hWide + j]? =
      some ((largeCheckBlock (hi := hi) (hw := hw) hWide nextIterPC bodyPC)[j]'hj) :=
    fun j hj => hPlaced j hj
  obtain ⟨s1, hs1, pc1, r1_13, k1, d1⟩ :=
    RamV14GlobalPack.step16_imm code input hpc (hAt 0 (by decide)) (by omega)
  have kr1_0 := k1 rZero (by decide)
  have kr1_1 := k1 rOne (by decide)
  have kr1_N := k1 rN (by decide)
  obtain ⟨s2, hs2, pc2, r2_13, k2, d2⟩ :=
    step16_add code input pc1 (hAt 1 (by decide)) (by omega)
  have kr2_0 : reg s2 rZero = reg s rZero := by rw [k2 rZero (by decide), kr1_0]
  have kr2_1 : reg s2 rOne = reg s rOne := by rw [k2 rOne (by decide), kr1_1]
  have kr2_N : reg s2 rN = reg s rN := by rw [k2 rN (by decide), kr1_N]
  have hND2 : (s2.data[scratchBase + scND]?).map Fin.val = some nD := by rw [d2, d1]; exact hND
  obtain ⟨wnd, hwnd, hwndV⟩ := Option.map_eq_some_iff.mp hND2
  have hr2_13' : (reg s2 r13).val = scratchBase + scND := by
    rw [r2_13]; change ((reg s1 rN).val + (reg s1 r13).val) % 2 ^ bits = scratchBase + scND
    rw [kr1_N, hScr, r1_13, Fin.val_mk, Nat.mod_eq_of_lt hScrFits]
  obtain ⟨s3, hs3, pc3, r3_M, k3, d3⟩ :=
    step16_loadData code input pc2 (hAt 2 (by decide)) (by rw [hr2_13']; exact hwnd) (by omega)
  have kr3_0 : reg s3 rZero = reg s rZero := by rw [k3 rZero (by decide), kr2_0]
  have kr3_1 : reg s3 rOne = reg s rOne := by rw [k3 rOne (by decide), kr2_1]
  have kr3_N : reg s3 rN = reg s rN := by rw [k3 rN (by decide), kr2_N]
  obtain ⟨s4, hs4, pc4, r4_Root, k4, d4⟩ :=
    RamV14GlobalPack.step16_imm code input pc3 (hAt 3 (by decide)) (by omega)
  have kr4_0 : reg s4 rZero = reg s rZero := by rw [k4 rZero (by decide), kr3_0]
  have kr4_1 : reg s4 rOne = reg s rOne := by rw [k4 rOne (by decide), kr3_1]
  have kr4_N : reg s4 rN = reg s rN := by rw [k4 rN (by decide), kr3_N]
  have kr4_M : reg s4 rM = reg s3 rM := k4 rM (by decide)
  have hBrCond : (reg s4 rRoot).val ≤ (reg s4 rM).val := by
    rw [kr4_M, r3_M, hwndV, r4_Root, Fin.val_mk]; exact hGe
  have hs5 := step16_branchLt_false code input pc4 (hAt 4 (by decide)) hBody hBrCond
  refine ⟨_, Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.zero _))))),
    rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [d4, d3, d2, d1]
  · change (reg s4 rZero).val = 0; rw [kr4_0, hZero]
  · change (reg s4 rOne).val = 1; rw [kr4_1, hOne]
  · change (reg s4 rN).val = scratchBase; rw [kr4_N, hScr]

private theorem eval_append {bits : Nat} (xs ys : List (Op bits)) (I : Image) :
    eval (xs ++ ys) I = eval ys (eval xs I) := by
  simp [eval, List.foldl_append]

private theorem fits_append {bits workCap : Nat} (xs ys : List (Op bits)) (I : Image) :
    Fits workCap (xs ++ ys) I ↔ Fits workCap xs I ∧ Fits workCap ys (eval xs I) := by
  induction xs generalizing I with
  | nil => simp [Fits, eval]
  | cons x rest ih => simp [Fits, eval, ih, and_assoc]

private theorem image_setReg_reg_same (I : Image) (d : Fin 15) (v : Nat) :
    (I.setReg d v).reg d = v := by
  simp [Image.setReg]

private theorem image_setReg_reg_ne (I : Image) (d r : Fin 15) (v : Nat) (hne : r ≠ d) :
    (I.setReg d v).reg r = I.reg r := by
  simp [Image.setReg, hne]

private theorem image_setReg_cell (I : Image) (d : Fin 15) (v : Nat) :
    (I.setReg d v).cell = I.cell := rfl

private theorem image_setCell_reg (I : Image) (a v : Nat) :
    (I.setCell a v).reg = I.reg := rfl

private theorem image_setCell_cell_same (I : Image) (a v : Nat) :
    (I.setCell a v).cell a = some v := by
  simp [Image.setCell]

private theorem image_setCell_cell_ne (I : Image) (a b v : Nat) (hne : b ≠ a) :
    (I.setCell a v).cell b = I.cell b := by
  simp [Image.setCell, hne]

private theorem mulConstOpsAux_spec {bits workCap : Nat} (k : Nat) (dst src : Fin 15)
    (hne : dst ≠ src) (c : Nat) (hc : c < 2 ^ k) (I : Image) (hFit : I.reg src * c < 2 ^ bits) :
    Fits workCap (mulConstOpsAux (bits := bits) k dst src c) I ∧
    (eval (mulConstOpsAux (bits := bits) k dst src c) I).reg dst = I.reg src * c ∧
    (∀ r : Fin 15, r ≠ dst → (eval (mulConstOpsAux (bits := bits) k dst src c) I).reg r = I.reg r) ∧
    (eval (mulConstOpsAux (bits := bits) k dst src c) I).cell = I.cell := by
  induction k generalizing c I with
  | zero =>
      have hc0 : c = 0 := by simp at hc; omega
      subst hc0
      simp only [mulConstOpsAux, Fits, Op.fits, eval, List.foldl_cons, List.foldl_nil, Op.eval]
      refine ⟨⟨Nat.le_refl _, trivial⟩, ?_, ?_, rfl⟩
      · rw [image_setReg_reg_same]; omega
      · intro r hr; exact image_setReg_reg_ne I dst r _ hr
  | succ k ih =>
      by_cases hc0 : c = 0
      · subst hc0
        simp only [mulConstOpsAux, ↓reduceIte, Fits, Op.fits, eval, List.foldl_cons, List.foldl_nil, Op.eval]
        refine ⟨⟨Nat.le_refl _, trivial⟩, ?_, ?_, rfl⟩
        · rw [image_setReg_reg_same]; omega
        · intro r hr; exact image_setReg_reg_ne I dst r _ hr
      · by_cases hc1 : c = 1
        · subst hc1
          simp only [mulConstOpsAux, hc0, ↓reduceIte, Fits, Op.fits, eval, List.foldl_cons, List.foldl_nil, Op.eval]
          refine ⟨⟨trivial, trivial⟩, ?_, ?_, rfl⟩
          · rw [image_setReg_reg_same]; omega
          · intro r hr; exact image_setReg_reg_ne I dst r _ hr
        · have hcDiv : c / 2 < 2 ^ k := by
            rw [Nat.pow_succ] at hc; omega
          have hFitHalf : I.reg src * (c / 2) < 2 ^ bits :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.div_le_self c 2)) hFit
          obtain ⟨hFH, hDH, hRH, hCH⟩ := ih (c / 2) hcDiv I hFitHalf
          have hSrcEq : (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg src = I.reg src :=
            hRH src hne.symm
          have h2le : I.reg src * (c / 2) + I.reg src * (c / 2) ≤ I.reg src * c := by
            have : c / 2 + c / 2 ≤ c := by omega
            calc I.reg src * (c / 2) + I.reg src * (c / 2)
                = I.reg src * (c / 2 + c / 2) := by rw [Nat.mul_add]
              _ ≤ I.reg src * c := Nat.mul_le_mul_left _ this
          by_cases hEven : c % 2 = 0
          · have hMulEq : I.reg src * (c / 2) + I.reg src * (c / 2) = I.reg src * c := by
              have : c / 2 + c / 2 = c := by omega
              rw [← Nat.mul_add, this]
            have hmEq : mulConstOpsAux (bits := bits) (k + 1) dst src c =
                mulConstOpsAux (bits := bits) k dst src (c / 2) ++ [.add dst dst dst] := by
              simp [mulConstOpsAux, hc0, hc1, hEven]
            rw [hmEq, fits_append, eval_append]
            refine ⟨⟨hFH, ?_⟩, ?_, ?_, ?_⟩
            · simp only [Fits, Op.fits, hDH]; exact ⟨Nat.lt_of_le_of_lt h2le hFit, trivial⟩
            · have hEval : eval ([Op.add dst dst dst] : List (Op bits))
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I) =
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).setReg dst
                    ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst +
                      (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst) := rfl
              rw [hEval, image_setReg_reg_same, hDH, hMulEq]
            · intro r hr
              have hEval : eval ([Op.add dst dst dst] : List (Op bits))
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I) =
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).setReg dst
                    ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst +
                      (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst) := rfl
              rw [hEval, image_setReg_reg_ne _ dst r _ hr]; exact hRH r hr
            · have hEval : eval ([Op.add dst dst dst] : List (Op bits))
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I) =
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).setReg dst
                    ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst +
                      (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst) := rfl
              rw [hEval, image_setReg_cell, hCH]
          · have hMulEq : I.reg src * (c / 2) + I.reg src * (c / 2) + I.reg src = I.reg src * c := by
              have : c / 2 + c / 2 + 1 = c := by omega
              calc I.reg src * (c / 2) + I.reg src * (c / 2) + I.reg src
                  = I.reg src * (c / 2 + c / 2) + I.reg src := by rw [Nat.mul_add]
                _ = I.reg src * (c / 2 + c / 2 + 1) := by rw [Nat.mul_succ]
                _ = I.reg src * c := by rw [this]
            have hmEq : mulConstOpsAux (bits := bits) (k + 1) dst src c =
                mulConstOpsAux (bits := bits) k dst src (c / 2) ++ [.add dst dst dst, .add dst dst src] := by
              simp [mulConstOpsAux, hc0, hc1, hEven]
            rw [hmEq, fits_append, eval_append]
            refine ⟨⟨hFH, ?_⟩, ?_, ?_, ?_⟩
            · simp only [Fits, Op.fits, Op.eval, hDH]
              refine ⟨Nat.lt_of_le_of_lt h2le hFit, ?_, trivial⟩
              rw [image_setReg_reg_same, image_setReg_reg_ne _ dst src _ hne.symm, hSrcEq, hMulEq]
              exact hFit
            · have hEval : eval ([Op.add dst dst dst, Op.add dst dst src] : List (Op bits))
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I) =
                  ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).setReg dst
                    ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst +
                      (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst)).setReg dst
                    (((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).setReg dst
                      ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst +
                        (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst)).reg dst +
                      ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).setReg dst
                        ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst +
                          (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst)).reg src) := rfl
              rw [hEval, image_setReg_reg_same, image_setReg_reg_same,
                image_setReg_reg_ne _ dst src _ hne.symm, hDH, hSrcEq, hMulEq]
            · intro r hr
              have hEval : eval ([Op.add dst dst dst, Op.add dst dst src] : List (Op bits))
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I) =
                  ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).setReg dst
                    ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst +
                      (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).reg dst)).setReg dst _ := rfl
              rw [hEval, image_setReg_reg_ne _ dst r _ hr, image_setReg_reg_ne _ dst r _ hr]
              exact hRH r hr
            · have hEval : eval ([Op.add dst dst dst, Op.add dst dst src] : List (Op bits))
                  (eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I) =
                  ((eval (mulConstOpsAux (bits := bits) k dst src (c / 2)) I).setReg dst _).setReg dst _ := rfl
              rw [hEval, image_setReg_cell, image_setReg_cell, hCH]

private theorem mulConstOps_spec {bits workCap : Nat} (dst src : Fin 15)
    (hne : dst ≠ src) (c : Nat) (hc : c < 2 ^ 16) (I : Image) (hFit : I.reg src * c < 2 ^ bits) :
    Fits workCap (mulConstOps (bits := bits) dst src c) I ∧
    (eval (mulConstOps (bits := bits) dst src c) I).reg dst = I.reg src * c ∧
    (∀ r : Fin 15, r ≠ dst → (eval (mulConstOps (bits := bits) dst src c) I).reg r = I.reg r) ∧
    (eval (mulConstOps (bits := bits) dst src c) I).cell = I.cell :=
  mulConstOpsAux_spec 16 dst src hne c hc I hFit

private theorem loadOffOps_spec {bits workCap : Nat} (hWide : 5969 < 2 ^ bits)
    (baseReg dst tmp : Fin 15) (hTmpBase : tmp ≠ baseReg)
    (off : Nat) (hoff : off ≤ 5969) (I : Image)
    (hAddrWC : I.reg baseReg + off < workCap)
    (hAddrBits : I.reg baseReg + off < 2 ^ bits)
    {v : Nat} (hCell : I.cell (I.reg baseReg + off) = some v) :
    Fits workCap (loadOffOps hWide baseReg dst tmp off hoff) I ∧
    (eval (loadOffOps hWide baseReg dst tmp off hoff) I).reg dst = v ∧
    (dst ≠ tmp → (eval (loadOffOps hWide baseReg dst tmp off hoff) I).reg tmp = I.reg baseReg + off) ∧
    (∀ r : Fin 15, r ≠ dst → r ≠ tmp → (eval (loadOffOps hWide baseReg dst tmp off hoff) I).reg r = I.reg r) ∧
    (eval (loadOffOps hWide baseReg dst tmp off hoff) I).cell = I.cell := by
  have hb : (I.setReg tmp off).reg baseReg = I.reg baseReg := image_setReg_reg_ne I tmp baseReg _ hTmpBase.symm
  have ht : (I.setReg tmp off).reg tmp = off := image_setReg_reg_same I tmp off
  have hSum : (I.setReg tmp off).reg baseReg + (I.setReg tmp off).reg tmp = I.reg baseReg + off := by
    rw [hb, ht]
  simp only [loadOffOps, Fits, Op.fits, eval, List.foldl_cons, List.foldl_nil, Op.eval]
  refine ⟨⟨trivial, ?_, ?_, trivial⟩, ?_, ?_, ?_, rfl⟩
  · rw [hSum]; exact hAddrBits
  · rw [image_setReg_reg_same, hSum]
    exact ⟨hAddrWC, by simp [image_setReg_cell, hCell]⟩
  · rw [image_setReg_reg_same, image_setReg_cell, image_setReg_cell, image_setReg_reg_same, hSum, hCell]
    rfl
  · intro hne
    rw [image_setReg_reg_ne _ dst tmp _ hne.symm, image_setReg_reg_same, hSum]
  · intro r hrd hrt
    rw [image_setReg_reg_ne _ dst r _ hrd, image_setReg_reg_ne _ tmp r _ hrt,
      image_setReg_reg_ne _ tmp r _ hrt]

private theorem storeOffOps_spec {bits workCap : Nat} (hWide : 5969 < 2 ^ bits)
    (baseReg valReg tmp : Fin 15) (hTmpBase : tmp ≠ baseReg) (hTmpVal : tmp ≠ valReg)
    (off : Nat) (hoff : off ≤ 5969) (I : Image)
    (hAddrWC : I.reg baseReg + off < workCap)
    (hAddrBits : I.reg baseReg + off < 2 ^ bits) :
    Fits workCap (storeOffOps hWide baseReg valReg tmp off hoff) I ∧
    (eval (storeOffOps hWide baseReg valReg tmp off hoff) I).reg tmp = I.reg baseReg + off ∧
    (∀ r : Fin 15, r ≠ tmp → (eval (storeOffOps hWide baseReg valReg tmp off hoff) I).reg r = I.reg r) ∧
    (eval (storeOffOps hWide baseReg valReg tmp off hoff) I).cell (I.reg baseReg + off) = some (I.reg valReg) ∧
    (∀ a : Nat, a ≠ I.reg baseReg + off → (eval (storeOffOps hWide baseReg valReg tmp off hoff) I).cell a = I.cell a) := by
  have hb : (I.setReg tmp off).reg baseReg = I.reg baseReg := image_setReg_reg_ne I tmp baseReg _ hTmpBase.symm
  have ht : (I.setReg tmp off).reg tmp = off := image_setReg_reg_same I tmp off
  have hSum : (I.setReg tmp off).reg baseReg + (I.setReg tmp off).reg tmp = I.reg baseReg + off := by
    rw [hb, ht]
  have hv : ((I.setReg tmp off).setReg tmp (I.reg baseReg + off)).reg valReg = I.reg valReg := by
    rw [image_setReg_reg_ne _ tmp valReg _ hTmpVal.symm, image_setReg_reg_ne _ tmp valReg _ hTmpVal.symm]
  simp only [storeOffOps, Fits, Op.fits, eval, List.foldl_cons, List.foldl_nil, Op.eval]
  have h2 : ((I.setReg tmp off).setReg tmp (I.reg baseReg + off)).reg tmp = I.reg baseReg + off :=
    image_setReg_reg_same _ _ _
  refine ⟨⟨trivial, ?_, ?_, trivial⟩, ?_, ?_, ?_, ?_⟩
  · rw [hSum]; exact hAddrBits
  · rw [image_setReg_reg_same, hSum]; exact hAddrWC
  · rw [image_setCell_reg, image_setReg_reg_same, hSum]
  · intro r hr
    rw [image_setCell_reg, image_setReg_reg_ne _ tmp r _ hr, image_setReg_reg_ne _ tmp r _ hr]
  · simp only [hb, ht]
    rw [h2, hv, image_setCell_cell_same]
  · intro a ha
    simp only [hb, ht]
    rw [h2, image_setCell_cell_ne _ _ a _ ha]; rfl

private theorem zeroRegLoopOps_spec {bits workCap : Nat} (k : Nat) (I : Image)
    (h0 : I.reg 0 = 0) (h1 : I.reg 1 = 1)
    (hWC : I.reg 11 + k ≤ workCap) (hBits : I.reg 11 + k < 2 ^ bits) :
    let ops : List (Op bits) := (List.replicate k ([.store 11 0, .add 11 11 1] : List (Op bits))).flatten
    Fits workCap ops I ∧
    (eval ops I).reg 11 = I.reg 11 + k ∧
    (∀ r : Fin 15, r ≠ 11 → (eval ops I).reg r = I.reg r) ∧
    (∀ j, j < k → (eval ops I).cell (I.reg 11 + j) = some 0) ∧
    (∀ a, a < I.reg 11 ∨ I.reg 11 + k ≤ a → (eval ops I).cell a = I.cell a) := by
  induction k generalizing I with
  | zero =>
      simp only [List.replicate_zero, List.flatten_nil, Fits, eval, List.foldl_nil, Nat.add_zero]
      exact ⟨trivial, trivial, fun _ _ => trivial, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => trivial⟩
  | succ k ih =>
      have hStep : List.replicate (k + 1) ([Op.store (bits := bits) 11 0, Op.add 11 11 1]) =
          [Op.store 11 0, Op.add 11 11 1] :: List.replicate k [Op.store 11 0, Op.add 11 11 1] := rfl
      dsimp only
      rw [hStep, List.flatten_cons, fits_append, eval_append]
      let I1 : Image := eval ([Op.store (bits := bits) 11 0, Op.add 11 11 1]) I
      have hI1_0 : I1.reg 0 = 0 := by
        simp only [I1, eval, List.foldl_cons, List.foldl_nil, Op.eval]
        rw [image_setReg_reg_ne _ 11 0 _ (by decide), image_setCell_reg]; exact h0
      have hI1_1 : I1.reg 1 = 1 := by
        simp only [I1, eval, List.foldl_cons, List.foldl_nil, Op.eval]
        rw [image_setReg_reg_ne _ 11 1 _ (by decide), image_setCell_reg]; exact h1
      have hI1_11 : I1.reg 11 = I.reg 11 + 1 := by
        simp only [I1, eval, List.foldl_cons, List.foldl_nil, Op.eval]
        rw [image_setReg_reg_same, image_setCell_reg, h1]
      obtain ⟨hFRest, h11Rest, hRRest, hCRest, hFrr⟩ := ih I1 hI1_0 hI1_1
        (by rw [hI1_11]; omega) (by rw [hI1_11]; omega)
      refine ⟨⟨?_, hFRest⟩, ?_, ?_, ?_, ?_⟩
      · simp only [Fits, Op.fits, Op.eval]
        refine ⟨by omega, ?_, trivial⟩
        rw [image_setCell_reg, h1]; omega
      · rw [h11Rest, hI1_11]; omega
      · intro r hr
        rw [hRRest r hr]
        simp only [I1, eval, List.foldl_cons, List.foldl_nil, Op.eval]
        rw [image_setReg_reg_ne _ 11 r _ hr, image_setCell_reg]
      · intro j hj
        rcases j with _ | j
        · rw [Nat.add_zero]
          have ha : I.reg 11 < I1.reg 11 := by rw [hI1_11]; omega
          rw [hFrr (I.reg 11) (Or.inl ha)]
          simp only [I1, eval, List.foldl_cons, List.foldl_nil, Op.eval, image_setReg_cell,
            image_setCell_cell_same, h0]
        · have hj' : j < k := Nat.lt_of_succ_lt_succ hj
          have heq : I.reg 11 + (j + 1) = I1.reg 11 + j := by rw [hI1_11]; omega
          rw [heq]; exact hCRest j hj'
      · intro a ha
        have ha1 : a < I1.reg 11 ∨ I1.reg 11 + k ≤ a := by rw [hI1_11]; rcases ha with h | h <;> omega
        rw [hFrr a ha1]
        have hne : a ≠ I.reg 11 := by rcases ha with h | h <;> omega
        simp only [I1, eval, List.foldl_cons, List.foldl_nil, Op.eval, image_setReg_cell,
          image_setCell_cell_ne _ _ a _ hne]

private theorem descriptors_of_copy {bits : Nat} {src dst : Array (Word bits)}
    {sBase dBase : Nat} {rows : List RamOwnerRetention.Span}
    (hDesc : Descriptors src sBase rows)
    (hCopy : ∀ j, j < 2 * rows.length → dst[dBase + j]? = src[sBase + j]?) :
    Descriptors dst dBase rows := by
  induction rows generalizing sBase dBase with
  | nil => simp [Descriptors]
  | cons sp rest ih =>
      simp only [Descriptors] at hDesc ⊢
      have hc0 := hCopy 0 (by simp)
      have hc1 := hCopy 1 (by simp; omega)
      simp only [Nat.add_zero] at hc0
      refine ⟨?_, ?_, ?_⟩
      · simpa [StaticLookup.RamLadder.atCell, hc0] using hDesc.1
      · simpa [StaticLookup.RamLadder.atCell, hc1] using hDesc.2.1
      · exact ih hDesc.2.2 (fun j hj => by
          have := hCopy (j + 2) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this)

private theorem packedAt_of_copy {bits : Nat} {src buf out : Array (Word bits)}
    {bufBase outBase : Nat} {rows : List RamOwnerRetention.Span}
    (hPack : RamOwnerRetention.PackedAt src buf bufBase rows)
    (hCopy : ∀ j, j < RamOwnerRetention.payloadWords rows → out[outBase + j]? = buf[bufBase + j]?) :
    RamOwnerRetention.PackedAt src out outBase rows := by
  induction rows generalizing bufBase outBase with
  | nil => simp [RamOwnerRetention.PackedAt]
  | cons sp rest ih =>
      simp only [RamOwnerRetention.PackedAt] at hPack ⊢
      refine ⟨fun j hj => ?_, ih hPack.2 (fun j hj => ?_)⟩
      · have := hCopy j (by
          simp only [RamOwnerRetention.payloadWords]
          change j < sp.words + RamOwnerRetention.payloadWords rest
          omega)
        rw [this]; exact hPack.1 j hj
      · have := hCopy (sp.words + j) (by
          simp only [RamOwnerRetention.payloadWords]
          change sp.words + j < sp.words + RamOwnerRetention.payloadWords rest
          omega)
        simpa [Nat.add_assoc] using this

private theorem retainedAddress_bounds (a : Nat) (rows : List RamOwnerRetention.Span) (base p : Nat)
    (h : RamOwnerRetention.retainedAddress a rows base = some p) :
    base ≤ p ∧ p < base + RamOwnerRetention.payloadWords rows := by
  induction rows generalizing base with
  | nil => simp [RamOwnerRetention.retainedAddress] at h
  | cons sp rest ih =>
      simp only [RamOwnerRetention.retainedAddress] at h
      by_cases hIn : sp.start ≤ a ∧ a < sp.start + sp.words
      · rw [ite_eq_left hIn] at h
        cases h
        have hpw : RamOwnerRetention.payloadWords (sp :: rest) =
            sp.words + RamOwnerRetention.payloadWords rest := rfl
        rw [hpw]; omega
      · rw [ite_eq_right hIn] at h
        have ⟨hLo, hHi⟩ := ih (base + sp.words) h
        have hpw : RamOwnerRetention.payloadWords (sp :: rest) =
            sp.words + RamOwnerRetention.payloadWords rest := rfl
        rw [hpw]; omega

private theorem retainedAddress_shift (a : Nat) (rows : List RamOwnerRetention.Span) (off base : Nat) :
    RamOwnerRetention.retainedAddress a rows (off + base) =
      (RamOwnerRetention.retainedAddress a rows base).map (off + ·) := by
  induction rows generalizing base with
  | nil => simp [RamOwnerRetention.retainedAddress]
  | cons sp rest ih =>
      simp only [RamOwnerRetention.retainedAddress]
      by_cases hIn : sp.start ≤ a ∧ a < sp.start + sp.words
      · simp [hIn, Nat.add_assoc]
      · simp only [hIn, ↓reduceIte]
        rw [Nat.add_assoc, ih]

private theorem retainedView_of_packedAt {bits : Nat} {src out : Array (Word bits)}
    {base : Nat} {rows : List RamOwnerRetention.Span}
    (hPack : RamOwnerRetention.PackedAt src out base rows) :
    RetainedView src out base rows := by
  intro a physical hAddr
  induction rows generalizing base with
  | nil => simp [RamOwnerRetention.retainedAddress] at hAddr
  | cons sp rest ih =>
      simp only [RamOwnerRetention.retainedAddress] at hAddr
      simp only [RamOwnerRetention.PackedAt] at hPack
      by_cases hIn : sp.start ≤ a ∧ a < sp.start + sp.words
      · rw [ite_eq_left hIn] at hAddr
        cases hAddr
        have hj : a - sp.start < sp.words := by omega
        have heq := hPack.1 (a - sp.start) hj
        rw [Nat.add_sub_cancel' hIn.1] at heq
        exact heq
      · rw [ite_eq_right hIn] at hAddr
        exact ih hPack.2 hAddr

private theorem retainedView_shift {bits : Nat} {src tData Iwords : Array (Word bits)}
    {sb packedV : Nat} {rows : List RamOwnerRetention.Span}
    (hRet : RetainedView src tData (sb + packedV) rows)
    (hCopy : ∀ j, j < RamOwnerRetention.payloadWords rows → Iwords[packedV + j]? = tData[sb + packedV + j]?) :
    RetainedView src Iwords packedV rows := by
  intro a physical hAddr
  have ⟨hLo, hHi⟩ := retainedAddress_bounds a rows packedV physical hAddr
  have hShift : RamOwnerRetention.retainedAddress a rows (sb + packedV) = some (sb + physical) := by
    rw [retainedAddress_shift, hAddr]; rfl
  have ht := hRet a (sb + physical) hShift
  have hc := hCopy (physical - packedV) (by omega)
  rw [Nat.add_sub_cancel' hLo] at hc
  have hEqIdx : sb + packedV + (physical - packedV) = sb + physical := by omega
  rw [hEqIdx] at hc
  exact hc.trans ht

end OwnerExecution

section OwnerLoopBounds

private theorem initOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (initOps (bits := bits) hWide).length ≤ 60 := by
  rw [initOps_len hWide]; decide

private theorem prepOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepOps (bits := bits) hWide).length ≤ 80 := by
  rw [prepOps_len hWide]; decide

private theorem setupPreOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupPreOps (bits := bits) hWide).length ≤ 300 := by
  rw [setupPreOps_len hWide]; decide

private theorem prepHeadCopyOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepHeadCopyOps (bits := bits) hWide).length ≤ 60 := by
  rw [prepHeadCopyOps_len hWide]; decide

private theorem prepTailCopyOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepTailCopyOps (bits := bits) hWide).length ≤ 60 := by
  rw [prepTailCopyOps_len hWide]; decide

private theorem prepRawSrcOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepRawSrcOps (bits := bits) hWide).length ≤ 60 := by
  rw [prepRawSrcOps_len hWide]; decide

private theorem prepRawHeadOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepRawHeadOps (bits := bits) hWide).length ≤ 60 := by
  rw [prepRawHeadOps_len hWide]; decide

private theorem finishPreSetupOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (finishPreSetupOps (bits := bits) hWide).length ≤ 20 := by
  rw [finishPreSetupOps_len hWide]; decide

private theorem setupLookupOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupLookupOps (bits := bits) hWide).length ≤ 80 := by
  rw [setupLookupOps_len hWide]; decide

private theorem setupRetainOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupRetainOps (bits := bits) hWide).length ≤ 180 := by
  rw [setupRetainOps_len hWide]; decide

private theorem prepDescCopyOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepDescCopyOps (bits := bits) hWide).length ≤ 40 := by
  rw [prepDescCopyOps_len hWide]; decide

private theorem prepPayCopyOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepPayCopyOps (bits := bits) hWide).length ≤ 40 := by
  rw [prepPayCopyOps_len hWide]; decide

private theorem dirUpdateOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (dirUpdateOps (bits := bits) hWide).length ≤ 40 := by
  rw [dirUpdateOps_len hWide]; decide

private theorem nextIterOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (nextIterOps (bits := bits) hWide).length ≤ 40 := by
  rw [nextIterOps_len hWide]; decide

private theorem epiOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (epiOps (bits := bits) hWide).length ≤ 40 := by
  rw [epiOps_len hWide]; decide

private theorem one_le_L (n : Nat) : 1 ≤ OracleContract.L n := by
  unfold OracleContract.L; omega

private theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
      by_cases ha : a < 2
      · have ha0 : a.log2 = 0 := by
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> decide
        rw [ha0]; exact Nat.zero_le _
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        have haL : a.log2 = (a / 2).log2 + 1 := by rw [Nat.log2_def, ite_eq_left ha2]
        have hbL : b.log2 = (b / 2).log2 + 1 := by rw [Nat.log2_def, ite_eq_left hb2]
        rw [haL, hbL]
        exact Nat.succ_le_succ (ih (b / 2) (Nat.div_lt_self (by omega) (by decide)) (Nat.div_le_div_right h))

private theorem L_mono {a b : Nat} (h : a ≤ b) : OracleContract.L a ≤ OracleContract.L b := by
  unfold OracleContract.L
  exact Nat.add_le_add_right (log2_mono (Nat.add_le_add_right h 1)) 1

private theorem labelsBase_add_eq (n m : Nat) :
    RamForestProgram.RawBuild.labelsBase n m + n = 25 * n + 7 * m + 13 := by
  simp only [RamForestProgram.RawBuild.labelsBase, RamForestProgram.RawBuild.backSndBase,
    RamForestProgram.RawBuild.backFstBase, RamForestProgram.RawBuild.jumpBase,
    RamForestProgram.RawBuild.dictBase, RamForestProgram.RawBuild.candSndBBase,
    RamForestProgram.RawBuild.candFstBBase, RamForestProgram.RawBuild.candSndABase,
    RamForestProgram.RawBuild.candFstABase, RamForestProgram.RawBuild.predBufBase,
    RamForestProgram.RawBuild.rowEndBase, RamForestProgram.RawBuild.rowStartBase,
    RamForestProgram.RawBuild.ranksBase, RamForestProgram.RawBuild.orderBase,
    RamForestProgram.RawBuild.stampsBase, RamForestProgram.RawBuild.indegBase,
    RamForestProgram.RawBuild.csrArenaWords]
  omega

private def ownerN {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) (i : Nat) : Nat :=
  if h : i < dense.length then 1 + (S.childSlice ⟨i, h⟩).length else 0

private def ownerM {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) (i : Nat) : Nat :=
  if h : i < dense.length then (S.emittedArcs ⟨i, h⟩).length else 0

private def largeVertSum {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) : Nat → Nat
  | 0 => 0
  | d + 1 => largeVertSum S d + (if 3 ≤ ownerN S d then ownerN S d else 0)

private def largeUnitSum {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) : Nat → Nat
  | 0 => 0
  | d + 1 => largeUnitSum S d + (if 3 ≤ ownerN S d then ownerN S d + ownerM S d + 1 else 0)

private theorem ownerN_eq_vertexCount {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {i : Nat} (hi : i < dense.length) :
    ownerN S i = (S.ramQuotient ⟨i, hi⟩).vertexCount := by
  simp only [ownerN, dite_eq_left hi]

private theorem ownerM_eq_arcCount {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {i : Nat} (hi : i < dense.length) :
    ownerM S i = (S.ramQuotient ⟨i, hi⟩).arcCount := by
  simp only [ownerM, dite_eq_left hi]
  exact (ramQuotient_arcCount_eq S ⟨i, hi⟩).symm

private theorem largeVertSum_bound {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {d : Nat} (hd : d ≤ dense.length) :
    2 * largeVertSum S d ≤ 3 * S.childStart d := by
  induction d with
  | zero => simp [largeVertSum]
  | succ d ih =>
      have hd' : d < dense.length := hd
      have hPrev := ih (Nat.le_of_lt hd')
      have hMono := S.childStart_mono d (d + 1) (Nat.le_succ d) hd
      simp only [largeVertSum]
      by_cases hBig : 3 ≤ ownerN S d
      · rw [ite_eq_left hBig]
        have hN : ownerN S d = 1 + (S.childStart (d + 1) - S.childStart d) := by
          simp [ownerN, dite_eq_left hd', StaticTreeSlice.childSlice]
        omega
      · rw [ite_eq_right hBig]; omega

private theorem largeUnitSum_bound {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {d : Nat} (hd : d ≤ dense.length) :
    largeUnitSum S d ≤ 2 * S.childStart d + qStartFn S d := by
  induction d with
  | zero =>
      simp only [largeUnitSum, RamQuotientEmitter.qStartFn_zero]
      omega
  | succ d ih =>
      have hd' : d < dense.length := hd
      have hPrev := ih (Nat.le_of_lt hd')
      have hMono := S.childStart_mono d (d + 1) (Nat.le_succ d) hd
      have hQSucc := RamQuotientEmitter.qStartFn_succ S hd'
      simp only [largeUnitSum]
      by_cases hBig : 3 ≤ ownerN S d
      · rw [ite_eq_left hBig]
        have hN : ownerN S d = 1 + (S.childStart (d + 1) - S.childStart d) := by
          simp [ownerN, dite_eq_left hd', StaticTreeSlice.childSlice]
        have hM : ownerM S d = (S.emittedArcs ⟨d, hd'⟩).length := by
          simp [ownerM, dite_eq_left hd']
        omega
      · rw [ite_eq_right hBig]; omega

private theorem largeSums_at_Q {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {n m : Nat}
    (hQle : dense.length ≤ n) (hArcLe : g.arcCount ≤ m) :
    2 * largeVertSum S dense.length ≤ 3 * n ∧
    largeUnitSum S dense.length ≤ 2 * n + m := by
  have h1 := largeVertSum_bound S (Nat.le_refl dense.length)
  have h2 := largeUnitSum_bound S (Nat.le_refl dense.length)
  have hEnd : S.childStart dense.length = dense.length - 1 := S.childStart_end
  have hArc := RamQuotientEmitter.qStartFn_le_arcCount S dense.length
  omega

private theorem vPreCode_halt_at {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (vPreCode hw hWide hW5k)[(vPreCode hw hWide hW5k).size - 1]? = some .halt := by
  unfold vPreCode RamOwnerCompleteIter.preProgram RamOwnerGraphROM.preRetain_with_entry
    RamOwnerGraphROM.assemblePreRetain
  rw [Array.size_append, show (#[Instr.halt] : Program _).size = 1 from rfl, Nat.add_sub_cancel,
    Array.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private structure OwnerLoopCtx {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits} where
  h24 : 24 < 2 ^ bits
  h32 : 32 ≤ 2 ^ bits
  input : Input (layout16 bits inputCap workCap hi hw)
  g : Digraph
  g' : Digraph
  r : Fin g'.vertexCount
  hnEq : g'.vertexCount = g.vertexCount
  hArcLe : g'.arcCount ≤ g.arcCount
  hAcyc : g'.IsAcyclic
  order : List (Fin g'.vertexCount)
  hLen : order.length = g'.vertexCount
  hTopo : g'.IsTopologicalList order
  treeBase : Nat
  emitBase : Nat
  loopBase : Nat
  sb : Nat
  gtLen : Nat
  forestUsed : Nat
  hWC : workCap = masterWorkCapV14 g.vertexCount g.arcCount
  hWCLt : workCap < 2 ^ bits
  hSb : sb = sealedBaseV14 g.vertexCount g.arcCount
  hForestUsed : forestUsed ≤ 38 * g.vertexCount
  s0 : State (layout16 bits inputCap workCap hi hw)
  hS0Sz : s0.data.size = workCap
  hQPos : 1 ≤ (RamDagReach.denseVertices g' r order hTopo).length
  hQLe : (RamDagReach.denseVertices g' r order hTopo).length ≤ g.vertexCount
  hConst0 : ConstRegs g.vertexCount g'.arcCount r.val s0
  hR5 : (reg s0 r5).val = (RamDagReach.denseVertices g' r order hTopo).length
  hR6 : (reg s0 r6).val = treeBase
  hR7 : (reg s0 r7).val = emitBase
  hR8 : (reg s0 r8).val = loopBase
  hR9 : (reg s0 r9).val = sb
  S : StaticTreeSlice s0.data treeBase g' r (RamDagReach.denseVertices g' r order hTopo)
  hMatches : MatchesPackedLayout S
  hFlat : ∀ d : Fin (RamDagReach.denseVertices g' r order hTopo).length, (S.ramQuotient d).IsFlat
  hForestRec : ∀ d : Fin (RamDagReach.denseVertices g' r order hTopo).length,
    RamPrefixAndForestLoop.OwnerForestPackedRecord S d loopBase g.vertexCount g'.arcCount forestUsed s0.data
  hQStart : ∀ j, j ≤ (RamDagReach.denseVertices g' r order hTopo).length →
    (s0.data[emitBase + 2 * g.vertexCount + j]?).map Fin.val = some (qStartFn S j)
  hEmitted : ∀ (d : Fin (RamDagReach.denseVertices g' r order hTopo).length) (p : Nat)
    (_hp : p < (S.emittedArcs d).length),
    let ea := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[p]'(
      Nat.lt_of_lt_of_eq _hp (countingSortedArcs_length _ (fun _ hx => (S.emittedArc_bounds d hx).2.1)).symm)
    (s0.data[emitBase + 3 * g.vertexCount + 1 + (qStartFn S d.val + p)]?).map Fin.val = some ea.srcLocal ∧
    (s0.data[emitBase + 3 * g.vertexCount + g'.arcCount + 1 + (qStartFn S d.val + p)]?).map Fin.val = some ea.headLocal ∧
    (s0.data[emitBase + 3 * g.vertexCount + 2 * g'.arcCount + 1 + (qStartFn S d.val + p)]?).map Fin.val = some ea.tailEntry
  hHdrQ : (s0.data[sb + RamV14QueryDispatch.hdrQ]?).map Fin.val =
    some (RamDagReach.denseVertices g' r order hTopo).length
  hHdrSelf : (s0.data[sb + RamV14QueryDispatch.hdrSelfSlot]?).map Fin.val =
    some (24 + g.vertexCount + (RamDagReach.denseVertices g' r order hTopo).length)
  hHdrEntry : (s0.data[sb + RamV14QueryDispatch.hdrEntryBase]?).map Fin.val =
    some (24 + g.vertexCount + 3 * (RamDagReach.denseVertices g' r order hTopo).length + 4 * (RamDagReach.denseVertices g' r order hTopo).length)
  hHdrStop : (s0.data[sb + RamV14QueryDispatch.hdrStopBase]?).map Fin.val =
    some (24 + g.vertexCount + 3 * (RamDagReach.denseVertices g' r order hTopo).length + 5 * (RamDagReach.denseVertices g' r order hTopo).length)
  hHdrDepth : (s0.data[sb + RamV14QueryDispatch.hdrDepthBase]?).map Fin.val =
    some (24 + g.vertexCount + 3 * (RamDagReach.denseVertices g' r order hTopo).length + (RamDagReach.denseVertices g' r order hTopo).length)
  hHdrDir : (s0.data[sb + RamV14QueryDispatch.hdrOwnerDir]?).map Fin.val =
    some (24 + g.vertexCount + 3 * (RamDagReach.denseVertices g' r order hTopo).length + gtLen)
  hHdrCnt : (s0.data[sb + RamV14QueryDispatch.hdrOwnerCountBase]?).map Fin.val =
    some (24 + g.vertexCount + 2 * (RamDagReach.denseVertices g' r order hTopo).length)
  hSelfSlot : ∀ i : Fin (RamDagReach.denseVertices g' r order hTopo).length,
    (s0.data[sb + 24 + g.vertexCount + (RamDagReach.denseVertices g' r order hTopo).length + i.val]?).map Fin.val =
      some (S.selfSlotFn i)
  hDirZero : ∀ j, j < 2 * (RamDagReach.denseVertices g' r order hTopo).length →
    (s0.data[sb + (24 + g.vertexCount + 3 * (RamDagReach.denseVertices g' r order hTopo).length + gtLen) + j]?).map Fin.val = some 0
  hGtCopy : ∀ j, j < 11 * (RamDagReach.denseVertices g' r order hTopo).length →
    s0.data[sb + (24 + g.vertexCount + 3 * (RamDagReach.denseVertices g' r order hTopo).length) + j]? =
      s0.data[treeBase + j]?
  hCountCopy : ∀ i : Fin (RamDagReach.denseVertices g' r order hTopo).length,
    (s0.data[sb + 24 + g.vertexCount + 2 * (RamDagReach.denseVertices g' r order hTopo).length + i.val]?).map Fin.val =
      some (1 + (S.childSlice i).length)
  hGtLenMin : 11 * (RamDagReach.denseVertices g' r order hTopo).length ≤ gtLen
  hGtLen : gtLen ≤ gtSubWorkCapV14 g.vertexCount
  hEmitEnd : emitBase + 3 * g.vertexCount + 3 * g'.arcCount + 1 ≤ sb
  hDirFit : sb + (24 + g.vertexCount + 3 * (RamDagReach.denseVertices g' r order hTopo).length + gtLen) +
    2 * (RamDagReach.denseVertices g' r order hTopo).length ≤ workCap

namespace OwnerLoopCtx

private abbrev n {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := C.g.vertexCount

private abbrev m {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := C.g.arcCount

private abbrev Q {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat :=
  (RamDagReach.denseVertices C.g' C.r C.order C.hTopo).length

private abbrev gtBase {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := 24 + C.n + 3 * C.Q

private abbrev dirRel {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := C.gtBase + C.gtLen

private abbrev retBase {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := C.sb + C.dirRel + 2 * C.Q

private theorem hW5k {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : 5000 ≤ workCap := by
  have := C.hWC; unfold masterWorkCapV14 at this; omega

private theorem hWide {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : 5969 < 2 ^ bits := by
  have h1 := C.hWC; unfold masterWorkCapV14 at h1; have h2 := C.hWCLt; omega

private theorem sb_eq_vSb {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : C.sb = vSb workCap := by
  have h1 := C.hSb; have h2 := C.hWC
  have hv : vSb workCap = vSb (masterWorkCapV14 C.g.vertexCount C.g.arcCount) := congrArg vSb h2
  rw [h1, hv]; unfold sealedBaseV14 masterWorkCapV14 vSb; omega

private theorem sb_ge {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : 1500 * (C.n + C.m + 1) = C.sb := by
  rw [C.hSb]; rfl

private theorem workCap_mul {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : workCap = 250000 * (C.n + C.m + 1) :=
  C.hWC

private theorem dirRel_le {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : C.dirRel ≤ 776 * C.n + 796 := by
  have h1 := C.hQLe; have h2 := C.hGtLen
  dsimp only [dirRel, gtBase, n, Q] at *
  unfold gtSubWorkCapV14 at h2; omega

private theorem retBase_lt {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : C.retBase < 4 * C.sb := by
  have h1 := C.dirRel_le; have h2 := C.hQLe; have h3 := C.sb_ge
  dsimp only [retBase, n, m, Q] at *
  omega

private theorem scrFits {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) :
    64 * C.sb + 21 ≤ workCap ∧ 127 * C.sb ≤ workCap ∧
    67 * C.sb = 64 * C.sb + C.sb + C.sb + C.sb := by
  have h1 := C.sb_ge; have h2 := C.workCap_mul; omega

end OwnerLoopCtx

private def OwnerRetainedWitness {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (data : Array (Word bits)) (retCur : Nat) (d' : Fin C.Q) : Prop :=
  3 ≤ (C.S.ramQuotient d').vertexCount →
  ∃ (packedD packedV : Nat)
    (p : ForestDictionary.Rows (C.S.ramQuotient d'))
    (dataH : Array (ForestHead.Vertex (C.S.ramQuotient d')))
    (sizeH : dataH.size = (C.S.ramQuotient d').vertexCount)
    (rank : ForestHead.Vertex (C.S.ramQuotient d') → Nat)
    (large : 3 ≤ (C.S.ramQuotient d').vertexCount)
    (rH : OrderedReaderResult p dataH sizeH rank large)
    (rankArc : ∀ u v, (C.S.ramQuotient d').HasQuotientArc u v → rank u < rank v)
    (B : ExitActualContract.ActualBuiltBank (C.S.ramQuotient d') p dataH sizeH rank large rH
      (denseRank C.S) rankArc (C.hFlat d') bits C.g'.vertexCount)
    (floor bases mapsAt top : Nat)
    (occupied : B.bundle.F.size ≤ (C.S.ramQuotient d').vertexCount + 1)
    (columns : RamForestProgram.RawBuild.labelsBase (C.S.ramQuotient d').vertexCount (C.S.ramQuotient d').arcCount +
      (C.S.ramQuotient d').vertexCount ≤ floor)
    (maps : mapsAt + 18 * B.bundle.F.size ≤ floor)
    (baseLo : 22 ≤ bases)
    (baseHi : bases + 6 * (C.S.ramQuotient d').vertexCount ≤ floor)
    (capacity : floor + extraWords B.bundle.F.size ≤ vOwnerCap workCap)
    (hWorkLt : vOwnerCap workCap < 2 ^ bits)
    (fitD : RamWeightedSlices.sliceWords B.bundle.F.size < 2 ^ bits)
    (fitO : RamWeightedSlices.sliceWords (4 * B.bundle.F.size + 1) < 2 ^ bits)
    (hRankBound : ∀ z : StaticLookup.Occurrence.Site B.bundle.F.size,
      ExitMap.Retention.RankBound top ((StaticLookup.Occurrence.ActualBuiltBank.occurrenceForest B).entering z).snd)
    (hVlt : (C.S.ramQuotient d').vertexCount < 2 ^ bits)
    (hFlt : 4 * B.bundle.F.size + 1 ≤ 2 ^ bits)
    (sBuilt : State (RamWeightedSlices.outerLayout bits (vOwnerIn workCap) (vOwnerCap workCap)
      (v_caps_lt (Nat.le_of_lt C.hWCLt) C.hWide C.hW5k).2.2.1
      (v_caps_lt (Nat.le_of_lt C.hWCLt) C.hWide C.hW5k).2.2.2.1))
    (payWords : Nat),
    let H := C.S.ramQuotient d'
    have hPos : 0 < B.bundle.F.size := B.bundle.hRoot.choose
    let X := fromFloor H B.bundle.F floor bases mapsAt large hPos occupied columns maps baseLo baseHi capacity hWorkLt
    C.dirRel + 2 * C.Q ≤ packedD ∧
    packedV = packedD + 16 ∧
    C.sb + packedV + payWords ≤ retCur ∧
    (data[C.sb + C.dirRel + 2 * d'.val]?).map Fin.val = some (C.sb + packedD) ∧
    (data[C.sb + C.dirRel + 2 * d'.val + 1]?).map Fin.val = some (C.sb + packedV) ∧
    Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 5969) C.hWide) fitD fitO top bases sBuilt ∧
    Descriptors data (C.sb + packedD) (lookupSpans X) ∧
    RetainedView sBuilt.data data (C.sb + packedV) (lookupSpans X) ∧
    payWords = RamOwnerRetention.payloadWords (lookupSpans X) ∧
    (∀ sp ∈ lookupSpans X, sp.start + sp.words < 2 ^ bits) ∧ C.n ≤ top

/-- Sealing shifts the descriptor and payload locations, preserving their
logical address ranges. The directory itself is handled separately. -/
private theorem sealOwnerBanks {bits : Nat}
    {source before after : Array (Word bits)} {sb table payload : Nat}
    {rows : List RamOwnerRetention.Span}
    (desc : Descriptors before (sb+table) rows)
    (view : RetainedView source before (sb+payload) rows)
    (descCells : ∀ j, table ≤ j → j < table+2*rows.length →
      after[j]? = before[sb+j]?)
    (payloadCells : ∀ j, payload ≤ j → j < payload+RamOwnerRetention.payloadWords rows →
      after[j]? = before[sb+j]?) :
    Descriptors after table rows ∧ RetainedView source after payload rows := by
  constructor
  · clear view payloadCells
    induction rows generalizing table with
    | nil => trivial
    | cons row rest ih =>
      obtain ⟨start,length,tail⟩ := desc
      simp only [List.length_cons] at descCells
      refine ⟨?_,?_,ih ?_ (fun j lo hi => descCells j (by omega) (by omega))⟩
      · unfold RamLadder.atCell at start ⊢
        rwa [descCells table (by omega) (by omega)]
      · unfold RamLadder.atCell at length ⊢
        rw [descCells (table+1) (by omega) (by omega), ← Nat.add_assoc]
        exact length
      · simpa only [Nat.add_assoc] using tail
  · intro address j found
    obtain ⟨lo,hi⟩ := RamOwnerRetention.retainedAddress_bounds found
    have old : RamOwnerRetention.retainedAddress address rows (sb+payload) = some (sb+j) := by
      rw [RamOwnerRetention.retainedAddress_offset,found]
      rfl
    rw [payloadCells j lo hi]
    exact view address (sb+j) old

/-- Each final directory word is zero for a small quotient or points
inside the retained owner region. -/
private theorem ownerDirectory_bounds {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) (data : Array (Word bits)) (used : Nat)
    (small : ∀ d : Fin C.Q, (C.S.ramQuotient d).vertexCount < 3 →
      (data[C.sb + C.dirRel + 2*d.val]?).map Fin.val = some 0 ∧
      (data[C.sb + C.dirRel + 2*d.val+1]?).map Fin.val = some 0)
    (large : ∀ d : Fin C.Q, 3 ≤ (C.S.ramQuotient d).vertexCount →
      OwnerRetainedWitness C data (C.retBase + used) d) :
    ∀ j < 2*C.Q, ∃ w : Word bits, data[C.sb + C.dirRel + j]? = some w ∧
      (w.val = 0 ∨ (C.retBase ≤ w.val ∧ w.val < C.retBase + used)) := by
  intro j hj
  let d : Fin C.Q := ⟨j/2, by omega⟩
  have slot : j = 2*d.val ∨ j = 2*d.val+1 := by
    change j = 2*(j/2) ∨ j = 2*(j/2)+1
    omega
  by_cases h : 3 ≤ (C.S.ramQuotient d).vertexCount
  · obtain ⟨pD,pV,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,payWords,
        lo,adjacent,within,atD,atV,_,_,_,payWordsEq,_,_⟩ := large d h h
    have start : C.retBase ≤ C.sb + pD := by
      change C.sb+C.dirRel+2*C.Q ≤ C.sb+pD
      omega
    have stopD : C.sb + pD < C.retBase+used := by omega
    have startV : C.retBase ≤ C.sb + pV := by omega
    have payloadPositive : 0 < payWords := by
      rw [payWordsEq, RamOwnerRetention.lookupSpans_words]
      omega
    rcases slot with hs | hs
    · rw [hs]
      obtain ⟨w,found,value⟩ := Option.map_eq_some_iff.mp atD
      refine ⟨w,found,Or.inr ?_⟩
      rw [value]
      exact ⟨start,stopD⟩
    · rw [hs, ← Nat.add_assoc (C.sb+C.dirRel)]
      obtain ⟨w,found,value⟩ := Option.map_eq_some_iff.mp atV
      refine ⟨w,found,Or.inr ?_⟩
      rw [value]
      exact ⟨startV,by omega⟩
  · obtain ⟨zero0,zero1⟩ := small d (by omega)
    have read : (data[C.sb+C.dirRel+j]?).map Fin.val = some 0 := by
      rcases slot with hs | hs
      · rwa [hs]
      · rwa [hs, ← Nat.add_assoc (C.sb+C.dirRel)]
    obtain ⟨w,found,value⟩ := Option.map_eq_some_iff.mp read
    exact ⟨w,found,Or.inl value⟩

/-- Read the two shifted directory pointers from the final index. -/
private theorem sealedDirectoryRow {bits : Nat}
    {built index : Array (Word bits)} {sb dirRel q : Nat}
    (relocated : ∀ j < 2*q, ∃ original shifted : Word bits,
      built[sb+dirRel+j]? = some original ∧ index[dirRel+j]? = some shifted ∧
      shifted.val = if original.val = 0 then 0 else original.val-sb)
    (d : Fin q) {desc payload : Nat}
    (readDesc : (built[sb+dirRel+2*d.val]?).map Fin.val = some desc)
    (readPayload : (built[sb+dirRel+2*d.val+1]?).map Fin.val = some payload) :
    ∃ descW payloadW : Word bits,
      index[dirRel+2*d.val]? = some descW ∧ index[dirRel+2*d.val+1]? = some payloadW ∧
      descW.val = (if desc = 0 then 0 else desc-sb) ∧
      payloadW.val = (if payload = 0 then 0 else payload-sb) := by
  have hd := d.isLt
  obtain ⟨wD,wD',originalD,shiftedD,valueD⟩ := relocated (2*d.val) (by omega)
  obtain ⟨wV,wV',originalV,shiftedV,valueV⟩ := relocated (2*d.val+1) (by omega)
  have descEq : wD.val = desc := by
    rw [originalD] at readDesc
    exact Option.some.inj readDesc
  have payloadEq : wV.val = payload := by
    rw [Nat.add_assoc (sb+dirRel),originalV] at readPayload
    exact Option.some.inj readPayload
  refine ⟨wD',wV',shiftedD,?_,by simpa only [descEq] using valueD,
    by simpa only [payloadEq] using valueV⟩
  rw [Nat.add_assoc]
  exact shiftedV

/-- The installed directory and the copied owner banks supply exactly the
pointers and span witnesses expected by the runtime lookup reader. -/
private theorem sealedOwnerEntry {bits q : Nat}
    {source built index : Array (Word bits)} {sb dirRel ownerUsed table payload : Nat}
    {rows : List RamOwnerRetention.Span} (d : Fin q)
    (size : index.size = dirRel+2*q+ownerUsed) (capacity : index.size ≤ 2^bits)
    (tableLo : dirRel+2*q ≤ table)
    (payloadAt : payload = table+2*rows.length)
    (payloadPositive : 0 < RamOwnerRetention.payloadWords rows)
    (payloadFit : payload+RamOwnerRetention.payloadWords rows ≤ index.size)
    (headerBelow : RamV14QueryDispatch.hdrRetainedWords < dirRel)
    (desc : Descriptors built (sb+table) rows)
    (view : RetainedView source built (sb+payload) rows)
    (copy : ∀ j < index.size, j ≠ RamV14QueryDispatch.hdrRetainedWords →
      (j < dirRel ∨ dirRel+2*q ≤ j) → index[j]? = built[sb+j]?)
    (relocated : ∀ j < 2*q, ∃ original shifted : Word bits,
      built[sb+dirRel+j]? = some original ∧ index[dirRel+j]? = some shifted ∧
      shifted.val = if original.val = 0 then 0 else original.val-sb)
    (readDesc : (built[sb+dirRel+2*d.val]?).map Fin.val = some (sb+table))
    (readPayload : (built[sb+dirRel+2*d.val+1]?).map Fin.val = some (sb+payload)) :
    ∃ wd wp : Word bits,
      index[dirRel+2*d.val]? = some wd ∧ index[dirRel+2*d.val+1]? = some wp ∧
      wd.val = table ∧ wp.val = payload ∧ 0 < table ∧
      table+2*rows.length < 2^bits ∧ dirRel+2*d.val+1 < index.size ∧
      Descriptors index table rows ∧ RetainedView source index payload rows := by
  have hd := d.isLt
  have tablePos : 0 < table := by omega
  have payPos : 0 < payload := by omega
  obtain ⟨wd,wp,readD,readP,valD,valP⟩ := sealedDirectoryRow relocated d readDesc readPayload
  rw [ite_eq_right (by omega : sb+table ≠ 0),Nat.add_sub_cancel_left] at valD
  rw [ite_eq_right (by omega : sb+payload ≠ 0),Nat.add_sub_cancel_left] at valP
  obtain ⟨descFinal,viewFinal⟩ := sealOwnerBanks desc view
    (fun j lo hi => copy j (by omega) (by omega) (Or.inr (by omega)))
    (fun j lo hi => copy j (by omega) (by omega) (Or.inr (by omega)))
  have descFit : table+2*rows.length < index.size := by omega
  exact ⟨wd,wp,readD,readP,valD,valP,tablePos,Nat.lt_of_lt_of_le descFit capacity,
    by omega,descFinal,viewFinal⟩

/-- Read a copied global-tree column through the sealed index. The
directory starts beyond the global-tree payload. -/
private theorem sealedTreeColumn {bits : Nat}
    {initial final index : Array (Word bits)}
    {sb gtBase dirRel treeBase offset q : Nat} {values : Fin q → Nat}
    (headerBelow : RamV14QueryDispatch.hdrRetainedWords < gtBase)
    (columnFits : gtBase+offset+q ≤ dirRel)
    (indexFits : dirRel ≤ index.size)
    (copied : ∀ v : Fin q, initial[sb+(gtBase+offset+v.val)]? =
      initial[treeBase+offset+v.val]?)
    (preserved : ∀ j < sb+dirRel, final[j]? = initial[j]?)
    (sealed : ∀ j < index.size, j ≠ RamV14QueryDispatch.hdrRetainedWords →
      j < dirRel → index[j]? = final[sb+j]?)
    (column : ∀ v : Fin q, (initial[treeBase+offset+v.val]?).map Fin.val = some (values v)) :
    ∀ v : Fin q, (index[gtBase+offset+v.val]?).map Fin.val = some (values v) := by
  intro v
  have inside : gtBase+offset+v.val < dirRel := by
    have := v.isLt
    omega
  rw [sealed _ (by omega) (by omega) inside,preserved _ (by omega),copied v]
  exact column v

/-- Recover the stored preorder interval for one failed vertex. -/
private theorem sealedFailureInterval {bits q : Nat}
    (index : Array (Word bits)) {entryBase stopBase : Nat}
    {entry stop : Fin q → Nat}
    (entryHeader : (index[RamV14QueryDispatch.hdrEntryBase]?).map Fin.val = some entryBase)
    (stopHeader : (index[RamV14QueryDispatch.hdrStopBase]?).map Fin.val = some stopBase)
    (entryColumn : ∀ v : Fin q, (index[entryBase+v.val]?).map Fin.val = some (entry v))
    (stopColumn : ∀ v : Fin q, (index[stopBase+v.val]?).map Fin.val = some (stop v))
    (capacity : index.size ≤ 2^bits) (v : Fin q) (failure : Word bits)
    (failureVal : failure.val = v.val) :
    ∃ entryPtr stopPtr entryW stopW : Word bits,
      index[RamV14QueryDispatch.hdrEntryBase]? = some entryPtr ∧
      index[RamV14QueryDispatch.hdrStopBase]? = some stopPtr ∧
      index[entryPtr.val+failure.val]? = some entryW ∧
      index[stopPtr.val+failure.val]? = some stopW ∧
      entryPtr.val+failure.val < 2^bits ∧ stopPtr.val+failure.val < 2^bits ∧
      entryW.val = entry v ∧ stopW.val = stop v := by
  obtain ⟨ePtr,eAt,eBase⟩ := Option.map_eq_some_iff.mp entryHeader
  obtain ⟨sPtr,sAt,sBase⟩ := Option.map_eq_some_iff.mp stopHeader
  obtain ⟨eWord,eCell,eVal⟩ := Option.map_eq_some_iff.mp (entryColumn v)
  obtain ⟨sWord,sCell,sVal⟩ := Option.map_eq_some_iff.mp (stopColumn v)
  have eFit := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp eCell).1 capacity
  have sFit := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp sCell).1 capacity
  refine ⟨ePtr,sPtr,eWord,sWord,eAt,sAt,?_,?_,?_,?_,eVal,sVal⟩ <;> rw [failureVal]
  · rwa [eBase]
  · rwa [sBase]
  · rwa [eBase]
  · rwa [sBase]

/-- The slot loaded by dispatch is the slot from the emitted
quotient, carried through the final index copy. -/
private theorem sealedSelfSlot {bits q : Nat}
    {initial final index : Array (Word bits)}
    {sb dirRel slotBase : Nat} {slot : Fin q → Nat}
    (aboveHeader : RamV14QueryDispatch.hdrRetainedWords < slotBase)
    (beforeDirectory : slotBase+q ≤ dirRel)
    (slotAt : ∀ v : Fin q, (initial[sb+slotBase+v.val]?).map Fin.val = some (slot v))
    (preserved : ∀ j < sb+dirRel, final[j]? = initial[j]?)
    (sealed : ∀ j < index.size, j ≠ RamV14QueryDispatch.hdrRetainedWords →
      j < dirRel → index[j]? = final[sb+j]?)
    (v : Fin q) {w : Word bits} (read : index[slotBase+v.val]? = some w) :
    w.val = slot v := by
  have idx := (Array.getElem?_eq_some_iff.mp read).1
  have hv := v.isLt
  have same := slotAt v
  rw [Nat.add_assoc, ← preserved _ (by omega),
    ← sealed _ idx (by omega) (by omega), read] at same
  exact Option.some.inj same

private structure OwnerInv {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (s : State (layout16 bits inputCap workCap hi hw))
    (d steps retCur : Nat) : Prop where
  d_le : d ≤ C.Q
  pc_eq : s.pc = offIter bits C.hWide
  data_sz : s.data.size = workCap
  r0_zero : (reg s rZero).val = 0
  r1_one : (reg s rOne).val = 1
  rN_scr : (reg s rN).val = 64 * C.sb
  scrN : (s.data[64 * C.sb + scN]?).map Fin.val = some C.n
  scrM : (s.data[64 * C.sb + scM]?).map Fin.val = some C.g'.arcCount
  scrRoot : (s.data[64 * C.sb + scRoot]?).map Fin.val = some C.r.val
  scrQ : (s.data[64 * C.sb + scQ]?).map Fin.val = some C.Q
  scrTreeBase : (s.data[64 * C.sb + scTreeBase]?).map Fin.val = some C.treeBase
  scrEmitBase : (s.data[64 * C.sb + scEmitBase]?).map Fin.val = some C.emitBase
  scrLoopBase : (s.data[64 * C.sb + scLoopBase]?).map Fin.val = some C.loopBase
  scrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb
  scrD : (s.data[64 * C.sb + scD]?).map Fin.val = some d
  scrDirPtr : (s.data[64 * C.sb + scDirPtr]?).map Fin.val = some (C.sb + C.dirRel + 2 * d)
  scrRetBase : (s.data[64 * C.sb + scRetBase]?).map Fin.val = some C.retBase
  scrRetCur : (s.data[64 * C.sb + scRetCur]?).map Fin.val = some retCur
  scrInBaseVM : (s.data[64 * C.sb + scInBaseVM]?).map Fin.val = some (65 * C.sb)
  scrWorkBaseVM : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb)
  scrRegBaseVM : (s.data[64 * C.sb + scRegBaseVM]?).map Fin.val = some (66 * C.sb + 100)
  frame_prefix : ∀ addr, addr < C.sb + C.dirRel → s.data[addr]? = C.s0.data[addr]?
  dir_small : ∀ d' : Fin C.Q, d'.val < d → (C.S.ramQuotient d').vertexCount < 3 →
    (s.data[C.sb + C.dirRel + 2 * d'.val]?).map Fin.val = some 0 ∧
    (s.data[C.sb + C.dirRel + 2 * d'.val + 1]?).map Fin.val = some 0
  dir_large : ∀ d' : Fin C.Q, d'.val < d → OwnerRetainedWitness C s.data retCur d'
  dir_future : ∀ j, d ≤ j → j < C.Q →
    (s.data[C.sb + C.dirRel + 2 * j]?).map Fin.val = some 0 ∧
    (s.data[C.sb + C.dirRel + 2 * j + 1]?).map Fin.val = some 0
  retBase_le : C.retBase ≤ retCur
  retCur_bound : retCur - C.retBase ≤ 23371 * largeVertSum C.S d
  retCur_lt_scr : retCur < 64 * C.sb
  steps_bound : steps ≤ 100 + 200 * d + 446600000 * (largeUnitSum C.S d * OracleContract.L C.n)

private theorem ownerRetainedWitness_mono {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {C : OwnerLoopCtx (hi := hi) (hw := hw)}
    {data1 data2 : Array (Word bits)} {retCur1 retCur2 : Nat} {d' : Fin C.Q}
    (hW : OwnerRetainedWitness C data1 retCur1 d')
    (hRetLe : retCur1 ≤ retCur2)
    (hDir : data2[C.sb + C.dirRel + 2 * d'.val]? = data1[C.sb + C.dirRel + 2 * d'.val]? ∧
      data2[C.sb + C.dirRel + 2 * d'.val + 1]? = data1[C.sb + C.dirRel + 2 * d'.val + 1]?)
    (hData : ∀ addr, C.retBase ≤ addr → addr < retCur1 → data2[addr]? = data1[addr]?) :
    OwnerRetainedWitness C data2 retCur2 d' := by
  intro hLarge
  obtain ⟨packedD, packedV, p, dataH, sizeH, rank, large, rH, rankArc, B,
    floor, bases, mapsAt, top, occupied, columns, maps, baseLo, baseHi, capacity, hWorkLt,
    fitD, fitO, hRankBound, hVlt, hFlt, sBuilt, payWords,
    hDLo, hVeq, hPayHi, hSlotD, hSlotV, hPrep, hDesc, hRetView, hPW, hSpans, hTop⟩ := hW hLarge
  refine ⟨packedD, packedV, p, dataH, sizeH, rank, large, rH, rankArc, B,
    floor, bases, mapsAt, top, occupied, columns, maps, baseLo, baseHi, capacity, hWorkLt,
    fitD, fitO, hRankBound, hVlt, hFlt, sBuilt, payWords,
    hDLo, hVeq, by omega, ?_, ?_, hPrep, ?_, ?_, hPW, hSpans, hTop⟩
  · rw [hDir.1]; exact hSlotD
  · rw [hDir.2]; exact hSlotV
  · apply descriptors_of_copy hDesc
    intro j hj
    have hLen : (lookupSpans
        (fromFloor (C.S.ramQuotient d') B.bundle.F floor bases mapsAt large
          B.bundle.hRoot.choose occupied columns maps baseLo baseHi capacity hWorkLt)).length = 8 := rfl
    have hjLo : C.retBase ≤ C.sb + packedD + j := by unfold OwnerLoopCtx.retBase; omega
    have hjHi : C.sb + packedD + j < retCur1 := by omega
    exact hData _ hjLo hjHi
  · intro a physical hAddr
    have ⟨hLo, hHi⟩ := retainedAddress_bounds a _ (C.sb + packedV) physical hAddr
    rw [← hPW] at hHi
    have hpLo : C.retBase ≤ physical := by unfold OwnerLoopCtx.retBase; omega
    exact (hData _ hpLo (by omega)).trans (hRetView a physical hAddr)

end OwnerLoopBounds

section OwnerLoopProof

private theorem data_eq_of_image_cell {bits : Nat} {a : Nat} {sData tData : Array (Word bits)}
    (haS : a < sData.size) (haT : a < tData.size)
    (hCell : (tData[a]?).map Fin.val = (sData[a]?).map Fin.val) :
    tData[a]? = sData[a]? := by
  rw [Array.getElem?_eq_getElem haT, Array.getElem?_eq_getElem haS] at hCell ⊢
  simp only [Option.map_some, Option.some.injEq] at hCell ⊢
  exact Fin.ext hCell

private theorem fits_append_of {bits workCap : Nat} {a b : List (Op bits)} {I I' : Image}
    (h1 : Fits workCap a I) (he : eval a I = I') (h2 : Fits workCap b I') :
    Fits workCap (a ++ b) I :=
  (fits_append a b I).mpr ⟨h1, he ▸ h2⟩

private theorem eval_append_eq {bits : Nat} {a b : List (Op bits)} {I I' J : Image}
    (h1 : eval a I = I') (h2 : eval b I' = J) : eval (a ++ b) I = J := by
  rw [eval_append, h1, h2]

private theorem loadOffOps_pi {bits : Nat} (hWide : 5969 < 2 ^ bits)
    (b d t : Fin 15) (off : Nat) (h1 h2 : off ≤ 5969) :
    loadOffOps hWide b d t off h1 = loadOffOps hWide b d t off h2 := rfl

private theorem storeOffOps_pi {bits : Nat} (hWide : 5969 < 2 ^ bits)
    (b v t : Fin 15) (off : Nat) (h1 h2 : off ≤ 5969) :
    storeOffOps hWide b v t off h1 = storeOffOps hWide b v t off h2 := rfl

private theorem image_reg_val {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s : State (layout16 bits inputCap workCap hi hw)) (r : Fin 15) :
    (reg s ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val = (image s).reg r := rfl

private theorem setReg_reg_ite (I : Image) (d r : Fin 15) (v : Nat) :
    (I.setReg d v).reg r = if r = d then v else I.reg r := by
  by_cases h : r = d
  · rw [ite_eq_left h, h, image_setReg_reg_same]
  · rw [ite_eq_right h]; exact image_setReg_reg_ne I d r v h

private theorem setCell_cell_ite (I : Image) (a b : Nat) (v : Nat) :
    (I.setCell a v).cell b = if b = a then some v else I.cell b := by
  by_cases h : b = a
  · rw [ite_eq_left h, h, image_setCell_cell_same]
  · rw [ite_eq_right h]; exact image_setCell_cell_ne I a b v h

private theorem image_cell_eq {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s : State (layout16 bits inputCap workCap hi hw)) (a : Nat) :
    (image s).cell a = (s.data[a]?).map Fin.val := rfl

private theorem image_reg_eq {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s : State (layout16 bits inputCap workCap hi hw)) (r : Fin 15) :
    (image s).reg r = (reg s ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val := rfl

private theorem init_establishes_inv {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k)) :
    ∃ s1 k1,
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input k1 (Phase.initial C.s0) s1 ∧
      OwnerInv C s1 0 k1 C.retBase := by
  let sInit : State (layout16 bits inputCap workCap hi hw) := Phase.initial C.s0
  let I0 : Image := image sInit
  have hScrFit : 64 * C.sb + 21 ≤ workCap := C.scrFits.1
  have hVMFit : 127 * C.sb ≤ workCap := C.scrFits.2.1
  have hWide := C.hWide
  have hWCLt := C.hWCLt
  have hSbGe := C.sb_ge
  have hRetLt := C.retBase_lt
  have hDirLe := C.dirRel_le
  have hQLe' : C.Q ≤ C.n := C.hQLe
  have hI0_0 : I0.reg 0 = 0 := C.hConst0.zero
  have hI0_1 : I0.reg 1 = 1 := C.hConst0.one
  have hI0_2 : I0.reg 2 = C.n := C.hConst0.nVal
  have hI0_3 : I0.reg 3 = C.g'.arcCount := C.hConst0.mVal
  have hI0_4 : I0.reg 4 = C.r.val := C.hConst0.rootVal
  have hI0_5 : I0.reg 5 = C.Q := C.hR5
  have hI0_6 : I0.reg 6 = C.treeBase := C.hR6
  have hI0_7 : I0.reg 7 = C.emitBase := C.hR7
  have hI0_8 : I0.reg 8 = C.loopBase := C.hR8
  have hI0_9 : I0.reg 9 = C.sb := C.hR9
  have hI0_hdrDir : I0.cell (C.sb + 19) = some C.dirRel := by
    simpa [I0, image_cell_eq, sInit, Phase.initial, RamV14QueryDispatch.hdrOwnerDir] using C.hHdrDir
  have hMul := mulConstOps_spec (bits := bits) (workCap := workCap) 10 9 (by decide) 64 (by decide) I0
    (by rw [hI0_9]; omega)
  let I1 := eval (mulConstOps (bits := bits) 10 9 64) I0
  have hI1_10 : I1.reg 10 = 64 * C.sb := by rw [hMul.2.1, hI0_9, Nat.mul_comm]
  have hI1_0 : I1.reg 0 = 0 := by rw [hMul.2.2.1 0 (by decide), hI0_0]
  have hI1_1 : I1.reg 1 = 1 := by rw [hMul.2.2.1 1 (by decide), hI0_1]
  have hI1_2 : I1.reg 2 = C.n := by rw [hMul.2.2.1 2 (by decide), hI0_2]
  have hI1_3 : I1.reg 3 = C.g'.arcCount := by rw [hMul.2.2.1 3 (by decide), hI0_3]
  have hI1_4 : I1.reg 4 = C.r.val := by rw [hMul.2.2.1 4 (by decide), hI0_4]
  have hI1_5 : I1.reg 5 = C.Q := by rw [hMul.2.2.1 5 (by decide), hI0_5]
  have hI1_6 : I1.reg 6 = C.treeBase := by rw [hMul.2.2.1 6 (by decide), hI0_6]
  have hI1_7 : I1.reg 7 = C.emitBase := by rw [hMul.2.2.1 7 (by decide), hI0_7]
  have hI1_8 : I1.reg 8 = C.loopBase := by rw [hMul.2.2.1 8 (by decide), hI0_8]
  have hI1_9 : I1.reg 9 = C.sb := by rw [hMul.2.2.1 9 (by decide), hI0_9]
  have hI1_cell : ∀ a, I1.cell a = I0.cell a := fun a => congrFun hMul.2.2.2 a
  let mid1a : List (Op bits) :=
    [.copy 11 10,
     .store 11 2, .add 11 11 1,
     .store 11 3, .add 11 11 1,
     .store 11 4, .add 11 11 1,
     .store 11 5, .add 11 11 1,
     .store 11 6, .add 11 11 1,
     .store 11 7, .add 11 11 1,
     .store 11 8, .add 11 11 1,
     .store 11 9, .add 11 11 1,
     .store 11 0, .add 11 11 1]
  let mid1b : List (Op bits) :=
    [.constant 14 ⟨19, Nat.lt_trans (by decide : 19 < 5969) hWide⟩, .add 14 9 14, .read 13 14, .add 13 9 13,
     .store 11 13, .add 11 11 1,
     .add 13 13 5, .add 13 13 5,
     .store 11 13, .add 11 11 1,
     .store 11 13,
     .add 13 10 9]
  have hMid1aFits : Fits workCap mid1a I1 := by
    simp only [mid1a, Fits, Op.fits, Op.eval,
      setReg_reg_ite, image_setCell_reg, Fin.reduceEq,
      ite_true, ite_false, hI1_0, hI1_1, hI1_2, hI1_3, hI1_4, hI1_5, hI1_6, hI1_7, hI1_8, hI1_9, hI1_10]
    refine ⟨trivial, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, trivial⟩
  let I1a := eval mid1a I1
  have hI1a_0 : I1a.reg 0 = 0 := by simp [I1a, mid1a, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1_0]
  have hI1a_1 : I1a.reg 1 = 1 := by simp [I1a, mid1a, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1_1]
  have hI1a_5 : I1a.reg 5 = C.Q := by simp [I1a, mid1a, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1_5]
  have hI1a_9 : I1a.reg 9 = C.sb := by simp [I1a, mid1a, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1_9]
  have hI1a_10 : I1a.reg 10 = 64 * C.sb := by simp [I1a, mid1a, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1_10]
  have hI1a_11 : I1a.reg 11 = 64 * C.sb + 9 := by
    simp only [I1a, mid1a, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      setReg_reg_ite, image_setCell_reg, Fin.reduceEq, ite_true, ite_false, hI1_1, hI1_10]
  have hI1a_cell : ∀ a, I1a.cell a =
      if a = 64 * C.sb + 8 then some 0
      else if a = 64 * C.sb + 7 then some C.sb
      else if a = 64 * C.sb + 6 then some C.loopBase
      else if a = 64 * C.sb + 5 then some C.emitBase
      else if a = 64 * C.sb + 4 then some C.treeBase
      else if a = 64 * C.sb + 3 then some C.Q
      else if a = 64 * C.sb + 2 then some C.r.val
      else if a = 64 * C.sb + 1 then some C.g'.arcCount
      else if a = 64 * C.sb + 0 then some C.n
      else I0.cell a := by
    intro a
    simp only [I1a, mid1a, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      setReg_reg_ite, image_setReg_cell, image_setCell_reg, setCell_cell_ite, Fin.reduceEq,
      ite_true, ite_false, hI1_0, hI1_1, hI1_2, hI1_3, hI1_4, hI1_5, hI1_6, hI1_7, hI1_8, hI1_9,
      hI1_10, hI1_cell, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  have hc19 : I1a.cell (C.sb + 19) = some C.dirRel := by
    rw [hI1a_cell]
    have hne : ∀ k ≤ 8, C.sb + 19 ≠ 64 * C.sb + k := fun k _ => by omega
    simp only [hne 8 (by decide), hne 7 (by decide), hne 6 (by decide), hne 5 (by decide),
      hne 4 (by decide), hne 3 (by decide), hne 2 (by decide), hne 1 (by decide), hne 0 (by decide),
      ite_false]
    exact hI0_hdrDir
  have hMid1bFits : Fits workCap mid1b I1a := by
    simp only [mid1b, Fits, Op.fits, Op.eval,
      setReg_reg_ite, image_setReg_cell, image_setCell_reg, Fin.reduceEq,
      ite_true, ite_false, hI1a_1, hI1a_5, hI1a_9, hI1a_10, hI1a_11, hc19,
      Option.getD_some, Option.isSome_some]
    refine ⟨trivial, by omega, ⟨by omega, trivial⟩, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
  let I2 := eval mid1b I1a
  have hI2_0 : I2.reg 0 = 0 := by
    simp [I2, mid1b, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1a_0]
  have hI2_1 : I2.reg 1 = 1 := by
    simp [I2, mid1b, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1a_1]
  have hI2_9 : I2.reg 9 = C.sb := by
    simp [I2, mid1b, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1a_9]
  have hI2_10 : I2.reg 10 = 64 * C.sb := by
    simp [I2, mid1b, eval, Op.eval, setReg_reg_ite, image_setCell_reg, hI1a_10]
  have hI2_13 : I2.reg 13 = 65 * C.sb := by
    simp only [I2, mid1b, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      setReg_reg_ite, image_setCell_reg, Fin.reduceEq, ite_true, ite_false, hI1a_9, hI1a_10]
    omega
  have hI2_cell : ∀ a, I2.cell a =
      if a = 64 * C.sb + 11 then some C.retBase
      else if a = 64 * C.sb + 10 then some C.retBase
      else if a = 64 * C.sb + 9 then some (C.sb + C.dirRel)
      else if a = 64 * C.sb + 8 then some 0
      else if a = 64 * C.sb + 7 then some C.sb
      else if a = 64 * C.sb + 6 then some C.loopBase
      else if a = 64 * C.sb + 5 then some C.emitBase
      else if a = 64 * C.sb + 4 then some C.treeBase
      else if a = 64 * C.sb + 3 then some C.Q
      else if a = 64 * C.sb + 2 then some C.r.val
      else if a = 64 * C.sb + 1 then some C.g'.arcCount
      else if a = 64 * C.sb + 0 then some C.n
      else I0.cell a := by
    intro a
    simp only [I2, mid1b, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      setReg_reg_ite, image_setReg_cell, image_setCell_reg, setCell_cell_ite, Fin.reduceEq,
      ite_true, ite_false, hI1a_1, hI1a_5, hI1a_9, hI1a_11, hc19,
      Option.getD_some, hI1a_cell, Nat.add_assoc, Nat.reduceAdd]
    by_cases h11 : a = 64 * C.sb + 11
    · simp only [h11, ite_true]; congr 1
      try rw [hI1a_5]
      omega
    · simp only [h11, ite_false]
      by_cases h10 : a = 64 * C.sb + 10
      · simp only [h10, ite_true]; congr 1
        try rw [hI1a_5]
        omega
      · simp only [h10, ite_false]
  have hStIn := storeOffOps_spec (workCap := workCap) C.hWide 10 13 14 (by decide) (by decide) scInBaseVM (by decide) I2
    (by rw [hI2_10]; unfold scInBaseVM; omega) (by rw [hI2_10]; unfold scInBaseVM; omega)
  let I3 := eval (storeOffOps C.hWide 10 13 14 scInBaseVM (by decide)) I2
  have hI3_0 : I3.reg 0 = 0 := by rw [hStIn.2.2.1 0 (by decide), hI2_0]
  have hI3_1 : I3.reg 1 = 1 := by rw [hStIn.2.2.1 1 (by decide), hI2_1]
  have hI3_9 : I3.reg 9 = C.sb := by rw [hStIn.2.2.1 9 (by decide), hI2_9]
  have hI3_10 : I3.reg 10 = 64 * C.sb := by rw [hStIn.2.2.1 10 (by decide), hI2_10]
  have hI3_13 : I3.reg 13 = 65 * C.sb := by rw [hStIn.2.2.1 13 (by decide), hI2_13]
  have hAdd2Fits : Fits workCap ([Op.add (bits := bits) 13 13 9]) I3 := by
    simp only [Fits, Op.fits, hI3_13, hI3_9]; exact ⟨by omega, trivial⟩
  let I3a := eval ([Op.add (bits := bits) 13 13 9]) I3
  have hI3a_0 : I3a.reg 0 = 0 := by simp [I3a, eval, Op.eval, setReg_reg_ite, hI3_0]
  have hI3a_1 : I3a.reg 1 = 1 := by simp [I3a, eval, Op.eval, setReg_reg_ite, hI3_1]
  have hI3a_9 : I3a.reg 9 = C.sb := by simp [I3a, eval, Op.eval, setReg_reg_ite, hI3_9]
  have hI3a_10 : I3a.reg 10 = 64 * C.sb := by simp [I3a, eval, Op.eval, setReg_reg_ite, hI3_10]
  have hI3a_13 : I3a.reg 13 = 66 * C.sb := by
    simp [I3a, eval, Op.eval, setReg_reg_ite, hI3_13, hI3_9]; omega
  let mid2 : List (Op bits) := [.constant 14 ⟨100, Nat.lt_trans (by decide : 100 < 5969) hWide⟩, .add 12 13 14]
  have hMid2Fits : Fits workCap mid2 I3a := by
    simp only [mid2, Fits, Op.fits, Op.eval,
      setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, hI3a_13]
    exact ⟨trivial, by omega, trivial⟩
  let I4 := eval mid2 I3a
  have hI4_0 : I4.reg 0 = 0 := by simp [I4, mid2, eval, Op.eval, setReg_reg_ite, hI3a_0]
  have hI4_1 : I4.reg 1 = 1 := by simp [I4, mid2, eval, Op.eval, setReg_reg_ite, hI3a_1]
  have hI4_9 : I4.reg 9 = C.sb := by simp [I4, mid2, eval, Op.eval, setReg_reg_ite, hI3a_9]
  have hI4_10 : I4.reg 10 = 64 * C.sb := by simp [I4, mid2, eval, Op.eval, setReg_reg_ite, hI3a_10]
  have hI4_12 : I4.reg 12 = 66 * C.sb + 100 := by
    simp only [I4, mid2, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, hI3a_13]
  have hI4_13 : I4.reg 13 = 66 * C.sb := by
    simp only [I4, mid2, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, hI3a_13]
  have hI4_cell : ∀ a, I4.cell a = I3.cell a := fun a => rfl
  have hStReg := storeOffOps_spec (workCap := workCap) C.hWide 10 12 14 (by decide) (by decide) scRegBaseVM (by decide) I4
    (by rw [hI4_10]; unfold scRegBaseVM; omega) (by rw [hI4_10]; unfold scRegBaseVM; omega)
  let I5 := eval (storeOffOps C.hWide 10 12 14 scRegBaseVM (by decide)) I4
  have hI5_0 : I5.reg 0 = 0 := by rw [hStReg.2.2.1 0 (by decide), hI4_0]
  have hI5_1 : I5.reg 1 = 1 := by rw [hStReg.2.2.1 1 (by decide), hI4_1]
  have hI5_9 : I5.reg 9 = C.sb := by rw [hStReg.2.2.1 9 (by decide), hI4_9]
  have hI5_10 : I5.reg 10 = 64 * C.sb := by rw [hStReg.2.2.1 10 (by decide), hI4_10]
  have hI5_13 : I5.reg 13 = 66 * C.sb := by rw [hStReg.2.2.1 13 (by decide), hI4_13]
  have hAdd3Fits : Fits workCap ([Op.add (bits := bits) 13 13 9]) I5 := by
    simp only [Fits, Op.fits, hI5_13, hI5_9]; exact ⟨by omega, trivial⟩
  let I6 := eval ([Op.add (bits := bits) 13 13 9]) I5
  have hI6_0 : I6.reg 0 = 0 := by simp [I6, eval, Op.eval, setReg_reg_ite, hI5_0]
  have hI6_1 : I6.reg 1 = 1 := by simp [I6, eval, Op.eval, setReg_reg_ite, hI5_1]
  have hI6_10 : I6.reg 10 = 64 * C.sb := by simp [I6, eval, Op.eval, setReg_reg_ite, hI5_10]
  have hI6_13 : I6.reg 13 = 67 * C.sb := by simp [I6, eval, Op.eval, setReg_reg_ite, hI5_13, hI5_9]; omega
  have hI6_cell : ∀ a, I6.cell a = I5.cell a := fun a => rfl
  have hStWork := storeOffOps_spec (workCap := workCap) C.hWide 10 13 14 (by decide) (by decide) scWorkBaseVM (by decide) I6
    (by rw [hI6_10]; unfold scWorkBaseVM; omega) (by rw [hI6_10]; unfold scWorkBaseVM; omega)
  let I7 := eval (storeOffOps C.hWide 10 13 14 scWorkBaseVM (by decide)) I6
  have hMid1Fits : Fits workCap (mid1a ++ mid1b) I1 :=
    (fits_append mid1a mid1b I1).mpr ⟨hMid1aFits, hMid1bFits⟩
  have hFullFits : Fits workCap (initOps C.hWide) I0 := by
    dsimp only [initOps]
    simp only [fits_append, eval_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hMul.1, hMid1Fits⟩, hStIn.1⟩, hAdd2Fits⟩, hMid2Fits⟩, hStReg.1⟩, hAdd3Fits⟩, hStWork.1⟩,
      by simp [Fits, Op.fits]⟩
  have hFullEval : eval (initOps C.hWide) I0 = eval ([Op.copy (bits := bits) 2 10]) I7 := by
    dsimp only [initOps]
    simp only [eval_append]
    rfl
  have hIterLt : offIter bits C.hWide < (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc
      offPrepDesc offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
      offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
      offCopySrc offSetupPre offLarge offPrep; omega
  have hInitFit : 0 + ((initOps (bits := bits) C.hWide).length + 1) ≤ (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [Nat.zero_add]; exact Nat.le_of_lt hIterLt
  obtain ⟨s1, hSteps, hs1PC, hs1Sz, hs1Img⟩ :=
    steps_opsBlock C.input hPl.pInit hInitFit hIterLt rfl hFullFits
  have hS1Sz : s1.data.size = workCap := by rw [hs1Sz]; exact C.hS0Sz
  have hI7_cell : ∀ a, a < 64 * C.sb + 18 → I7.cell a = I2.cell a := by
    intro a ha
    have ha1 : a ≠ 64 * C.sb + scWorkBaseVM := by unfold scWorkBaseVM; omega
    have ha2 : a ≠ 64 * C.sb + scRegBaseVM := by unfold scRegBaseVM; omega
    have ha3 : a ≠ 64 * C.sb + scInBaseVM := by unfold scInBaseVM; omega
    calc I7.cell a
        = I6.cell a := hStWork.2.2.2.2 a (by rw [hI6_10]; exact ha1)
      _ = I5.cell a := rfl
      _ = I4.cell a := hStReg.2.2.2.2 a (by rw [hI4_10]; exact ha2)
      _ = I3.cell a := rfl
      _ = I2.cell a := hStIn.2.2.2.2 a (by rw [hI2_10]; exact ha3)
  have hImgCell : ∀ a, (s1.data[a]?).map Fin.val = I7.cell a := by
    intro a; rw [← image_cell_eq, hs1Img, hFullEval]; rfl
  refine ⟨s1, (initOps (bits := bits) C.hWide).length + 1, hSteps, ?_⟩
  refine
    { d_le := Nat.zero_le _
      pc_eq := hs1PC
      data_sz := hS1Sz
      r0_zero := ?_
      r1_one := ?_
      rN_scr := ?_
      scrN := ?_
      scrM := ?_
      scrRoot := ?_
      scrQ := ?_
      scrTreeBase := ?_
      scrEmitBase := ?_
      scrLoopBase := ?_
      scrSb := ?_
      scrD := ?_
      scrDirPtr := ?_
      scrRetBase := ?_
      scrRetCur := ?_
      scrInBaseVM := ?_
      scrWorkBaseVM := ?_
      scrRegBaseVM := ?_
      frame_prefix := ?_
      dir_small := fun d' hd' => absurd hd' (Nat.not_lt_zero _)
      dir_large := fun d' hd' => absurd hd' (Nat.not_lt_zero _)
      dir_future := ?_
      retBase_le := Nat.le_refl _
      retCur_bound := by simp [largeVertSum]
      retCur_lt_scr := by omega
      steps_bound := by have := initOps_len_le C.hWide; simp [largeUnitSum]; omega }
  · change (image s1).reg 0 = 0; rw [hs1Img, hFullEval]
    dsimp only [eval, List.foldl, Op.eval]
    rw [image_setReg_reg_ne _ 2 0 _ (by decide), hStWork.2.2.1 0 (by decide), hI6_0]
  · change (image s1).reg 1 = 1; rw [hs1Img, hFullEval]
    dsimp only [eval, List.foldl, Op.eval]
    rw [image_setReg_reg_ne _ 2 1 _ (by decide), hStWork.2.2.1 1 (by decide), hI6_1]
  · change (image s1).reg 2 = 64 * C.sb; rw [hs1Img, hFullEval]
    dsimp only [eval, List.foldl, Op.eval]
    rw [image_setReg_reg_same, hStWork.2.2.1 10 (by decide), hI6_10]
  · rw [hImgCell, hI7_cell _ (by unfold scN; omega), hI2_cell]; simp [scN]
  · rw [hImgCell, hI7_cell _ (by unfold scM; omega), hI2_cell]; simp [scM]
  · rw [hImgCell, hI7_cell _ (by unfold scRoot; omega), hI2_cell]; simp [scRoot]
  · rw [hImgCell, hI7_cell _ (by unfold scQ; omega), hI2_cell]; simp [scQ]
  · rw [hImgCell, hI7_cell _ (by unfold scTreeBase; omega), hI2_cell]; simp [scTreeBase]
  · rw [hImgCell, hI7_cell _ (by unfold scEmitBase; omega), hI2_cell]; simp [scEmitBase]
  · rw [hImgCell, hI7_cell _ (by unfold scLoopBase; omega), hI2_cell]; simp [scLoopBase]
  · rw [hImgCell, hI7_cell _ (by unfold scSb; omega), hI2_cell]; simp [scSb]
  · rw [hImgCell, hI7_cell _ (by unfold scD; omega), hI2_cell]; simp [scD]
  · rw [hImgCell, hI7_cell _ (by unfold scDirPtr; omega), hI2_cell]; simp [scDirPtr, Nat.add_zero]
  · rw [hImgCell, hI7_cell _ (by unfold scRetBase; omega), hI2_cell]; simp [scRetBase]
  · rw [hImgCell, hI7_cell _ (by unfold scRetCur; omega), hI2_cell]; simp [scRetCur]
  · have ha1 : 64 * C.sb + scInBaseVM ≠ 64 * C.sb + scWorkBaseVM := by unfold scInBaseVM scWorkBaseVM; omega
    have ha2 : 64 * C.sb + scInBaseVM ≠ 64 * C.sb + scRegBaseVM := by unfold scInBaseVM scRegBaseVM; omega
    rw [hImgCell]
    change (I7.cell (64 * C.sb + scInBaseVM)) = some (65 * C.sb)
    rw [hStWork.2.2.2.2 _ (by rw [hI6_10]; exact ha1)]
    change (I5.cell (64 * C.sb + scInBaseVM)) = some (65 * C.sb)
    rw [hStReg.2.2.2.2 _ (by rw [hI4_10]; exact ha2)]
    change (I3.cell (64 * C.sb + scInBaseVM)) = some (65 * C.sb)
    rw [← hI2_10, hStIn.2.2.2.1, hI2_13]
  · rw [hImgCell]
    change (I7.cell (64 * C.sb + scWorkBaseVM)) = some (67 * C.sb)
    rw [← hI6_10, hStWork.2.2.2.1, hI6_13]
  · have ha1 : 64 * C.sb + scRegBaseVM ≠ 64 * C.sb + scWorkBaseVM := by unfold scRegBaseVM scWorkBaseVM; omega
    rw [hImgCell]
    change (I7.cell (64 * C.sb + scRegBaseVM)) = some (66 * C.sb + 100)
    rw [hStWork.2.2.2.2 _ (by rw [hI6_10]; exact ha1)]
    change (I5.cell (64 * C.sb + scRegBaseVM)) = some (66 * C.sb + 100)
    rw [← hI4_10, hStReg.2.2.2.1, hI4_12]
  · intro addr haddr
    apply data_eq_of_image_cell (by rw [C.hS0Sz]; omega) (by rw [hS1Sz]; omega)
    rw [hImgCell, hI7_cell addr (by omega), hI2_cell]
    have hneq : ∀ k ≤ 11, addr ≠ 64 * C.sb + k := fun k _ => by omega
    simp only [hneq 11 (by decide), hneq 10 (by decide), hneq 9 (by decide), hneq 8 (by decide),
      hneq 7 (by decide), hneq 6 (by decide), hneq 5 (by decide), hneq 4 (by decide),
      hneq 3 (by decide), hneq 2 (by decide), hneq 1 (by decide), hneq 0 (by decide), ↓reduceIte]
    rfl
  · intro j _ hjQ
    have hRetDef : C.retBase = C.sb + C.dirRel + 2 * C.Q := rfl
    have hDirDef : C.dirRel = 24 + C.n + 3 * C.Q + C.gtLen := rfl
    have h0 := C.hDirZero (2 * j) (by dsimp only [OwnerLoopCtx.Q] at hjQ; omega)
    have h1 := C.hDirZero (2 * j + 1) (by dsimp only [OwnerLoopCtx.Q] at hjQ; omega)
    have hKeep : ∀ a, a < C.retBase → (s1.data[a]?).map Fin.val = (C.s0.data[a]?).map Fin.val := by
      intro a ha
      rw [hImgCell, hI7_cell a (by rw [hRetDef] at ha; omega), hI2_cell]
      have hneq : ∀ k ≤ 11, a ≠ 64 * C.sb + k := fun k _ => by rw [hRetDef] at ha; omega
      simp only [hneq 11 (by decide), hneq 10 (by decide), hneq 9 (by decide), hneq 8 (by decide),
        hneq 7 (by decide), hneq 6 (by decide), hneq 5 (by decide), hneq 4 (by decide),
        hneq 3 (by decide), hneq 2 (by decide), hneq 1 (by decide), hneq 0 (by decide), ↓reduceIte]
      rfl
    constructor
    · rw [hKeep _ (by rw [hRetDef]; omega)]; exact h0
    · rw [show C.sb + C.dirRel + 2 * j + 1 = C.sb + (24 + C.n + 3 * C.Q + C.gtLen) + (2 * j + 1) by
        rw [hDirDef]; omega]
      rw [hKeep _ (by rw [hRetDef]; omega)]; exact h1

private theorem prepOps_step {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d : Nat}
    (hSz : s.data.size = workCap)
    (hpc : s.pc = offPrep bits C.hWide)
    (hr0 : (reg s rZero).val = 0)
    (hr1 : (reg s rOne).val = 1)
    (hrN : (reg s rN).val = 64 * C.sb)
    (hScrN : (s.data[64 * C.sb + scN]?).map Fin.val = some C.n)
    (hScrQ : (s.data[64 * C.sb + scQ]?).map Fin.val = some C.Q)
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrEmit : (s.data[64 * C.sb + scEmitBase]?).map Fin.val = some C.emitBase)
    (hScrD : (s.data[64 * C.sb + scD]?).map Fin.val = some d)
    (hPrefix : ∀ addr, addr < C.sb + C.dirRel → s.data[addr]? = C.s0.data[addr]?)
    (hdLt : d < C.Q) :
    let dFin : Fin C.Q := ⟨d, hdLt⟩
    let nD := (C.S.ramQuotient dFin).vertexCount
    let mD := (C.S.ramQuotient dFin).arcCount
    ∃ t, Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input ((prepOps (bits := bits) C.hWide).length + 1) s t ∧
      t.pc = offLarge bits C.hWide ∧
      t.data.size = workCap ∧
      (reg t rZero).val = 0 ∧
      (reg t rOne).val = 1 ∧
      (reg t rN).val = 64 * C.sb ∧
      (t.data[64 * C.sb + scND]?).map Fin.val = some nD ∧
      (t.data[64 * C.sb + scMD]?).map Fin.val = some mD ∧
      (t.data[64 * C.sb + scQStart]?).map Fin.val = some (qStartFn C.S d) ∧
      (∀ addr, addr ≠ 64 * C.sb + scND → addr ≠ 64 * C.sb + scMD →
        addr ≠ 64 * C.sb + scQStart → t.data[addr]? = s.data[addr]?) := by
  intro dFin nD mD
  have hWide := C.hWide
  have hScrFit := C.scrFits.1
  have hSbGe := C.sb_ge
  have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hRetLt : C.retBase < 4 * C.sb := C.retBase_lt
  have hEmitEnd : C.emitBase + 3 * C.n + 3 * C.g'.arcCount + 1 ≤ C.sb := C.hEmitEnd
  have hQLe : C.Q ≤ C.n := C.hQLe
  have hDirLe : C.dirRel ≤ 776 * C.n + 796 := C.dirRel_le
  have hQPos : 1 ≤ C.Q := C.hQPos
  have hND_eq : nD = 1 + (C.S.childSlice dFin).length := rfl
  have hMD_eq : mD = (C.S.emittedArcs dFin).length := ramQuotient_arcCount_eq C.S dFin
  have hQSucc : qStartFn C.S (d + 1) = qStartFn C.S d + mD := by
    rw [RamQuotientEmitter.qStartFn_succ C.S hdLt, ← hMD_eq]
  have hND_src : (s.data[C.sb + 24 + C.n + 2 * C.Q + d]?).map Fin.val = some nD := by
    have hFr := hPrefix (C.sb + 24 + C.n + 2 * C.Q + d) (by
      dsimp only [OwnerLoopCtx.dirRel, OwnerLoopCtx.gtBase]; omega)
    rw [hFr]
    dsimp only [OwnerLoopCtx.n, OwnerLoopCtx.Q]
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, hND_eq] using C.hCountCopy ⟨d, hdLt⟩
  have hQ0_src : (s.data[C.emitBase + 2 * C.n + d]?).map Fin.val = some (qStartFn C.S d) := by
    have hFr := hPrefix (C.emitBase + 2 * C.n + d) (by
      dsimp only [OwnerLoopCtx.dirRel, OwnerLoopCtx.gtBase]; omega)
    rw [hFr]; exact C.hQStart d (Nat.le_of_lt hdLt)
  have hQ1_src : (s.data[C.emitBase + 2 * C.n + d + 1]?).map Fin.val = some (qStartFn C.S (d + 1)) := by
    have hFr := hPrefix (C.emitBase + 2 * C.n + d + 1) (by
      dsimp only [OwnerLoopCtx.dirRel, OwnerLoopCtx.gtBase]; omega)
    rw [hFr, show C.emitBase + 2 * C.n + d + 1 = C.emitBase + 2 * C.n + (d + 1) by omega]
    exact C.hQStart (d + 1) hdLt
  let I0 := image s
  have hI0_0 : I0.reg 0 = 0 := hr0
  have hI0_1 : I0.reg 1 = 1 := hr1
  have hI0_2 : I0.reg 2 = 64 * C.sb := hrN
  have hL_D := loadOffOps_spec (workCap := workCap) hWide 2 3 14 (by decide) scD (by decide) I0
    (by rw [hI0_2]; unfold scD; omega) (by rw [hI0_2]; unfold scD; omega)
    (by rw [hI0_2]; exact hScrD)
  let I1 := eval (loadOffOps hWide 2 3 14 scD (by decide)) I0
  have hI1_0 : I1.reg 0 = 0 := by rw [hL_D.2.2.2.1 0 (by decide) (by decide), hI0_0]
  have hI1_1 : I1.reg 1 = 1 := by rw [hL_D.2.2.2.1 1 (by decide) (by decide), hI0_1]
  have hI1_2 : I1.reg 2 = 64 * C.sb := by rw [hL_D.2.2.2.1 2 (by decide) (by decide), hI0_2]
  have hI1_3 : I1.reg 3 = d := hL_D.2.1
  have hI1_c : I1.cell = I0.cell := hL_D.2.2.2.2
  have hL_N := loadOffOps_spec (workCap := workCap) hWide 2 4 14 (by decide) scN (by decide) I1
    (by rw [hI1_2]; unfold scN; omega) (by rw [hI1_2]; unfold scN; omega)
    (by rw [hI1_2, hI1_c]; exact hScrN)
  let I2 := eval (loadOffOps hWide 2 4 14 scN (by decide)) I1
  have hI2_0 : I2.reg 0 = 0 := by rw [hL_N.2.2.2.1 0 (by decide) (by decide), hI1_0]
  have hI2_1 : I2.reg 1 = 1 := by rw [hL_N.2.2.2.1 1 (by decide) (by decide), hI1_1]
  have hI2_2 : I2.reg 2 = 64 * C.sb := by rw [hL_N.2.2.2.1 2 (by decide) (by decide), hI1_2]
  have hI2_3 : I2.reg 3 = d := by rw [hL_N.2.2.2.1 3 (by decide) (by decide), hI1_3]
  have hI2_4 : I2.reg 4 = C.n := hL_N.2.1
  have hI2_c : I2.cell = I0.cell := by rw [hL_N.2.2.2.2, hI1_c]
  have hL_Q := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scQ (by decide) I2
    (by rw [hI2_2]; unfold scQ; omega) (by rw [hI2_2]; unfold scQ; omega)
    (by rw [hI2_2, hI2_c]; exact hScrQ)
  let I3 := eval (loadOffOps hWide 2 5 14 scQ (by decide)) I2
  have hI3_0 : I3.reg 0 = 0 := by rw [hL_Q.2.2.2.1 0 (by decide) (by decide), hI2_0]
  have hI3_1 : I3.reg 1 = 1 := by rw [hL_Q.2.2.2.1 1 (by decide) (by decide), hI2_1]
  have hI3_2 : I3.reg 2 = 64 * C.sb := by rw [hL_Q.2.2.2.1 2 (by decide) (by decide), hI2_2]
  have hI3_3 : I3.reg 3 = d := by rw [hL_Q.2.2.2.1 3 (by decide) (by decide), hI2_3]
  have hI3_4 : I3.reg 4 = C.n := by rw [hL_Q.2.2.2.1 4 (by decide) (by decide), hI2_4]
  have hI3_5 : I3.reg 5 = C.Q := hL_Q.2.1
  have hI3_c : I3.cell = I0.cell := by rw [hL_Q.2.2.2.2, hI2_c]
  have hL_Sb := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I3
    (by rw [hI3_2]; unfold scSb; omega) (by rw [hI3_2]; unfold scSb; omega)
    (by rw [hI3_2, hI3_c]; exact hScrSb)
  let I4 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I3
  have hI4_0 : I4.reg 0 = 0 := by rw [hL_Sb.2.2.2.1 0 (by decide) (by decide), hI3_0]
  have hI4_1 : I4.reg 1 = 1 := by rw [hL_Sb.2.2.2.1 1 (by decide) (by decide), hI3_1]
  have hI4_2 : I4.reg 2 = 64 * C.sb := by rw [hL_Sb.2.2.2.1 2 (by decide) (by decide), hI3_2]
  have hI4_3 : I4.reg 3 = d := by rw [hL_Sb.2.2.2.1 3 (by decide) (by decide), hI3_3]
  have hI4_4 : I4.reg 4 = C.n := by rw [hL_Sb.2.2.2.1 4 (by decide) (by decide), hI3_4]
  have hI4_5 : I4.reg 5 = C.Q := by rw [hL_Sb.2.2.2.1 5 (by decide) (by decide), hI3_5]
  have hI4_6 : I4.reg 6 = C.sb := hL_Sb.2.1
  have hI4_c : I4.cell = I0.cell := by rw [hL_Sb.2.2.2.2, hI3_c]
  have hL_Emit := loadOffOps_spec (workCap := workCap) hWide 2 7 14 (by decide) scEmitBase (by decide) I4
    (by rw [hI4_2]; unfold scEmitBase; omega) (by rw [hI4_2]; unfold scEmitBase; omega)
    (by rw [hI4_2, hI4_c]; exact hScrEmit)
  let I5 := eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I4
  have hI5_0 : I5.reg 0 = 0 := by rw [hL_Emit.2.2.2.1 0 (by decide) (by decide), hI4_0]
  have hI5_1 : I5.reg 1 = 1 := by rw [hL_Emit.2.2.2.1 1 (by decide) (by decide), hI4_1]
  have hI5_2 : I5.reg 2 = 64 * C.sb := by rw [hL_Emit.2.2.2.1 2 (by decide) (by decide), hI4_2]
  have hI5_3 : I5.reg 3 = d := by rw [hL_Emit.2.2.2.1 3 (by decide) (by decide), hI4_3]
  have hI5_4 : I5.reg 4 = C.n := by rw [hL_Emit.2.2.2.1 4 (by decide) (by decide), hI4_4]
  have hI5_5 : I5.reg 5 = C.Q := by rw [hL_Emit.2.2.2.1 5 (by decide) (by decide), hI4_5]
  have hI5_6 : I5.reg 6 = C.sb := by rw [hL_Emit.2.2.2.1 6 (by decide) (by decide), hI4_6]
  have hI5_7 : I5.reg 7 = C.emitBase := hL_Emit.2.1
  have hI5_c : I5.cell = I0.cell := by rw [hL_Emit.2.2.2.2, hI4_c]
  let m1 : List (Op bits) :=
    [.constant 14 ⟨24, Nat.lt_trans (by decide : 24 < 5969) hWide⟩,
     .add 8 6 14, .add 8 8 4, .add 8 8 5, .add 8 8 5, .add 8 8 3, .read 9 8]
  have hcND : I5.cell (C.sb + 24 + C.n + C.Q + C.Q + d) = some nD := by
    rw [hI5_c]; change (s.data[C.sb + 24 + C.n + C.Q + C.Q + d]?).map Fin.val = some nD
    simpa [Nat.add_assoc, show C.Q + C.Q = 2 * C.Q by omega] using hND_src
  have hm1Fits : Fits workCap m1 I5 := by
    simp only [m1, Fits, Op.fits, Op.eval,
      setReg_reg_ite, image_setReg_cell, Fin.reduceEq, ite_true, ite_false,
      hI5_3, hI5_4, hI5_5, hI5_6, hcND, Option.isSome_some]
    exact ⟨trivial, by omega, by omega, by omega, by omega, by omega, ⟨by omega, trivial⟩, trivial⟩
  let I6 := eval m1 I5
  have hI6_0 : I6.reg 0 = 0 := by simp [I6, m1, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI5_0]
  have hI6_1 : I6.reg 1 = 1 := by simp [I6, m1, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI5_1]
  have hI6_2 : I6.reg 2 = 64 * C.sb := by simp [I6, m1, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI5_2]
  have hI6_3 : I6.reg 3 = d := by simp [I6, m1, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI5_3]
  have hI6_4 : I6.reg 4 = C.n := by simp [I6, m1, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI5_4]
  have hI6_7 : I6.reg 7 = C.emitBase := by simp [I6, m1, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI5_7]
  have hI6_9 : I6.reg 9 = nD := by
    simp [I6, m1, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI5_3, hI5_4, hI5_5, hI5_6, hcND]
  have hI6_c : I6.cell = I0.cell := by
    simp [I6, m1, eval, Op.eval, image_setReg_cell, hI5_c]
  have hStND := storeOffOps_spec (workCap := workCap) hWide 2 9 14 (by decide) (by decide) scND (by decide) I6
    (by rw [hI6_2]; unfold scND; omega) (by rw [hI6_2]; unfold scND; omega)
  let I7 := eval (storeOffOps hWide 2 9 14 scND (by decide)) I6
  have hI7_0 : I7.reg 0 = 0 := by rw [hStND.2.2.1 0 (by decide), hI6_0]
  have hI7_1 : I7.reg 1 = 1 := by rw [hStND.2.2.1 1 (by decide), hI6_1]
  have hI7_2 : I7.reg 2 = 64 * C.sb := by rw [hStND.2.2.1 2 (by decide), hI6_2]
  have hI7_3 : I7.reg 3 = d := by rw [hStND.2.2.1 3 (by decide), hI6_3]
  have hI7_4 : I7.reg 4 = C.n := by rw [hStND.2.2.1 4 (by decide), hI6_4]
  have hI7_7 : I7.reg 7 = C.emitBase := by rw [hStND.2.2.1 7 (by decide), hI6_7]
  have hI7_c : ∀ a, a ≠ 64 * C.sb + scND → I7.cell a = I0.cell a := by
    intro a ha; rw [hStND.2.2.2.2 a (by rw [hI6_2]; exact ha), hI6_c]
  have hcQ0 : I7.cell (C.emitBase + C.n + C.n + d) = some (qStartFn C.S d) := by
    rw [hI7_c _ (by unfold scND; omega)]
    change (s.data[C.emitBase + C.n + C.n + d]?).map Fin.val = some (qStartFn C.S d)
    simpa [Nat.add_assoc, show C.n + C.n = 2 * C.n by omega] using hQ0_src
  have hcQ1 : I7.cell (C.emitBase + C.n + C.n + d + 1) = some (qStartFn C.S (d + 1)) := by
    rw [hI7_c _ (by unfold scND; omega)]
    change (s.data[C.emitBase + C.n + C.n + d + 1]?).map Fin.val = some (qStartFn C.S (d + 1))
    simpa [Nat.add_assoc, show C.n + C.n = 2 * C.n by omega] using hQ1_src
  let m2 : List (Op bits) :=
    [.add 8 7 4, .add 8 8 4, .add 8 8 3, .read 10 8, .add 8 8 1, .read 11 8, .subtract 11 11 10]
  have hm2Fits : Fits workCap m2 I7 := by
    simp only [m2, Fits, Op.fits, Op.eval,
      setReg_reg_ite, image_setReg_cell, Fin.reduceEq, ite_true, ite_false,
      hI7_1, hI7_3, hI7_4, hI7_7, hcQ0, hcQ1, Option.getD_some, Option.isSome_some]
    refine ⟨by omega, by omega, by omega, ⟨by omega, trivial⟩, by omega, ⟨by omega, trivial⟩, ?_, trivial⟩
    omega
  let I8 := eval m2 I7
  have hI8_0 : I8.reg 0 = 0 := by simp [I8, m2, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI7_0]
  have hI8_1 : I8.reg 1 = 1 := by simp [I8, m2, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI7_1]
  have hI8_2 : I8.reg 2 = 64 * C.sb := by simp [I8, m2, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI7_2]
  have hI8_10 : I8.reg 10 = qStartFn C.S d := by
    simp [I8, m2, eval, Op.eval, setReg_reg_ite, image_setReg_cell, hI7_1, hI7_3, hI7_4, hI7_7, hcQ0, hcQ1]
  have hI8_11 : I8.reg 11 = mD := by
    simp only [I8, m2, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      setReg_reg_ite, image_setReg_cell, Fin.reduceEq, ite_true, ite_false,
      hI7_1, hI7_3, hI7_4, hI7_7, hcQ0, hcQ1, Option.getD_some]
    omega
  have hI8_c : I8.cell = I7.cell := by simp [I8, m2, eval, Op.eval, image_setReg_cell]
  have hStMD := storeOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) (by decide) scMD (by decide) I8
    (by rw [hI8_2]; unfold scMD; omega) (by rw [hI8_2]; unfold scMD; omega)
  let I9 := eval (storeOffOps hWide 2 11 14 scMD (by decide)) I8
  have hI9_0 : I9.reg 0 = 0 := by rw [hStMD.2.2.1 0 (by decide), hI8_0]
  have hI9_1 : I9.reg 1 = 1 := by rw [hStMD.2.2.1 1 (by decide), hI8_1]
  have hI9_2 : I9.reg 2 = 64 * C.sb := by rw [hStMD.2.2.1 2 (by decide), hI8_2]
  have hI9_10 : I9.reg 10 = qStartFn C.S d := by rw [hStMD.2.2.1 10 (by decide), hI8_10]
  have hStQS := storeOffOps_spec (workCap := workCap) hWide 2 10 14 (by decide) (by decide) scQStart (by decide) I9
    (by rw [hI9_2]; unfold scQStart; omega) (by rw [hI9_2]; unfold scQStart; omega)
  let I10 := eval (storeOffOps hWide 2 10 14 scQStart (by decide)) I9
  have he1 : ∀ h, eval (loadOffOps hWide 2 3 14 scD h) I0 = I1 := fun h => by
    rw [loadOffOps_pi hWide 2 3 14 scD h (by decide)]
  have he2 : ∀ h, eval (loadOffOps hWide 2 4 14 scN h) I1 = I2 := fun h => by
    rw [loadOffOps_pi hWide 2 4 14 scN h (by decide)]
  have he3 : ∀ h, eval (loadOffOps hWide 2 5 14 scQ h) I2 = I3 := fun h => by
    rw [loadOffOps_pi hWide 2 5 14 scQ h (by decide)]
  have he4 : ∀ h, eval (loadOffOps hWide 2 6 14 scSb h) I3 = I4 := fun h => by
    rw [loadOffOps_pi hWide 2 6 14 scSb h (by decide)]
  have he5 : ∀ h, eval (loadOffOps hWide 2 7 14 scEmitBase h) I4 = I5 := fun h => by
    rw [loadOffOps_pi hWide 2 7 14 scEmitBase h (by decide)]
  have he6 : ∀ h, eval ([Op.constant (bits := bits) 14 ⟨24, h⟩, .add 8 6 14, .add 8 8 4,
      .add 8 8 5, .add 8 8 5, .add 8 8 3, .read 9 8]) I5 = I6 := fun h => by
    have hm : ([Op.constant (bits := bits) 14 ⟨24, h⟩, .add 8 6 14, .add 8 8 4,
        .add 8 8 5, .add 8 8 5, .add 8 8 3, .read 9 8] : List (Op bits)) = m1 := by
      simp only [m1]
    rw [hm]
  have he7 : ∀ h, eval (storeOffOps hWide 2 9 14 scND h) I6 = I7 := fun h => by
    rw [storeOffOps_pi hWide 2 9 14 scND h (by decide)]
  have he8 : eval [.add 8 7 4, .add 8 8 4, .add 8 8 3, .read 10 8,
      .add 8 8 1, .read 11 8, .subtract 11 11 10] I7 = I8 := rfl
  have he9 : ∀ h, eval (storeOffOps hWide 2 11 14 scMD h) I8 = I9 := fun h => by
    rw [storeOffOps_pi hWide 2 11 14 scMD h (by decide)]
  have he10 : ∀ h, eval (storeOffOps hWide 2 10 14 scQStart h) I9 = I10 := fun h => by
    rw [storeOffOps_pi hWide 2 10 14 scQStart h (by decide)]
  have hPrepEval : eval (prepOps hWide) I0 = I10 := by
    conv =>
      lhs
      dsimp only [prepOps]
      rw [eval_append, eval_append, eval_append, eval_append, eval_append,
        eval_append, eval_append, eval_append, eval_append]
      rw [he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
  have hfm1 : ∀ h, Fits workCap ([Op.constant (bits := bits) 14 ⟨24, h⟩, .add 8 6 14, .add 8 8 4,
      .add 8 8 5, .add 8 8 5, .add 8 8 3, .read 9 8]) I5 := fun h => by
    have hm : ([Op.constant (bits := bits) 14 ⟨24, h⟩, .add 8 6 14, .add 8 8 4,
        .add 8 8 5, .add 8 8 5, .add 8 8 3, .read 9 8] : List (Op bits)) = m1 := by
      simp only [m1]
    rw [hm]; exact hm1Fits
  have hPrepFits : Fits workCap (prepOps hWide) I0 := by
    dsimp only [prepOps]
    refine fits_append_of (I' := I9) ?_ ?_
      (by rw [storeOffOps_pi hWide 2 10 14 scQStart _ (by decide)]; exact hStQS.1)
    · refine fits_append_of (I' := I8) ?_ ?_
        (by rw [storeOffOps_pi hWide 2 11 14 scMD _ (by decide)]; exact hStMD.1)
      · refine fits_append_of (I' := I7) ?_ ?_ hm2Fits
        · refine fits_append_of (I' := I6) ?_ ?_
            (by rw [storeOffOps_pi hWide 2 9 14 scND _ (by decide)]; exact hStND.1)
          · refine fits_append_of (I' := I5) ?_ ?_ (hfm1 _)
            · refine fits_append_of (I' := I4) ?_ ?_
                (by rw [loadOffOps_pi hWide 2 7 14 scEmitBase _ (by decide)]; exact hL_Emit.1)
              · refine fits_append_of (I' := I3) ?_ ?_
                  (by rw [loadOffOps_pi hWide 2 6 14 scSb _ (by decide)]; exact hL_Sb.1)
                · refine fits_append_of (I' := I2) ?_ ?_
                    (by rw [loadOffOps_pi hWide 2 5 14 scQ _ (by decide)]; exact hL_Q.1)
                  · exact fits_append_of (I' := I1)
                      (by rw [loadOffOps_pi hWide 2 3 14 scD _ (by decide)]; exact hL_D.1)
                      (he1 _)
                      (by rw [loadOffOps_pi hWide 2 4 14 scN _ (by decide)]; exact hL_N.1)
                  · exact eval_append_eq (he1 _) (he2 _)
                · exact eval_append_eq (eval_append_eq (he1 _) (he2 _)) (he3 _)
              · exact eval_append_eq (eval_append_eq (eval_append_eq (he1 _) (he2 _)) (he3 _)) (he4 _)
            · exact eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (he1 _) (he2 _)) (he3 _)) (he4 _)) (he5 _)
          · exact eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (he1 _) (he2 _)) (he3 _)) (he4 _)) (he5 _)) (he6 _)
        · exact eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (he1 _) (he2 _)) (he3 _)) (he4 _)) (he5 _)) (he6 _)) (he7 _)
      · exact eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (he1 _) (he2 _)) (he3 _)) (he4 _)) (he5 _)) (he6 _)) (he7 _)) he8
    · exact eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (eval_append_eq (he1 _) (he2 _)) (he3 _)) (he4 _)) (he5 _)) (he6 _)) (he7 _)) he8) (he9 _)
  have hLargeLt : offLarge bits C.hWide < (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc
      offPrepDesc offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
      offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
      offCopySrc offSetupPre; omega
  have hPrepFit : offPrep bits C.hWide + ((prepOps (bits := bits) C.hWide).length + 1) ≤
      (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    unfold offLarge at hLargeLt
    rw [← Nat.add_assoc]
    exact Nat.le_of_lt hLargeLt
  obtain ⟨t, hSteps, htPC, htSz, htImg⟩ :=
    steps_opsBlock C.input hPl.pPrep hPrepFit hLargeLt hpc hPrepFits
  have htSzW : t.data.size = workCap := by rw [htSz, hSz]
  have htCell : ∀ a, (t.data[a]?).map Fin.val = I10.cell a := fun a => by
    rw [← image_cell_eq, htImg, hPrepEval]
  refine ⟨t, hSteps, htPC, htSzW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (image t).reg 0 = 0; rw [htImg, hPrepEval]
    exact (hStQS.2.2.1 0 (by decide)).trans hI9_0
  · change (image t).reg 1 = 1; rw [htImg, hPrepEval]
    exact (hStQS.2.2.1 1 (by decide)).trans hI9_1
  · change (image t).reg 2 = 64 * C.sb; rw [htImg, hPrepEval]
    exact (hStQS.2.2.1 2 (by decide)).trans hI9_2
  · have ha1 : 64 * C.sb + scND ≠ 64 * C.sb + scQStart := by unfold scND scQStart; omega
    have ha2 : 64 * C.sb + scND ≠ 64 * C.sb + scMD := by unfold scND scMD; omega
    rw [htCell]
    change I10.cell (64 * C.sb + scND) = some nD
    rw [hStQS.2.2.2.2 _ (by rw [hI9_2]; exact ha1)]
    change I9.cell (64 * C.sb + scND) = some nD
    rw [hStMD.2.2.2.2 _ (by rw [hI8_2]; exact ha2), hI8_c]
    rw [← hI6_2, hStND.2.2.2.1, hI6_9]
  · have ha1 : 64 * C.sb + scMD ≠ 64 * C.sb + scQStart := by unfold scMD scQStart; omega
    rw [htCell]
    change I10.cell (64 * C.sb + scMD) = some mD
    rw [hStQS.2.2.2.2 _ (by rw [hI9_2]; exact ha1)]
    change I9.cell (64 * C.sb + scMD) = some mD
    rw [← hI8_2, hStMD.2.2.2.1, hI8_11]
  · rw [htCell]
    change I10.cell (64 * C.sb + scQStart) = some (qStartFn C.S d)
    rw [← hI9_2, hStQS.2.2.2.1, hI9_10]
  · intro addr hND hMD hQS
    by_cases hWC : addr < workCap
    · apply data_eq_of_image_cell (by rw [hSz]; exact hWC) (by rw [htSzW]; exact hWC)
      rw [htCell]
      have ha1 := hStQS.2.2.2.2 addr (by rw [hI9_2]; exact hQS)
      have ha2 := hStMD.2.2.2.2 addr (by rw [hI8_2]; exact hMD)
      have ha3 := hI7_c addr hND
      change I10.cell addr = I0.cell addr
      rw [ha1]; change I9.cell addr = I0.cell addr
      rw [ha2, hI8_c, ha3]
    · rw [Array.getElem?_eq_none (by rw [htSzW]; omega),
        Array.getElem?_eq_none (by rw [hSz]; omega)]

private theorem nextIterOps_step {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d : Nat} (hdLt : d < C.Q)
    (hSz : s.data.size = workCap)
    (hpc : s.pc = offNextIter bits C.hWide)
    (hr0 : (reg s rZero).val = 0) (hr1 : (reg s rOne).val = 1) (hrN : (reg s rN).val = 64 * C.sb)
    (hScrD : (s.data[64 * C.sb + scD]?).map Fin.val = some d)
    (hScrDirPtr : (s.data[64 * C.sb + scDirPtr]?).map Fin.val = some (C.sb + C.dirRel + 2 * d)) :
    ∃ t, Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input ((nextIterOps (bits := bits) C.hWide).length + 1) s t ∧
      t.pc = offIter bits C.hWide ∧
      t.data.size = workCap ∧
      (reg t rZero).val = 0 ∧
      (reg t rOne).val = 1 ∧
      (reg t rN).val = 64 * C.sb ∧
      (t.data[64 * C.sb + scD]?).map Fin.val = some (d + 1) ∧
      (t.data[64 * C.sb + scDirPtr]?).map Fin.val = some (C.sb + C.dirRel + 2 * (d + 1)) ∧
      (∀ addr, addr ≠ 64 * C.sb + scD → addr ≠ 64 * C.sb + scDirPtr → t.data[addr]? = s.data[addr]?) := by
  have hWide := C.hWide
  have hScrFit := C.scrFits.1
  have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWC : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hQLe : C.Q ≤ C.n := C.hQLe
  have hQPos : 1 ≤ C.Q := C.hQPos
  have hRetLt := C.retBase_lt
  have hDirLe := C.dirRel_le
  let I0 := image s
  have hI0_0 : I0.reg 0 = 0 := hr0
  have hI0_1 : I0.reg 1 = 1 := hr1
  have hI0_2 : I0.reg 2 = 64 * C.sb := hrN
  have hLD := loadOffOps_spec (workCap := workCap) hWide 2 3 14 (by decide) scD (by decide) I0
    (by rw [hI0_2]; unfold scD; omega) (by rw [hI0_2]; unfold scD; omega) (by rw [hI0_2]; exact hScrD)
  let I1 := eval (loadOffOps hWide 2 3 14 scD (by decide)) I0
  have hI1_0 : I1.reg 0 = 0 := by rw [hLD.2.2.2.1 0 (by decide) (by decide), hI0_0]
  have hI1_1 : I1.reg 1 = 1 := by rw [hLD.2.2.2.1 1 (by decide) (by decide), hI0_1]
  have hI1_2 : I1.reg 2 = 64 * C.sb := by rw [hLD.2.2.2.1 2 (by decide) (by decide), hI0_2]
  have hI1_3 : I1.reg 3 = d := hLD.2.1
  have hI1_c : I1.cell = I0.cell := hLD.2.2.2.2
  have hLPtr := loadOffOps_spec (workCap := workCap) hWide 2 4 14 (by decide) scDirPtr (by decide) I1
    (by rw [hI1_2]; unfold scDirPtr; omega) (by rw [hI1_2]; unfold scDirPtr; omega)
    (by rw [hI1_2, hI1_c]; exact hScrDirPtr)
  let I2 := eval (loadOffOps hWide 2 4 14 scDirPtr (by decide)) I1
  have hI2_0 : I2.reg 0 = 0 := by rw [hLPtr.2.2.2.1 0 (by decide) (by decide), hI1_0]
  have hI2_1 : I2.reg 1 = 1 := by rw [hLPtr.2.2.2.1 1 (by decide) (by decide), hI1_1]
  have hI2_2 : I2.reg 2 = 64 * C.sb := by rw [hLPtr.2.2.2.1 2 (by decide) (by decide), hI1_2]
  have hI2_3 : I2.reg 3 = d := by rw [hLPtr.2.2.2.1 3 (by decide) (by decide), hI1_3]
  have hI2_4 : I2.reg 4 = C.sb + C.dirRel + 2 * d := hLPtr.2.1
  have hI2_c : I2.cell = I0.cell := by rw [hLPtr.2.2.2.2, hI1_c]
  let m1 : List (Op bits) := [.add 3 3 1, .add 4 4 1, .add 4 4 1]
  have hm1Fits : Fits workCap m1 I2 := by
    simp only [m1, Fits, Op.fits, Op.eval,
      setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, hI2_1, hI2_3, hI2_4]
    refine ⟨by omega, by omega, by omega, trivial⟩
  let I3 := eval m1 I2
  have hI3_0 : I3.reg 0 = 0 := by simp [I3, m1, eval, Op.eval, setReg_reg_ite, hI2_0]
  have hI3_1 : I3.reg 1 = 1 := by simp [I3, m1, eval, Op.eval, setReg_reg_ite, hI2_1]
  have hI3_2 : I3.reg 2 = 64 * C.sb := by simp [I3, m1, eval, Op.eval, setReg_reg_ite, hI2_2]
  have hI3_3 : I3.reg 3 = d + 1 := by simp [I3, m1, eval, Op.eval, setReg_reg_ite, hI2_1, hI2_3]
  have hI3_4 : I3.reg 4 = C.sb + C.dirRel + 2 * (d + 1) := by
    simp only [I3, m1, eval, List.foldl_cons, List.foldl_nil, Op.eval,
      setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, hI2_1, hI2_4]; omega
  have hI3_c : I3.cell = I0.cell := by simp [I3, m1, eval, Op.eval, image_setReg_cell, hI2_c]
  have hStD := storeOffOps_spec (workCap := workCap) hWide 2 3 14 (by decide) (by decide) scD (by decide) I3
    (by rw [hI3_2]; unfold scD; omega) (by rw [hI3_2]; unfold scD; omega)
  let I4 := eval (storeOffOps hWide 2 3 14 scD (by decide)) I3
  have hI4_0 : I4.reg 0 = 0 := by rw [hStD.2.2.1 0 (by decide), hI3_0]
  have hI4_1 : I4.reg 1 = 1 := by rw [hStD.2.2.1 1 (by decide), hI3_1]
  have hI4_2 : I4.reg 2 = 64 * C.sb := by rw [hStD.2.2.1 2 (by decide), hI3_2]
  have hI4_4 : I4.reg 4 = C.sb + C.dirRel + 2 * (d + 1) := by rw [hStD.2.2.1 4 (by decide), hI3_4]
  have hStPtr := storeOffOps_spec (workCap := workCap) hWide 2 4 14 (by decide) (by decide) scDirPtr (by decide) I4
    (by rw [hI4_2]; unfold scDirPtr; omega) (by rw [hI4_2]; unfold scDirPtr; omega)
  let I5 := eval (storeOffOps hWide 2 4 14 scDirPtr (by decide)) I4
  have hFullFits : Fits workCap (nextIterOps hWide) I0 := by
    dsimp only [nextIterOps]
    rw [fits_append]; refine ⟨?_, hStPtr.1⟩
    rw [fits_append]; refine ⟨?_, hStD.1⟩
    rw [fits_append]; refine ⟨?_, hm1Fits⟩
    rw [fits_append]; exact ⟨hLD.1, hLPtr.1⟩
  have hFullEval : eval (nextIterOps hWide) I0 = I5 := by
    dsimp only [nextIterOps]; simp only [eval_append]; rfl
  have hIterLt : offIter bits C.hWide < (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc
      offPrepDesc offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
      offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
      offCopySrc offSetupPre offLarge offPrep; omega
  have hNextFit : offNextIter bits C.hWide + ((nextIterOps (bits := bits) C.hWide).length + 1) ≤
      (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi; omega
  obtain ⟨t, hSteps, htPC, htSz, htImg⟩ :=
    steps_opsBlock C.input hPl.pNextIter hNextFit hIterLt hpc hFullFits
  have htSzW : t.data.size = workCap := by rw [htSz, hSz]
  have htCell : ∀ a, (t.data[a]?).map Fin.val = I5.cell a := fun a => by
    rw [← image_cell_eq, htImg, hFullEval]
  refine ⟨t, hSteps, htPC, htSzW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (image t).reg 0 = 0; rw [htImg, hFullEval]
    exact (hStPtr.2.2.1 0 (by decide)).trans hI4_0
  · change (image t).reg 1 = 1; rw [htImg, hFullEval]
    exact (hStPtr.2.2.1 1 (by decide)).trans hI4_1
  · change (image t).reg 2 = 64 * C.sb; rw [htImg, hFullEval]
    exact (hStPtr.2.2.1 2 (by decide)).trans hI4_2
  · have hne : 64 * C.sb + scD ≠ 64 * C.sb + scDirPtr := by unfold scD scDirPtr; omega
    rw [htCell]
    change I5.cell (64 * C.sb + scD) = some (d + 1)
    rw [hStPtr.2.2.2.2 _ (by rw [hI4_2]; exact hne)]
    change I4.cell (64 * C.sb + scD) = some (d + 1)
    rw [← hI3_2, hStD.2.2.2.1, hI3_3]
  · rw [htCell]
    change I5.cell (64 * C.sb + scDirPtr) = some (C.sb + C.dirRel + 2 * (d + 1))
    rw [← hI4_2, hStPtr.2.2.2.1, hI4_4]
  · intro addr hD hPtr
    by_cases hWC : addr < workCap
    · apply data_eq_of_image_cell (by rw [hSz]; exact hWC) (by rw [htSzW]; exact hWC)
      rw [htCell]
      change I5.cell addr = I0.cell addr
      rw [hStPtr.2.2.2.2 addr (by rw [hI4_2]; exact hPtr)]
      change I4.cell addr = I0.cell addr
      rw [hStD.2.2.2.2 addr (by rw [hI3_2]; exact hD), hI3_c]
    · rw [Array.getElem?_eq_none (by rw [htSzW]; omega), Array.getElem?_eq_none (by rw [hSz]; omega)]

private theorem step_small_iter {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d steps retCur : Nat} (hInv : OwnerInv C s d steps retCur)
    (hdLt : d < C.Q) (hSmall : (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount < 3) :
    ∃ s' steps',
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input steps' s s' ∧
      OwnerInv C s' (d + 1) (steps + steps') retCur := by
  have hWide := C.hWide
  have hScrFit := C.scrFits.1
  have hWCLt := C.hWCLt
  have hIterBound : offIter bits C.hWide + 7 ≤ (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc
      offPrepDesc offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
      offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
      offCopySrc offSetupPre offLarge offPrep; omega
  have hPrepLt : offPrep bits C.hWide < (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc
      offPrepDesc offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
      offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
      offCopySrc offSetupPre offLarge; omega
  have hLargeBound : offLarge bits C.hWide + 5 ≤ (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc
      offPrepDesc offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
      offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
      offCopySrc offSetupPre; omega
  have hNextLt : offNextIter bits C.hWide < (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi; omega
  obtain ⟨s1, hSt1, hs1PC, hs1Data, hs1R0, hs1R1, hs1RN⟩ :=
    step_iterCheck_lt hWide C.input hPl.pIterCheck hIterBound hPrepLt hInv.pc_eq
      hInv.r0_zero hInv.r1_one hInv.rN_scr hInv.scrD hInv.scrQ (by unfold scD; omega) hdLt
  obtain ⟨s2, hSt2, hs2PC, hs2Sz, hs2R0, hs2R1, hs2RN, hs2ND, _, _, hs2Fr⟩ :=
    prepOps_step C hPl (by rw [hs1Data]; exact hInv.data_sz) hs1PC hs1R0 hs1R1 hs1RN
      (by rw [hs1Data]; exact hInv.scrN) (by rw [hs1Data]; exact hInv.scrQ)
      (by rw [hs1Data]; exact hInv.scrSb) (by rw [hs1Data]; exact hInv.scrEmitBase)
      (by rw [hs1Data]; exact hInv.scrD)
      (fun addr ha => by rw [hs1Data]; exact hInv.frame_prefix addr ha) hdLt
  obtain ⟨s3, hSt3, hs3PC, hs3Data, hs3R0, hs3R1, hs3RN⟩ :=
    step_largeCheck_lt hWide C.input hPl.pLargeCheck hLargeBound hNextLt hs2PC
      hs2R0 hs2R1 hs2RN hs2ND (by unfold scND; omega) hSmall
  have hFr23 : ∀ addr, addr ≠ 64 * C.sb + scND → addr ≠ 64 * C.sb + scMD →
      addr ≠ 64 * C.sb + scQStart → s3.data[addr]? = s.data[addr]? := fun addr a b c => by
    rw [hs3Data, hs2Fr addr a b c, hs1Data]
  have hs3D : (s3.data[64 * C.sb + scD]?).map Fin.val = some d := by
    rw [hFr23 _ (by unfold scD scND; omega) (by unfold scD scMD; omega) (by unfold scD scQStart; omega)]
    exact hInv.scrD
  have hs3Ptr : (s3.data[64 * C.sb + scDirPtr]?).map Fin.val = some (C.sb + C.dirRel + 2 * d) := by
    rw [hFr23 _ (by unfold scDirPtr scND; omega) (by unfold scDirPtr scMD; omega) (by unfold scDirPtr scQStart; omega)]
    exact hInv.scrDirPtr
  obtain ⟨s4, hSt4, hs4PC, hs4Sz, hs4R0, hs4R1, hs4RN, hs4D, hs4Ptr, hs4Fr⟩ :=
    nextIterOps_step C hPl hdLt (by rw [hs3Data, hs2Sz]) hs3PC hs3R0 hs3R1 hs3RN hs3D hs3Ptr
  have hKeep : ∀ addr, addr < 64 * C.sb + 12 → addr ≠ 64 * C.sb + 8 → addr ≠ 64 * C.sb + 9 →
      s4.data[addr]? = s.data[addr]? := fun addr ha h8 h9 => by
    rw [hs4Fr addr (by unfold scD; exact h8) (by unfold scDirPtr; exact h9),
      hFr23 addr (by unfold scND; omega) (by unfold scMD; omega) (by unfold scQStart; omega)]
  have hKeepVM : ∀ addr, 64 * C.sb + 18 ≤ addr → addr < 64 * C.sb + 21 → s4.data[addr]? = s.data[addr]? :=
    fun addr hlo hhi => by
      rw [hs4Fr addr (by unfold scD; omega) (by unfold scDirPtr; omega),
        hFr23 addr (by unfold scND; omega) (by unfold scMD; omega) (by unfold scQStart; omega)]
  have hRetLt := C.retBase_lt
  have hUnit : largeUnitSum C.S (d + 1) = largeUnitSum C.S d := by
    simp only [largeUnitSum, ownerN_eq_vertexCount C.S hdLt, ite_eq_right (Nat.not_le_of_lt hSmall), Nat.add_zero]
  have hVert : largeVertSum C.S (d + 1) = largeVertSum C.S d := by
    simp only [largeVertSum, ownerN_eq_vertexCount C.S hdLt, ite_eq_right (Nat.not_le_of_lt hSmall), Nat.add_zero]
  have hPrepLen := prepOps_len_le C.hWide
  have hNextLen := nextIterOps_len_le C.hWide
  refine ⟨s4, 7 + ((prepOps (bits := bits) C.hWide).length + 1) + 5 +
      ((nextIterOps (bits := bits) C.hWide).length + 1),
    ((hSt1.append hSt2).append hSt3).append hSt4, ?_⟩
  refine
    { d_le := hdLt
      pc_eq := hs4PC
      data_sz := hs4Sz
      r0_zero := hs4R0
      r1_one := hs4R1
      rN_scr := hs4RN
      scrN := by rw [hKeep _ (by unfold scN; omega) (by unfold scN; omega) (by unfold scN; omega)]; exact hInv.scrN
      scrM := by rw [hKeep _ (by unfold scM; omega) (by unfold scM; omega) (by unfold scM; omega)]; exact hInv.scrM
      scrRoot := by rw [hKeep _ (by unfold scRoot; omega) (by unfold scRoot; omega) (by unfold scRoot; omega)]; exact hInv.scrRoot
      scrQ := by rw [hKeep _ (by unfold scQ; omega) (by unfold scQ; omega) (by unfold scQ; omega)]; exact hInv.scrQ
      scrTreeBase := by rw [hKeep _ (by unfold scTreeBase; omega) (by unfold scTreeBase; omega) (by unfold scTreeBase; omega)]; exact hInv.scrTreeBase
      scrEmitBase := by rw [hKeep _ (by unfold scEmitBase; omega) (by unfold scEmitBase; omega) (by unfold scEmitBase; omega)]; exact hInv.scrEmitBase
      scrLoopBase := by rw [hKeep _ (by unfold scLoopBase; omega) (by unfold scLoopBase; omega) (by unfold scLoopBase; omega)]; exact hInv.scrLoopBase
      scrSb := by rw [hKeep _ (by unfold scSb; omega) (by unfold scSb; omega) (by unfold scSb; omega)]; exact hInv.scrSb
      scrD := hs4D
      scrDirPtr := hs4Ptr
      scrRetBase := by rw [hKeep _ (by unfold scRetBase; omega) (by unfold scRetBase; omega) (by unfold scRetBase; omega)]; exact hInv.scrRetBase
      scrRetCur := by rw [hKeep _ (by unfold scRetCur; omega) (by unfold scRetCur; omega) (by unfold scRetCur; omega)]; exact hInv.scrRetCur
      scrInBaseVM := by rw [hKeepVM _ (by unfold scInBaseVM; omega) (by unfold scInBaseVM; omega)]; exact hInv.scrInBaseVM
      scrWorkBaseVM := by rw [hKeepVM _ (by unfold scWorkBaseVM; omega) (by unfold scWorkBaseVM; omega)]; exact hInv.scrWorkBaseVM
      scrRegBaseVM := by rw [hKeepVM _ (by unfold scRegBaseVM; omega) (by unfold scRegBaseVM; omega)]; exact hInv.scrRegBaseVM
      frame_prefix := fun addr ha => by rw [hKeep addr (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega)]; exact hInv.frame_prefix addr ha
      dir_small := fun d' hd' _ => by
        by_cases hEq : d' = ⟨d, hdLt⟩
        · subst hEq
          have hf := hInv.dir_future d (Nat.le_refl d) hdLt
          rw [hKeep _ (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega),
            hKeep _ (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega)]
          exact hf
        · have hdPrev : d'.val < d := by
            have : d'.val ≠ d := fun h => hEq (Fin.ext h)
            omega
          have hSm := hInv.dir_small d' hdPrev ‹_›
          rw [hKeep _ (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega),
            hKeep _ (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega)]
          exact hSm
      dir_large := fun d' hd' => by
        by_cases hEq : d' = ⟨d, hdLt⟩
        · subst hEq; intro hBig; exact absurd hBig (Nat.not_le_of_lt hSmall)
        · have hdPrev : d'.val < d := by
            have : d'.val ≠ d := fun h => hEq (Fin.ext h)
            omega
          have hRetScr := hInv.retCur_lt_scr
          exact ownerRetainedWitness_mono (hInv.dir_large d' hdPrev) (Nat.le_refl _)
            ⟨hKeep _ (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega),
             hKeep _ (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega)⟩
            (fun addr _ hhi => hKeep addr (by omega) (by omega) (by omega))
      dir_future := fun j hj1 hj2 => by
        rw [hKeep _ (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega),
          hKeep _ (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega) (by unfold OwnerLoopCtx.retBase at *; omega)]
        exact hInv.dir_future j (by omega) hj2
      retBase_le := hInv.retBase_le
      retCur_bound := by rw [hVert]; exact hInv.retCur_bound
      retCur_lt_scr := hInv.retCur_lt_scr
      steps_bound := by
        rw [hUnit]
        have := hInv.steps_bound
        omega }

private theorem epi_finishes {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {steps retCur : Nat} (hInv : OwnerInv C s C.Q steps retCur) :
    ∃ t total,
      total ≤ 7 + ((epiOps (bits := bits) C.hWide).length + 1) ∧
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input total s t ∧
      t.pc = offHalt bits C.hWide ∧
      t.data = s.data ∧
      ConstRegs C.n C.g'.arcCount C.r.val t ∧
      (reg t r5).val = C.Q ∧
      (reg t r6).val = C.treeBase ∧
      (reg t r8).val = retCur - C.retBase ∧
      (reg t r9).val = C.sb := by
  have hWide := C.hWide
  have hScrFit := C.scrFits.1
  have hWCLt := C.hWCLt
  have hIterBound : offIter bits C.hWide + 7 ≤ (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc
      offPrepDesc offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead
      offPrepRawHead offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead
      offCopySrc offSetupPre offLarge offPrep; omega
  have hEpiLt : offEpi bits C.hWide < (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt; omega
  have hHaltLt : offHalt bits C.hWide < (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; omega
  obtain ⟨s1, hSt1, hs1PC, hs1Data, hs1R0, hs1R1, hs1RN⟩ :=
    step_iterCheck_ge hWide C.input hPl.pIterCheck hIterBound hEpiLt hInv.pc_eq
      hInv.r0_zero hInv.r1_one hInv.rN_scr hInv.scrD hInv.scrQ (by unfold scD; omega) (Nat.le_refl C.Q)
  let I0 := image s1
  have hI0_0 : I0.reg 0 = 0 := hs1R0
  have hI0_1 : I0.reg 1 = 1 := hs1R1
  have hI0_2 : I0.reg 2 = 64 * C.sb := hs1RN
  have hcEq : ∀ a, I0.cell a = (s.data[a]?).map Fin.val := fun a => by simp [I0, image_cell_eq, hs1Data]
  have hL_M := loadOffOps_spec (workCap := workCap) hWide 2 3 14 (by decide) scM (by decide) I0
    (by rw [hI0_2]; unfold scM; omega) (by rw [hI0_2]; unfold scM; omega) (by rw [hI0_2, hcEq]; exact hInv.scrM)
  let I1 := eval (loadOffOps hWide 2 3 14 scM (by decide)) I0
  have hI1_0 : I1.reg 0 = 0 := by rw [hL_M.2.2.2.1 0 (by decide) (by decide), hI0_0]
  have hI1_1 : I1.reg 1 = 1 := by rw [hL_M.2.2.2.1 1 (by decide) (by decide), hI0_1]
  have hI1_2 : I1.reg 2 = 64 * C.sb := by rw [hL_M.2.2.2.1 2 (by decide) (by decide), hI0_2]
  have hI1_3 : I1.reg 3 = C.g'.arcCount := hL_M.2.1
  have hI1_c : I1.cell = I0.cell := hL_M.2.2.2.2
  have hL_Root := loadOffOps_spec (workCap := workCap) hWide 2 4 14 (by decide) scRoot (by decide) I1
    (by rw [hI1_2]; unfold scRoot; omega) (by rw [hI1_2]; unfold scRoot; omega) (by rw [hI1_2, hI1_c, hcEq]; exact hInv.scrRoot)
  let I2 := eval (loadOffOps hWide 2 4 14 scRoot (by decide)) I1
  have hI2_0 : I2.reg 0 = 0 := by rw [hL_Root.2.2.2.1 0 (by decide) (by decide), hI1_0]
  have hI2_1 : I2.reg 1 = 1 := by rw [hL_Root.2.2.2.1 1 (by decide) (by decide), hI1_1]
  have hI2_2 : I2.reg 2 = 64 * C.sb := by rw [hL_Root.2.2.2.1 2 (by decide) (by decide), hI1_2]
  have hI2_3 : I2.reg 3 = C.g'.arcCount := by rw [hL_Root.2.2.2.1 3 (by decide) (by decide), hI1_3]
  have hI2_4 : I2.reg 4 = C.r.val := hL_Root.2.1
  have hI2_c : I2.cell = I0.cell := by rw [hL_Root.2.2.2.2, hI1_c]
  have hL_Q := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scQ (by decide) I2
    (by rw [hI2_2]; unfold scQ; omega) (by rw [hI2_2]; unfold scQ; omega) (by rw [hI2_2, hI2_c, hcEq]; exact hInv.scrQ)
  let I3 := eval (loadOffOps hWide 2 5 14 scQ (by decide)) I2
  have hI3_0 : I3.reg 0 = 0 := by rw [hL_Q.2.2.2.1 0 (by decide) (by decide), hI2_0]
  have hI3_1 : I3.reg 1 = 1 := by rw [hL_Q.2.2.2.1 1 (by decide) (by decide), hI2_1]
  have hI3_2 : I3.reg 2 = 64 * C.sb := by rw [hL_Q.2.2.2.1 2 (by decide) (by decide), hI2_2]
  have hI3_3 : I3.reg 3 = C.g'.arcCount := by rw [hL_Q.2.2.2.1 3 (by decide) (by decide), hI2_3]
  have hI3_4 : I3.reg 4 = C.r.val := by rw [hL_Q.2.2.2.1 4 (by decide) (by decide), hI2_4]
  have hI3_5 : I3.reg 5 = C.Q := hL_Q.2.1
  have hI3_c : I3.cell = I0.cell := by rw [hL_Q.2.2.2.2, hI2_c]
  have hL_Tree := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scTreeBase (by decide) I3
    (by rw [hI3_2]; unfold scTreeBase; omega) (by rw [hI3_2]; unfold scTreeBase; omega) (by rw [hI3_2, hI3_c, hcEq]; exact hInv.scrTreeBase)
  let I4 := eval (loadOffOps hWide 2 6 14 scTreeBase (by decide)) I3
  have hI4_0 : I4.reg 0 = 0 := by rw [hL_Tree.2.2.2.1 0 (by decide) (by decide), hI3_0]
  have hI4_1 : I4.reg 1 = 1 := by rw [hL_Tree.2.2.2.1 1 (by decide) (by decide), hI3_1]
  have hI4_2 : I4.reg 2 = 64 * C.sb := by rw [hL_Tree.2.2.2.1 2 (by decide) (by decide), hI3_2]
  have hI4_3 : I4.reg 3 = C.g'.arcCount := by rw [hL_Tree.2.2.2.1 3 (by decide) (by decide), hI3_3]
  have hI4_4 : I4.reg 4 = C.r.val := by rw [hL_Tree.2.2.2.1 4 (by decide) (by decide), hI3_4]
  have hI4_5 : I4.reg 5 = C.Q := by rw [hL_Tree.2.2.2.1 5 (by decide) (by decide), hI3_5]
  have hI4_6 : I4.reg 6 = C.treeBase := hL_Tree.2.1
  have hI4_c : I4.cell = I0.cell := by rw [hL_Tree.2.2.2.2, hI3_c]
  have hL_Sb := loadOffOps_spec (workCap := workCap) hWide 2 9 14 (by decide) scSb (by decide) I4
    (by rw [hI4_2]; unfold scSb; omega) (by rw [hI4_2]; unfold scSb; omega) (by rw [hI4_2, hI4_c, hcEq]; exact hInv.scrSb)
  let I5 := eval (loadOffOps hWide 2 9 14 scSb (by decide)) I4
  have hI5_0 : I5.reg 0 = 0 := by rw [hL_Sb.2.2.2.1 0 (by decide) (by decide), hI4_0]
  have hI5_1 : I5.reg 1 = 1 := by rw [hL_Sb.2.2.2.1 1 (by decide) (by decide), hI4_1]
  have hI5_2 : I5.reg 2 = 64 * C.sb := by rw [hL_Sb.2.2.2.1 2 (by decide) (by decide), hI4_2]
  have hI5_3 : I5.reg 3 = C.g'.arcCount := by rw [hL_Sb.2.2.2.1 3 (by decide) (by decide), hI4_3]
  have hI5_4 : I5.reg 4 = C.r.val := by rw [hL_Sb.2.2.2.1 4 (by decide) (by decide), hI4_4]
  have hI5_5 : I5.reg 5 = C.Q := by rw [hL_Sb.2.2.2.1 5 (by decide) (by decide), hI4_5]
  have hI5_6 : I5.reg 6 = C.treeBase := by rw [hL_Sb.2.2.2.1 6 (by decide) (by decide), hI4_6]
  have hI5_9 : I5.reg 9 = C.sb := hL_Sb.2.1
  have hI5_c : I5.cell = I0.cell := by rw [hL_Sb.2.2.2.2, hI4_c]
  have hL_RetB := loadOffOps_spec (workCap := workCap) hWide 2 10 14 (by decide) scRetBase (by decide) I5
    (by rw [hI5_2]; unfold scRetBase; omega) (by rw [hI5_2]; unfold scRetBase; omega) (by rw [hI5_2, hI5_c, hcEq]; exact hInv.scrRetBase)
  let I6 := eval (loadOffOps hWide 2 10 14 scRetBase (by decide)) I5
  have hI6_0 : I6.reg 0 = 0 := by rw [hL_RetB.2.2.2.1 0 (by decide) (by decide), hI5_0]
  have hI6_1 : I6.reg 1 = 1 := by rw [hL_RetB.2.2.2.1 1 (by decide) (by decide), hI5_1]
  have hI6_2 : I6.reg 2 = 64 * C.sb := by rw [hL_RetB.2.2.2.1 2 (by decide) (by decide), hI5_2]
  have hI6_3 : I6.reg 3 = C.g'.arcCount := by rw [hL_RetB.2.2.2.1 3 (by decide) (by decide), hI5_3]
  have hI6_4 : I6.reg 4 = C.r.val := by rw [hL_RetB.2.2.2.1 4 (by decide) (by decide), hI5_4]
  have hI6_5 : I6.reg 5 = C.Q := by rw [hL_RetB.2.2.2.1 5 (by decide) (by decide), hI5_5]
  have hI6_6 : I6.reg 6 = C.treeBase := by rw [hL_RetB.2.2.2.1 6 (by decide) (by decide), hI5_6]
  have hI6_9 : I6.reg 9 = C.sb := by rw [hL_RetB.2.2.2.1 9 (by decide) (by decide), hI5_9]
  have hI6_10 : I6.reg 10 = C.retBase := hL_RetB.2.1
  have hI6_c : I6.cell = I0.cell := by rw [hL_RetB.2.2.2.2, hI5_c]
  have hL_RetC := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scRetCur (by decide) I6
    (by rw [hI6_2]; unfold scRetCur; omega) (by rw [hI6_2]; unfold scRetCur; omega) (by rw [hI6_2, hI6_c, hcEq]; exact hInv.scrRetCur)
  let I7 := eval (loadOffOps hWide 2 11 14 scRetCur (by decide)) I6
  have hI7_0 : I7.reg 0 = 0 := by rw [hL_RetC.2.2.2.1 0 (by decide) (by decide), hI6_0]
  have hI7_1 : I7.reg 1 = 1 := by rw [hL_RetC.2.2.2.1 1 (by decide) (by decide), hI6_1]
  have hI7_2 : I7.reg 2 = 64 * C.sb := by rw [hL_RetC.2.2.2.1 2 (by decide) (by decide), hI6_2]
  have hI7_3 : I7.reg 3 = C.g'.arcCount := by rw [hL_RetC.2.2.2.1 3 (by decide) (by decide), hI6_3]
  have hI7_4 : I7.reg 4 = C.r.val := by rw [hL_RetC.2.2.2.1 4 (by decide) (by decide), hI6_4]
  have hI7_5 : I7.reg 5 = C.Q := by rw [hL_RetC.2.2.2.1 5 (by decide) (by decide), hI6_5]
  have hI7_6 : I7.reg 6 = C.treeBase := by rw [hL_RetC.2.2.2.1 6 (by decide) (by decide), hI6_6]
  have hI7_9 : I7.reg 9 = C.sb := by rw [hL_RetC.2.2.2.1 9 (by decide) (by decide), hI6_9]
  have hI7_10 : I7.reg 10 = C.retBase := by rw [hL_RetC.2.2.2.1 10 (by decide) (by decide), hI6_10]
  have hI7_11 : I7.reg 11 = retCur := hL_RetC.2.1
  have hI7_c : I7.cell = I0.cell := by rw [hL_RetC.2.2.2.2, hI6_c]
  have hSubFit : Fits workCap ([Op.subtract (bits := bits) 8 11 10]) I7 := by
    simp only [Fits, Op.fits, hI7_10, hI7_11]; exact ⟨hInv.retBase_le, trivial⟩
  let I8 := eval ([Op.subtract (bits := bits) 8 11 10]) I7
  have hI8_0 : I8.reg 0 = 0 := by simp [I8, eval, Op.eval, setReg_reg_ite, hI7_0]
  have hI8_1 : I8.reg 1 = 1 := by simp [I8, eval, Op.eval, setReg_reg_ite, hI7_1]
  have hI8_2 : I8.reg 2 = 64 * C.sb := by simp [I8, eval, Op.eval, setReg_reg_ite, hI7_2]
  have hI8_3 : I8.reg 3 = C.g'.arcCount := by simp [I8, eval, Op.eval, setReg_reg_ite, hI7_3]
  have hI8_4 : I8.reg 4 = C.r.val := by simp [I8, eval, Op.eval, setReg_reg_ite, hI7_4]
  have hI8_5 : I8.reg 5 = C.Q := by simp [I8, eval, Op.eval, setReg_reg_ite, hI7_5]
  have hI8_6 : I8.reg 6 = C.treeBase := by simp [I8, eval, Op.eval, setReg_reg_ite, hI7_6]
  have hI8_8 : I8.reg 8 = retCur - C.retBase := by
    simp [I8, eval, Op.eval, setReg_reg_ite, hI7_10, hI7_11]
  have hI8_9 : I8.reg 9 = C.sb := by simp [I8, eval, Op.eval, setReg_reg_ite, hI7_9]
  have hI8_c : I8.cell = I0.cell := by simp [I8, eval, Op.eval, image_setReg_cell, hI7_c]
  have hL_N := loadOffOps_spec (workCap := workCap) hWide 2 2 14 (by decide) scN (by decide) I8
    (by rw [hI8_2]; unfold scN; omega) (by rw [hI8_2]; unfold scN; omega) (by rw [hI8_2, hI8_c, hcEq]; exact hInv.scrN)
  let I9 := eval (loadOffOps hWide 2 2 14 scN (by decide)) I8
  have hEpiFits : Fits workCap (epiOps hWide) I0 := by
    dsimp only [epiOps]
    rw [fits_append]; refine ⟨?_, hL_N.1⟩
    rw [fits_append]; refine ⟨?_, hSubFit⟩
    rw [fits_append]; refine ⟨?_, hL_RetC.1⟩
    rw [fits_append]; refine ⟨?_, hL_RetB.1⟩
    rw [fits_append]; refine ⟨?_, hL_Sb.1⟩
    rw [fits_append]; refine ⟨?_, hL_Tree.1⟩
    rw [fits_append]; refine ⟨?_, hL_Q.1⟩
    rw [fits_append]; exact ⟨hL_M.1, hL_Root.1⟩
  have hEpiEval : eval (epiOps hWide) I0 = I9 := by
    dsimp only [epiOps]; simp only [eval_append]; rfl
  have hEpiFit : offEpi bits C.hWide + ((epiOps (bits := bits) C.hWide).length + 1) ≤
      (realOwnerCode (hi := hi) hw C.hWide C.hW5k).size := by
    rw [hPl.code_size]; unfold offHalt; omega
  obtain ⟨t, hSt2, htPC, htSz, htImg⟩ :=
    steps_opsBlock C.input hPl.pEpi hEpiFit hHaltLt hs1PC hEpiFits
  have htData : t.data = s.data := by
    apply Array.ext
    · rw [htSz, hs1Data]
    · intro idx hi1 hi2
      have hOpt := data_eq_of_image_cell hi2 hi1 (by
        change (image t).cell idx = (image s).cell idx
        rw [htImg, hEpiEval, hL_N.2.2.2.2, hI8_c]
        exact hcEq idx)
      rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hOpt
      simpa using hOpt
  refine ⟨t, 7 + ((epiOps (bits := bits) C.hWide).length + 1), Nat.le_refl _,
    hSt1.append hSt2, htPC, htData, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { zero := by change (image t).reg 0 = 0; rw [htImg, hEpiEval, hL_N.2.2.2.1 0 (by decide) (by decide), hI8_0]
        one := by change (image t).reg 1 = 1; rw [htImg, hEpiEval, hL_N.2.2.2.1 1 (by decide) (by decide), hI8_1]
        nVal := by change (image t).reg 2 = C.n; rw [htImg, hEpiEval]; exact hL_N.2.1
        mVal := by change (image t).reg 3 = C.g'.arcCount; rw [htImg, hEpiEval, hL_N.2.2.2.1 3 (by decide) (by decide), hI8_3]
        rootVal := by change (image t).reg 4 = C.r.val; rw [htImg, hEpiEval, hL_N.2.2.2.1 4 (by decide) (by decide), hI8_4] }
  · change (image t).reg 5 = C.Q; rw [htImg, hEpiEval, hL_N.2.2.2.1 5 (by decide) (by decide), hI8_5]
  · change (image t).reg 6 = C.treeBase; rw [htImg, hEpiEval, hL_N.2.2.2.1 6 (by decide) (by decide), hI8_6]
  · change (image t).reg 8 = retCur - C.retBase; rw [htImg, hEpiEval, hL_N.2.2.2.1 8 (by decide) (by decide), hI8_8]
  · change (image t).reg 9 = C.sb; rw [htImg, hEpiEval, hL_N.2.2.2.1 9 (by decide) (by decide), hI8_9]

/-! ### Straight-line block specifications for `step_large_iter` -/

private theorem storeOffOps_cell_ite {bits workCap : Nat} (hWide : 5969 < 2 ^ bits)
    (b v t : Fin 15) (hTb : t ≠ b) (hTv : t ≠ v) (off : Nat) (hoff : off ≤ 5969) (I : Image)
    (hAddrWC : I.reg b + off < workCap) (hAddrBits : I.reg b + off < 2 ^ bits) (a : Nat) :
    (eval (storeOffOps hWide b v t off hoff) I).cell a =
      if a = I.reg b + off then some (I.reg v) else I.cell a := by
  have h := storeOffOps_spec (workCap := workCap) hWide b v t hTb hTv off hoff I hAddrWC hAddrBits
  by_cases ha : a = I.reg b + off
  · rw [ite_eq_left ha, ha]; exact h.2.2.2.1
  · rw [ite_eq_right ha]; exact h.2.2.2.2 a (by omega)

private theorem rawWorkCap_eq (n m : Nat) :
    RamForestProgram.RawBuild.rawWorkCap n m = 32 * n + 7 * m + 17 := by
  unfold RamForestProgram.RawBuild.rawWorkCap
  have := labelsBase_add_eq n m
  omega

private theorem setupPreOps_eq_parts {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    setupPreOps (bits := bits) hWide =
      setupPreP1 hWide ++ setupPreP2 hWide ++ setupPreP3 hWide ++ setupPreP4 hWide := rfl

private theorem setupPreP1_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (I0 : Image) {nD mD : Nat}
    (h0 : I0.reg 0 = 0) (h1 : I0.reg 1 = 1) (h2 : I0.reg 2 = 64 * C.sb)
    (hScrSb : I0.cell (64 * C.sb + scSb) = some C.sb)
    (hScrND : I0.cell (64 * C.sb + scND) = some nD)
    (hScrMD : I0.cell (64 * C.sb + scMD) = some mD)
    (hScrWork : I0.cell (64 * C.sb + scWorkBaseVM) = some (67 * C.sb))
    (hScrReg : I0.cell (64 * C.sb + scRegBaseVM) = some (66 * C.sb + 100)) :
    let J := eval (setupPreP1 (bits := bits) C.hWide) I0
    Fits workCap (setupPreP1 (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 4 = nD ∧ J.reg 5 = mD ∧ J.reg 6 = C.sb ∧ J.reg 11 = 67 * C.sb ∧
    (∀ k < 17, J.cell (66 * C.sb + 100 + k) = some 0) ∧
    (∀ a, a < 66 * C.sb + 100 ∨ 66 * C.sb + 117 ≤ a → J.cell a = I0.cell a) := by
  intro J
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge
  have hL0 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scRegBaseVM (by decide) I0
    (by rw [h2]; unfold scRegBaseVM; omega) (by rw [h2]; unfold scRegBaseVM; omega) (by rw [h2]; exact hScrReg)
  let I1 := eval (loadOffOps hWide 2 11 14 scRegBaseVM (by decide)) I0
  have hI1_0 : I1.reg 0 = 0 := by rw [hL0.2.2.2.1 0 (by decide) (by decide), h0]
  have hI1_1 : I1.reg 1 = 1 := by rw [hL0.2.2.2.1 1 (by decide) (by decide), h1]
  have hI1_2 : I1.reg 2 = 64 * C.sb := by rw [hL0.2.2.2.1 2 (by decide) (by decide), h2]
  have hI1_11 : I1.reg 11 = 66 * C.sb + 100 := hL0.2.1
  have hI1_c : I1.cell = I0.cell := hL0.2.2.2.2
  have hZR := zeroRegLoopOps_spec (bits := bits) (workCap := workCap) 17 I1 hI1_0 hI1_1
    (by rw [hI1_11]; omega) (by rw [hI1_11]; omega)
  let I2 := eval (zeroRegLoopOps (bits := bits)) I1
  have hI2_0 : I2.reg 0 = 0 := by
    change (eval (List.replicate 17 ([Op.store 11 0, Op.add 11 11 1] : List (Op bits))).flatten I1).reg 0 = 0
    rw [hZR.2.2.1 0 (by decide), hI1_0]
  have hI2_1 : I2.reg 1 = 1 := by
    change (eval (List.replicate 17 ([Op.store 11 0, Op.add 11 11 1] : List (Op bits))).flatten I1).reg 1 = 1
    rw [hZR.2.2.1 1 (by decide), hI1_1]
  have hI2_2 : I2.reg 2 = 64 * C.sb := by
    change (eval (List.replicate 17 ([Op.store 11 0, Op.add 11 11 1] : List (Op bits))).flatten I1).reg 2 = 64 * C.sb
    rw [hZR.2.2.1 2 (by decide), hI1_2]
  have hI2_zero : ∀ k < 17, I2.cell (66 * C.sb + 100 + k) = some 0 := by
    intro k hk
    change (eval (List.replicate 17 ([Op.store 11 0, Op.add 11 11 1] : List (Op bits))).flatten I1).cell _ = some 0
    rw [← hI1_11]; exact hZR.2.2.2.1 k hk
  have hI2_frame : ∀ a, a < 66 * C.sb + 100 ∨ 66 * C.sb + 117 ≤ a → I2.cell a = I0.cell a := by
    intro a ha
    change (eval (List.replicate 17 ([Op.store 11 0, Op.add 11 11 1] : List (Op bits))).flatten I1).cell a = I0.cell a
    rw [hZR.2.2.2.2 a (by rw [hI1_11]; omega), hI1_c]
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I2
    (by rw [hI2_2]; unfold scWorkBaseVM; omega) (by rw [hI2_2]; unfold scWorkBaseVM; omega)
    (by rw [hI2_2, hI2_frame _ (by unfold scWorkBaseVM; omega)]; exact hScrWork)
  let I3 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I2
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I3
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI2_2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI2_2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI2_2, hL1.2.2.2.2, hI2_frame _ (by unfold scSb; omega)]; exact hScrSb)
  let I4 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I3
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 4 14 (by decide) scND (by decide) I4
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI2_2]; unfold scND; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI2_2]; unfold scND; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI2_2,
      hL2.2.2.2.2, hL1.2.2.2.2, hI2_frame _ (by unfold scND; omega)]; exact hScrND)
  let I5 := eval (loadOffOps hWide 2 4 14 scND (by decide)) I4
  have hL4 := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scMD (by decide) I5
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI2_2]; unfold scMD; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI2_2]; unfold scMD; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI2_2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2,
      hI2_frame _ (by unfold scMD; omega)]; exact hScrMD)
  let I6 := eval (loadOffOps hWide 2 5 14 scMD (by decide)) I5
  have hEval : J = I6 := by
    unfold J setupPreP1; simp only [List.append_assoc, eval_append]; rfl
  have hFits : Fits workCap (setupPreP1 (bits := bits) C.hWide) I0 := by
    unfold setupPreP1; simp only [List.append_assoc]
    exact fits_append_of hL0.1 rfl <| fits_append_of hZR.1 rfl <|
      fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL3.1 rfl hL4.1
  have hI6_c : ∀ a, I6.cell a = I2.cell a := by
    intro a; change (eval (loadOffOps hWide 2 5 14 scMD (by decide)) I5).cell a = I2.cell a
    rw [hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEval, hL4.2.2.2.1 0 (by decide) (by decide), hL3.2.2.2.1 0 (by decide) (by decide),
      hL2.2.2.2.1 0 (by decide) (by decide), hL1.2.2.2.1 0 (by decide) (by decide), hI2_0]
  · rw [hEval, hL4.2.2.2.1 1 (by decide) (by decide), hL3.2.2.2.1 1 (by decide) (by decide),
      hL2.2.2.2.1 1 (by decide) (by decide), hL1.2.2.2.1 1 (by decide) (by decide), hI2_1]
  · rw [hEval, hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI2_2]
  · rw [hEval, hL4.2.2.2.1 4 (by decide) (by decide), hL3.2.1]
  · rw [hEval, hL4.2.1]
  · rw [hEval, hL4.2.2.2.1 6 (by decide) (by decide), hL3.2.2.2.1 6 (by decide) (by decide), hL2.2.1]
  · rw [hEval, hL4.2.2.2.1 11 (by decide) (by decide), hL3.2.2.2.1 11 (by decide) (by decide),
      hL2.2.2.2.1 11 (by decide) (by decide), hL1.2.1]
  · intro k hk; rw [hEval, hI6_c]; exact hI2_zero k hk
  · intro a ha; rw [hEval, hI6_c]; exact hI2_frame a ha

private theorem setupPreP2_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (I0 : Image) {nD mD : Nat} (hnD : nD ≤ C.n) (hmD : mD ≤ C.g'.arcCount)
    (h0 : I0.reg 0 = 0) (h1 : I0.reg 1 = 1) (h2 : I0.reg 2 = 64 * C.sb)
    (h4 : I0.reg 4 = nD) (h5 : I0.reg 5 = mD) (h6 : I0.reg 6 = C.sb) (h11 : I0.reg 11 = 67 * C.sb) :
    let J := eval (setupPreP2 (bits := bits) C.hWide) I0
    Fits workCap (setupPreP2 (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 4 = nD ∧ J.reg 5 = mD ∧ J.reg 6 = C.sb ∧ J.reg 11 = 67 * C.sb ∧
    J.reg 7 = 32 * nD + 7 * mD + 17 ∧
    J.reg 8 = 25 * nD + 7 * mD + 13 ∧
    J.reg 10 = 60 * C.sb ∧
    J.reg 12 = 56 * C.sb ∧
    J.reg 13 = 2 * C.sb + 60 ∧
    J.cell = I0.cell := by
  intro J
  have hWide := C.hWide; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge
  have hArcLe := C.hArcLe; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hM1 := mulConstOps_spec (bits := bits) (workCap := workCap) 7 4 (by decide) 32 (by decide) I0 (by rw [h4]; omega)
  let I1 := eval (mulConstOps (bits := bits) 7 4 32) I0
  have hI1_7 : I1.reg 7 = 32 * nD := by rw [hM1.2.1, h4, Nat.mul_comm]
  have hM2 := mulConstOps_spec (bits := bits) (workCap := workCap) 13 5 (by decide) 7 (by decide) I1
    (by rw [hM1.2.2.1 5 (by decide), h5]; omega)
  let I2 := eval (mulConstOps (bits := bits) 13 5 7) I1
  have hI2_7 : I2.reg 7 = 32 * nD := by rw [hM2.2.2.1 7 (by decide), hI1_7]
  have hI2_13 : I2.reg 13 = 7 * mD := by rw [hM2.2.1, hM1.2.2.1 5 (by decide), h5, Nat.mul_comm]
  let opsA1 : List (Op bits) := [.add 7 7 13, .constant 14 ⟨17, by omega⟩, .add 7 7 14]
  have hFA1 : Fits workCap opsA1 I2 := by
    simp only [opsA1, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true, hI2_7, hI2_13]
    exact ⟨by omega, by omega⟩
  let I3 := eval opsA1 I2
  have hI3_k : ∀ r : Fin 15, r ≠ 7 → r ≠ 14 → I3.reg r = I2.reg r := by
    intro r hr7 hr14
    simp only [I3, opsA1, eval, List.foldl_cons, List.foldl_nil, Op.eval]
    rw [image_setReg_reg_ne _ _ _ _ hr7, image_setReg_reg_ne _ _ _ _ hr14, image_setReg_reg_ne _ _ _ _ hr7]
  have hI3_7 : I3.reg 7 = 32 * nD + 7 * mD + 17 := by
    simp only [I3, opsA1, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, hI2_7, hI2_13]
  have hM3 := mulConstOps_spec (bits := bits) (workCap := workCap) 8 4 (by decide) 25 (by decide) I3
    (by rw [hI3_k 4 (by decide) (by decide), hM2.2.2.1 4 (by decide), hM1.2.2.1 4 (by decide), h4]; omega)
  let I4 := eval (mulConstOps (bits := bits) 8 4 25) I3
  have hI4_8 : I4.reg 8 = 25 * nD := by
    rw [hM3.2.1, hI3_k 4 (by decide) (by decide), hM2.2.2.1 4 (by decide), hM1.2.2.1 4 (by decide), h4, Nat.mul_comm]
  have hI4_13 : I4.reg 13 = 7 * mD := by rw [hM3.2.2.1 13 (by decide), hI3_k 13 (by decide) (by decide), hI2_13]
  let opsA2 : List (Op bits) := [.add 8 8 13, .constant 14 ⟨13, by omega⟩, .add 8 8 14]
  have hFA2 : Fits workCap opsA2 I4 := by
    simp only [opsA2, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true, hI4_8, hI4_13]
    exact ⟨by omega, by omega⟩
  let I5 := eval opsA2 I4
  have hI5_k : ∀ r : Fin 15, r ≠ 8 → r ≠ 14 → I5.reg r = I4.reg r := by
    intro r hr8 hr14
    simp only [I5, opsA2, eval, List.foldl_cons, List.foldl_nil, Op.eval]
    rw [image_setReg_reg_ne _ _ _ _ hr8, image_setReg_reg_ne _ _ _ _ hr14, image_setReg_reg_ne _ _ _ _ hr8]
  have hI5_8 : I5.reg 8 = 25 * nD + 7 * mD + 13 := by
    simp only [I5, opsA2, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, hI4_8, hI4_13]
  have hI5_6 : I5.reg 6 = C.sb := by
    rw [hI5_k 6 (by decide) (by decide), hM3.2.2.1 6 (by decide), hI3_k 6 (by decide) (by decide),
      hM2.2.2.1 6 (by decide), hM1.2.2.1 6 (by decide), h6]
  have hM4 := mulConstOps_spec (bits := bits) (workCap := workCap) 10 6 (by decide) 60 (by decide) I5 (by rw [hI5_6]; omega)
  let I6 := eval (mulConstOps (bits := bits) 10 6 60) I5
  have hI6_6 : I6.reg 6 = C.sb := by rw [hM4.2.2.1 6 (by decide), hI5_6]
  have hM5 := mulConstOps_spec (bits := bits) (workCap := workCap) 12 6 (by decide) 56 (by decide) I6 (by rw [hI6_6]; omega)
  let I7 := eval (mulConstOps (bits := bits) 12 6 56) I6
  have hI7_6 : I7.reg 6 = C.sb := by rw [hM5.2.2.1 6 (by decide), hI6_6]
  let opsA3 : List (Op bits) := [.add 13 6 6, .constant 14 ⟨60, by omega⟩, .add 13 13 14]
  have hFA3 : Fits workCap opsA3 I7 := by
    simp only [opsA3, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true, hI7_6]
    exact ⟨by omega, by omega⟩
  have hEval : J = eval opsA3 I7 := by
    unfold J setupPreP2; conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (mulConstOps (bits := bits) 7 4 32) I0 = I1 from rfl]
      rw [eval_append, show eval (mulConstOps (bits := bits) 13 5 7) I1 = I2 from rfl]
      rw [eval_append, show eval opsA1 I2 = I3 from rfl]
      rw [eval_append, show eval (mulConstOps (bits := bits) 8 4 25) I3 = I4 from rfl]
      rw [eval_append, show eval opsA2 I4 = I5 from rfl]
      rw [eval_append, show eval (mulConstOps (bits := bits) 10 6 60) I5 = I6 from rfl]
      rw [eval_append, show eval (mulConstOps (bits := bits) 12 6 56) I6 = I7 from rfl]
  have hFits : Fits workCap (setupPreP2 (bits := bits) C.hWide) I0 := by
    unfold setupPreP2; simp only [List.append_assoc]
    exact fits_append_of hM1.1 rfl <| fits_append_of hM2.1 rfl <| fits_append_of hFA1 rfl <|
      fits_append_of hM3.1 rfl <| fits_append_of hFA2 rfl <| fits_append_of hM4.1 rfl <|
      fits_append_of hM5.1 rfl hFA3
  have hI7_k : ∀ r : Fin 15, r ≠ 12 → r ≠ 10 → r ≠ 14 → r ≠ 8 → r ≠ 13 → r ≠ 7 → I7.reg r = I0.reg r := by
    intro r h12 h10 h14 h8 h13 h7
    rw [hM5.2.2.1 r h12, hM4.2.2.1 r h10, hI5_k r h8 h14, hM3.2.2.1 r h8, hI3_k r h7 h14, hM2.2.2.1 r h13, hM1.2.2.1 r h7]
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (change J.reg _ = _; rw [hEval]; simp only [opsA3, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false])
  · rw [hI7_k 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0]
  · rw [hI7_k 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1]
  · rw [hI7_k 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2]
  · rw [hI7_k 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4]
  · rw [hI7_k 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5]
  · exact hI7_6
  · rw [hI7_k 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11]
  · rw [hM5.2.2.1 7 (by decide), hM4.2.2.1 7 (by decide), hI5_k 7 (by decide) (by decide), hM3.2.2.1 7 (by decide), hI3_7]
  · rw [hM5.2.2.1 8 (by decide), hM4.2.2.1 8 (by decide), hI5_8]
  · rw [hM5.2.2.1 10 (by decide), hM4.2.1, hI5_6]; omega
  · rw [hM5.2.1, hI6_6]; omega
  · rw [hI7_6]; omega
  · rw [hEval]; change I7.cell = I0.cell
    have c5 : (eval opsA2 I4).cell = I4.cell := rfl
    have c3 : (eval opsA1 I2).cell = I2.cell := rfl
    change (eval opsA3 I7).cell = I0.cell
    have c7 : (eval opsA3 I7).cell = I7.cell := rfl
    rw [c7, hM5.2.2.2, hM4.2.2.2]; change I5.cell = I0.cell; rw [c5, hM3.2.2.2]; change I3.cell = I0.cell
    rw [c3, hM2.2.2.2, hM1.2.2.2]

private theorem setupPreP3_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (I0 : Image) {nD mD : Nat} (hnD : nD ≤ C.n) (hmD : mD ≤ C.g'.arcCount)
    (h0 : I0.reg 0 = 0) (h1 : I0.reg 1 = 1) (h2 : I0.reg 2 = 64 * C.sb)
    (h4 : I0.reg 4 = nD) (h5 : I0.reg 5 = mD) (h6 : I0.reg 6 = C.sb)
    (h7 : I0.reg 7 = 32 * nD + 7 * mD + 17) (h8 : I0.reg 8 = 25 * nD + 7 * mD + 13)
    (h10 : I0.reg 10 = 60 * C.sb) (h11 : I0.reg 11 = 67 * C.sb) (h12 : I0.reg 12 = 56 * C.sb)
    (h13 : I0.reg 13 = 2 * C.sb + 60) :
    let J := eval (setupPreP3 (bits := bits) C.hWide) I0
    let work := 67 * C.sb
    Fits workCap (setupPreP3 (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 4 = nD ∧ J.reg 5 = mD ∧ J.reg 6 = C.sb ∧
    J.reg 7 = 32 * nD + 7 * mD + 17 ∧ J.reg 8 = 25 * nD + 7 * mD + 13 ∧
    J.reg 9 = 4 * C.sb ∧ J.reg 11 = work ∧ J.reg 13 = 2 * C.sb + 60 ∧
    J.cell (work + 13) = some (60 * C.sb) ∧
    J.cell (work + 14) = some (56 * C.sb) ∧
    J.cell (work + 18) = some (2 * C.sb + 60) ∧
    J.cell (work + 45) = some (2 * C.sb + 60) ∧
    J.cell (work + 46) = some (4 * C.sb) ∧
    J.cell (work + 19) = some (4 * C.sb) ∧
    J.cell (work + 20) = some (3 * C.sb + 60) ∧
    J.cell (work + 21) = some (3 * C.sb + 60 + mD) ∧
    J.cell (work + 22) = some (3 * C.sb + 60 + 2 * mD) ∧
    J.cell (work + 23) = some nD ∧
    J.cell (work + 24) = some mD ∧
    (∀ a, a < work + 13 ∨ (work + 25 ≤ a ∧ a < work + 45) ∨ work + 47 ≤ a → J.cell a = I0.cell a) := by
  intro J work
  have hWide := C.hWide; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge
  have hArcLe := C.hArcLe; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hS13 := storeOffOps_spec (workCap := workCap) hWide 11 10 14 (by decide) (by decide) 13 (by decide) I0
    (by rw [h11]; omega) (by rw [h11]; omega)
  let I1 := eval (storeOffOps hWide 11 10 14 13 (by decide)) I0
  have hS14 := storeOffOps_spec (workCap := workCap) hWide 11 12 14 (by decide) (by decide) 14 (by decide) I1
    (by rw [hS13.2.2.1 11 (by decide), h11]; omega) (by rw [hS13.2.2.1 11 (by decide), h11]; omega)
  let I2 := eval (storeOffOps hWide 11 12 14 14 (by decide)) I1
  have hS18 := storeOffOps_spec (workCap := workCap) hWide 11 13 14 (by decide) (by decide) 18 (by decide) I2
    (by rw [hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)
    (by rw [hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)
  let I3 := eval (storeOffOps hWide 11 13 14 18 (by decide)) I2
  have hS45 := storeOffOps_spec (workCap := workCap) hWide 11 13 14 (by decide) (by decide) 45 (by decide) I3
    (by rw [hS18.2.2.1 11 (by decide), hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)
    (by rw [hS18.2.2.1 11 (by decide), hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)
  let I4 := eval (storeOffOps hWide 11 13 14 45 (by decide)) I3
  have hI4_k : ∀ r : Fin 15, r ≠ 14 → I4.reg r = I0.reg r := by
    intro r hr; rw [hS45.2.2.1 r hr, hS18.2.2.1 r hr, hS14.2.2.1 r hr, hS13.2.2.1 r hr]
  let opsSub9 : List (Op bits) := [.subtract 9 10 12]
  have hFSub9 : Fits workCap opsSub9 I4 := by
    simp only [opsSub9, Fits, Op.fits, and_true, hI4_k 10 (by decide), hI4_k 12 (by decide), h10, h12]; omega
  let I5 := eval opsSub9 I4
  have hI5_9 : I5.reg 9 = 4 * C.sb := by
    change (I4.setReg 9 (I4.reg 10 - I4.reg 12)).reg 9 = _
    rw [image_setReg_reg_same, hI4_k 10 (by decide), hI4_k 12 (by decide), h10, h12]; omega
  have hI5_k : ∀ r : Fin 15, r ≠ 9 → r ≠ 14 → I5.reg r = I0.reg r := by
    intro r hr9 hr14; change (I4.setReg 9 _).reg r = _
    rw [image_setReg_reg_ne _ _ _ _ hr9, hI4_k r hr14]
  have hS46 := storeOffOps_spec (workCap := workCap) hWide 11 9 14 (by decide) (by decide) 46 (by decide) I5
    (by rw [hI5_k 11 (by decide) (by decide), h11]; omega) (by rw [hI5_k 11 (by decide) (by decide), h11]; omega)
  let I6 := eval (storeOffOps hWide 11 9 14 46 (by decide)) I5
  have hS19 := storeOffOps_spec (workCap := workCap) hWide 11 9 14 (by decide) (by decide) 19 (by decide) I6
    (by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]; omega)
    (by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]; omega)
  let I7 := eval (storeOffOps hWide 11 9 14 19 (by decide)) I6
  have hI7_k : ∀ r : Fin 15, r ≠ 9 → r ≠ 14 → I7.reg r = I0.reg r := by
    intro r hr9 hr14; rw [hS19.2.2.1 r hr14, hS46.2.2.1 r hr14, hI5_k r hr9 hr14]
  have hI7_9 : I7.reg 9 = 4 * C.sb := by rw [hS19.2.2.1 9 (by decide), hS46.2.2.1 9 (by decide), hI5_9]
  let opsAdd10a : List (Op bits) := [.add 10 13 6]
  have hFA10a : Fits workCap opsAdd10a I7 := by
    simp only [opsAdd10a, Fits, Op.fits, and_true, hI7_k 13 (by decide) (by decide), hI7_k 6 (by decide) (by decide), h13, h6]; omega
  let I8 := eval opsAdd10a I7
  have hI8_10 : I8.reg 10 = 3 * C.sb + 60 := by
    change (I7.setReg 10 _).reg 10 = _
    rw [image_setReg_reg_same, hI7_k 13 (by decide) (by decide), hI7_k 6 (by decide) (by decide), h13, h6]; omega
  have hI8_5 : I8.reg 5 = mD := by change (I7.setReg 10 _).reg 5 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hI7_k 5 (by decide) (by decide), h5]
  have hI8_11 : I8.reg 11 = work := by change (I7.setReg 10 _).reg 11 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hI7_k 11 (by decide) (by decide), h11]
  have hS20 := storeOffOps_spec (workCap := workCap) hWide 11 10 14 (by decide) (by decide) 20 (by decide) I8
    (by rw [hI8_11]; omega) (by rw [hI8_11]; omega)
  let I9 := eval (storeOffOps hWide 11 10 14 20 (by decide)) I8
  let opsAdd10b : List (Op bits) := [.add 10 10 5]
  have hFA10b : Fits workCap opsAdd10b I9 := by
    simp only [opsAdd10b, Fits, Op.fits, and_true]
    change I9.reg 10 + I9.reg 5 < 2 ^ bits
    rw [show I9.reg 10 = I8.reg 10 from hS20.2.2.1 10 (by decide),
      show I9.reg 5 = I8.reg 5 from hS20.2.2.1 5 (by decide), hI8_10, hI8_5]; omega
  let I10 := eval opsAdd10b I9
  have hI10_10 : I10.reg 10 = 3 * C.sb + 60 + mD := by
    change (I9.setReg 10 _).reg 10 = _
    rw [image_setReg_reg_same, hS20.2.2.1 10 (by decide), hS20.2.2.1 5 (by decide), hI8_10, hI8_5]
  have hI10_5 : I10.reg 5 = mD := by change (I9.setReg 10 _).reg 5 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hS20.2.2.1 5 (by decide), hI8_5]
  have hI10_11 : I10.reg 11 = work := by change (I9.setReg 10 _).reg 11 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hS20.2.2.1 11 (by decide), hI8_11]
  have hS21 := storeOffOps_spec (workCap := workCap) hWide 11 10 14 (by decide) (by decide) 21 (by decide) I10
    (by rw [hI10_11]; omega) (by rw [hI10_11]; omega)
  let I11 := eval (storeOffOps hWide 11 10 14 21 (by decide)) I10
  have hFA10c : Fits workCap opsAdd10b I11 := by
    simp only [opsAdd10b, Fits, Op.fits, and_true]
    change I11.reg 10 + I11.reg 5 < 2 ^ bits
    rw [show I11.reg 10 = I10.reg 10 from hS21.2.2.1 10 (by decide),
      show I11.reg 5 = I10.reg 5 from hS21.2.2.1 5 (by decide), hI10_10, hI10_5]; omega
  let I12 := eval opsAdd10b I11
  have hI12_10 : I12.reg 10 = 3 * C.sb + 60 + 2 * mD := by
    change (I11.setReg 10 _).reg 10 = _
    rw [image_setReg_reg_same, hS21.2.2.1 10 (by decide), hS21.2.2.1 5 (by decide), hI10_10, hI10_5]; omega
  have hI12_11 : I12.reg 11 = work := by change (I11.setReg 10 _).reg 11 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hS21.2.2.1 11 (by decide), hI10_11]
  have hS22 := storeOffOps_spec (workCap := workCap) hWide 11 10 14 (by decide) (by decide) 22 (by decide) I12
    (by rw [hI12_11]; omega) (by rw [hI12_11]; omega)
  let I13 := eval (storeOffOps hWide 11 10 14 22 (by decide)) I12
  have hS23 := storeOffOps_spec (workCap := workCap) hWide 11 4 14 (by decide) (by decide) 23 (by decide) I13
    (by rw [hS22.2.2.1 11 (by decide), hI12_11]; omega) (by rw [hS22.2.2.1 11 (by decide), hI12_11]; omega)
  let I14 := eval (storeOffOps hWide 11 4 14 23 (by decide)) I13
  have hS24 := storeOffOps_spec (workCap := workCap) hWide 11 5 14 (by decide) (by decide) 24 (by decide) I14
    (by rw [hS23.2.2.1 11 (by decide), hS22.2.2.1 11 (by decide), hI12_11]; omega)
    (by rw [hS23.2.2.1 11 (by decide), hS22.2.2.1 11 (by decide), hI12_11]; omega)
  let I15 := eval (storeOffOps hWide 11 5 14 24 (by decide)) I14
  have hEval : J = I15 := by
    unfold J setupPreP3; conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (storeOffOps hWide 11 10 14 13 (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 12 14 14 (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 13 14 18 (by decide)) I2 = I3 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 13 14 45 (by decide)) I3 = I4 from rfl]
      rw [eval_append, show eval opsSub9 I4 = I5 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 9 14 46 (by decide)) I5 = I6 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 9 14 19 (by decide)) I6 = I7 from rfl]
      rw [eval_append, show eval opsAdd10a I7 = I8 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 10 14 20 (by decide)) I8 = I9 from rfl]
      rw [eval_append, show eval opsAdd10b I9 = I10 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 10 14 21 (by decide)) I10 = I11 from rfl]
      rw [eval_append, show eval opsAdd10b I11 = I12 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 10 14 22 (by decide)) I12 = I13 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 11 4 14 23 (by decide)) I13 = I14 from rfl]
  have hFits : Fits workCap (setupPreP3 (bits := bits) C.hWide) I0 := by
    unfold setupPreP3; simp only [List.append_assoc]
    exact fits_append_of hS13.1 rfl <| fits_append_of hS14.1 rfl <| fits_append_of hS18.1 rfl <|
      fits_append_of hS45.1 rfl <| fits_append_of hFSub9 rfl <| fits_append_of hS46.1 rfl <|
      fits_append_of hS19.1 rfl <| fits_append_of hFA10a rfl <| fits_append_of hS20.1 rfl <|
      fits_append_of hFA10b rfl <| fits_append_of hS21.1 rfl <| fits_append_of hFA10c rfl <|
      fits_append_of hS22.1 rfl <| fits_append_of hS23.1 rfl hS24.1
  have hI15_k : ∀ r : Fin 15, r ≠ 10 → r ≠ 9 → r ≠ 14 → I15.reg r = I0.reg r := by
    intro r hr10 hr9 hr14
    rw [hS24.2.2.1 r hr14, hS23.2.2.1 r hr14, hS22.2.2.1 r hr14]
    change (I11.setReg 10 _).reg r = _; rw [image_setReg_reg_ne _ _ _ _ hr10, hS21.2.2.1 r hr14]
    change (I9.setReg 10 _).reg r = _; rw [image_setReg_reg_ne _ _ _ _ hr10, hS20.2.2.1 r hr14]
    change (I7.setReg 10 _).reg r = _; rw [image_setReg_reg_ne _ _ _ _ hr10, hI7_k r hr9 hr14]
  have hCell_from_I8 : ∀ a, a < work + 20 ∨ work + 25 ≤ a → I15.cell a = I8.cell a := by
    intro a ha
    rw [hS24.2.2.2.2 a (by rw [hS23.2.2.1 11 (by decide), hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    rw [hS23.2.2.2.2 a (by rw [hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    rw [hS22.2.2.2.2 a (by rw [hI12_11]; omega)]
    change I11.cell a = I8.cell a
    rw [hS21.2.2.2.2 a (by rw [hI10_11]; omega)]
    change I9.cell a = I8.cell a
    exact hS20.2.2.2.2 a (by rw [hI8_11]; omega)
  have hCell_I7_eq : ∀ a, a < work + 13 ∨ (work + 20 ≤ a ∧ a < work + 45) ∨ work + 47 ≤ a → I7.cell a = I0.cell a := by
    intro a ha
    rw [hS19.2.2.2.2 a (by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS46.2.2.2.2 a (by rw [hI5_k 11 (by decide) (by decide), h11]; omega)]
    change I4.cell a = I0.cell a
    rw [hS45.2.2.2.2 a (by rw [hS18.2.2.1 11 (by decide), hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)]
    rw [hS18.2.2.2.2 a (by rw [hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)]
    rw [hS14.2.2.2.2 a (by rw [hS13.2.2.1 11 (by decide), h11]; omega)]
    exact hS13.2.2.2.2 a (by rw [h11]; omega)
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEval, hI15_k 0 (by decide) (by decide) (by decide), h0]
  · rw [hEval, hI15_k 1 (by decide) (by decide) (by decide), h1]
  · rw [hEval, hI15_k 2 (by decide) (by decide) (by decide), h2]
  · rw [hEval, hI15_k 4 (by decide) (by decide) (by decide), h4]
  · rw [hEval, hI15_k 5 (by decide) (by decide) (by decide), h5]
  · rw [hEval, hI15_k 6 (by decide) (by decide) (by decide), h6]
  · rw [hEval, hI15_k 7 (by decide) (by decide) (by decide), h7]
  · rw [hEval, hI15_k 8 (by decide) (by decide) (by decide), h8]
  · rw [hEval, hS24.2.2.1 9 (by decide), hS23.2.2.1 9 (by decide), hS22.2.2.1 9 (by decide)]
    change (I11.setReg 10 _).reg 9 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hS21.2.2.1 9 (by decide)]
    change (I9.setReg 10 _).reg 9 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hS20.2.2.1 9 (by decide)]
    change (I7.setReg 10 _).reg 9 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hI7_9]
  · rw [hEval, hI15_k 11 (by decide) (by decide) (by decide), h11]
  · rw [hEval, hI15_k 13 (by decide) (by decide) (by decide), h13]
  · rw [hEval, hCell_from_I8 _ (by omega)]; change I7.cell _ = _
    rw [hS19.2.2.2.2 _ (by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS46.2.2.2.2 _ (by rw [hI5_k 11 (by decide) (by decide), h11]; omega)]; change I4.cell _ = _
    rw [hS45.2.2.2.2 _ (by rw [hS18.2.2.1 11 (by decide), hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)]
    rw [hS18.2.2.2.2 _ (by rw [hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)]
    rw [hS14.2.2.2.2 _ (by rw [hS13.2.2.1 11 (by decide), h11]; omega)]
    simpa [h11, h10] using hS13.2.2.2.1
  · rw [hEval, hCell_from_I8 _ (by omega)]; change I7.cell _ = _
    rw [hS19.2.2.2.2 _ (by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS46.2.2.2.2 _ (by rw [hI5_k 11 (by decide) (by decide), h11]; omega)]; change I4.cell _ = _
    rw [hS45.2.2.2.2 _ (by rw [hS18.2.2.1 11 (by decide), hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)]
    rw [hS18.2.2.2.2 _ (by rw [hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)]
    have r1_11 : I1.reg 11 = work := by rw [hS13.2.2.1 11 (by decide), h11]
    have r1_12 : I1.reg 12 = 56 * C.sb := by rw [hS13.2.2.1 12 (by decide), h12]
    change I2.cell (work + 14) = some (56 * C.sb)
    rw [← r1_11, ← r1_12]; exact hS14.2.2.2.1
  · rw [hEval, hCell_from_I8 _ (by omega)]; change I7.cell _ = _
    rw [hS19.2.2.2.2 _ (by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS46.2.2.2.2 _ (by rw [hI5_k 11 (by decide) (by decide), h11]; omega)]; change I4.cell _ = _
    rw [hS45.2.2.2.2 _ (by rw [hS18.2.2.1 11 (by decide), hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]; omega)]
    have r2_11 : I2.reg 11 = work := by rw [hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]
    have r2_13 : I2.reg 13 = 2 * C.sb + 60 := by rw [hS14.2.2.1 13 (by decide), hS13.2.2.1 13 (by decide), h13]
    change I3.cell (work + 18) = some (2 * C.sb + 60)
    rw [← r2_11, ← r2_13]; exact hS18.2.2.2.1
  · rw [hEval, hCell_from_I8 _ (by omega)]; change I7.cell _ = _
    rw [hS19.2.2.2.2 _ (by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS46.2.2.2.2 _ (by rw [hI5_k 11 (by decide) (by decide), h11]; omega)]; change I4.cell _ = _
    have r3_11 : I3.reg 11 = work := by rw [hS18.2.2.1 11 (by decide), hS14.2.2.1 11 (by decide), hS13.2.2.1 11 (by decide), h11]
    have r3_13 : I3.reg 13 = 2 * C.sb + 60 := by rw [hS18.2.2.1 13 (by decide), hS14.2.2.1 13 (by decide), hS13.2.2.1 13 (by decide), h13]
    change I4.cell (work + 45) = some (2 * C.sb + 60)
    rw [← r3_11, ← r3_13]; exact hS45.2.2.2.1
  · rw [hEval, hCell_from_I8 _ (by omega)]; change I7.cell _ = _
    rw [hS19.2.2.2.2 _ (by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]; omega)]
    simpa [hI5_k 11 (by decide) (by decide), h11, hI5_9] using hS46.2.2.2.1
  · rw [hEval, hCell_from_I8 _ (by omega)]; change I7.cell _ = _
    have r6_11 : I6.reg 11 = work := by rw [hS46.2.2.1 11 (by decide), hI5_k 11 (by decide) (by decide), h11]
    have r6_9 : I6.reg 9 = 4 * C.sb := by rw [hS46.2.2.1 9 (by decide), hI5_9]
    change I7.cell (work + 19) = some (4 * C.sb)
    rw [← r6_11, ← r6_9]; exact hS19.2.2.2.1
  · rw [hEval]
    rw [hS24.2.2.2.2 _ (by rw [hS23.2.2.1 11 (by decide), hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    rw [hS23.2.2.2.2 _ (by rw [hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    rw [hS22.2.2.2.2 _ (by rw [hI12_11]; omega)]; change I11.cell _ = _
    rw [hS21.2.2.2.2 _ (by rw [hI10_11]; omega)]; change I9.cell _ = _
    simpa [hI8_11, hI8_10] using hS20.2.2.2.1
  · rw [hEval]
    rw [hS24.2.2.2.2 _ (by rw [hS23.2.2.1 11 (by decide), hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    rw [hS23.2.2.2.2 _ (by rw [hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    rw [hS22.2.2.2.2 _ (by rw [hI12_11]; omega)]; change I11.cell _ = _
    simpa [hI10_11, hI10_10] using hS21.2.2.2.1
  · rw [hEval]
    rw [hS24.2.2.2.2 _ (by rw [hS23.2.2.1 11 (by decide), hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    rw [hS23.2.2.2.2 _ (by rw [hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    simpa [hI12_11, hI12_10] using hS22.2.2.2.1
  · rw [hEval]
    rw [hS24.2.2.2.2 _ (by rw [hS23.2.2.1 11 (by decide), hS22.2.2.1 11 (by decide), hI12_11]; omega)]
    have h13_4 : I13.reg 4 = nD := by
      rw [hS22.2.2.1 4 (by decide)]; change (I11.setReg 10 _).reg 4 = _
      rw [image_setReg_reg_ne _ _ _ _ (by decide), hS21.2.2.1 4 (by decide)]
      change (I9.setReg 10 _).reg 4 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hS20.2.2.1 4 (by decide)]
      change (I7.setReg 10 _).reg 4 = _; rw [image_setReg_reg_ne _ _ _ _ (by decide), hI7_k 4 (by decide) (by decide), h4]
    have r13_11 : I13.reg 11 = work := by rw [hS22.2.2.1 11 (by decide), hI12_11]
    change I14.cell (work + 23) = some nD
    rw [← r13_11, ← h13_4]; exact hS23.2.2.2.1
  · rw [hEval]
    have h14_5 : I14.reg 5 = mD := by
      rw [hS23.2.2.1 5 (by decide), hS22.2.2.1 5 (by decide)]; change (I11.setReg 10 _).reg 5 = _
      rw [image_setReg_reg_ne _ _ _ _ (by decide), hS21.2.2.1 5 (by decide), hI10_5]
    have r14_11 : I14.reg 11 = work := by rw [hS23.2.2.1 11 (by decide), hS22.2.2.1 11 (by decide), hI12_11]
    change I15.cell (work + 24) = some mD
    rw [← r14_11, ← h14_5]; exact hS24.2.2.2.1
  · intro a ha; rw [hEval, hCell_from_I8 a (by omega)]
    exact hCell_I7_eq a (by rcases ha with h | ⟨h1, h2⟩ | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, h2⟩); exact Or.inr (Or.inr h))

private theorem setupPreP4_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (I0 : Image) {d nD mD : Nat} (_hdLt : d < C.Q) (hnD : nD ≤ C.n) (hmD : mD ≤ C.g'.arcCount)
    (h0 : I0.reg 0 = 0) (h1 : I0.reg 1 = 1) (h2 : I0.reg 2 = 64 * C.sb)
    (h4 : I0.reg 4 = nD) (h5 : I0.reg 5 = mD) (h6 : I0.reg 6 = C.sb)
    (h7 : I0.reg 7 = 32 * nD + 7 * mD + 17) (h8 : I0.reg 8 = 25 * nD + 7 * mD + 13)
    (h9 : I0.reg 9 = 4 * C.sb) (h11 : I0.reg 11 = 67 * C.sb) (h13 : I0.reg 13 = 2 * C.sb + 60)
    (hScrN : I0.cell (64 * C.sb + scN) = some C.n)
    (hScrEmit : I0.cell (64 * C.sb + scEmitBase) = some C.emitBase)
    (hScrD : I0.cell (64 * C.sb + scD) = some d)
    (hScrQS : I0.cell (64 * C.sb + scQStart) = some (qStartFn C.S d)) :
    let J := eval (setupPreP4 (bits := bits) C.hWide) I0
    let work := 67 * C.sb
    Fits workCap (setupPreP4 (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 3 = C.emitBase + 3 * C.n + 1 + qStartFn C.S d ∧
    J.reg 4 = work + 3 * C.sb + 60 ∧ J.reg 5 = mD ∧
    J.cell (work + 25) = some (4 * C.sb + (25 * nD + 7 * mD + 13)) ∧
    J.cell (work + 26) = some (4 * C.sb + (32 * nD + 7 * mD + 17)) ∧
    J.cell (work + 27) = some C.n ∧
    J.cell (work + 28) = some d ∧
    J.cell (work + 29) = some 58 ∧
    J.cell (work + 30) = some (32 * nD + 7 * mD + 17) ∧
    J.cell (work + 31) = some 0 ∧
    J.cell (work + 2 * C.sb + 60) = some nD ∧
    J.cell (work + 2 * C.sb + 61) = some mD ∧
    J.cell (work + 2 * C.sb + 62) = some 0 ∧
    (∀ a, a < work + 25 ∨ (work + 32 ≤ a ∧ a < work + 2 * C.sb + 60) ∨ work + 2 * C.sb + 63 ≤ a → J.cell a = I0.cell a) := by
  intro J work
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge
  have hQLe := C.hQLe; have hArcLe := C.hArcLe; have hEmitEnd := C.hEmitEnd
  have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hQSLe : qStartFn C.S d ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S d
  let opsA8a : List (Op bits) := [.add 8 9 8]
  have hFA8a : Fits workCap opsA8a I0 := by simp only [opsA8a, Fits, Op.fits, and_true, h9, h8]; omega
  obtain ⟨I1, hI1_def⟩ : ∃ I1, I1 = eval opsA8a I0 := ⟨_, rfl⟩
  have hI1_8 : I1.reg 8 = 4 * C.sb + (25 * nD + 7 * mD + 13) := by
    rw [hI1_def]; change (I0.setReg 8 _).reg 8 = _; rw [image_setReg_reg_same, h9, h8]
  have hI1_k : ∀ r : Fin 15, r ≠ 8 → I1.reg r = I0.reg r := fun r hr => by
    rw [hI1_def]; exact image_setReg_reg_ne _ 8 r _ hr
  have hI1_c : I1.cell = I0.cell := by rw [hI1_def]; rfl
  have hS25 := storeOffOps_spec (workCap := workCap) hWide 11 8 14 (by decide) (by decide) 25 (by decide) I1
    (by rw [hI1_k 11 (by decide), h11]; omega) (by rw [hI1_k 11 (by decide), h11]; omega)
  obtain ⟨I2, hI2_def⟩ : ∃ I2, I2 = eval (storeOffOps hWide 11 8 14 25 (by decide)) I1 := ⟨_, rfl⟩
  rw [← hI2_def] at hS25
  let opsA8b : List (Op bits) := [.add 8 9 7]
  have hFA8b : Fits workCap opsA8b I2 := by
    simp only [opsA8b, Fits, Op.fits, and_true]
    change I2.reg 9 + I2.reg 7 < 2 ^ bits
    rw [hS25.2.2.1 9 (by decide), hS25.2.2.1 7 (by decide), hI1_k 9 (by decide), hI1_k 7 (by decide), h9, h7]; omega
  obtain ⟨I3, hI3_def⟩ : ∃ I3, I3 = eval opsA8b I2 := ⟨_, rfl⟩
  have hI3_8 : I3.reg 8 = 4 * C.sb + (32 * nD + 7 * mD + 17) := by
    rw [hI3_def]; change (I2.setReg 8 _).reg 8 = _
    rw [image_setReg_reg_same, hS25.2.2.1 9 (by decide), hS25.2.2.1 7 (by decide),
      hI1_k 9 (by decide), hI1_k 7 (by decide), h9, h7]
  have hI3_k : ∀ r : Fin 15, r ≠ 8 → r ≠ 14 → I3.reg r = I0.reg r := by
    intro r hr8 hr14; rw [hI3_def]; change (I2.setReg 8 _).reg r = _
    rw [image_setReg_reg_ne _ _ _ _ hr8, hS25.2.2.1 r hr14, hI1_k r hr8]
  have hI3_c : I3.cell = I2.cell := by rw [hI3_def]; rfl
  have hS26 := storeOffOps_spec (workCap := workCap) hWide 11 8 14 (by decide) (by decide) 26 (by decide) I3
    (by rw [hI3_k 11 (by decide) (by decide), h11]; omega) (by rw [hI3_k 11 (by decide) (by decide), h11]; omega)
  obtain ⟨I4, hI4_def⟩ : ∃ I4, I4 = eval (storeOffOps hWide 11 8 14 26 (by decide)) I3 := ⟨_, rfl⟩
  rw [← hI4_def] at hS26
  have hI4_cell_scr : ∀ addr, addr < work → I4.cell addr = I0.cell addr := by
    intro addr hlt
    rw [hS26.2.2.2.2 addr (by rw [hI3_k 11 (by decide) (by decide), h11]; omega), hI3_c]
    rw [hS25.2.2.2.2 addr (by rw [hI1_k 11 (by decide), h11]; omega), hI1_c]
  have hL_N := loadOffOps_spec (workCap := workCap) hWide 2 8 14 (by decide) scN (by decide) I4
    (by rw [hS26.2.2.1 2 (by decide), hI3_k 2 (by decide) (by decide), h2]; unfold scN; omega)
    (by rw [hS26.2.2.1 2 (by decide), hI3_k 2 (by decide) (by decide), h2]; unfold scN; omega)
    (by rw [hS26.2.2.1 2 (by decide), hI3_k 2 (by decide) (by decide), h2, hI4_cell_scr _ (by unfold scN; omega)]; exact hScrN)
  obtain ⟨I5, hI5_def⟩ : ∃ I5, I5 = eval (loadOffOps hWide 2 8 14 scN (by decide)) I4 := ⟨_, rfl⟩
  rw [← hI5_def] at hL_N
  have hS27 := storeOffOps_spec (workCap := workCap) hWide 11 8 14 (by decide) (by decide) 27 (by decide) I5
    (by rw [hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega)
    (by rw [hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega)
  obtain ⟨I6, hI6_def⟩ : ∃ I6, I6 = eval (storeOffOps hWide 11 8 14 27 (by decide)) I5 := ⟨_, rfl⟩
  rw [← hI6_def] at hS27
  have hI6_cell_scr : ∀ addr, addr < work → I6.cell addr = I0.cell addr := by
    intro addr hlt
    rw [hS27.2.2.2.2 addr (by rw [hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide),
      hI3_k 11 (by decide) (by decide), h11]; omega), hL_N.2.2.2.2]
    exact hI4_cell_scr addr hlt
  have hL_D := loadOffOps_spec (workCap := workCap) hWide 2 8 14 (by decide) scD (by decide) I6
    (by rw [hS27.2.2.1 2 (by decide), hL_N.2.2.2.1 2 (by decide) (by decide), hS26.2.2.1 2 (by decide),
      hI3_k 2 (by decide) (by decide), h2]; unfold scD; omega)
    (by rw [hS27.2.2.1 2 (by decide), hL_N.2.2.2.1 2 (by decide) (by decide), hS26.2.2.1 2 (by decide),
      hI3_k 2 (by decide) (by decide), h2]; unfold scD; omega)
    (by rw [hS27.2.2.1 2 (by decide), hL_N.2.2.2.1 2 (by decide) (by decide), hS26.2.2.1 2 (by decide),
      hI3_k 2 (by decide) (by decide), h2, hI6_cell_scr _ (by unfold scD; omega)]; exact hScrD)
  obtain ⟨I7, hI7_def⟩ : ∃ I7, I7 = eval (loadOffOps hWide 2 8 14 scD (by decide)) I6 := ⟨_, rfl⟩
  rw [← hI7_def] at hL_D
  have hS28 := storeOffOps_spec (workCap := workCap) hWide 11 8 14 (by decide) (by decide) 28 (by decide) I7
    (by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide), hL_N.2.2.2.1 11 (by decide) (by decide),
      hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega)
    (by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide), hL_N.2.2.2.1 11 (by decide) (by decide),
      hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega)
  obtain ⟨I8, hI8_def⟩ : ∃ I8, I8 = eval (storeOffOps hWide 11 8 14 28 (by decide)) I7 := ⟨_, rfl⟩
  rw [← hI8_def] at hS28
  let opsC58 : List (Op bits) := [.constant 8 ⟨58, Nat.lt_trans (by decide : 58 < 5969) hWide⟩]
  have hFC58 : Fits workCap opsC58 I8 := by simp only [opsC58, Fits, Op.fits, and_true]
  obtain ⟨I9, hI9_def⟩ : ∃ I9, I9 = eval opsC58 I8 := ⟨_, rfl⟩
  have hI9_8 : I9.reg 8 = 58 := by rw [hI9_def]; rfl
  have hI9_c : I9.cell = I8.cell := by rw [hI9_def]; rfl
  have hI9_k : ∀ r : Fin 15, r ≠ 8 → r ≠ 14 → I9.reg r = I0.reg r := by
    intro r hr8 hr14; rw [hI9_def]; change (I8.setReg 8 _).reg r = _
    rw [image_setReg_reg_ne _ _ _ _ hr8, hS28.2.2.1 r hr14, hL_D.2.2.2.1 r hr8 hr14,
      hS27.2.2.1 r hr14, hL_N.2.2.2.1 r hr8 hr14, hS26.2.2.1 r hr14, hI3_k r hr8 hr14]
  have hS29 := storeOffOps_spec (workCap := workCap) hWide 11 8 14 (by decide) (by decide) 29 (by decide) I9
    (by rw [hI9_k 11 (by decide) (by decide), h11]; omega) (by rw [hI9_k 11 (by decide) (by decide), h11]; omega)
  obtain ⟨I10, hI10_def⟩ : ∃ I10, I10 = eval (storeOffOps hWide 11 8 14 29 (by decide)) I9 := ⟨_, rfl⟩
  rw [← hI10_def] at hS29
  have hS30 := storeOffOps_spec (workCap := workCap) hWide 11 7 14 (by decide) (by decide) 30 (by decide) I10
    (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)
    (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)
  obtain ⟨I11, hI11_def⟩ : ∃ I11, I11 = eval (storeOffOps hWide 11 7 14 30 (by decide)) I10 := ⟨_, rfl⟩
  rw [← hI11_def] at hS30
  have hS31 := storeOffOps_spec (workCap := workCap) hWide 11 0 14 (by decide) (by decide) 31 (by decide) I11
    (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)
    (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)
  obtain ⟨I12, hI12_def⟩ : ∃ I12, I12 = eval (storeOffOps hWide 11 0 14 31 (by decide)) I11 := ⟨_, rfl⟩
  rw [← hI12_def] at hS31
  have hI12_k : ∀ r : Fin 15, r ≠ 8 → r ≠ 14 → I12.reg r = I0.reg r := by
    intro r hr8 hr14; rw [hS31.2.2.1 r hr14, hS30.2.2.1 r hr14, hS29.2.2.1 r hr14, hI9_k r hr8 hr14]
  let opsRaw : List (Op bits) :=
    [.add 13 11 13, .store 13 4, .add 13 13 1, .store 13 5, .add 13 13 1, .store 13 0]
  have hFRaw : Fits workCap opsRaw I12 := by
    simp only [opsRaw, Fits, Op.fits, Op.eval, setReg_reg_ite, image_setCell_reg, Fin.reduceEq, ite_true, ite_false, and_true]
    rw [hI12_k 11 (by decide) (by decide), hI12_k 13 (by decide) (by decide),
      hI12_k 1 (by decide) (by decide), h11, h13, h1]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨I13, hI13_def⟩ : ∃ I13, I13 = eval opsRaw I12 := ⟨_, rfl⟩
  have hI13_cell_scr : ∀ addr, addr < work → I13.cell addr = I0.cell addr := by
    intro addr hlt
    rw [hI13_def]
    simp only [opsRaw, eval, List.foldl_cons, List.foldl_nil, Op.eval, image_setReg_cell, setCell_cell_ite,
      image_setCell_reg, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
    rw [hI12_k 11 (by decide) (by decide), hI12_k 13 (by decide) (by decide), hI12_k 1 (by decide) (by decide),
      h11, h13, h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hS31.2.2.2.2 addr (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS30.2.2.2.2 addr (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS29.2.2.2.2 addr (by rw [hI9_k 11 (by decide) (by decide), h11]; omega), hI9_c]
    rw [hS28.2.2.2.2 addr (by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide),
      hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega)]
    rw [hL_D.2.2.2.2]; exact hI6_cell_scr addr hlt
  have hI13_k : ∀ r : Fin 15, r ≠ 8 → r ≠ 13 → r ≠ 14 → I13.reg r = I0.reg r := by
    intro r hr8 hr13 hr14
    rw [hI13_def]
    simp only [opsRaw, eval, List.foldl_cons, List.foldl_nil, Op.eval, image_setCell_reg, setReg_reg_ite, hr13, ite_false]
    exact hI12_k r hr8 hr14
  have hL_E := loadOffOps_spec (workCap := workCap) hWide 2 7 14 (by decide) scEmitBase (by decide) I13
    (by rw [hI13_k 2 (by decide) (by decide) (by decide), h2]; unfold scEmitBase; omega)
    (by rw [hI13_k 2 (by decide) (by decide) (by decide), h2]; unfold scEmitBase; omega)
    (by rw [hI13_k 2 (by decide) (by decide) (by decide), h2, hI13_cell_scr _ (by unfold scEmitBase; omega)]; exact hScrEmit)
  obtain ⟨I14, hI14_def⟩ : ∃ I14, I14 = eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I13 := ⟨_, rfl⟩
  rw [← hI14_def] at hL_E
  have hL_N2 := loadOffOps_spec (workCap := workCap) hWide 2 8 14 (by decide) scN (by decide) I14
    (by rw [hL_E.2.2.2.1 2 (by decide) (by decide), hI13_k 2 (by decide) (by decide) (by decide), h2]; unfold scN; omega)
    (by rw [hL_E.2.2.2.1 2 (by decide) (by decide), hI13_k 2 (by decide) (by decide) (by decide), h2]; unfold scN; omega)
    (by rw [hL_E.2.2.2.1 2 (by decide) (by decide), hI13_k 2 (by decide) (by decide) (by decide), h2,
      hL_E.2.2.2.2, hI13_cell_scr _ (by unfold scN; omega)]; exact hScrN)
  obtain ⟨I15, hI15_def⟩ : ∃ I15, I15 = eval (loadOffOps hWide 2 8 14 scN (by decide)) I14 := ⟨_, rfl⟩
  rw [← hI15_def] at hL_N2
  have hL_QS := loadOffOps_spec (workCap := workCap) hWide 2 9 14 (by decide) scQStart (by decide) I15
    (by rw [hL_N2.2.2.2.1 2 (by decide) (by decide), hL_E.2.2.2.1 2 (by decide) (by decide),
      hI13_k 2 (by decide) (by decide) (by decide), h2]; unfold scQStart; omega)
    (by rw [hL_N2.2.2.2.1 2 (by decide) (by decide), hL_E.2.2.2.1 2 (by decide) (by decide),
      hI13_k 2 (by decide) (by decide) (by decide), h2]; unfold scQStart; omega)
    (by rw [hL_N2.2.2.2.1 2 (by decide) (by decide), hL_E.2.2.2.1 2 (by decide) (by decide),
      hI13_k 2 (by decide) (by decide) (by decide), h2, hL_N2.2.2.2.2, hL_E.2.2.2.2,
      hI13_cell_scr _ (by unfold scQStart; omega)]; exact hScrQS)
  obtain ⟨I16, hI16_def⟩ : ∃ I16, I16 = eval (loadOffOps hWide 2 9 14 scQStart (by decide)) I15 := ⟨_, rfl⟩
  rw [← hI16_def] at hL_QS
  have hI16_0 : I16.reg 0 = 0 := by rw [hL_QS.2.2.2.1 0 (by decide) (by decide), hL_N2.2.2.2.1 0 (by decide) (by decide),
    hL_E.2.2.2.1 0 (by decide) (by decide), hI13_k 0 (by decide) (by decide) (by decide), h0]
  have hI16_1 : I16.reg 1 = 1 := by rw [hL_QS.2.2.2.1 1 (by decide) (by decide), hL_N2.2.2.2.1 1 (by decide) (by decide),
    hL_E.2.2.2.1 1 (by decide) (by decide), hI13_k 1 (by decide) (by decide) (by decide), h1]
  have hI16_2 : I16.reg 2 = 64 * C.sb := by rw [hL_QS.2.2.2.1 2 (by decide) (by decide), hL_N2.2.2.2.1 2 (by decide) (by decide),
    hL_E.2.2.2.1 2 (by decide) (by decide), hI13_k 2 (by decide) (by decide) (by decide), h2]
  have hI16_5 : I16.reg 5 = mD := by rw [hL_QS.2.2.2.1 5 (by decide) (by decide), hL_N2.2.2.2.1 5 (by decide) (by decide),
    hL_E.2.2.2.1 5 (by decide) (by decide), hI13_k 5 (by decide) (by decide) (by decide), h5]
  have hI16_6 : I16.reg 6 = C.sb := by rw [hL_QS.2.2.2.1 6 (by decide) (by decide), hL_N2.2.2.2.1 6 (by decide) (by decide),
    hL_E.2.2.2.1 6 (by decide) (by decide), hI13_k 6 (by decide) (by decide) (by decide), h6]
  have hI16_7 : I16.reg 7 = C.emitBase := by rw [hL_QS.2.2.2.1 7 (by decide) (by decide), hL_N2.2.2.2.1 7 (by decide) (by decide), hL_E.2.1]
  have hI16_8 : I16.reg 8 = C.n := by rw [hL_QS.2.2.2.1 8 (by decide) (by decide), hL_N2.2.1]
  have hI16_9 : I16.reg 9 = qStartFn C.S d := hL_QS.2.1
  have hI16_11 : I16.reg 11 = work := by rw [hL_QS.2.2.2.1 11 (by decide) (by decide), hL_N2.2.2.2.1 11 (by decide) (by decide),
    hL_E.2.2.2.1 11 (by decide) (by decide), hI13_k 11 (by decide) (by decide) (by decide), h11]
  let opsEnd : List (Op bits) :=
    [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 1, .add 3 3 9,
     .add 4 11 6, .add 4 4 6, .add 4 4 6, .constant 14 ⟨60, Nat.lt_trans (by decide : 60 < 5969) hWide⟩, .add 4 4 14]
  have hFEnd : Fits workCap opsEnd I16 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI16_7, hI16_8, hI16_1, hI16_9, hI16_11, hI16_6]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hEval : J = eval opsEnd I16 := by
    unfold J setupPreP4; simp only [List.append_assoc]
    rw [eval_append, ← hI1_def, eval_append, ← hI2_def, eval_append, ← hI3_def, eval_append, ← hI4_def,
      eval_append, ← hI5_def, eval_append, ← hI6_def, eval_append, ← hI7_def, eval_append, ← hI8_def,
      eval_append, ← hI9_def, eval_append, ← hI10_def, eval_append, ← hI11_def, eval_append, ← hI12_def,
      eval_append, ← hI13_def, eval_append, ← hI14_def, eval_append, ← hI15_def, eval_append, ← hI16_def]
  have hFits : Fits workCap (setupPreP4 (bits := bits) C.hWide) I0 := by
    unfold setupPreP4; simp only [List.append_assoc]
    exact fits_append_of hFA8a hI1_def.symm <| fits_append_of hS25.1 hI2_def.symm <| fits_append_of hFA8b hI3_def.symm <|
      fits_append_of hS26.1 hI4_def.symm <| fits_append_of hL_N.1 hI5_def.symm <| fits_append_of hS27.1 hI6_def.symm <|
      fits_append_of hL_D.1 hI7_def.symm <| fits_append_of hS28.1 hI8_def.symm <| fits_append_of hFC58 hI9_def.symm <|
      fits_append_of hS29.1 hI10_def.symm <| fits_append_of hS30.1 hI11_def.symm <| fits_append_of hS31.1 hI12_def.symm <|
      fits_append_of hFRaw hI13_def.symm <| fits_append_of hL_E.1 hI14_def.symm <| fits_append_of hL_N2.1 hI15_def.symm <|
      fits_append_of hL_QS.1 hI16_def.symm hFEnd
  have hJ_c : ∀ a, J.cell a = I13.cell a := by
    intro a; rw [hEval]; change (eval opsEnd I16).cell a = I13.cell a
    have ce : (eval opsEnd I16).cell a = I16.cell a := rfl
    rw [ce, hL_QS.2.2.2.2, hL_N2.2.2.2.2, hL_E.2.2.2.2]
  have h12_cell : ∀ a, work + 32 ≤ a → I12.cell a = I0.cell a := by
    intro a ha
    rw [hS31.2.2.2.2 a (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS30.2.2.2.2 a (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)]
    rw [hS29.2.2.2.2 a (by rw [hI9_k 11 (by decide) (by decide), h11]; omega), hI9_c]
    rw [hS28.2.2.2.2 a (by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide),
      hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega)]
    rw [hL_D.2.2.2.2, hS27.2.2.2.2 a (by rw [hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide),
      hI3_k 11 (by decide) (by decide), h11]; omega)]
    rw [hL_N.2.2.2.2, hS26.2.2.2.2 a (by rw [hI3_k 11 (by decide) (by decide), h11]; omega), hI3_c]
    rw [hS25.2.2.2.2 a (by rw [hI1_k 11 (by decide), h11]; omega), hI1_c]
  have hI13_raw : ∀ a, work + 32 ≤ a → I13.cell a =
      if a = work + 2 * C.sb + 62 then some 0
      else if a = work + 2 * C.sb + 61 then some mD
      else if a = work + 2 * C.sb + 60 then some nD
      else I0.cell a := by
    intro a ha
    have e0 : 67 * C.sb + (2 * C.sb + 60) = work + 2 * C.sb + 60 := by omega
    have e1 : work + (2 * C.sb + 60) + 1 = work + 2 * C.sb + 61 := by omega
    have e2 : work + (2 * C.sb + 60) + 1 + 1 = work + 2 * C.sb + 62 := by omega
    rw [hI13_def]
    simp only [opsRaw, eval, List.foldl_cons, List.foldl_nil, Op.eval, image_setReg_cell, setCell_cell_ite,
      image_setCell_reg, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
    rw [hI12_k 11 (by decide) (by decide), hI12_k 13 (by decide) (by decide), hI12_k 1 (by decide) (by decide),
      hI12_k 4 (by decide) (by decide), hI12_k 5 (by decide) (by decide), hI12_k 0 (by decide) (by decide),
      h11, h13, h1, h4, h5, h0, h12_cell a ha, e2, e1, e0]
  have hI13_low : ∀ a, a < work + 32 → I13.cell a = I12.cell a := by
    intro a ha
    rw [hI13_def]
    simp only [opsRaw, eval, List.foldl_cons, List.foldl_nil, Op.eval, image_setReg_cell, setCell_cell_ite,
      image_setCell_reg, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
    rw [hI12_k 11 (by decide) (by decide), hI12_k 13 (by decide) (by decide), hI12_k 1 (by decide) (by decide),
      h11, h13, h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI16_0
  · change J.reg 1 = 1; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI16_1
  · change J.reg 2 = 64 * C.sb; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI16_2
  · change J.reg 3 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI16_7, hI16_8, hI16_1, hI16_9]; omega
  · change J.reg 4 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI16_11, hI16_6]; omega
  · change J.reg 5 = mD; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI16_5
  all_goals try rw [hJ_c]
  · rw [hI13_low _ (by omega),
      hS31.2.2.2.2 _ (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS30.2.2.2.2 _ (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS29.2.2.2.2 _ (by rw [hI9_k 11 (by decide) (by decide), h11]; omega), hI9_c,
      hS28.2.2.2.2 _ (by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide),
        hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega),
      hL_D.2.2.2.2,
      hS27.2.2.2.2 _ (by rw [hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide),
        hI3_k 11 (by decide) (by decide), h11]; omega),
      hL_N.2.2.2.2,
      hS26.2.2.2.2 _ (by rw [hI3_k 11 (by decide) (by decide), h11]; omega), hI3_c]
    have r1_11 : I1.reg 11 = work := by rw [hI1_k 11 (by decide), h11]
    rw [← r1_11, ← hI1_8]; exact hS25.2.2.2.1
  · rw [hI13_low _ (by omega),
      hS31.2.2.2.2 _ (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS30.2.2.2.2 _ (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS29.2.2.2.2 _ (by rw [hI9_k 11 (by decide) (by decide), h11]; omega), hI9_c,
      hS28.2.2.2.2 _ (by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide),
        hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega),
      hL_D.2.2.2.2,
      hS27.2.2.2.2 _ (by rw [hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide),
        hI3_k 11 (by decide) (by decide), h11]; omega),
      hL_N.2.2.2.2]
    have r3_11 : I3.reg 11 = work := by rw [hI3_k 11 (by decide) (by decide), h11]
    rw [← r3_11, ← hI3_8]; exact hS26.2.2.2.1
  · rw [hI13_low _ (by omega),
      hS31.2.2.2.2 _ (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS30.2.2.2.2 _ (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS29.2.2.2.2 _ (by rw [hI9_k 11 (by decide) (by decide), h11]; omega), hI9_c,
      hS28.2.2.2.2 _ (by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide),
        hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega),
      hL_D.2.2.2.2]
    have r5_11 : I5.reg 11 = work := by rw [hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide),
      hI3_k 11 (by decide) (by decide), h11]
    rw [← r5_11, ← hL_N.2.1]; exact hS27.2.2.2.1
  · rw [hI13_low _ (by omega),
      hS31.2.2.2.2 _ (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS30.2.2.2.2 _ (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS29.2.2.2.2 _ (by rw [hI9_k 11 (by decide) (by decide), h11]; omega), hI9_c]
    have r7_11 : I7.reg 11 = work := by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide),
      hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]
    rw [← r7_11, ← hL_D.2.1]; exact hS28.2.2.2.1
  · rw [hI13_low _ (by omega),
      hS31.2.2.2.2 _ (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
      hS30.2.2.2.2 _ (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)]
    have r9_11 : I9.reg 11 = work := by rw [hI9_k 11 (by decide) (by decide), h11]
    rw [← r9_11, ← hI9_8]; exact hS29.2.2.2.1
  · rw [hI13_low _ (by omega),
      hS31.2.2.2.2 _ (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega)]
    have r10_11 : I10.reg 11 = work := by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]
    have r10_7 : I10.reg 7 = 32 * nD + 7 * mD + 17 := by rw [hS29.2.2.1 7 (by decide), hI9_k 7 (by decide) (by decide), h7]
    rw [← r10_11, ← r10_7]; exact hS30.2.2.2.1
  · rw [hI13_low _ (by omega)]
    have r11_11 : I11.reg 11 = work := by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]
    have r11_0 : I11.reg 0 = 0 := by rw [hS30.2.2.1 0 (by decide), hS29.2.2.1 0 (by decide), hI9_k 0 (by decide) (by decide), h0]
    rw [← r11_11, ← r11_0]; exact hS31.2.2.2.1
  · rw [hI13_raw _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [hI13_raw _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [hI13_raw _ (by omega), ite_eq_left rfl]
  · intro a ha
    rw [hJ_c a]
    rcases ha with ha | ⟨ha1, ha2⟩ | ha
    · rw [hI13_low a (by omega),
        hS31.2.2.2.2 a (by rw [hS30.2.2.1 11 (by decide), hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
        hS30.2.2.2.2 a (by rw [hS29.2.2.1 11 (by decide), hI9_k 11 (by decide) (by decide), h11]; omega),
        hS29.2.2.2.2 a (by rw [hI9_k 11 (by decide) (by decide), h11]; omega), hI9_c,
        hS28.2.2.2.2 a (by rw [hL_D.2.2.2.1 11 (by decide) (by decide), hS27.2.2.1 11 (by decide),
          hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide), h11]; omega),
        hL_D.2.2.2.2,
        hS27.2.2.2.2 a (by rw [hL_N.2.2.2.1 11 (by decide) (by decide), hS26.2.2.1 11 (by decide),
          hI3_k 11 (by decide) (by decide), h11]; omega),
        hL_N.2.2.2.2,
        hS26.2.2.2.2 a (by rw [hI3_k 11 (by decide) (by decide), h11]; omega), hI3_c,
        hS25.2.2.2.2 a (by rw [hI1_k 11 (by decide), h11]; omega), hI1_c]
    · rw [hI13_raw a ha1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [hI13_raw a (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem setupPreOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d nD mD : Nat} (hdLt : d < C.Q)
    (hnD : nD ≤ C.n) (hmD : mD ≤ C.g'.arcCount)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrN : (s.data[64 * C.sb + scN]?).map Fin.val = some C.n)
    (hScrEmit : (s.data[64 * C.sb + scEmitBase]?).map Fin.val = some C.emitBase)
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (_hScrD : (s.data[64 * C.sb + scD]?).map Fin.val = some d)
    (hScrND : (s.data[64 * C.sb + scND]?).map Fin.val = some nD)
    (hScrMD : (s.data[64 * C.sb + scMD]?).map Fin.val = some mD)
    (hScrQS : (s.data[64 * C.sb + scQStart]?).map Fin.val = some (qStartFn C.S d))
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb))
    (hScrReg : (s.data[64 * C.sb + scRegBaseVM]?).map Fin.val = some (66 * C.sb + 100)) :
    let I0 := image s
    let J := eval (setupPreOps (bits := bits) C.hWide) I0
    let work := 67 * C.sb
    Fits workCap (setupPreOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 3 = C.emitBase + 3 * C.n + 1 + qStartFn C.S d ∧
    J.reg 4 = work + 3 * C.sb + 60 ∧
    J.reg 5 = mD ∧
    (∀ k < 17, J.cell (66 * C.sb + 100 + k) = some 0) ∧
    J.cell (work + 13) = some (60 * C.sb) ∧
    J.cell (work + 14) = some (56 * C.sb) ∧
    J.cell (work + 18) = some (2 * C.sb + 60) ∧
    J.cell (work + 45) = some (2 * C.sb + 60) ∧
    J.cell (work + 46) = some (4 * C.sb) ∧
    J.cell (work + 19) = some (4 * C.sb) ∧
    J.cell (work + 20) = some (3 * C.sb + 60) ∧
    J.cell (work + 21) = some (3 * C.sb + 60 + mD) ∧
    J.cell (work + 22) = some (3 * C.sb + 60 + 2 * mD) ∧
    J.cell (work + 23) = some nD ∧
    J.cell (work + 24) = some mD ∧
    J.cell (work + 25) = some (4 * C.sb + (25 * nD + 7 * mD + 13)) ∧
    J.cell (work + 26) = some (4 * C.sb + (32 * nD + 7 * mD + 17)) ∧
    J.cell (work + 27) = some C.n ∧
    J.cell (work + 28) = some d ∧
    J.cell (work + 29) = some 58 ∧
    J.cell (work + 30) = some (32 * nD + 7 * mD + 17) ∧
    J.cell (work + 31) = some 0 ∧
    J.cell (work + 2 * C.sb + 60) = some nD ∧
    J.cell (work + 2 * C.sb + 61) = some mD ∧
    J.cell (work + 2 * C.sb + 62) = some 0 ∧
    (∀ a, a < 66 * C.sb + 100 ∨ (66 * C.sb + 117 ≤ a ∧ a < work + 13) ∨
      (work + 32 ≤ a ∧ a < work + 45) ∨ (work + 47 ≤ a ∧ a < work + 2 * C.sb + 60) ∨
      work + 2 * C.sb + 63 ≤ a → J.cell a = I0.cell a) := by
  intro I0 J work
  have hScrFit := C.scrFits.1
  have hSb1500 : 1500 ≤ C.sb := by rw [← C.sb_ge]; omega
  obtain ⟨I1, hI1_def⟩ : ∃ I1, I1 = eval (setupPreP1 (bits := bits) C.hWide) I0 := ⟨_, rfl⟩
  have hP1 := setupPreP1_spec C I0 h0 h1 h2 hScrSb hScrND hScrMD hScrWork hScrReg
  rw [← hI1_def] at hP1
  obtain ⟨hF1, h1_0, h1_1, h1_2, h1_4, h1_5, h1_6, h1_11, h1_zero, h1_fr⟩ := hP1
  obtain ⟨I2, hI2_def⟩ : ∃ I2, I2 = eval (setupPreP2 (bits := bits) C.hWide) I1 := ⟨_, rfl⟩
  have hP2 := setupPreP2_spec C I1 hnD hmD h1_0 h1_1 h1_2 h1_4 h1_5 h1_6 h1_11
  rw [← hI2_def] at hP2
  obtain ⟨hF2, h2_0, h2_1, h2_2, h2_4, h2_5, h2_6, h2_11, h2_7, h2_8, h2_10, h2_12, h2_13, h2_c⟩ := hP2
  obtain ⟨I3, hI3_def⟩ : ∃ I3, I3 = eval (setupPreP3 (bits := bits) C.hWide) I2 := ⟨_, rfl⟩
  have hP3 := setupPreP3_spec C I2 hnD hmD h2_0 h2_1 h2_2 h2_4 h2_5 h2_6 h2_7 h2_8 h2_10 h2_11 h2_12 h2_13
  rw [← hI3_def] at hP3
  obtain ⟨hF3, h3_0, h3_1, h3_2, h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_11, h3_13,
    hc13, hc14, hc18, hc45, hc46, hc19, hc20, hc21, hc22, hc23, hc24, h3_fr⟩ := hP3
  obtain ⟨I4, hI4_def⟩ : ∃ I4, I4 = eval (setupPreP4 (bits := bits) C.hWide) I3 := ⟨_, rfl⟩
  have hP4 :=
    setupPreP4_spec C I3 hdLt hnD hmD h3_0 h3_1 h3_2 h3_4 h3_5 h3_6 h3_7 h3_8 h3_9 h3_11 h3_13
      (by rw [h3_fr _ (by unfold scN; omega), h2_c, h1_fr _ (by unfold scN; omega)]; exact hScrN)
      (by rw [h3_fr _ (by unfold scEmitBase; omega), h2_c, h1_fr _ (by unfold scEmitBase; omega)]; exact hScrEmit)
      (by rw [h3_fr _ (by unfold scD; omega), h2_c, h1_fr _ (by unfold scD; omega)]; exact _hScrD)
      (by rw [h3_fr _ (by unfold scQStart; omega), h2_c, h1_fr _ (by unfold scQStart; omega)]; exact hScrQS)
  rw [← hI4_def] at hP4
  obtain ⟨hF4, h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, hc25, hc26, hc27, hc28, hc29, hc30, hc31,
    hcR0, hcR1, hcR2, h4_fr⟩ := hP4
  have hEval : J = I4 := by
    unfold J; rw [setupPreOps_eq_parts, eval_append, eval_append, eval_append, ← hI1_def, ← hI2_def, ← hI3_def, ← hI4_def]
  have hFits : Fits workCap (setupPreOps (bits := bits) C.hWide) I0 := by
    rw [setupPreOps_eq_parts]
    have hF12 : Fits workCap (setupPreP1 C.hWide ++ setupPreP2 C.hWide) I0 := fits_append_of hF1 hI1_def.symm hF2
    have hF123 : Fits workCap (setupPreP1 C.hWide ++ setupPreP2 C.hWide ++ setupPreP3 C.hWide) I0 :=
      fits_append_of hF12 (by rw [eval_append, ← hI1_def, ← hI2_def]) hF3
    exact fits_append_of hF123 (by rw [eval_append, eval_append, ← hI1_def, ← hI2_def, ← hI3_def]) hF4
  refine ⟨hFits, ?_⟩
  rw [hEval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h4_0
  · exact h4_1
  · exact h4_2
  · exact h4_3
  · exact h4_4
  · exact h4_5
  · intro k hk; rw [h4_fr _ (by omega), h3_fr _ (by omega), h2_c]; exact h1_zero k hk
  · rw [h4_fr _ (by omega)]; exact hc13
  · rw [h4_fr _ (by omega)]; exact hc14
  · rw [h4_fr _ (by omega)]; exact hc18
  · rw [h4_fr _ (by omega)]; exact hc45
  · rw [h4_fr _ (by omega)]; exact hc46
  · rw [h4_fr _ (by omega)]; exact hc19
  · rw [h4_fr _ (by omega)]; exact hc20
  · rw [h4_fr _ (by omega)]; exact hc21
  · rw [h4_fr _ (by omega)]; exact hc22
  · rw [h4_fr _ (by omega)]; exact hc23
  · rw [h4_fr _ (by omega)]; exact hc24
  · exact hc25
  · exact hc26
  · exact hc27
  · exact hc28
  · exact hc29
  · exact hc30
  · exact hc31
  · exact hcR0
  · exact hcR1
  · exact hcR2
  · intro a ha
    rw [h4_fr a (by omega), h3_fr a (by omega), h2_c]; exact h1_fr a (by omega)

private theorem prepHeadCopyOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d mD : Nat} (_hdLt : d < C.Q) (hmD : mD ≤ C.g'.arcCount)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrN : (s.data[64 * C.sb + scN]?).map Fin.val = some C.n)
    (hScrM : (s.data[64 * C.sb + scM]?).map Fin.val = some C.g'.arcCount)
    (hScrEmit : (s.data[64 * C.sb + scEmitBase]?).map Fin.val = some C.emitBase)
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrMD : (s.data[64 * C.sb + scMD]?).map Fin.val = some mD)
    (hScrQS : (s.data[64 * C.sb + scQStart]?).map Fin.val = some (qStartFn C.S d))
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb)) :
    let I0 := image s
    let J := eval (prepHeadCopyOps (bits := bits) C.hWide) I0
    Fits workCap (prepHeadCopyOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 3 = C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d ∧
    J.reg 4 = 67 * C.sb + 3 * C.sb + 60 + mD ∧
    J.reg 5 = mD ∧
    J.cell = I0.cell := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hSbGe := C.sb_ge; have hArcLe := C.hArcLe; have hEmitEnd := C.hEmitEnd
  have hQSLe : qStartFn C.S d ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S d
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 7 14 (by decide) scEmitBase (by decide) I0
    (by rw [hI0_2]; unfold scEmitBase; omega) (by rw [hI0_2]; unfold scEmitBase; omega) (by rw [hI0_2]; exact hScrEmit)
  let I1 := eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 8 14 (by decide) scN (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scN; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scN; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrN)
  let I2 := eval (loadOffOps hWide 2 8 14 scN (by decide)) I1
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 9 14 (by decide) scM (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrM)
  let I3 := eval (loadOffOps hWide 2 9 14 scM (by decide)) I2
  have hL4 := loadOffOps_spec (workCap := workCap) hWide 2 10 14 (by decide) scQStart (by decide) I3
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scQStart; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scQStart; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrQS)
  let I4 := eval (loadOffOps hWide 2 10 14 scQStart (by decide)) I3
  have hL5 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I4
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scWorkBaseVM; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scWorkBaseVM; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrWork)
  let I5 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I4
  have hL6 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I5
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrSb)
  let I6 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I5
  have hL7 := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scMD (by decide) I6
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
        unfold scMD; omega)
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
        unfold scMD; omega)
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrMD)
  let I7 := eval (loadOffOps hWide 2 5 14 scMD (by decide)) I6
  have rI7 : ∀ r : Fin 15, r ≠ 14 → r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 10 → r ≠ 9 → r ≠ 8 → r ≠ 7 → I7.reg r = I0.reg r := by
    intro r _ h5 h6 h11 h10 h9 h8 h7
    rw [hL7.2.2.2.1 r h5 (by assumption), hL6.2.2.2.1 r h6 (by assumption), hL5.2.2.2.1 r h11 (by assumption),
      hL4.2.2.2.1 r h10 (by assumption), hL3.2.2.2.1 r h9 (by assumption), hL2.2.2.2.1 r h8 (by assumption),
      hL1.2.2.2.1 r h7 (by assumption)]
  have hI7_0 : I7.reg 0 = 0 := by rw [rI7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_0
  have hI7_1 : I7.reg 1 = 1 := by rw [rI7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_1
  have hI7_2 : I7.reg 2 = 64 * C.sb := by rw [rI7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_2
  have hI7_5 : I7.reg 5 = mD := hL7.2.1
  have hI7_6 : I7.reg 6 = C.sb := by rw [hL7.2.2.2.1 6 (by decide) (by decide), hL6.2.1]
  have hI7_7 : I7.reg 7 = C.emitBase := by
    rw [hL7.2.2.2.1 7 (by decide) (by decide), hL6.2.2.2.1 7 (by decide) (by decide), hL5.2.2.2.1 7 (by decide) (by decide),
      hL4.2.2.2.1 7 (by decide) (by decide), hL3.2.2.2.1 7 (by decide) (by decide), hL2.2.2.2.1 7 (by decide) (by decide), hL1.2.1]
  have hI7_8 : I7.reg 8 = C.n := by
    rw [hL7.2.2.2.1 8 (by decide) (by decide), hL6.2.2.2.1 8 (by decide) (by decide), hL5.2.2.2.1 8 (by decide) (by decide),
      hL4.2.2.2.1 8 (by decide) (by decide), hL3.2.2.2.1 8 (by decide) (by decide), hL2.2.1]
  have hI7_9 : I7.reg 9 = C.g'.arcCount := by
    rw [hL7.2.2.2.1 9 (by decide) (by decide), hL6.2.2.2.1 9 (by decide) (by decide), hL5.2.2.2.1 9 (by decide) (by decide),
      hL4.2.2.2.1 9 (by decide) (by decide), hL3.2.1]
  have hI7_10 : I7.reg 10 = qStartFn C.S d := by
    rw [hL7.2.2.2.1 10 (by decide) (by decide), hL6.2.2.2.1 10 (by decide) (by decide), hL5.2.2.2.1 10 (by decide) (by decide), hL4.2.1]
  have hI7_11 : I7.reg 11 = 67 * C.sb := by
    rw [hL7.2.2.2.1 11 (by decide) (by decide), hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.1]
  let opsEnd : List (Op bits) :=
    [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 9, .add 3 3 1, .add 3 3 10,
     .add 4 11 6, .add 4 4 6, .add 4 4 6, .constant 14 ⟨60, by omega⟩, .add 4 4 14, .add 4 4 5]
  have hFEnd : Fits workCap opsEnd I7 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI7_7, hI7_8, hI7_9, hI7_1, hI7_10, hI7_11, hI7_6, hI7_5]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  have hEval : J = eval opsEnd I7 := by
    unfold J prepHeadCopyOps
    conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 8 14 scN (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 9 14 scM (by decide)) I2 = I3 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 10 14 scQStart (by decide)) I3 = I4 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I4 = I5 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 6 14 scSb (by decide)) I5 = I6 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 5 14 scMD (by decide)) I6 = I7 from rfl]
  have hFits : Fits workCap (prepHeadCopyOps (bits := bits) C.hWide) I0 := by
    unfold prepHeadCopyOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL3.1 rfl <|
      fits_append_of hL4.1 rfl <| fits_append_of hL5.1 rfl <| fits_append_of hL6.1 rfl <|
      fits_append_of hL7.1 rfl hFEnd
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_0
  · change J.reg 1 = 1; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_1
  · change J.reg 2 = 64 * C.sb; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_2
  · change J.reg 3 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI7_7, hI7_8, hI7_9, hI7_1, hI7_10]; omega
  · change J.reg 4 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI7_11, hI7_6, hI7_5]; omega
  · change J.reg 5 = mD; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_5
  · rw [hEval]; change I7.cell = I0.cell; rw [hL7.2.2.2.2, hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]

private theorem prepTailCopyOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d mD : Nat} (_hdLt : d < C.Q) (hmD : mD ≤ C.g'.arcCount)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrN : (s.data[64 * C.sb + scN]?).map Fin.val = some C.n)
    (hScrM : (s.data[64 * C.sb + scM]?).map Fin.val = some C.g'.arcCount)
    (hScrEmit : (s.data[64 * C.sb + scEmitBase]?).map Fin.val = some C.emitBase)
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrMD : (s.data[64 * C.sb + scMD]?).map Fin.val = some mD)
    (hScrQS : (s.data[64 * C.sb + scQStart]?).map Fin.val = some (qStartFn C.S d))
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb)) :
    let I0 := image s
    let J := eval (prepTailCopyOps (bits := bits) C.hWide) I0
    Fits workCap (prepTailCopyOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 3 = C.emitBase + 3 * C.n + 2 * C.g'.arcCount + 1 + qStartFn C.S d ∧
    J.reg 4 = 67 * C.sb + 3 * C.sb + 60 + 2 * mD ∧
    J.reg 5 = mD ∧
    J.cell = I0.cell := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hSbGe := C.sb_ge; have hArcLe := C.hArcLe; have hEmitEnd := C.hEmitEnd
  have hQSLe : qStartFn C.S d ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S d
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 7 14 (by decide) scEmitBase (by decide) I0
    (by rw [hI0_2]; unfold scEmitBase; omega) (by rw [hI0_2]; unfold scEmitBase; omega) (by rw [hI0_2]; exact hScrEmit)
  let I1 := eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 8 14 (by decide) scN (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scN; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scN; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrN)
  let I2 := eval (loadOffOps hWide 2 8 14 scN (by decide)) I1
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 9 14 (by decide) scM (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrM)
  let I3 := eval (loadOffOps hWide 2 9 14 scM (by decide)) I2
  have hL4 := loadOffOps_spec (workCap := workCap) hWide 2 10 14 (by decide) scQStart (by decide) I3
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scQStart; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scQStart; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrQS)
  let I4 := eval (loadOffOps hWide 2 10 14 scQStart (by decide)) I3
  have hL5 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I4
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scWorkBaseVM; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scWorkBaseVM; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrWork)
  let I5 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I4
  have hL6 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I5
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrSb)
  let I6 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I5
  have hL7 := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scMD (by decide) I6
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
        unfold scMD; omega)
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
        unfold scMD; omega)
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrMD)
  let I7 := eval (loadOffOps hWide 2 5 14 scMD (by decide)) I6
  have rI7 : ∀ r : Fin 15, r ≠ 14 → r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 10 → r ≠ 9 → r ≠ 8 → r ≠ 7 → I7.reg r = I0.reg r := by
    intro r _ h5 h6 h11 h10 h9 h8 h7
    rw [hL7.2.2.2.1 r h5 (by assumption), hL6.2.2.2.1 r h6 (by assumption), hL5.2.2.2.1 r h11 (by assumption),
      hL4.2.2.2.1 r h10 (by assumption), hL3.2.2.2.1 r h9 (by assumption), hL2.2.2.2.1 r h8 (by assumption),
      hL1.2.2.2.1 r h7 (by assumption)]
  have hI7_0 : I7.reg 0 = 0 := by rw [rI7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_0
  have hI7_1 : I7.reg 1 = 1 := by rw [rI7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_1
  have hI7_2 : I7.reg 2 = 64 * C.sb := by rw [rI7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_2
  have hI7_5 : I7.reg 5 = mD := hL7.2.1
  have hI7_6 : I7.reg 6 = C.sb := by rw [hL7.2.2.2.1 6 (by decide) (by decide), hL6.2.1]
  have hI7_7 : I7.reg 7 = C.emitBase := by
    rw [hL7.2.2.2.1 7 (by decide) (by decide), hL6.2.2.2.1 7 (by decide) (by decide), hL5.2.2.2.1 7 (by decide) (by decide),
      hL4.2.2.2.1 7 (by decide) (by decide), hL3.2.2.2.1 7 (by decide) (by decide), hL2.2.2.2.1 7 (by decide) (by decide), hL1.2.1]
  have hI7_8 : I7.reg 8 = C.n := by
    rw [hL7.2.2.2.1 8 (by decide) (by decide), hL6.2.2.2.1 8 (by decide) (by decide), hL5.2.2.2.1 8 (by decide) (by decide),
      hL4.2.2.2.1 8 (by decide) (by decide), hL3.2.2.2.1 8 (by decide) (by decide), hL2.2.1]
  have hI7_9 : I7.reg 9 = C.g'.arcCount := by
    rw [hL7.2.2.2.1 9 (by decide) (by decide), hL6.2.2.2.1 9 (by decide) (by decide), hL5.2.2.2.1 9 (by decide) (by decide),
      hL4.2.2.2.1 9 (by decide) (by decide), hL3.2.1]
  have hI7_10 : I7.reg 10 = qStartFn C.S d := by
    rw [hL7.2.2.2.1 10 (by decide) (by decide), hL6.2.2.2.1 10 (by decide) (by decide), hL5.2.2.2.1 10 (by decide) (by decide), hL4.2.1]
  have hI7_11 : I7.reg 11 = 67 * C.sb := by
    rw [hL7.2.2.2.1 11 (by decide) (by decide), hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.1]
  let opsEnd : List (Op bits) :=
    [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 9, .add 3 3 9, .add 3 3 1, .add 3 3 10,
     .add 4 11 6, .add 4 4 6, .add 4 4 6, .constant 14 ⟨60, by omega⟩, .add 4 4 14, .add 4 4 5, .add 4 4 5]
  have hFEnd : Fits workCap opsEnd I7 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI7_7, hI7_8, hI7_9, hI7_1, hI7_10, hI7_11, hI7_6, hI7_5]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  have hEval : J = eval opsEnd I7 := by
    unfold J prepTailCopyOps
    conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 8 14 scN (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 9 14 scM (by decide)) I2 = I3 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 10 14 scQStart (by decide)) I3 = I4 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I4 = I5 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 6 14 scSb (by decide)) I5 = I6 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 5 14 scMD (by decide)) I6 = I7 from rfl]
  have hFits : Fits workCap (prepTailCopyOps (bits := bits) C.hWide) I0 := by
    unfold prepTailCopyOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL3.1 rfl <|
      fits_append_of hL4.1 rfl <| fits_append_of hL5.1 rfl <| fits_append_of hL6.1 rfl <|
      fits_append_of hL7.1 rfl hFEnd
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_0
  · change J.reg 1 = 1; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_1
  · change J.reg 2 = 64 * C.sb; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_2
  · change J.reg 3 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI7_7, hI7_8, hI7_9, hI7_1, hI7_10]; omega
  · change J.reg 4 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI7_11, hI7_6, hI7_5]; omega
  · change J.reg 5 = mD; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_5
  · rw [hEval]; change I7.cell = I0.cell; rw [hL7.2.2.2.2, hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]

private theorem prepRawSrcOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d mD : Nat} (_hdLt : d < C.Q) (_hmD : mD ≤ C.g'.arcCount)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrN : (s.data[64 * C.sb + scN]?).map Fin.val = some C.n)
    (hScrEmit : (s.data[64 * C.sb + scEmitBase]?).map Fin.val = some C.emitBase)
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrMD : (s.data[64 * C.sb + scMD]?).map Fin.val = some mD)
    (hScrQS : (s.data[64 * C.sb + scQStart]?).map Fin.val = some (qStartFn C.S d))
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb)) :
    let I0 := image s
    let J := eval (prepRawSrcOps (bits := bits) C.hWide) I0
    Fits workCap (prepRawSrcOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 3 = C.emitBase + 3 * C.n + 1 + qStartFn C.S d ∧
    J.reg 4 = 67 * C.sb + 2 * C.sb + 63 ∧
    J.reg 5 = mD ∧
    J.cell = I0.cell := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hSbGe := C.sb_ge; have hArcLe := C.hArcLe; have hEmitEnd := C.hEmitEnd
  have hQSLe : qStartFn C.S d ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S d
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 7 14 (by decide) scEmitBase (by decide) I0
    (by rw [hI0_2]; unfold scEmitBase; omega) (by rw [hI0_2]; unfold scEmitBase; omega) (by rw [hI0_2]; exact hScrEmit)
  let I1 := eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 8 14 (by decide) scN (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scN; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scN; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrN)
  let I2 := eval (loadOffOps hWide 2 8 14 scN (by decide)) I1
  have hL4 := loadOffOps_spec (workCap := workCap) hWide 2 10 14 (by decide) scQStart (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scQStart; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scQStart; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrQS)
  let I4 := eval (loadOffOps hWide 2 10 14 scQStart (by decide)) I2
  have hL5 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I4
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
        unfold scWorkBaseVM; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
        unfold scWorkBaseVM; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL4.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrWork)
  let I5 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I4
  have hL6 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I5
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL5.2.2.2.2, hL4.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrSb)
  let I6 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I5
  have hL7 := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scMD (by decide) I6
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scMD; omega)
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scMD; omega)
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrMD)
  let I7 := eval (loadOffOps hWide 2 5 14 scMD (by decide)) I6
  have rI7 : ∀ r : Fin 15, r ≠ 14 → r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 10 → r ≠ 8 → r ≠ 7 → I7.reg r = I0.reg r := by
    intro r _ h5 h6 h11 h10 h8 h7
    rw [hL7.2.2.2.1 r h5 (by assumption), hL6.2.2.2.1 r h6 (by assumption), hL5.2.2.2.1 r h11 (by assumption),
      hL4.2.2.2.1 r h10 (by assumption), hL2.2.2.2.1 r h8 (by assumption), hL1.2.2.2.1 r h7 (by assumption)]
  have hI7_0 : I7.reg 0 = 0 := by rw [rI7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_0
  have hI7_1 : I7.reg 1 = 1 := by rw [rI7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_1
  have hI7_2 : I7.reg 2 = 64 * C.sb := by rw [rI7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_2
  have hI7_5 : I7.reg 5 = mD := hL7.2.1
  have hI7_6 : I7.reg 6 = C.sb := by rw [hL7.2.2.2.1 6 (by decide) (by decide), hL6.2.1]
  have hI7_7 : I7.reg 7 = C.emitBase := by
    rw [hL7.2.2.2.1 7 (by decide) (by decide), hL6.2.2.2.1 7 (by decide) (by decide), hL5.2.2.2.1 7 (by decide) (by decide),
      hL4.2.2.2.1 7 (by decide) (by decide), hL2.2.2.2.1 7 (by decide) (by decide), hL1.2.1]
  have hI7_8 : I7.reg 8 = C.n := by
    rw [hL7.2.2.2.1 8 (by decide) (by decide), hL6.2.2.2.1 8 (by decide) (by decide), hL5.2.2.2.1 8 (by decide) (by decide),
      hL4.2.2.2.1 8 (by decide) (by decide), hL2.2.1]
  have hI7_10 : I7.reg 10 = qStartFn C.S d := by
    rw [hL7.2.2.2.1 10 (by decide) (by decide), hL6.2.2.2.1 10 (by decide) (by decide), hL5.2.2.2.1 10 (by decide) (by decide), hL4.2.1]
  have hI7_11 : I7.reg 11 = 67 * C.sb := by
    rw [hL7.2.2.2.1 11 (by decide) (by decide), hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.1]
  let opsEnd : List (Op bits) :=
    [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 1, .add 3 3 10,
     .add 4 11 6, .add 4 4 6, .constant 14 ⟨63, by omega⟩, .add 4 4 14]
  have hFEnd : Fits workCap opsEnd I7 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI7_7, hI7_8, hI7_1, hI7_10, hI7_11, hI7_6]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hEval : J = eval opsEnd I7 := by
    unfold J prepRawSrcOps
    conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 8 14 scN (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 10 14 scQStart (by decide)) I2 = I4 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I4 = I5 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 6 14 scSb (by decide)) I5 = I6 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 5 14 scMD (by decide)) I6 = I7 from rfl]
  have hFits : Fits workCap (prepRawSrcOps (bits := bits) C.hWide) I0 := by
    unfold prepRawSrcOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL4.1 rfl <|
      fits_append_of hL5.1 rfl <| fits_append_of hL6.1 rfl <| fits_append_of hL7.1 rfl hFEnd
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_0
  · change J.reg 1 = 1; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_1
  · change J.reg 2 = 64 * C.sb; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_2
  · change J.reg 3 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI7_7, hI7_8, hI7_1, hI7_10]; omega
  · change J.reg 4 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI7_11, hI7_6]; omega
  · change J.reg 5 = mD; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_5
  · rw [hEval]; change I7.cell = I0.cell; rw [hL7.2.2.2.2, hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]

private theorem prepRawHeadOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d mD : Nat} (_hdLt : d < C.Q) (hmD : mD ≤ C.g'.arcCount)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrN : (s.data[64 * C.sb + scN]?).map Fin.val = some C.n)
    (hScrM : (s.data[64 * C.sb + scM]?).map Fin.val = some C.g'.arcCount)
    (hScrEmit : (s.data[64 * C.sb + scEmitBase]?).map Fin.val = some C.emitBase)
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrMD : (s.data[64 * C.sb + scMD]?).map Fin.val = some mD)
    (hScrQS : (s.data[64 * C.sb + scQStart]?).map Fin.val = some (qStartFn C.S d))
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb)) :
    let I0 := image s
    let J := eval (prepRawHeadOps (bits := bits) C.hWide) I0
    Fits workCap (prepRawHeadOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 3 = C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d ∧
    J.reg 4 = 67 * C.sb + 2 * C.sb + 63 + mD ∧
    J.reg 5 = mD ∧
    J.cell = I0.cell := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hSbGe := C.sb_ge; have hArcLe := C.hArcLe; have hEmitEnd := C.hEmitEnd
  have hQSLe : qStartFn C.S d ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S d
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 7 14 (by decide) scEmitBase (by decide) I0
    (by rw [hI0_2]; unfold scEmitBase; omega) (by rw [hI0_2]; unfold scEmitBase; omega) (by rw [hI0_2]; exact hScrEmit)
  let I1 := eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 8 14 (by decide) scN (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scN; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scN; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrN)
  let I2 := eval (loadOffOps hWide 2 8 14 scN (by decide)) I1
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 9 14 (by decide) scM (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrM)
  let I3 := eval (loadOffOps hWide 2 9 14 scM (by decide)) I2
  have hL4 := loadOffOps_spec (workCap := workCap) hWide 2 10 14 (by decide) scQStart (by decide) I3
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scQStart; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scQStart; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrQS)
  let I4 := eval (loadOffOps hWide 2 10 14 scQStart (by decide)) I3
  have hL5 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I4
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scWorkBaseVM; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scWorkBaseVM; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrWork)
  let I5 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I4
  have hL6 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I5
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide),
      hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrSb)
  let I6 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I5
  have hL7 := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scMD (by decide) I6
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
        unfold scMD; omega)
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
        unfold scMD; omega)
    (by rw [hL6.2.2.2.1 2 (by decide) (by decide), hL5.2.2.2.1 2 (by decide) (by decide), hL4.2.2.2.1 2 (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrMD)
  let I7 := eval (loadOffOps hWide 2 5 14 scMD (by decide)) I6
  have rI7 : ∀ r : Fin 15, r ≠ 14 → r ≠ 5 → r ≠ 6 → r ≠ 11 → r ≠ 10 → r ≠ 9 → r ≠ 8 → r ≠ 7 → I7.reg r = I0.reg r := by
    intro r _ h5 h6 h11 h10 h9 h8 h7
    rw [hL7.2.2.2.1 r h5 (by assumption), hL6.2.2.2.1 r h6 (by assumption), hL5.2.2.2.1 r h11 (by assumption),
      hL4.2.2.2.1 r h10 (by assumption), hL3.2.2.2.1 r h9 (by assumption), hL2.2.2.2.1 r h8 (by assumption),
      hL1.2.2.2.1 r h7 (by assumption)]
  have hI7_0 : I7.reg 0 = 0 := by rw [rI7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_0
  have hI7_1 : I7.reg 1 = 1 := by rw [rI7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_1
  have hI7_2 : I7.reg 2 = 64 * C.sb := by rw [rI7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hI0_2
  have hI7_5 : I7.reg 5 = mD := hL7.2.1
  have hI7_6 : I7.reg 6 = C.sb := by rw [hL7.2.2.2.1 6 (by decide) (by decide), hL6.2.1]
  have hI7_7 : I7.reg 7 = C.emitBase := by
    rw [hL7.2.2.2.1 7 (by decide) (by decide), hL6.2.2.2.1 7 (by decide) (by decide), hL5.2.2.2.1 7 (by decide) (by decide),
      hL4.2.2.2.1 7 (by decide) (by decide), hL3.2.2.2.1 7 (by decide) (by decide), hL2.2.2.2.1 7 (by decide) (by decide), hL1.2.1]
  have hI7_8 : I7.reg 8 = C.n := by
    rw [hL7.2.2.2.1 8 (by decide) (by decide), hL6.2.2.2.1 8 (by decide) (by decide), hL5.2.2.2.1 8 (by decide) (by decide),
      hL4.2.2.2.1 8 (by decide) (by decide), hL3.2.2.2.1 8 (by decide) (by decide), hL2.2.1]
  have hI7_9 : I7.reg 9 = C.g'.arcCount := by
    rw [hL7.2.2.2.1 9 (by decide) (by decide), hL6.2.2.2.1 9 (by decide) (by decide), hL5.2.2.2.1 9 (by decide) (by decide),
      hL4.2.2.2.1 9 (by decide) (by decide), hL3.2.1]
  have hI7_10 : I7.reg 10 = qStartFn C.S d := by
    rw [hL7.2.2.2.1 10 (by decide) (by decide), hL6.2.2.2.1 10 (by decide) (by decide), hL5.2.2.2.1 10 (by decide) (by decide), hL4.2.1]
  have hI7_11 : I7.reg 11 = 67 * C.sb := by
    rw [hL7.2.2.2.1 11 (by decide) (by decide), hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.1]
  let opsEnd : List (Op bits) :=
    [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 9, .add 3 3 1, .add 3 3 10,
     .add 4 11 6, .add 4 4 6, .constant 14 ⟨63, by omega⟩, .add 4 4 14, .add 4 4 5]
  have hFEnd : Fits workCap opsEnd I7 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI7_7, hI7_8, hI7_9, hI7_1, hI7_10, hI7_11, hI7_6, hI7_5]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hEval : J = eval opsEnd I7 := by
    unfold J prepRawHeadOps
    conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (loadOffOps hWide 2 7 14 scEmitBase (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 8 14 scN (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 9 14 scM (by decide)) I2 = I3 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 10 14 scQStart (by decide)) I3 = I4 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I4 = I5 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 6 14 scSb (by decide)) I5 = I6 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 5 14 scMD (by decide)) I6 = I7 from rfl]
  have hFits : Fits workCap (prepRawHeadOps (bits := bits) C.hWide) I0 := by
    unfold prepRawHeadOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL3.1 rfl <|
      fits_append_of hL4.1 rfl <| fits_append_of hL5.1 rfl <| fits_append_of hL6.1 rfl <|
      fits_append_of hL7.1 rfl hFEnd
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_0
  · change J.reg 1 = 1; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_1
  · change J.reg 2 = 64 * C.sb; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_2
  · change J.reg 3 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI7_7, hI7_8, hI7_9, hI7_1, hI7_10]; omega
  · change J.reg 4 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI7_11, hI7_6, hI7_5]; omega
  · change J.reg 5 = mD; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI7_5
  · rw [hEval]; change I7.cell = I0.cell; rw [hL7.2.2.2.2, hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]

private theorem finishPreSetupOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrIn : (s.data[64 * C.sb + scInBaseVM]?).map Fin.val = some (65 * C.sb))
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb))
    (hScrReg : (s.data[64 * C.sb + scRegBaseVM]?).map Fin.val = some (66 * C.sb + 100)) :
    let I0 := image s
    let J := eval (finishPreSetupOps (bits := bits) C.hWide) I0
    Fits workCap (finishPreSetupOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 10 = 65 * C.sb ∧ J.reg 11 = 67 * C.sb ∧ J.reg 12 = 66 * C.sb + 100 ∧
    J.cell = I0.cell := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 10 14 (by decide) scInBaseVM (by decide) I0
    (by rw [hI0_2]; unfold scInBaseVM; omega) (by rw [hI0_2]; unfold scInBaseVM; omega) (by rw [hI0_2]; exact hScrIn)
  let I1 := eval (loadOffOps hWide 2 10 14 scInBaseVM (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scWorkBaseVM; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scWorkBaseVM; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrWork)
  let I2 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I1
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 12 14 (by decide) scRegBaseVM (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scRegBaseVM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scRegBaseVM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrReg)
  have hEval : J = eval (loadOffOps hWide 2 12 14 scRegBaseVM (by decide)) I2 := by
    unfold J finishPreSetupOps; simp only [List.append_assoc, eval_append]; rfl
  have hFits : Fits workCap (finishPreSetupOps (bits := bits) C.hWide) I0 := by
    unfold finishPreSetupOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl hL3.1
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval, hL3.2.2.2.1 0 (by decide) (by decide), hL2.2.2.2.1 0 (by decide) (by decide), hL1.2.2.2.1 0 (by decide) (by decide)]; exact hI0_0
  · change J.reg 1 = 1; rw [hEval, hL3.2.2.2.1 1 (by decide) (by decide), hL2.2.2.2.1 1 (by decide) (by decide), hL1.2.2.2.1 1 (by decide) (by decide)]; exact hI0_1
  · change J.reg 2 = 64 * C.sb; rw [hEval, hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide)]; exact hI0_2
  · change J.reg 10 = 65 * C.sb; rw [hEval, hL3.2.2.2.1 10 (by decide) (by decide), hL2.2.2.2.1 10 (by decide) (by decide), hL1.2.1]
  · change J.reg 11 = 67 * C.sb; rw [hEval, hL3.2.2.2.1 11 (by decide) (by decide), hL2.2.1]
  · change J.reg 12 = 66 * C.sb + 100; rw [hEval, hL3.2.1]
  · change J.cell = I0.cell; rw [hEval, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]

private theorem setupLookupOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {nVal floorVal basesVal recsVal topVal : Nat}
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb))
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrReg : (s.data[64 * C.sb + scRegBaseVM]?).map Fin.val = some (66 * C.sb + 100))
    (hN : (s.data[67 * C.sb + 51]?).map Fin.val = some nVal)
    (hFl : (s.data[67 * C.sb + 52]?).map Fin.val = some floorVal)
    (hBs : (s.data[67 * C.sb + 53]?).map Fin.val = some basesVal)
    (hRc : (s.data[67 * C.sb + 54]?).map Fin.val = some recsVal)
    (hTp : (s.data[67 * C.sb + 55]?).map Fin.val = some topVal) :
    let I0 := image s
    let J := eval (setupLookupOps (bits := bits) C.hWide) I0
    Fits workCap (setupLookupOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 10 = 69 * C.sb + 60 ∧ J.reg 11 = 71 * C.sb ∧ J.reg 12 = 66 * C.sb + 100 ∧
    J.cell (66 * C.sb + 100) = some nVal ∧
    J.cell (66 * C.sb + 101) = some floorVal ∧
    J.cell (66 * C.sb + 102) = some recsVal ∧
    J.cell (66 * C.sb + 103) = some basesVal ∧
    J.cell (66 * C.sb + 104) = some topVal ∧
    (∀ a, a < 66 * C.sb + 100 ∨ 66 * C.sb + 105 ≤ a → J.cell a = I0.cell a) := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I0
    (by rw [hI0_2]; unfold scWorkBaseVM; omega) (by rw [hI0_2]; unfold scWorkBaseVM; omega) (by rw [hI0_2]; exact hScrWork)
  let I1 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrSb)
  let I2 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I1
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 12 14 (by decide) scRegBaseVM (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scRegBaseVM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scRegBaseVM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrReg)
  let I3 := eval (loadOffOps hWide 2 12 14 scRegBaseVM (by decide)) I2
  have hI3_0 : I3.reg 0 = 0 := by rw [hL3.2.2.2.1 0 (by decide) (by decide), hL2.2.2.2.1 0 (by decide) (by decide), hL1.2.2.2.1 0 (by decide) (by decide)]; exact hI0_0
  have hI3_1 : I3.reg 1 = 1 := by rw [hL3.2.2.2.1 1 (by decide) (by decide), hL2.2.2.2.1 1 (by decide) (by decide), hL1.2.2.2.1 1 (by decide) (by decide)]; exact hI0_1
  have hI3_2 : I3.reg 2 = 64 * C.sb := by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide)]; exact hI0_2
  have hI3_6 : I3.reg 6 = C.sb := by rw [hL3.2.2.2.1 6 (by decide) (by decide), hL2.2.1]
  have hI3_11 : I3.reg 11 = 67 * C.sb := by rw [hL3.2.2.2.1 11 (by decide) (by decide), hL2.2.2.2.1 11 (by decide) (by decide), hL1.2.1]
  have hI3_12 : I3.reg 12 = 66 * C.sb + 100 := hL3.2.1
  have hI3_c : I3.cell = I0.cell := by rw [hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]
  have hL51 := loadOffOps_spec (workCap := workCap) hWide 11 3 14 (by decide) 51 (by decide) I3
    (by rw [hI3_11]; omega) (by rw [hI3_11]; omega) (by rw [hI3_11, hI3_c]; exact hN)
  let I4 := eval (loadOffOps hWide 11 3 14 51 (by decide)) I3
  let opsSt0 : List (Op bits) := [.store 12 3]
  have hFSt0 : Fits workCap opsSt0 I4 := by
    simp only [opsSt0, Fits, Op.fits, and_true]
    change I4.reg 12 < workCap
    rw [hL51.2.2.2.1 12 (by decide) (by decide), hI3_12]; omega
  let I5 := eval opsSt0 I4
  have hL52 := loadOffOps_spec (workCap := workCap) hWide 11 3 14 (by decide) 52 (by decide) I5
    (by change (I4.setCell (I4.reg 12) (I4.reg 3)).reg 11 + 52 < workCap; rw [image_setCell_reg, hL51.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by change (I4.setCell (I4.reg 12) (I4.reg 3)).reg 11 + 52 < 2 ^ bits; rw [image_setCell_reg, hL51.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by change (I4.setCell (I4.reg 12) (I4.reg 3)).cell ((I4.setCell (I4.reg 12) (I4.reg 3)).reg 11 + 52) = some floorVal
        rw [image_setCell_reg, hL51.2.2.2.1 11 (by decide) (by decide), hI3_11, setCell_cell_ite,
          ite_eq_right (by rw [hL51.2.2.2.1 12 (by decide) (by decide), hI3_12]; omega), hL51.2.2.2.2, hI3_c]; exact hFl)
  let I6 := eval (loadOffOps hWide 11 3 14 52 (by decide)) I5
  have hI6_12 : I6.reg 12 = 66 * C.sb + 100 := by
    rw [hL52.2.2.2.1 12 (by decide) (by decide)]; change I4.reg 12 = _
    rw [hL51.2.2.2.1 12 (by decide) (by decide), hI3_12]
  have hS1 := storeOffOps_spec (workCap := workCap) hWide 12 3 14 (by decide) (by decide) 1 (by decide) I6
    (by rw [hI6_12]; omega) (by rw [hI6_12]; omega)
  let I7 := eval (storeOffOps hWide 12 3 14 1 (by decide)) I6
  have hI7_11 : I7.reg 11 = 67 * C.sb := by
    rw [hS1.2.2.1 11 (by decide), hL52.2.2.2.1 11 (by decide) (by decide)]
    change I4.reg 11 = _; rw [hL51.2.2.2.1 11 (by decide) (by decide), hI3_11]
  have hI7_12 : I7.reg 12 = 66 * C.sb + 100 := by rw [hS1.2.2.1 12 (by decide), hI6_12]
  have hL54 := loadOffOps_spec (workCap := workCap) hWide 11 3 14 (by decide) 54 (by decide) I7
    (by rw [hI7_11]; omega) (by rw [hI7_11]; omega)
    (by rw [hI7_11, hS1.2.2.2.2 _ (by rw [hI6_12]; omega), hL52.2.2.2.2]
        change (I4.setCell (I4.reg 12) (I4.reg 3)).cell _ = _
        rw [setCell_cell_ite, ite_eq_right (by rw [hL51.2.2.2.1 12 (by decide) (by decide), hI3_12]; omega), hL51.2.2.2.2, hI3_c]; exact hRc)
  let I8 := eval (loadOffOps hWide 11 3 14 54 (by decide)) I7
  have hS2 := storeOffOps_spec (workCap := workCap) hWide 12 3 14 (by decide) (by decide) 2 (by decide) I8
    (by rw [hL54.2.2.2.1 12 (by decide) (by decide), hI7_12]; omega)
    (by rw [hL54.2.2.2.1 12 (by decide) (by decide), hI7_12]; omega)
  let I9 := eval (storeOffOps hWide 12 3 14 2 (by decide)) I8
  have hI9_11 : I9.reg 11 = 67 * C.sb := by
    rw [hS2.2.2.1 11 (by decide), hL54.2.2.2.1 11 (by decide) (by decide), hI7_11]
  have hI9_12 : I9.reg 12 = 66 * C.sb + 100 := by
    rw [hS2.2.2.1 12 (by decide), hL54.2.2.2.1 12 (by decide) (by decide), hI7_12]
  have hL53 := loadOffOps_spec (workCap := workCap) hWide 11 3 14 (by decide) 53 (by decide) I9
    (by rw [hI9_11]; omega) (by rw [hI9_11]; omega)
    (by rw [hI9_11, hS2.2.2.2.2 _ (by rw [hL54.2.2.2.1 12 (by decide) (by decide), hI7_12]; omega), hL54.2.2.2.2,
          hS1.2.2.2.2 _ (by rw [hI6_12]; omega), hL52.2.2.2.2]
        change (I4.setCell (I4.reg 12) (I4.reg 3)).cell _ = _
        rw [setCell_cell_ite, ite_eq_right (by rw [hL51.2.2.2.1 12 (by decide) (by decide), hI3_12]; omega), hL51.2.2.2.2, hI3_c]; exact hBs)
  let I10 := eval (loadOffOps hWide 11 3 14 53 (by decide)) I9
  have hS3 := storeOffOps_spec (workCap := workCap) hWide 12 3 14 (by decide) (by decide) 3 (by decide) I10
    (by rw [hL53.2.2.2.1 12 (by decide) (by decide), hI9_12]; omega)
    (by rw [hL53.2.2.2.1 12 (by decide) (by decide), hI9_12]; omega)
  let I11 := eval (storeOffOps hWide 12 3 14 3 (by decide)) I10
  have hI11_11 : I11.reg 11 = 67 * C.sb := by
    rw [hS3.2.2.1 11 (by decide), hL53.2.2.2.1 11 (by decide) (by decide), hI9_11]
  have hI11_12 : I11.reg 12 = 66 * C.sb + 100 := by
    rw [hS3.2.2.1 12 (by decide), hL53.2.2.2.1 12 (by decide) (by decide), hI9_12]
  have hL55 := loadOffOps_spec (workCap := workCap) hWide 11 3 14 (by decide) 55 (by decide) I11
    (by rw [hI11_11]; omega) (by rw [hI11_11]; omega)
    (by rw [hI11_11, hS3.2.2.2.2 _ (by rw [hL53.2.2.2.1 12 (by decide) (by decide), hI9_12]; omega), hL53.2.2.2.2,
          hS2.2.2.2.2 _ (by rw [hL54.2.2.2.1 12 (by decide) (by decide), hI7_12]; omega), hL54.2.2.2.2,
          hS1.2.2.2.2 _ (by rw [hI6_12]; omega), hL52.2.2.2.2]
        change (I4.setCell (I4.reg 12) (I4.reg 3)).cell _ = _
        rw [setCell_cell_ite, ite_eq_right (by rw [hL51.2.2.2.1 12 (by decide) (by decide), hI3_12]; omega), hL51.2.2.2.2, hI3_c]; exact hTp)
  let I12 := eval (loadOffOps hWide 11 3 14 55 (by decide)) I11
  have hS4 := storeOffOps_spec (workCap := workCap) hWide 12 3 14 (by decide) (by decide) 4 (by decide) I12
    (by rw [hL55.2.2.2.1 12 (by decide) (by decide), hI11_12]; omega)
    (by rw [hL55.2.2.2.1 12 (by decide) (by decide), hI11_12]; omega)
  let I13 := eval (storeOffOps hWide 12 3 14 4 (by decide)) I12
  have hI13_k : ∀ r : Fin 15, r ≠ 3 → r ≠ 14 → I13.reg r = I3.reg r := by
    intro r hr3 hr14
    rw [hS4.2.2.1 r hr14, hL55.2.2.2.1 r hr3 hr14, hS3.2.2.1 r hr14, hL53.2.2.2.1 r hr3 hr14,
      hS2.2.2.1 r hr14, hL54.2.2.2.1 r hr3 hr14, hS1.2.2.1 r hr14, hL52.2.2.2.1 r hr3 hr14]
    change (I4.setCell (I4.reg 12) (I4.reg 3)).reg r = _
    rw [image_setCell_reg, hL51.2.2.2.1 r hr3 hr14]
  let opsEnd : List (Op bits) :=
    [.add 10 11 6, .add 10 10 6, .constant 14 ⟨60, by omega⟩, .add 10 10 14,
     .add 11 11 6, .add 11 11 6, .add 11 11 6, .add 11 11 6]
  have hFEnd : Fits workCap opsEnd I13 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI13_k 11 (by decide) (by decide), hI13_k 6 (by decide) (by decide), hI3_11, hI3_6]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hEval : J = eval opsEnd I13 := by
    unfold J setupLookupOps; conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 6 14 scSb (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 12 14 scRegBaseVM (by decide)) I2 = I3 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 11 3 14 51 (by decide)) I3 = I4 from rfl]
      rw [eval_append, show eval opsSt0 I4 = I5 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 11 3 14 52 (by decide)) I5 = I6 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 12 3 14 1 (by decide)) I6 = I7 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 11 3 14 54 (by decide)) I7 = I8 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 12 3 14 2 (by decide)) I8 = I9 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 11 3 14 53 (by decide)) I9 = I10 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 12 3 14 3 (by decide)) I10 = I11 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 11 3 14 55 (by decide)) I11 = I12 from rfl]
      rw [eval_append, show eval (storeOffOps hWide 12 3 14 4 (by decide)) I12 = I13 from rfl]
  have hFits : Fits workCap (setupLookupOps (bits := bits) C.hWide) I0 := by
    unfold setupLookupOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL3.1 rfl <|
      fits_append_of hL51.1 rfl <| fits_append_of hFSt0 rfl <| fits_append_of hL52.1 rfl <|
      fits_append_of hS1.1 rfl <| fits_append_of hL54.1 rfl <| fits_append_of hS2.1 rfl <|
      fits_append_of hL53.1 rfl <| fits_append_of hS3.1 rfl <| fits_append_of hL55.1 rfl <|
      fits_append_of hS4.1 rfl hFEnd
  have hI13_cell : ∀ a, I13.cell a =
      if a = 66 * C.sb + 104 then some topVal
      else if a = 66 * C.sb + 103 then some basesVal
      else if a = 66 * C.sb + 102 then some recsVal
      else if a = 66 * C.sb + 101 then some floorVal
      else if a = 66 * C.sb + 100 then some nVal
      else I0.cell a := by
    intro a
    have c4 := storeOffOps_cell_ite (workCap := workCap) hWide 12 3 14 (by decide) (by decide) 4 (by decide) I12
      (by rw [hL55.2.2.2.1 12 (by decide) (by decide), hI11_12]; omega)
      (by rw [hL55.2.2.2.1 12 (by decide) (by decide), hI11_12]; omega) a
    have c3 := storeOffOps_cell_ite (workCap := workCap) hWide 12 3 14 (by decide) (by decide) 3 (by decide) I10
      (by rw [hL53.2.2.2.1 12 (by decide) (by decide), hI9_12]; omega)
      (by rw [hL53.2.2.2.1 12 (by decide) (by decide), hI9_12]; omega) a
    have c2 := storeOffOps_cell_ite (workCap := workCap) hWide 12 3 14 (by decide) (by decide) 2 (by decide) I8
      (by rw [hL54.2.2.2.1 12 (by decide) (by decide), hI7_12]; omega)
      (by rw [hL54.2.2.2.1 12 (by decide) (by decide), hI7_12]; omega) a
    have c1 := storeOffOps_cell_ite (workCap := workCap) hWide 12 3 14 (by decide) (by decide) 1 (by decide) I6
      (by rw [hI6_12]; omega) (by rw [hI6_12]; omega) a
    have c0 : I5.cell a = if a = 66 * C.sb + 100 then some nVal else I0.cell a := by
      change (I4.setCell (I4.reg 12) (I4.reg 3)).cell a = _
      rw [setCell_cell_ite, hL51.2.2.2.1 12 (by decide) (by decide), hI3_12, hL51.2.1, hL51.2.2.2.2, hI3_c]
    rw [show I13.cell a = _ from c4, hL55.2.2.2.1 12 (by decide) (by decide), hI11_12, hL55.2.1, hL55.2.2.2.2]
    rw [show I11.cell a = _ from c3, hL53.2.2.2.1 12 (by decide) (by decide), hI9_12, hL53.2.1, hL53.2.2.2.2]
    rw [show I9.cell a = _ from c2, hL54.2.2.2.1 12 (by decide) (by decide), hI7_12, hL54.2.1, hL54.2.2.2.2]
    rw [show I7.cell a = _ from c1, hI6_12, hL52.2.1, hL52.2.2.2.2, c0]
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (change J.reg _ = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false])
  · rw [hI13_k 0 (by decide) (by decide), hI3_0]
  · rw [hI13_k 1 (by decide) (by decide), hI3_1]
  · rw [hI13_k 2 (by decide) (by decide), hI3_2]
  · rw [hI13_k 11 (by decide) (by decide), hI13_k 6 (by decide) (by decide), hI3_11, hI3_6]; omega
  · rw [hI13_k 11 (by decide) (by decide), hI13_k 6 (by decide) (by decide), hI3_11, hI3_6]; omega
  · rw [hI13_k 12 (by decide) (by decide), hI3_12]
  · change J.cell _ = _; rw [hEval]; change I13.cell _ = _; rw [hI13_cell]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · change J.cell _ = _; rw [hEval]; change I13.cell _ = _; rw [hI13_cell]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · change J.cell _ = _; rw [hEval]; change I13.cell _ = _; rw [hI13_cell]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · change J.cell _ = _; rw [hEval]; change I13.cell _ = _; rw [hI13_cell]
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  · change J.cell _ = _; rw [hEval]; change I13.cell _ = _; rw [hI13_cell]
    rw [ite_eq_left rfl]
  · intro a ha; change J.cell _ = I0.cell _; rw [hEval]; change I13.cell _ = _; rw [hI13_cell]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem setupRetainOps_eq_parts {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    setupRetainOps (bits := bits) hWide =
      setupRetainP1 hWide ++ setupRetainP2 hWide ++ setupRetainP3 hWide := rfl

attribute [irreducible] mulConstOps

private theorem setupRetainP1_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (I0 : Image) {nD mD fSz floorVal basesVal : Nat}
    (h0 : I0.reg 0 = 0) (h1 : I0.reg 1 = 1) (h2 : I0.reg 2 = 64 * C.sb)
    (hScrWork : I0.cell (64 * C.sb + scWorkBaseVM) = some (67 * C.sb))
    (hScrSb : I0.cell (64 * C.sb + scSb) = some C.sb)
    (hScrReg : I0.cell (64 * C.sb + scRegBaseVM) = some (66 * C.sb + 100))
    (hVerts : I0.cell (67 * C.sb + 48) = some nD)
    (hArcs : I0.cell (67 * C.sb + 50) = some mD)
    (hNodes : I0.cell (67 * C.sb + 51) = some fSz)
    (hFl : I0.cell (67 * C.sb + 52) = some floorVal)
    (hBs : I0.cell (67 * C.sb + 53) = some basesVal) :
    let J := eval (setupRetainP1 (bits := bits) C.hWide) I0
    Fits workCap (setupRetainP1 (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 4 = nD ∧ J.reg 5 = mD ∧ J.reg 6 = C.sb ∧
    J.reg 7 = fSz ∧ J.reg 8 = floorVal ∧
    J.reg 11 = 67 * C.sb ∧ J.reg 12 = 66 * C.sb + 100 ∧ J.reg 13 = basesVal ∧
    J.cell = I0.cell := by
  intro J
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge
  have hSb1500 : 1500 ≤ C.sb := by rw [← hSbGe]; omega
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I0
    (by rw [h2]; unfold scWorkBaseVM; omega) (by rw [h2]; unfold scWorkBaseVM; omega) (by rw [h2]; exact hScrWork)
  obtain ⟨I1, hI1_def⟩ : ∃ I1, I1 = eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I0 := ⟨_, rfl⟩
  rw [← hI1_def] at hL1
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), h2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), h2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), h2, hL1.2.2.2.2]; exact hScrSb)
  obtain ⟨I2, hI2_def⟩ : ∃ I2, I2 = eval (loadOffOps hWide 2 6 14 scSb (by decide)) I1 := ⟨_, rfl⟩
  rw [← hI2_def] at hL2
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 12 14 (by decide) scRegBaseVM (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), h2]; unfold scRegBaseVM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), h2]; unfold scRegBaseVM; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), h2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrReg)
  obtain ⟨I3, hI3_def⟩ : ∃ I3, I3 = eval (loadOffOps hWide 2 12 14 scRegBaseVM (by decide)) I2 := ⟨_, rfl⟩
  rw [← hI3_def] at hL3
  have hI3_11 : I3.reg 11 = 67 * C.sb := by rw [hL3.2.2.2.1 11 (by decide) (by decide), hL2.2.2.2.1 11 (by decide) (by decide), hL1.2.1]
  have hI3_c : I3.cell = I0.cell := by rw [hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]
  have hL4 := loadOffOps_spec (workCap := workCap) hWide 11 4 14 (by decide) 48 (by decide) I3
    (by rw [hI3_11]; omega) (by rw [hI3_11]; omega) (by rw [hI3_11, hI3_c]; exact hVerts)
  obtain ⟨I4, hI4_def⟩ : ∃ I4, I4 = eval (loadOffOps hWide 11 4 14 48 (by decide)) I3 := ⟨_, rfl⟩
  rw [← hI4_def] at hL4
  have hL5 := loadOffOps_spec (workCap := workCap) hWide 11 5 14 (by decide) 50 (by decide) I4
    (by rw [hL4.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by rw [hL4.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by rw [hL4.2.2.2.1 11 (by decide) (by decide), hI3_11, hL4.2.2.2.2, hI3_c]; exact hArcs)
  obtain ⟨I5, hI5_def⟩ : ∃ I5, I5 = eval (loadOffOps hWide 11 5 14 50 (by decide)) I4 := ⟨_, rfl⟩
  rw [← hI5_def] at hL5
  have hL6 := loadOffOps_spec (workCap := workCap) hWide 11 7 14 (by decide) 51 (by decide) I5
    (by rw [hL5.2.2.2.1 11 (by decide) (by decide), hL4.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by rw [hL5.2.2.2.1 11 (by decide) (by decide), hL4.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by rw [hL5.2.2.2.1 11 (by decide) (by decide), hL4.2.2.2.1 11 (by decide) (by decide), hI3_11,
      hL5.2.2.2.2, hL4.2.2.2.2, hI3_c]; exact hNodes)
  obtain ⟨I6, hI6_def⟩ : ∃ I6, I6 = eval (loadOffOps hWide 11 7 14 51 (by decide)) I5 := ⟨_, rfl⟩
  rw [← hI6_def] at hL6
  have hL7 := loadOffOps_spec (workCap := workCap) hWide 11 8 14 (by decide) 52 (by decide) I6
    (by rw [hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.2.2.1 11 (by decide) (by decide), hL4.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by rw [hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.2.2.1 11 (by decide) (by decide), hL4.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by rw [hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.2.2.1 11 (by decide) (by decide), hL4.2.2.2.1 11 (by decide) (by decide), hI3_11,
      hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hI3_c]; exact hFl)
  obtain ⟨I7, hI7_def⟩ : ∃ I7, I7 = eval (loadOffOps hWide 11 8 14 52 (by decide)) I6 := ⟨_, rfl⟩
  rw [← hI7_def] at hL7
  have hL8 := loadOffOps_spec (workCap := workCap) hWide 11 13 14 (by decide) 53 (by decide) I7
    (by rw [hL7.2.2.2.1 11 (by decide) (by decide), hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.2.2.1 11 (by decide) (by decide),
      hL4.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by rw [hL7.2.2.2.1 11 (by decide) (by decide), hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.2.2.1 11 (by decide) (by decide),
      hL4.2.2.2.1 11 (by decide) (by decide), hI3_11]; omega)
    (by rw [hL7.2.2.2.1 11 (by decide) (by decide), hL6.2.2.2.1 11 (by decide) (by decide), hL5.2.2.2.1 11 (by decide) (by decide),
      hL4.2.2.2.1 11 (by decide) (by decide), hI3_11, hL7.2.2.2.2, hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hI3_c]; exact hBs)
  obtain ⟨I8, hI8_def⟩ : ∃ I8, I8 = eval (loadOffOps hWide 11 13 14 53 (by decide)) I7 := ⟨_, rfl⟩
  rw [← hI8_def] at hL8
  have hEval : J = I8 := by
    unfold J setupRetainP1; simp only [List.append_assoc]
    rw [eval_append, ← hI1_def, eval_append, ← hI2_def, eval_append, ← hI3_def, eval_append, ← hI4_def,
      eval_append, ← hI5_def, eval_append, ← hI6_def, eval_append, ← hI7_def, ← hI8_def]
  have hFits : Fits workCap (setupRetainP1 (bits := bits) C.hWide) I0 := by
    unfold setupRetainP1; simp only [List.append_assoc]
    exact fits_append_of hL1.1 hI1_def.symm <| fits_append_of hL2.1 hI2_def.symm <|
      fits_append_of hL3.1 hI3_def.symm <| fits_append_of hL4.1 hI4_def.symm <|
      fits_append_of hL5.1 hI5_def.symm <| fits_append_of hL6.1 hI6_def.symm <|
      fits_append_of hL7.1 hI7_def.symm hL8.1
  have rI8_keep : ∀ r : Fin 15, r ≠ 14 → r ≠ 13 → r ≠ 8 → r ≠ 7 → r ≠ 5 → r ≠ 4 → I8.reg r = I3.reg r := by
    intro r _ h13 h8 h7 h5 h4
    rw [hL8.2.2.2.1 r h13 (by assumption), hL7.2.2.2.1 r h8 (by assumption), hL6.2.2.2.1 r h7 (by assumption),
      hL5.2.2.2.1 r h5 (by assumption), hL4.2.2.2.1 r h4 (by assumption)]
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [hEval]
  · rw [rI8_keep 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hL3.2.2.2.1 0 (by decide) (by decide), hL2.2.2.2.1 0 (by decide) (by decide), hL1.2.2.2.1 0 (by decide) (by decide)]; exact h0
  · rw [rI8_keep 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hL3.2.2.2.1 1 (by decide) (by decide), hL2.2.2.2.1 1 (by decide) (by decide), hL1.2.2.2.1 1 (by decide) (by decide)]; exact h1
  · rw [rI8_keep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide)]; exact h2
  · rw [hL8.2.2.2.1 4 (by decide) (by decide), hL7.2.2.2.1 4 (by decide) (by decide), hL6.2.2.2.1 4 (by decide) (by decide),
      hL5.2.2.2.1 4 (by decide) (by decide), hL4.2.1]
  · rw [hL8.2.2.2.1 5 (by decide) (by decide), hL7.2.2.2.1 5 (by decide) (by decide), hL6.2.2.2.1 5 (by decide) (by decide), hL5.2.1]
  · rw [rI8_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hL3.2.2.2.1 6 (by decide) (by decide), hL2.2.1]
  · rw [hL8.2.2.2.1 7 (by decide) (by decide), hL7.2.2.2.1 7 (by decide) (by decide), hL6.2.1]
  · rw [hL8.2.2.2.1 8 (by decide) (by decide), hL7.2.1]
  · rw [rI8_keep 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hI3_11]
  · rw [rI8_keep 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hL3.2.1]
  · exact hL8.2.1
  · rw [hL8.2.2.2.2, hL7.2.2.2.2, hL6.2.2.2.2, hL5.2.2.2.2, hL4.2.2.2.2, hI3_c]

private theorem setupRetainP2_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (I0 : Image) {nD mD fSz floorVal basesVal : Nat}
    (_hfLt : fSz < 2 ^ bits)
    (hFloor : floorVal + (16021 * fSz + 5950) + 16 < 2 ^ bits)
    (_hPayFit : 16026 * fSz + 8 * nD + 5969 < 2 ^ bits)
    (h0 : I0.reg 0 = 0) (h1 : I0.reg 1 = 1) (h2 : I0.reg 2 = 64 * C.sb)
    (h4 : I0.reg 4 = nD) (h5 : I0.reg 5 = mD) (h6 : I0.reg 6 = C.sb)
    (h7 : I0.reg 7 = fSz) (h8 : I0.reg 8 = floorVal)
    (h11 : I0.reg 11 = 67 * C.sb) (h12 : I0.reg 12 = 66 * C.sb + 100) (h13 : I0.reg 13 = basesVal)
    {J : Image} (hJ : J = eval (setupRetainP2 (bits := bits) C.hWide) I0) :
    let table := floorVal + (16021 * fSz + 5950)
    let dst := table + 16
    Fits workCap (setupRetainP2 (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 4 = nD ∧ J.reg 6 = C.sb ∧ J.reg 7 = fSz ∧
    J.reg 11 = 67 * C.sb ∧ J.reg 12 = 66 * C.sb + 100 ∧
    J.cell (64 * C.sb + scTable) = some table ∧
    J.cell (64 * C.sb + scDst) = some dst ∧
    J.cell (66 * C.sb + 100) = some table ∧
    J.cell (66 * C.sb + 101) = some nD ∧
    J.cell (66 * C.sb + 102) = some dst ∧
    J.cell (66 * C.sb + 103) = some mD ∧
    J.cell (66 * C.sb + 104) = some fSz ∧
    J.cell (66 * C.sb + 105) = some floorVal ∧
    J.cell (66 * C.sb + 106) = some basesVal ∧
    (∀ a, a ≠ 64 * C.sb + scTable → a ≠ 64 * C.sb + scDst →
      (a < 66 * C.sb + 100 ∨ 66 * C.sb + 107 ≤ a) → J.cell a = I0.cell a) := by
  intro table dst
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge
  have hSb1500 : 1500 ≤ C.sb := by rw [← hSbGe]; omega
  have hFA1_3 : floorVal + (fSz * 16021 + 5950) + 16 < 2 ^ bits := by
    simpa only [Nat.mul_comm fSz 16021] using hFloor
  have hFA1_2 : floorVal + (fSz * 16021 + 5950) < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ 16) hFA1_3
  have hFA1_1 : fSz * 16021 + 5950 < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ floorVal) hFA1_2
  have hM1_fit : fSz * 16021 < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ 5950) hFA1_1
  have hM1 := mulConstOps_spec (bits := bits) (workCap := workCap) 9 7 (by decide) 16021 (by decide) I0
    (by rw [h7]; exact hM1_fit)
  obtain ⟨I1, hI1_def⟩ : ∃ I1, I1 = eval (mulConstOps (bits := bits) 9 7 16021) I0 := ⟨_, rfl⟩
  rw [← hI1_def] at hM1
  let opsA1 : List (Op bits) :=
    [.constant 14 ⟨5950, Nat.lt_trans (by decide : 5950 < 5969) hWide⟩, .add 9 9 14, .add 9 8 9,
     .constant 14 ⟨16, Nat.lt_trans (by decide : 16 < 5969) hWide⟩, .add 10 9 14]
  have hFA1 : Fits workCap opsA1 I1 := by
    simp only [opsA1, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hM1.2.1, hM1.2.2.1 8 (by decide), h7, h8]
    exact ⟨hFA1_1, hFA1_2, hFA1_3⟩
  obtain ⟨I2, hI2_def⟩ : ∃ I2, I2 = eval opsA1 I1 := ⟨_, rfl⟩
  have hI2_9 : I2.reg 9 = table := by
    rw [hI2_def]
    simp only [opsA1, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
    rw [hM1.2.1, hM1.2.2.1 8 (by decide), h7, h8]; omega
  have hI2_10 : I2.reg 10 = dst := by
    rw [hI2_def]
    simp only [opsA1, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
    rw [hM1.2.1, hM1.2.2.1 8 (by decide), h7, h8]; omega
  have hI2_k : ∀ r : Fin 15, r ≠ 9 → r ≠ 10 → r ≠ 14 → I2.reg r = I0.reg r := by
    intro r hr9 hr10 hr14
    rw [hI2_def]
    simp only [opsA1, eval, List.foldl_cons, List.foldl_nil, Op.eval]
    rw [image_setReg_reg_ne _ _ _ _ hr10, image_setReg_reg_ne _ _ _ _ hr14, image_setReg_reg_ne _ _ _ _ hr9,
      image_setReg_reg_ne _ _ _ _ hr9, image_setReg_reg_ne _ _ _ _ hr14, hM1.2.2.1 r hr9]
  have hI2_2 : I2.reg 2 = 64 * C.sb := by rw [hI2_k 2 (by decide) (by decide) (by decide), h2]
  have hI2_12 : I2.reg 12 = 66 * C.sb + 100 := by rw [hI2_k 12 (by decide) (by decide) (by decide), h12]
  have hI2_c : I2.cell = I0.cell := by rw [hI2_def]; change I1.cell = I0.cell; exact hM1.2.2.2
  have hST := storeOffOps_spec (workCap := workCap) hWide 2 9 14 (by decide) (by decide) scTable (by decide) I2
    (by rw [hI2_2]; unfold scTable; omega) (by rw [hI2_2]; unfold scTable; omega)
  obtain ⟨I3, hI3_def⟩ : ∃ I3, I3 = eval (storeOffOps hWide 2 9 14 scTable (by decide)) I2 := ⟨_, rfl⟩
  rw [← hI3_def] at hST
  have hSD := storeOffOps_spec (workCap := workCap) hWide 2 10 14 (by decide) (by decide) scDst (by decide) I3
    (by rw [hST.2.2.1 2 (by decide), hI2_2]; unfold scDst; omega)
    (by rw [hST.2.2.1 2 (by decide), hI2_2]; unfold scDst; omega)
  obtain ⟨I4, hI4_def⟩ : ∃ I4, I4 = eval (storeOffOps hWide 2 10 14 scDst (by decide)) I3 := ⟨_, rfl⟩
  rw [← hI4_def] at hSD
  let opsSt0 : List (Op bits) := [.store 12 9]
  have hFSt0 : Fits workCap opsSt0 I4 := by
    simp only [opsSt0, Fits, Op.fits, and_true]
    change I4.reg 12 < workCap
    rw [hSD.2.2.1 12 (by decide), hST.2.2.1 12 (by decide), hI2_12]; omega
  obtain ⟨I5, hI5_def⟩ : ∃ I5, I5 = eval opsSt0 I4 := ⟨_, rfl⟩
  have hI5_k : ∀ r : Fin 15, r ≠ 14 → I5.reg r = I2.reg r := by
    intro r hr; rw [hI5_def]; change (I4.setCell (I4.reg 12) (I4.reg 9)).reg r = _
    rw [image_setCell_reg, hSD.2.2.1 r hr, hST.2.2.1 r hr]
  have h5_12 : I5.reg 12 = 66 * C.sb + 100 := by rw [hI5_k 12 (by decide), hI2_12]
  have hS1 := storeOffOps_spec (workCap := workCap) hWide 12 4 14 (by decide) (by decide) 1 (by decide) I5
    (by rw [h5_12]; omega) (by rw [h5_12]; omega)
  obtain ⟨I6, hI6_def⟩ : ∃ I6, I6 = eval (storeOffOps hWide 12 4 14 1 (by decide)) I5 := ⟨_, rfl⟩
  rw [← hI6_def] at hS1
  have h6_12 : I6.reg 12 = 66 * C.sb + 100 := by rw [hS1.2.2.1 12 (by decide), h5_12]
  have hS2 := storeOffOps_spec (workCap := workCap) hWide 12 10 14 (by decide) (by decide) 2 (by decide) I6
    (by rw [h6_12]; omega) (by rw [h6_12]; omega)
  obtain ⟨I7, hI7_def⟩ : ∃ I7, I7 = eval (storeOffOps hWide 12 10 14 2 (by decide)) I6 := ⟨_, rfl⟩
  rw [← hI7_def] at hS2
  have h7_12 : I7.reg 12 = 66 * C.sb + 100 := by rw [hS2.2.2.1 12 (by decide), h6_12]
  have hS3 := storeOffOps_spec (workCap := workCap) hWide 12 5 14 (by decide) (by decide) 3 (by decide) I7
    (by rw [h7_12]; omega) (by rw [h7_12]; omega)
  obtain ⟨I8, hI8_def⟩ : ∃ I8, I8 = eval (storeOffOps hWide 12 5 14 3 (by decide)) I7 := ⟨_, rfl⟩
  rw [← hI8_def] at hS3
  have h8_12 : I8.reg 12 = 66 * C.sb + 100 := by rw [hS3.2.2.1 12 (by decide), h7_12]
  have hS4 := storeOffOps_spec (workCap := workCap) hWide 12 7 14 (by decide) (by decide) 4 (by decide) I8
    (by rw [h8_12]; omega) (by rw [h8_12]; omega)
  obtain ⟨I9, hI9_def⟩ : ∃ I9, I9 = eval (storeOffOps hWide 12 7 14 4 (by decide)) I8 := ⟨_, rfl⟩
  rw [← hI9_def] at hS4
  have h9_12 : I9.reg 12 = 66 * C.sb + 100 := by rw [hS4.2.2.1 12 (by decide), h8_12]
  have hS5 := storeOffOps_spec (workCap := workCap) hWide 12 8 14 (by decide) (by decide) 5 (by decide) I9
    (by rw [h9_12]; omega) (by rw [h9_12]; omega)
  obtain ⟨I10, hI10_def⟩ : ∃ I10, I10 = eval (storeOffOps hWide 12 8 14 5 (by decide)) I9 := ⟨_, rfl⟩
  rw [← hI10_def] at hS5
  have h10_12 : I10.reg 12 = 66 * C.sb + 100 := by rw [hS5.2.2.1 12 (by decide), h9_12]
  have hS6 := storeOffOps_spec (workCap := workCap) hWide 12 13 14 (by decide) (by decide) 6 (by decide) I10
    (by rw [h10_12]; omega) (by rw [h10_12]; omega)
  obtain ⟨I11, hI11_def⟩ : ∃ I11, I11 = eval (storeOffOps hWide 12 13 14 6 (by decide)) I10 := ⟨_, rfl⟩
  rw [← hI11_def] at hS6
  have hEval : J = I11 := by
    rw [hJ]; unfold setupRetainP2; simp only [List.append_assoc]
    rw [eval_append, ← hI1_def, eval_append, ← hI2_def, eval_append, ← hI3_def, eval_append, ← hI4_def,
      eval_append, ← hI5_def, eval_append, ← hI6_def, eval_append, ← hI7_def, eval_append, ← hI8_def,
      eval_append, ← hI9_def, eval_append, ← hI10_def, ← hI11_def]
  have hFits : Fits workCap (setupRetainP2 (bits := bits) C.hWide) I0 := by
    unfold setupRetainP2; simp only [List.append_assoc]
    exact fits_append_of hM1.1 hI1_def.symm <| fits_append_of hFA1 hI2_def.symm <|
      fits_append_of hST.1 hI3_def.symm <| fits_append_of hSD.1 hI4_def.symm <|
      fits_append_of hFSt0 hI5_def.symm <| fits_append_of hS1.1 hI6_def.symm <|
      fits_append_of hS2.1 hI7_def.symm <| fits_append_of hS3.1 hI8_def.symm <|
      fits_append_of hS4.1 hI9_def.symm <| fits_append_of hS5.1 hI10_def.symm hS6.1
  have hI11_k : ∀ r : Fin 15, r ≠ 9 → r ≠ 10 → r ≠ 14 → I11.reg r = I0.reg r := by
    intro r hr9 hr10 hr14
    rw [hS6.2.2.1 r hr14, hS5.2.2.1 r hr14, hS4.2.2.1 r hr14,
      hS3.2.2.1 r hr14, hS2.2.2.1 r hr14, hS1.2.2.1 r hr14, hI5_k r hr14, hI2_k r hr9 hr10 hr14]
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [hEval]
  · rw [hI11_k 0 (by decide) (by decide) (by decide), h0]
  · rw [hI11_k 1 (by decide) (by decide) (by decide), h1]
  · rw [hI11_k 2 (by decide) (by decide) (by decide), h2]
  · rw [hI11_k 4 (by decide) (by decide) (by decide), h4]
  · rw [hI11_k 6 (by decide) (by decide) (by decide), h6]
  · rw [hI11_k 7 (by decide) (by decide) (by decide), h7]
  · rw [hI11_k 11 (by decide) (by decide) (by decide), h11]
  · rw [hI11_k 12 (by decide) (by decide) (by decide), h12]
  · rw [hS6.2.2.2.2 _ (by rw [h10_12]; unfold scTable; omega),
      hS5.2.2.2.2 _ (by rw [h9_12]; unfold scTable; omega),
      hS4.2.2.2.2 _ (by rw [h8_12]; unfold scTable; omega),
      hS3.2.2.2.2 _ (by rw [h7_12]; unfold scTable; omega),
      hS2.2.2.2.2 _ (by rw [h6_12]; unfold scTable; omega),
      hS1.2.2.2.2 _ (by rw [h5_12]; unfold scTable; omega)]
    rw [hI5_def]; change (I4.setCell (I4.reg 12) (I4.reg 9)).cell _ = _
    rw [setCell_cell_ite, ite_eq_right (by rw [hSD.2.2.1 12 (by decide), hST.2.2.1 12 (by decide), hI2_12]; unfold scTable; omega)]
    rw [hSD.2.2.2.2 _ (by rw [hST.2.2.1 2 (by decide), hI2_2]; unfold scTable scDst; omega)]
    simpa [hI2_2, hI2_9] using hST.2.2.2.1
  · rw [hS6.2.2.2.2 _ (by rw [h10_12]; unfold scDst; omega),
      hS5.2.2.2.2 _ (by rw [h9_12]; unfold scDst; omega),
      hS4.2.2.2.2 _ (by rw [h8_12]; unfold scDst; omega),
      hS3.2.2.2.2 _ (by rw [h7_12]; unfold scDst; omega),
      hS2.2.2.2.2 _ (by rw [h6_12]; unfold scDst; omega),
      hS1.2.2.2.2 _ (by rw [h5_12]; unfold scDst; omega)]
    rw [hI5_def]; change (I4.setCell (I4.reg 12) (I4.reg 9)).cell _ = _
    rw [setCell_cell_ite, ite_eq_right (by rw [hSD.2.2.1 12 (by decide), hST.2.2.1 12 (by decide), hI2_12]; unfold scDst; omega)]
    simpa [hST.2.2.1 2 (by decide), hI2_2, hST.2.2.1 10 (by decide), hI2_10] using hSD.2.2.2.1
  · rw [hS6.2.2.2.2 _ (by rw [h10_12]; omega), hS5.2.2.2.2 _ (by rw [h9_12]; omega),
      hS4.2.2.2.2 _ (by rw [h8_12]; omega), hS3.2.2.2.2 _ (by rw [h7_12]; omega),
      hS2.2.2.2.2 _ (by rw [h6_12]; omega), hS1.2.2.2.2 _ (by rw [h5_12]; omega)]
    rw [hI5_def]; change (I4.setCell (I4.reg 12) (I4.reg 9)).cell _ = _
    rw [setCell_cell_ite, hSD.2.2.1 12 (by decide), hST.2.2.1 12 (by decide), hI2_12, ite_eq_left rfl,
      hSD.2.2.1 9 (by decide), hST.2.2.1 9 (by decide), hI2_9]
  · rw [hS6.2.2.2.2 _ (by rw [h10_12]; omega), hS5.2.2.2.2 _ (by rw [h9_12]; omega),
      hS4.2.2.2.2 _ (by rw [h8_12]; omega), hS3.2.2.2.2 _ (by rw [h7_12]; omega),
      hS2.2.2.2.2 _ (by rw [h6_12]; omega)]
    have r5_4 : I5.reg 4 = nD := by rw [hI5_k 4 (by decide), hI2_k 4 (by decide) (by decide) (by decide), h4]
    simpa [h5_12, r5_4] using hS1.2.2.2.1
  · rw [hS6.2.2.2.2 _ (by rw [h10_12]; omega), hS5.2.2.2.2 _ (by rw [h9_12]; omega),
      hS4.2.2.2.2 _ (by rw [h8_12]; omega), hS3.2.2.2.2 _ (by rw [h7_12]; omega)]
    have r6_10 : I6.reg 10 = dst := by rw [hS1.2.2.1 10 (by decide), hI5_k 10 (by decide), hI2_10]
    simpa [h6_12, r6_10] using hS2.2.2.2.1
  · rw [hS6.2.2.2.2 _ (by rw [h10_12]; omega), hS5.2.2.2.2 _ (by rw [h9_12]; omega),
      hS4.2.2.2.2 _ (by rw [h8_12]; omega)]
    have r7_5 : I7.reg 5 = mD := by rw [hS2.2.2.1 5 (by decide), hS1.2.2.1 5 (by decide), hI5_k 5 (by decide), hI2_k 5 (by decide) (by decide) (by decide), h5]
    simpa [h7_12, r7_5] using hS3.2.2.2.1
  · rw [hS6.2.2.2.2 _ (by rw [h10_12]; omega), hS5.2.2.2.2 _ (by rw [h9_12]; omega)]
    have r8_7 : I8.reg 7 = fSz := by rw [hS3.2.2.1 7 (by decide), hS2.2.2.1 7 (by decide), hS1.2.2.1 7 (by decide), hI5_k 7 (by decide), hI2_k 7 (by decide) (by decide) (by decide), h7]
    simpa [h8_12, r8_7] using hS4.2.2.2.1
  · rw [hS6.2.2.2.2 _ (by rw [h10_12]; omega)]
    have r9_8 : I9.reg 8 = floorVal := by rw [hS4.2.2.1 8 (by decide), hS3.2.2.1 8 (by decide), hS2.2.2.1 8 (by decide), hS1.2.2.1 8 (by decide), hI5_k 8 (by decide), hI2_k 8 (by decide) (by decide) (by decide), h8]
    simpa [h9_12, r9_8] using hS5.2.2.2.1
  · have r10_13 : I10.reg 13 = basesVal := by rw [hS5.2.2.1 13 (by decide), hS4.2.2.1 13 (by decide), hS3.2.2.1 13 (by decide), hS2.2.2.1 13 (by decide), hS1.2.2.1 13 (by decide), hI5_k 13 (by decide), hI2_k 13 (by decide) (by decide) (by decide), h13]
    simpa [h10_12, r10_13] using hS6.2.2.2.1
  · intro a hT hD hR
    rw [hS6.2.2.2.2 a (by rw [h10_12]; omega), hS5.2.2.2.2 a (by rw [h9_12]; omega),
      hS4.2.2.2.2 a (by rw [h8_12]; omega), hS3.2.2.2.2 a (by rw [h7_12]; omega),
      hS2.2.2.2.2 a (by rw [h6_12]; omega), hS1.2.2.2.2 a (by rw [h5_12]; omega)]
    rw [hI5_def]; change (I4.setCell (I4.reg 12) (I4.reg 9)).cell a = I0.cell a
    rw [setCell_cell_ite, ite_eq_right (by rw [hSD.2.2.1 12 (by decide), hST.2.2.1 12 (by decide), hI2_12]; omega)]
    rw [hSD.2.2.2.2 a (by rw [hST.2.2.1 2 (by decide), hI2_2]; exact hD)]
    rw [hST.2.2.2.2 a (by rw [hI2_2]; exact hT), hI2_c]

private theorem setupRetainP3_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (I0 : Image) {nD fSz : Nat}
    (_hfLt : fSz < 2 ^ bits)
    (hPayFit : 16026 * fSz + 8 * nD + 5969 < 2 ^ bits)
    (h0 : I0.reg 0 = 0) (h1 : I0.reg 1 = 1) (h2 : I0.reg 2 = 64 * C.sb)
    (h4 : I0.reg 4 = nD) (h6 : I0.reg 6 = C.sb) (h7 : I0.reg 7 = fSz)
    (h11 : I0.reg 11 = 67 * C.sb) (h12 : I0.reg 12 = 66 * C.sb + 100)
    {J : Image} (hJ : J = eval (setupRetainP3 (bits := bits) C.hWide) I0) :
    let payWords := 16026 * fSz + 8 * nD + 5969
    Fits workCap (setupRetainP3 (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 10 = 69 * C.sb + 60 ∧ J.reg 11 = 71 * C.sb ∧ J.reg 12 = 66 * C.sb + 100 ∧
    J.cell (64 * C.sb + scPayWords) = some payWords ∧
    (∀ a, a ≠ 64 * C.sb + scPayWords → J.cell a = I0.cell a) := by
  intro payWords
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge
  have hSb1500 : 1500 ≤ C.sb := by rw [← hSbGe]; omega
  have hM2_fit : fSz * 16026 < 2 ^ bits := by omega
  have hM3_fit : nD * 8 < 2 ^ bits := by omega
  have hFA2_1 : 16026 * fSz + 8 * nD < 2 ^ bits := by omega
  have hFA2_2 : 16026 * fSz + 8 * nD + 5969 < 2 ^ bits := hPayFit
  have hM2 := mulConstOps_spec (bits := bits) (workCap := workCap) 9 7 (by decide) 16026 (by decide) I0 (by rw [h7]; exact hM2_fit)
  obtain ⟨I1, hI1_def⟩ : ∃ I1, I1 = eval (mulConstOps (bits := bits) 9 7 16026) I0 := ⟨_, rfl⟩
  rw [← hI1_def] at hM2
  have hM3 := mulConstOps_spec (bits := bits) (workCap := workCap) 13 4 (by decide) 8 (by decide) I1
    (by rw [hM2.2.2.1 4 (by decide), h4]; exact hM3_fit)
  obtain ⟨I2, hI2_def⟩ : ∃ I2, I2 = eval (mulConstOps (bits := bits) 13 4 8) I1 := ⟨_, rfl⟩
  rw [← hI2_def] at hM3
  have hI2_9 : I2.reg 9 = 16026 * fSz := by rw [hM3.2.2.1 9 (by decide), hM2.2.1, h7, Nat.mul_comm]
  have hI2_13 : I2.reg 13 = 8 * nD := by rw [hM3.2.1, hM2.2.2.1 4 (by decide), h4, Nat.mul_comm]
  let opsA2 : List (Op bits) := [.add 9 9 13, .constant 14 ⟨5969, hWide⟩, .add 9 9 14]
  have hFA2 : Fits workCap opsA2 I2 := by
    simp only [opsA2, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI2_9, hI2_13]; exact ⟨hFA2_1, hFA2_2⟩
  obtain ⟨I3, hI3_def⟩ : ∃ I3, I3 = eval opsA2 I2 := ⟨_, rfl⟩
  have hI3_k : ∀ r : Fin 15, r ≠ 9 → r ≠ 13 → r ≠ 14 → I3.reg r = I0.reg r := by
    intro r hr9 hr13 hr14; rw [hI3_def]
    simp only [opsA2, eval, List.foldl_cons, List.foldl_nil, Op.eval]
    rw [image_setReg_reg_ne _ _ _ _ hr9, image_setReg_reg_ne _ _ _ _ hr14, image_setReg_reg_ne _ _ _ _ hr9,
      hM3.2.2.1 r hr13, hM2.2.2.1 r hr9]
  have hI3_2 : I3.reg 2 = 64 * C.sb := by rw [hI3_k 2 (by decide) (by decide) (by decide), h2]
  have hI3_9 : I3.reg 9 = payWords := by
    rw [hI3_def]
    simp only [opsA2, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
    rw [hI2_9, hI2_13]
  have hI3_c : I3.cell = I0.cell := by rw [hI3_def]; change I2.cell = I0.cell; rw [hM3.2.2.2, hM2.2.2.2]
  have hSPW := storeOffOps_spec (workCap := workCap) hWide 2 9 14 (by decide) (by decide) scPayWords (by decide) I3
    (by rw [hI3_2]; unfold scPayWords; omega) (by rw [hI3_2]; unfold scPayWords; omega)
  obtain ⟨I4, hI4_def⟩ : ∃ I4, I4 = eval (storeOffOps hWide 2 9 14 scPayWords (by decide)) I3 := ⟨_, rfl⟩
  rw [← hI4_def] at hSPW
  have hI4_6 : I4.reg 6 = C.sb := by rw [hSPW.2.2.1 6 (by decide), hI3_k 6 (by decide) (by decide) (by decide), h6]
  have hI4_11 : I4.reg 11 = 67 * C.sb := by rw [hSPW.2.2.1 11 (by decide), hI3_k 11 (by decide) (by decide) (by decide), h11]
  let opsEnd : List (Op bits) :=
    [.add 10 11 6, .add 10 10 6, .constant 14 ⟨60, Nat.lt_trans (by decide : 60 < 5969) hWide⟩, .add 10 10 14,
     .add 11 11 6, .add 11 11 6, .add 11 11 6, .add 11 11 6]
  have hFEnd : Fits workCap opsEnd I4 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI4_11, hI4_6]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hEval : J = eval opsEnd I4 := by
    rw [hJ]; unfold setupRetainP3; simp only [List.append_assoc]
    rw [eval_append, ← hI1_def, eval_append, ← hI2_def, eval_append, ← hI3_def, eval_append, ← hI4_def]
  have hFits : Fits workCap (setupRetainP3 (bits := bits) C.hWide) I0 := by
    unfold setupRetainP3; simp only [List.append_assoc]
    exact fits_append_of hM2.1 hI1_def.symm <| fits_append_of hM3.1 hI2_def.symm <|
      fits_append_of hFA2 hI3_def.symm <| fits_append_of hSPW.1 hI4_def.symm hFEnd
  have hI4_k : ∀ r : Fin 15, r ≠ 9 → r ≠ 13 → r ≠ 14 → I4.reg r = I0.reg r := by
    intro r hr9 hr13 hr14; rw [hSPW.2.2.1 r hr14, hI3_k r hr9 hr13 hr14]
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]
    rw [hI4_k 0 (by decide) (by decide) (by decide), h0]
  · change J.reg 1 = 1; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]
    rw [hI4_k 1 (by decide) (by decide) (by decide), h1]
  · change J.reg 2 = 64 * C.sb; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]
    rw [hI4_k 2 (by decide) (by decide) (by decide), h2]
  · change J.reg 10 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
    rw [hI4_11, hI4_6]; omega
  · change J.reg 11 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
    rw [hI4_11, hI4_6]; omega
  · change J.reg 12 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]
    rw [hI4_k 12 (by decide) (by decide) (by decide), h12]
  · change J.cell _ = _; rw [hEval]; change I4.cell _ = _; simpa [hI3_2, hI3_9] using hSPW.2.2.2.1
  · intro a ha; change J.cell a = I0.cell a; rw [hEval]; change I4.cell a = I0.cell a
    rw [hSPW.2.2.2.2 a (by rw [hI3_2]; exact ha), hI3_c]

private theorem setupRetainOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {nD mD fSz floorVal basesVal : Nat}
    (_hnD : nD ≤ C.n) (_hmD : mD ≤ C.g'.arcCount) (_hfSz : fSz ≤ C.n + 1) (hfLt : fSz < 2 ^ bits)
    (hFloor : floorVal + (16021 * fSz + 5950) + 16 < 2 ^ bits)
    (hPayFit : 16026 * fSz + 8 * nD + 5969 < 2 ^ bits)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb))
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrReg : (s.data[64 * C.sb + scRegBaseVM]?).map Fin.val = some (66 * C.sb + 100))
    (hVerts : (s.data[67 * C.sb + 48]?).map Fin.val = some nD)
    (hArcs : (s.data[67 * C.sb + 50]?).map Fin.val = some mD)
    (hNodes : (s.data[67 * C.sb + 51]?).map Fin.val = some fSz)
    (hFl : (s.data[67 * C.sb + 52]?).map Fin.val = some floorVal)
    (hBs : (s.data[67 * C.sb + 53]?).map Fin.val = some basesVal) :
    let I0 := image s
    let J := eval (setupRetainOps (bits := bits) C.hWide) I0
    let table := floorVal + (16021 * fSz + 5950)
    let dst := table + 16
    let payWords := 16026 * fSz + 8 * nD + 5969
    Fits workCap (setupRetainOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 10 = 69 * C.sb + 60 ∧ J.reg 11 = 71 * C.sb ∧ J.reg 12 = 66 * C.sb + 100 ∧
    J.cell (64 * C.sb + scTable) = some table ∧
    J.cell (64 * C.sb + scDst) = some dst ∧
    J.cell (64 * C.sb + scPayWords) = some payWords ∧
    J.cell (66 * C.sb + 100) = some table ∧
    J.cell (66 * C.sb + 101) = some nD ∧
    J.cell (66 * C.sb + 102) = some dst ∧
    J.cell (66 * C.sb + 103) = some mD ∧
    J.cell (66 * C.sb + 104) = some fSz ∧
    J.cell (66 * C.sb + 105) = some floorVal ∧
    J.cell (66 * C.sb + 106) = some basesVal ∧
    (∀ a, a ≠ 64 * C.sb + scTable → a ≠ 64 * C.sb + scDst → a ≠ 64 * C.sb + scPayWords →
      (a < 66 * C.sb + 100 ∨ 66 * C.sb + 107 ≤ a) → J.cell a = I0.cell a) := by
  intro I0 J table dst payWords
  have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge
  have hSb1500 : 1500 ≤ C.sb := by rw [← hSbGe]; omega
  obtain ⟨I1, hI1_def⟩ : ∃ I1, I1 = eval (setupRetainP1 (bits := bits) C.hWide) I0 := ⟨_, rfl⟩
  have hP1 := setupRetainP1_spec C I0 h0 h1 h2 hScrWork hScrSb hScrReg hVerts hArcs hNodes hFl hBs
  rw [← hI1_def] at hP1
  obtain ⟨hF1, h1_0, h1_1, h1_2, h1_4, h1_5, h1_6, h1_7, h1_8, h1_11, h1_12, h1_13, h1_c⟩ := hP1
  obtain ⟨I2, hI2_def⟩ : ∃ I2, I2 = eval (setupRetainP2 (bits := bits) C.hWide) I1 := ⟨_, rfl⟩
  obtain ⟨hF2, h2_0, h2_1, h2_2, h2_4, h2_6, h2_7, h2_11, h2_12,
    hcT, hcD, hc100, hc101, hc102, hc103, hc104, hc105, hc106, h2_fr⟩ :=
    setupRetainP2_spec C I1 hfLt hFloor hPayFit h1_0 h1_1 h1_2 h1_4 h1_5 h1_6 h1_7 h1_8 h1_11 h1_12 h1_13 hI2_def
  obtain ⟨I3, hI3_def⟩ : ∃ I3, I3 = eval (setupRetainP3 (bits := bits) C.hWide) I2 := ⟨_, rfl⟩
  have hP3 := setupRetainP3_spec C I2 hfLt hPayFit h2_0 h2_1 h2_2 h2_4 h2_6 h2_7 h2_11 h2_12 hI3_def
  obtain ⟨hF3, h3_0, h3_1, h3_2, h3_10, h3_11, h3_12, hcPW, h3_fr⟩ := hP3
  have hEval : J = I3 := by
    unfold J; rw [setupRetainOps_eq_parts, eval_append, eval_append, ← hI1_def, ← hI2_def, ← hI3_def]
  have hFits : Fits workCap (setupRetainOps (bits := bits) C.hWide) I0 := by
    rw [setupRetainOps_eq_parts]
    have hF12 : Fits workCap (setupRetainP1 C.hWide ++ setupRetainP2 C.hWide) I0 :=
      fits_append_of hF1 hI1_def.symm hF2
    exact fits_append_of hF12 (by rw [eval_append, ← hI1_def, ← hI2_def]) hF3
  refine ⟨hFits, ?_⟩
  rw [hEval]
  refine ⟨h3_0, h3_1, h3_2, h3_10, h3_11, h3_12, ?_, ?_, hcPW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3_fr _ (by unfold scTable scPayWords; omega)]; exact hcT
  · rw [h3_fr _ (by unfold scDst scPayWords; omega)]; exact hcD
  · rw [h3_fr _ (by unfold scPayWords; omega)]; exact hc100
  · rw [h3_fr _ (by unfold scPayWords; omega)]; exact hc101
  · rw [h3_fr _ (by unfold scPayWords; omega)]; exact hc102
  · rw [h3_fr _ (by unfold scPayWords; omega)]; exact hc103
  · rw [h3_fr _ (by unfold scPayWords; omega)]; exact hc104
  · rw [h3_fr _ (by unfold scPayWords; omega)]; exact hc105
  · rw [h3_fr _ (by unfold scPayWords; omega)]; exact hc106
  · intro a hT hD hPW hR
    rw [h3_fr a hPW, h2_fr a hT hD hR, h1_c]

private theorem prepDescCopyOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {tableVal retCur : Nat}
    (hTable : tableVal < 56 * C.sb) (_hRet : retCur + 16 < 64 * C.sb)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb))
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrTab : (s.data[64 * C.sb + scTable]?).map Fin.val = some tableVal)
    (hScrRet : (s.data[64 * C.sb + scRetCur]?).map Fin.val = some retCur) :
    let I0 := image s
    let J := eval (prepDescCopyOps (bits := bits) C.hWide) I0
    Fits workCap (prepDescCopyOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 3 = 71 * C.sb + tableVal ∧ J.reg 4 = retCur ∧ J.reg 5 = 16 ∧
    J.cell = I0.cell := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I0
    (by rw [hI0_2]; unfold scWorkBaseVM; omega) (by rw [hI0_2]; unfold scWorkBaseVM; omega) (by rw [hI0_2]; exact hScrWork)
  let I1 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrSb)
  let I2 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I1
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 7 14 (by decide) scTable (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scTable; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scTable; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrTab)
  let I3 := eval (loadOffOps hWide 2 7 14 scTable (by decide)) I2
  have hL4 := loadOffOps_spec (workCap := workCap) hWide 2 4 14 (by decide) scRetCur (by decide) I3
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scRetCur; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scRetCur; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrRet)
  let I4 := eval (loadOffOps hWide 2 4 14 scRetCur (by decide)) I3
  have hI4_0 : I4.reg 0 = 0 := by
    rw [hL4.2.2.2.1 0 (by decide) (by decide), hL3.2.2.2.1 0 (by decide) (by decide), hL2.2.2.2.1 0 (by decide) (by decide),
      hL1.2.2.2.1 0 (by decide) (by decide), hI0_0]
  have hI4_1 : I4.reg 1 = 1 := by
    rw [hL4.2.2.2.1 1 (by decide) (by decide), hL3.2.2.2.1 1 (by decide) (by decide), hL2.2.2.2.1 1 (by decide) (by decide),
      hL1.2.2.2.1 1 (by decide) (by decide), hI0_1]
  have hI4_2 : I4.reg 2 = 64 * C.sb := by
    rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
  have hI4_4 : I4.reg 4 = retCur := hL4.2.1
  have hI4_6 : I4.reg 6 = C.sb := by
    rw [hL4.2.2.2.1 6 (by decide) (by decide), hL3.2.2.2.1 6 (by decide) (by decide), hL2.2.1]
  have hI4_7 : I4.reg 7 = tableVal := by rw [hL4.2.2.2.1 7 (by decide) (by decide), hL3.2.1]
  have hI4_11 : I4.reg 11 = 67 * C.sb := by
    rw [hL4.2.2.2.1 11 (by decide) (by decide), hL3.2.2.2.1 11 (by decide) (by decide), hL2.2.2.2.1 11 (by decide) (by decide), hL1.2.1]
  let opsEnd : List (Op bits) := [.add 3 11 6, .add 3 3 6, .add 3 3 6, .add 3 3 6, .add 3 3 7, .constant 5 ⟨16, by omega⟩]
  have hFEnd : Fits workCap opsEnd I4 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, and_true]
    rw [hI4_11, hI4_6, hI4_7]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hEval : J = eval opsEnd I4 := by
    unfold J prepDescCopyOps; conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 6 14 scSb (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 7 14 scTable (by decide)) I2 = I3 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 4 14 scRetCur (by decide)) I3 = I4 from rfl]
  have hFits : Fits workCap (prepDescCopyOps (bits := bits) C.hWide) I0 := by
    unfold prepDescCopyOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL3.1 rfl <| fits_append_of hL4.1 rfl hFEnd
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI4_0
  · change J.reg 1 = 1; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI4_1
  · change J.reg 2 = 64 * C.sb; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI4_2
  · change J.reg 3 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI4_11, hI4_6, hI4_7]; omega
  · change J.reg 4 = retCur; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI4_4
  · change J.reg 5 = 16; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]
  · rw [hEval]; change I4.cell = I0.cell; rw [hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]

private theorem prepPayCopyOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dstVal retCur payWords : Nat}
    (hDst : dstVal < 56 * C.sb) (hRet : retCur + 16 < 64 * C.sb) (_hPW : payWords < 2 ^ bits)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrWork : (s.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb))
    (hScrSb : (s.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrDst : (s.data[64 * C.sb + scDst]?).map Fin.val = some dstVal)
    (hScrRet : (s.data[64 * C.sb + scRetCur]?).map Fin.val = some retCur)
    (hScrPW : (s.data[64 * C.sb + scPayWords]?).map Fin.val = some payWords) :
    let I0 := image s
    let J := eval (prepPayCopyOps (bits := bits) C.hWide) I0
    Fits workCap (prepPayCopyOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.reg 3 = 71 * C.sb + dstVal ∧ J.reg 4 = retCur + 16 ∧ J.reg 5 = payWords ∧
    J.cell = I0.cell := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 11 14 (by decide) scWorkBaseVM (by decide) I0
    (by rw [hI0_2]; unfold scWorkBaseVM; omega) (by rw [hI0_2]; unfold scWorkBaseVM; omega) (by rw [hI0_2]; exact hScrWork)
  let I1 := eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) scSb (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scSb; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrSb)
  let I2 := eval (loadOffOps hWide 2 6 14 scSb (by decide)) I1
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 7 14 (by decide) scDst (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scDst; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scDst; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrDst)
  let I3 := eval (loadOffOps hWide 2 7 14 scDst (by decide)) I2
  have hL4 := loadOffOps_spec (workCap := workCap) hWide 2 4 14 (by decide) scRetCur (by decide) I3
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scRetCur; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scRetCur; omega)
    (by rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2,
      hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrRet)
  let I4 := eval (loadOffOps hWide 2 4 14 scRetCur (by decide)) I3
  have hL5 := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scPayWords (by decide) I4
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scPayWords; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scPayWords; omega)
    (by rw [hL4.2.2.2.1 2 (by decide) (by decide), hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide),
      hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrPW)
  let I5 := eval (loadOffOps hWide 2 5 14 scPayWords (by decide)) I4
  have rI5 : ∀ r : Fin 15, r ≠ 14 → r ≠ 5 → r ≠ 4 → r ≠ 7 → r ≠ 6 → r ≠ 11 → I5.reg r = I0.reg r := by
    intro r _ h5 h4 h7 h6 h11
    rw [hL5.2.2.2.1 r h5 (by assumption), hL4.2.2.2.1 r h4 (by assumption), hL3.2.2.2.1 r h7 (by assumption),
      hL2.2.2.2.1 r h6 (by assumption), hL1.2.2.2.1 r h11 (by assumption)]
  have hI5_0 : I5.reg 0 = 0 := by rw [rI5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hI0_0]
  have hI5_1 : I5.reg 1 = 1 := by rw [rI5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hI0_1]
  have hI5_2 : I5.reg 2 = 64 * C.sb := by rw [rI5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hI0_2]
  have hI5_5 : I5.reg 5 = payWords := hL5.2.1
  have hI5_4 : I5.reg 4 = retCur := by rw [hL5.2.2.2.1 4 (by decide) (by decide), hL4.2.1]
  have hI5_7 : I5.reg 7 = dstVal := by rw [hL5.2.2.2.1 7 (by decide) (by decide), hL4.2.2.2.1 7 (by decide) (by decide), hL3.2.1]
  have hI5_6 : I5.reg 6 = C.sb := by
    rw [hL5.2.2.2.1 6 (by decide) (by decide), hL4.2.2.2.1 6 (by decide) (by decide), hL3.2.2.2.1 6 (by decide) (by decide), hL2.2.1]
  have hI5_11 : I5.reg 11 = 67 * C.sb := by
    rw [hL5.2.2.2.1 11 (by decide) (by decide), hL4.2.2.2.1 11 (by decide) (by decide), hL3.2.2.2.1 11 (by decide) (by decide),
      hL2.2.2.2.1 11 (by decide) (by decide), hL1.2.1]
  let opsEnd : List (Op bits) :=
    [.add 3 11 6, .add 3 3 6, .add 3 3 6, .add 3 3 6, .add 3 3 7, .constant 14 ⟨16, by omega⟩, .add 4 4 14]
  have hFEnd : Fits workCap opsEnd I5 := by
    simp only [opsEnd, Fits, Op.fits, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI5_11, hI5_6, hI5_7, hI5_4]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hEval : J = eval opsEnd I5 := by
    unfold J prepPayCopyOps; conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (loadOffOps hWide 2 11 14 scWorkBaseVM (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 6 14 scSb (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 7 14 scDst (by decide)) I2 = I3 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 4 14 scRetCur (by decide)) I3 = I4 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 5 14 scPayWords (by decide)) I4 = I5 from rfl]
  have hFits : Fits workCap (prepPayCopyOps (bits := bits) C.hWide) I0 := by
    unfold prepPayCopyOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL3.1 rfl <|
      fits_append_of hL4.1 rfl <| fits_append_of hL5.1 rfl hFEnd
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI5_0
  · change J.reg 1 = 1; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI5_1
  · change J.reg 2 = 64 * C.sb; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI5_2
  · change J.reg 3 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI5_11, hI5_6, hI5_7]; omega
  · change J.reg 4 = _; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_true, ite_false]; rw [hI5_4]
  · change J.reg 5 = payWords; rw [hEval]; simp only [opsEnd, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, Fin.reduceEq, ite_false]; exact hI5_5
  · rw [hEval]; change I5.cell = I0.cell; rw [hL5.2.2.2.2, hL4.2.2.2.2, hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]

private theorem dirUpdateOps_spec {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d retCur payWords : Nat} (hdLt : d < C.Q)
    (hRetNext : retCur + 16 + payWords < 64 * C.sb)
    (h0 : (reg s rZero).val = 0) (h1 : (reg s rOne).val = 1) (h2 : (reg s rN).val = 64 * C.sb)
    (hScrRet : (s.data[64 * C.sb + scRetCur]?).map Fin.val = some retCur)
    (hScrDir : (s.data[64 * C.sb + scDirPtr]?).map Fin.val = some (C.sb + C.dirRel + 2 * d))
    (hScrPW : (s.data[64 * C.sb + scPayWords]?).map Fin.val = some payWords) :
    let I0 := image s
    let J := eval (dirUpdateOps (bits := bits) C.hWide) I0
    Fits workCap (dirUpdateOps (bits := bits) C.hWide) I0 ∧
    J.reg 0 = 0 ∧ J.reg 1 = 1 ∧ J.reg 2 = 64 * C.sb ∧
    J.cell (C.sb + C.dirRel + 2 * d) = some retCur ∧
    J.cell (C.sb + C.dirRel + 2 * d + 1) = some (retCur + 16) ∧
    J.cell (64 * C.sb + scRetCur) = some (retCur + 16 + payWords) ∧
    (∀ a, a ≠ C.sb + C.dirRel + 2 * d → a ≠ C.sb + C.dirRel + 2 * d + 1 →
      a ≠ 64 * C.sb + scRetCur → J.cell a = I0.cell a) := by
  intro I0 J
  have hI0_0 : I0.reg 0 = 0 := h0
  have hI0_1 : I0.reg 1 = 1 := h1
  have hI0_2 : I0.reg 2 = 64 * C.sb := h2
  have hWide := C.hWide; have hScrFit := C.scrFits.1; have hWCLt := C.hWCLt; have hSbGe : 1500 * (C.g.vertexCount + C.g.arcCount + 1) = C.sb := C.sb_ge; have hNDef : C.n = C.g.vertexCount := rfl; have hMDef : C.m = C.g.arcCount := rfl
  have hDirLe : C.dirRel ≤ 776 * C.n + 796 := C.dirRel_le
  have hRetEq : C.retBase = C.sb + C.dirRel + 2 * C.Q := rfl
  have hRetLt := C.retBase_lt; have hQLe := C.hQLe; have hSbGe := C.sb_ge
  have hL1 := loadOffOps_spec (workCap := workCap) hWide 2 3 14 (by decide) scRetCur (by decide) I0
    (by rw [hI0_2]; unfold scRetCur; omega) (by rw [hI0_2]; unfold scRetCur; omega) (by rw [hI0_2]; exact hScrRet)
  let I1 := eval (loadOffOps hWide 2 3 14 scRetCur (by decide)) I0
  have hL2 := loadOffOps_spec (workCap := workCap) hWide 2 4 14 (by decide) scDirPtr (by decide) I1
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scDirPtr; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scDirPtr; omega)
    (by rw [hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL1.2.2.2.2]; exact hScrDir)
  let I2 := eval (loadOffOps hWide 2 4 14 scDirPtr (by decide)) I1
  have hL3 := loadOffOps_spec (workCap := workCap) hWide 2 5 14 (by decide) scPayWords (by decide) I2
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scPayWords; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]; unfold scPayWords; omega)
    (by rw [hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2, hL2.2.2.2.2, hL1.2.2.2.2]; exact hScrPW)
  let I3 := eval (loadOffOps hWide 2 5 14 scPayWords (by decide)) I2
  have hI3_0 : I3.reg 0 = 0 := by
    rw [hL3.2.2.2.1 0 (by decide) (by decide), hL2.2.2.2.1 0 (by decide) (by decide), hL1.2.2.2.1 0 (by decide) (by decide), hI0_0]
  have hI3_1 : I3.reg 1 = 1 := by
    rw [hL3.2.2.2.1 1 (by decide) (by decide), hL2.2.2.2.1 1 (by decide) (by decide), hL1.2.2.2.1 1 (by decide) (by decide), hI0_1]
  have hI3_2 : I3.reg 2 = 64 * C.sb := by
    rw [hL3.2.2.2.1 2 (by decide) (by decide), hL2.2.2.2.1 2 (by decide) (by decide), hL1.2.2.2.1 2 (by decide) (by decide), hI0_2]
  have hI3_3 : I3.reg 3 = retCur := by
    rw [hL3.2.2.2.1 3 (by decide) (by decide), hL2.2.2.2.1 3 (by decide) (by decide), hL1.2.1]
  have hI3_4 : I3.reg 4 = C.sb + C.dirRel + 2 * d := by rw [hL3.2.2.2.1 4 (by decide) (by decide), hL2.2.1]
  have hI3_5 : I3.reg 5 = payWords := hL3.2.1
  have hI3_c : I3.cell = I0.cell := by rw [hL3.2.2.2.2, hL2.2.2.2.2, hL1.2.2.2.2]
  let opsMid : List (Op bits) :=
    [.store 4 3, .add 4 4 1, .constant 14 ⟨16, by omega⟩, .add 6 3 14, .store 4 6, .add 6 6 5]
  have hFMid : Fits workCap opsMid I3 := by
    simp only [opsMid, Fits, Op.fits, Op.eval, setReg_reg_ite, image_setCell_reg, Fin.reduceEq, ite_true, ite_false, true_and, and_true]
    rw [hI3_4, hI3_3, hI3_1, hI3_5]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  let I4 := eval opsMid I3
  have hI4_0 : I4.reg 0 = 0 := by
    simp only [I4, opsMid, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, image_setCell_reg, Fin.reduceEq, ite_false]; exact hI3_0
  have hI4_1 : I4.reg 1 = 1 := by
    simp only [I4, opsMid, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, image_setCell_reg, Fin.reduceEq, ite_false]; exact hI3_1
  have hI4_2 : I4.reg 2 = 64 * C.sb := by
    simp only [I4, opsMid, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, image_setCell_reg, Fin.reduceEq, ite_false]; exact hI3_2
  have hI4_6 : I4.reg 6 = retCur + 16 + payWords := by
    simp only [I4, opsMid, eval, List.foldl_cons, List.foldl_nil, Op.eval, setReg_reg_ite, image_setCell_reg, Fin.reduceEq, ite_true, ite_false]
    rw [hI3_3, hI3_5]
  have hS := storeOffOps_spec (workCap := workCap) hWide 2 6 14 (by decide) (by decide) scRetCur (by decide) I4
    (by rw [hI4_2]; unfold scRetCur; omega) (by rw [hI4_2]; unfold scRetCur; omega)
  have hEval : J = eval (storeOffOps hWide 2 6 14 scRetCur (by decide)) I4 := by
    unfold J dirUpdateOps; conv =>
      lhs; simp only [List.append_assoc]
      rw [eval_append, show eval (loadOffOps hWide 2 3 14 scRetCur (by decide)) I0 = I1 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 4 14 scDirPtr (by decide)) I1 = I2 from rfl]
      rw [eval_append, show eval (loadOffOps hWide 2 5 14 scPayWords (by decide)) I2 = I3 from rfl]
      rw [eval_append, show eval opsMid I3 = I4 from rfl]
  have hFits : Fits workCap (dirUpdateOps (bits := bits) C.hWide) I0 := by
    unfold dirUpdateOps; simp only [List.append_assoc]
    exact fits_append_of hL1.1 rfl <| fits_append_of hL2.1 rfl <| fits_append_of hL3.1 rfl <| fits_append_of hFMid rfl hS.1
  have hI4_cell : ∀ a, I4.cell a =
      if a = C.sb + C.dirRel + 2 * d + 1 then some (retCur + 16)
      else if a = C.sb + C.dirRel + 2 * d then some retCur
      else I0.cell a := by
    intro a
    simp only [I4, opsMid, eval, List.foldl_cons, List.foldl_nil, Op.eval, image_setReg_cell, setCell_cell_ite,
      setReg_reg_ite, Fin.reduceEq, ite_true, ite_false, image_setCell_reg,
      hI3_4, hI3_3, hI3_1, hI3_c]
  have hJ_cell : ∀ a, J.cell a =
      if a = 64 * C.sb + scRetCur then some (retCur + 16 + payWords)
      else if a = C.sb + C.dirRel + 2 * d + 1 then some (retCur + 16)
      else if a = C.sb + C.dirRel + 2 * d then some retCur
      else I0.cell a := by
    intro a
    rw [hEval, storeOffOps_cell_ite (workCap := workCap) hWide 2 6 14 (by decide) (by decide) scRetCur (by decide) I4
      (by rw [hI4_2]; unfold scRetCur; omega) (by rw [hI4_2]; unfold scRetCur; omega) a, hI4_2, hI4_6, hI4_cell a]
  refine ⟨hFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change J.reg 0 = 0; rw [hEval, hS.2.2.1 0 (by decide), hI4_0]
  · change J.reg 1 = 1; rw [hEval, hS.2.2.1 1 (by decide), hI4_1]
  · change J.reg 2 = 64 * C.sb; rw [hEval, hS.2.2.1 2 (by decide), hI4_2]
  · rw [hJ_cell, ite_eq_right (by unfold scRetCur; omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [hJ_cell, ite_eq_right (by unfold scRetCur; omega), ite_eq_left rfl]
  · rw [hJ_cell, ite_eq_left rfl]
  · intro a ha1 ha2 ha3; rw [hJ_cell, ite_eq_right ha3, ite_eq_right ha2, ite_eq_right ha1]

attribute [irreducible] realOwnerCode vPreCode vBuildCode vRetainCode
  initOps prepOps setupPreOps prepHeadCopyOps prepTailCopyOps prepRawSrcOps prepRawHeadOps
  finishPreSetupOps setupLookupOps setupRetainOps prepDescCopyOps prepPayCopyOps dirUpdateOps
  nextIterOps epiOps

private theorem getElem?_eq_of_map_fin_val {bits : Nat} {a b : Option (Word bits)}
    (h : a.map Fin.val = b.map Fin.val) : a = b := by
  cases a <;> cases b <;> simp at h ⊢; exact Fin.ext h

private theorem extraWords_eq (n : Nat) :
    RamQuotientArena.extraWords n = 16021 * n + 5950 := by
  unfold RamQuotientArena.extraWords RamPairTreeBuild.arenaWords
  rw [RamWeightedSlices.totalWords_eq]
  omega

private theorem dense_vertexCount_le {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) (dFin : Fin C.Q) :
    (C.S.ramQuotient dFin).vertexCount ≤ C.n := by
  have hm0 := C.S.childStart_mono dFin.val (dFin.val + 1) (Nat.le_succ _) dFin.isLt
  have hm := C.S.childStart_mono (dFin.val + 1) C.Q dFin.isLt (Nat.le_refl _)
  rw [C.S.childStart_end] at hm
  have hQPos : 1 ≤ C.Q := C.hQPos
  have hQLe : C.Q ≤ C.n := C.hQLe
  dsimp only [OwnerLoopCtx.Q, OwnerLoopCtx.n] at *
  change 1 + (C.S.childSlice dFin).length ≤ C.g.vertexCount
  simp only [StaticTreeSlice.childSlice, List.length_ofFn]
  omega

private theorem large_arena_fit {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) (dFin : Fin C.Q)
    (N D : Nat) (hN : N ≤ (C.S.ramQuotient dFin).vertexCount + 1)
    (h2D : 2 * D ≤ (C.S.ramQuotient dFin).arcCount) :
    let H := C.S.ramQuotient dFin
    let table := RamForestProgram.RawBuild.rawWorkCap H.vertexCount H.arcCount +
      (3 * D + 3 * H.vertexCount + 2 * N + 3) + 3 * H.arcCount
    let offset := table + 16 + workCap / 64
    let floor := offset + 19 * N + 6 * H.vertexCount
    offset + vExitCap workCap ≤ vOwnerCap workCap ∧
      floor + RamQuotientArena.extraWords N + 16 + payloadSize H N ≤ vOwnerCap workCap := by
  intro H table offset floor
  have hnLe : H.vertexCount ≤ C.n := dense_vertexCount_le C dFin
  have hmLe : H.arcCount ≤ C.m := by
    have hM : H.arcCount = (C.S.emittedArcs dFin).length :=
      ramQuotient_arcCount_eq C.S dFin
    have hQ : qStartFn C.S (dFin.val + 1) ≤ C.g'.arcCount :=
      RamQuotientEmitter.qStartFn_le_arcCount C.S (dFin.val + 1)
    have hS := RamQuotientEmitter.qStartFn_succ C.S dFin.isLt
    rw [show (⟨dFin.val, dFin.isLt⟩ : Fin C.Q) = dFin from rfl] at hS
    have hA := C.hArcLe
    dsimp only [OwnerLoopCtx.m] at *
    omega
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hSbEq : vSb workCap = C.sb := C.sb_eq_vSb.symm
  have hRaw : RamForestProgram.RawBuild.rawWorkCap H.vertexCount H.arcCount =
      32 * H.vertexCount + 7 * H.arcCount + 17 := rfl
  have hPay := RamOwnerExitHandoff.payloadSize_eq H N
  have hExt := extraWords_eq N
  have hOwnerCap : vOwnerCap workCap = 56 * C.sb := by unfold vOwnerCap; rw [hSbEq]
  have hExitCap : vExitCap workCap = 3 * C.sb := by unfold vExitCap; rw [hSbEq]
  dsimp only [H, OwnerLoopCtx.n, OwnerLoopCtx.m, table, offset, floor] at *
  rw [hRaw, hPay, hExt, hOwnerCap, hExitCap]
  omega

private theorem large_retCur_next_bound {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) {d retCur fSz : Nat}
    (hdLt : d < C.Q) (hLarge : 3 ≤ (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount)
    (hfSz : fSz ≤ (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount + 1)
    (hCurBound : retCur - C.retBase ≤ 23371 * largeVertSum C.S d) :
    let nD := (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount
    let payWords := 16026 * fSz + 8 * nD + 5969
    (retCur + 16 + payWords) - C.retBase ≤ 23371 * largeVertSum C.S (d + 1) ∧
    retCur + 16 + payWords < 64 * C.sb := by
  intro nD payWords
  have hN_eq : ownerN C.S d = nD := ownerN_eq_vertexCount C.S hdLt
  have hLVS : largeVertSum C.S (d + 1) = largeVertSum C.S d + nD := by
    have hL : 3 ≤ nD := hLarge
    simp only [largeVertSum, hN_eq, ite_eq_left hL]
  have hStep : 16 + payWords ≤ 23371 * nD := by
    dsimp only [payWords]
    omega
  have hVertBnd : 2 * largeVertSum C.S (d + 1) ≤ 3 * C.S.childStart (d + 1) :=
    largeVertSum_bound C.S hdLt
  have hMono := C.S.childStart_mono (d + 1) C.Q hdLt (Nat.le_refl _)
  rw [C.S.childStart_end] at hMono
  have hQLe : C.Q ≤ C.n := C.hQLe
  have hRetLt : C.retBase < 4 * C.sb := C.retBase_lt
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  dsimp only [OwnerLoopCtx.Q, OwnerLoopCtx.n, OwnerLoopCtx.m] at *
  omega

private theorem extract_size_exact {α : Type} (a : Array α) (off len : Nat) (h : off + len ≤ a.size) :
    (a.extract off (off + len)).size = len := by
  simp only [Array.size_extract]; omega

private theorem getElem?_extract_exact {α : Type} (a : Array α) (off len j : Nat)
    (hj : j < len) (h : off + len ≤ a.size) :
    (a.extract off (off + len))[j]? = some (a[off + j]'(by omega)) := by
  rw [Array.getElem?_extract]
  have hmin : min (off + len) a.size - off = len := by omega
  simp only [hmin, hj, ↓reduceIte]
  exact Array.getElem?_eq_getElem (by omega)

private theorem getElem_extract_val {α : Type} (a : Array α) (off len j : Nat)
    (hj : j < len) (h : off + len ≤ a.size) :
    ((a.extract off (off + len))[j]'(by rw [extract_size_exact a off len h]; exact hj)) =
      (a[off + j]'(by omega)) :=
  Array.getElem_extract ..

private theorem off_le_chain {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    offIter bits hWide < offPrep bits hWide ∧
    offPrep bits hWide < offLarge bits hWide ∧
    offLarge bits hWide < offSetupPre bits hWide ∧
    offSetupPre bits hWide < offCopySrc bits hWide ∧
    offCopySrc bits hWide + 9 ≤ offPrepHead bits hWide ∧
    offPrepHead bits hWide < offCopyHead bits hWide ∧
    offCopyHead bits hWide + 9 ≤ offPrepTail bits hWide ∧
    offPrepTail bits hWide < offCopyTail bits hWide ∧
    offCopyTail bits hWide + 9 ≤ offPrepRawSrc bits hWide ∧
    offPrepRawSrc bits hWide < offCopyRawSrc bits hWide ∧
    offCopyRawSrc bits hWide + 9 ≤ offPrepRawHead bits hWide ∧
    offPrepRawHead bits hWide < offCopyRawHead bits hWide ∧
    offCopyRawHead bits hWide + 9 ≤ offFinPre bits hWide ∧
    offFinPre bits hWide < offVMPre bits hWide ∧
    offVMPre bits hWide < offSetupLookup bits hWide ∧
    offSetupLookup bits hWide < offVMLookup bits hWide ∧
    offVMLookup bits hWide < offSetupRetain bits hWide ∧
    offSetupRetain bits hWide < offVMRetain bits hWide ∧
    offVMRetain bits hWide < offPrepDesc bits hWide ∧
    offPrepDesc bits hWide < offCopyDesc bits hWide ∧
    offCopyDesc bits hWide + 9 ≤ offPrepPay bits hWide ∧
    offPrepPay bits hWide < offCopyPay bits hWide ∧
    offCopyPay bits hWide + 9 ≤ offDirUpd bits hWide ∧
    offDirUpd bits hWide < offNextIter bits hWide ∧
    offNextIter bits hWide < offEpi bits hWide ∧
    offEpi bits hWide < offHalt bits hWide := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold offPrep; omega
  · unfold offLarge; omega
  · unfold offSetupPre; omega
  · unfold offCopySrc; omega
  · unfold offPrepHead; omega
  · unfold offCopyHead; omega
  · unfold offPrepTail; omega
  · unfold offCopyTail; omega
  · unfold offPrepRawSrc; omega
  · unfold offCopyRawSrc; omega
  · unfold offPrepRawHead; omega
  · unfold offCopyRawHead; omega
  · unfold offFinPre; omega
  · unfold offVMPre; omega
  · unfold offSetupLookup vmStride; omega
  · unfold offVMLookup; omega
  · unfold offSetupRetain vmStride; omega
  · unfold offVMRetain; omega
  · unfold offPrepDesc vmStride; omega
  · unfold offCopyDesc; omega
  · unfold offPrepPay; omega
  · unfold offCopyPay; omega
  · unfold offDirUpd; omega
  · unfold offNextIter; omega
  · unfold offEpi; omega
  · unfold offHalt; omega

private theorem step_large_preVM_setup {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d steps retCur : Nat} (hInv : OwnerInv C s d steps retCur)
    (hdLt : d < C.Q) (hLarge : 3 ≤ (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount) :
    let dFin : Fin C.Q := ⟨d, hdLt⟩
    let H := C.S.ramQuotient dFin
    let nD := H.vertexCount
    let mD := H.arcCount
    ∃ (s3 s4 : State (layout16 bits inputCap workCap hi hw)) (kSetup : Nat),
      kSetup = 7 + ((prepOps (bits := bits) C.hWide).length + 1) + 5 +
        ((setupPreOps (bits := bits) C.hWide).length + 1) ∧
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input kSetup s s4 ∧
      s4.pc = offCopySrc bits C.hWide ∧
      s4.data.size = workCap ∧
      s3.data.size = workCap ∧
      (s3.data[64 * C.sb + scMD]?).map Fin.val = some mD ∧
      (s3.data[64 * C.sb + scQStart]?).map Fin.val = some (qStartFn C.S d) ∧
      (reg s4 rZero).val = 0 ∧
      (reg s4 rOne).val = 1 ∧
      (reg s4 rN).val = 64 * C.sb ∧
      (∀ a, a ≠ 64 * C.sb + scND → a ≠ 64 * C.sb + scMD → a ≠ 64 * C.sb + scQStart →
        s3.data[a]? = s.data[a]?) ∧
      (∀ a, a < C.sb + C.dirRel → s3.data[a]? = C.s0.data[a]?) ∧
      (∀ a, a < 66 * C.sb + 100 ∨ (66 * C.sb + 117 ≤ a ∧ a < 67 * C.sb + 13) ∨
        (67 * C.sb + 32 ≤ a ∧ a < 67 * C.sb + 45) ∨ (67 * C.sb + 47 ≤ a ∧ a < 69 * C.sb + 60) ∨
        69 * C.sb + 63 ≤ a → s4.data[a]? = s3.data[a]?) ∧
      (∀ k < 17, (s4.data[66 * C.sb + 100 + k]?).map Fin.val = some 0) ∧
      (image s4).reg 3 = C.emitBase + 3 * C.n + 1 + qStartFn C.S d ∧
      (image s4).reg 4 = 67 * C.sb + 3 * C.sb + 60 ∧
      (image s4).reg 5 = mD ∧
      (s4.data[67 * C.sb + 13]?).map Fin.val = some (60 * C.sb) ∧
      (s4.data[67 * C.sb + 14]?).map Fin.val = some (56 * C.sb) ∧
      (s4.data[67 * C.sb + 18]?).map Fin.val = some (2 * C.sb + 60) ∧
      (s4.data[67 * C.sb + 45]?).map Fin.val = some (2 * C.sb + 60) ∧
      (s4.data[67 * C.sb + 46]?).map Fin.val = some (4 * C.sb) ∧
      (s4.data[67 * C.sb + 19]?).map Fin.val = some (4 * C.sb) ∧
      (s4.data[67 * C.sb + 20]?).map Fin.val = some (3 * C.sb + 60) ∧
      (s4.data[67 * C.sb + 21]?).map Fin.val = some (3 * C.sb + 60 + mD) ∧
      (s4.data[67 * C.sb + 22]?).map Fin.val = some (3 * C.sb + 60 + 2 * mD) ∧
      (s4.data[67 * C.sb + 23]?).map Fin.val = some nD ∧
      (s4.data[67 * C.sb + 24]?).map Fin.val = some mD ∧
      (s4.data[67 * C.sb + 25]?).map Fin.val = some (4 * C.sb + (25 * nD + 7 * mD + 13)) ∧
      (s4.data[67 * C.sb + 26]?).map Fin.val = some (4 * C.sb + (32 * nD + 7 * mD + 17)) ∧
      (s4.data[67 * C.sb + 27]?).map Fin.val = some C.n ∧
      (s4.data[67 * C.sb + 28]?).map Fin.val = some d ∧
      (s4.data[67 * C.sb + 29]?).map Fin.val = some 58 ∧
      (s4.data[67 * C.sb + 30]?).map Fin.val = some (32 * nD + 7 * mD + 17) ∧
      (s4.data[67 * C.sb + 31]?).map Fin.val = some 0 ∧
      (s4.data[67 * C.sb + 2 * C.sb + 60]?).map Fin.val = some nD ∧
      (s4.data[67 * C.sb + 2 * C.sb + 61]?).map Fin.val = some mD ∧
      (s4.data[67 * C.sb + 2 * C.sb + 62]?).map Fin.val = some 0 := by
  intro dFin H nD mD
  have hWide := C.hWide; have hW5k := C.hW5k; have h24 := C.h24
  have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hEmitEnd := C.hEmitEnd
  have hDirLe := C.dirRel_le
  have hnD : nD ≤ C.n := dense_vertexCount_le C dFin
  have hmD : mD ≤ C.g'.arcCount := by
    have hM : (C.S.ramQuotient ⟨d, hdLt⟩).arcCount = (C.S.emittedArcs ⟨d, hdLt⟩).length :=
      ramQuotient_arcCount_eq C.S ⟨d, hdLt⟩
    have hQ : qStartFn C.S (d + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (d + 1)
    have hS := RamQuotientEmitter.qStartFn_succ C.S hdLt
    dsimp only [mD, H, dFin]
    omega
  let code := realOwnerCode (hi := hi) hw hWide hW5k
  have hCodeSz : code.size = offHalt bits hWide + 1 := hPl.code_size
  have hIterB : offIter bits hWide + 7 ≤ code.size := by
    rw [hCodeSz]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc offPrepDesc
      offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead offPrepRawHead
      offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead offCopySrc offSetupPre
      offLarge offPrep; omega
  have hPrepLt : offPrep bits hWide < code.size := by
    rw [hCodeSz]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc offPrepDesc
      offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead offPrepRawHead
      offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead offCopySrc offSetupPre
      offLarge; omega
  have hLargeB : offLarge bits hWide + 5 ≤ code.size := by
    rw [hCodeSz]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc offPrepDesc
      offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead offPrepRawHead
      offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead offCopySrc offSetupPre; omega
  have hSetupPreLt : offSetupPre bits hWide < code.size := by
    rw [hCodeSz]; unfold offHalt offEpi offNextIter offDirUpd offCopyPay offPrepPay offCopyDesc offPrepDesc
      offVMRetain offSetupRetain offVMLookup offSetupLookup offVMPre offFinPre offCopyRawHead offPrepRawHead
      offCopyRawSrc offPrepRawSrc offCopyTail offPrepTail offCopyHead offPrepHead offCopySrc; omega
  obtain ⟨s1, hSt1, hs1PC, hs1Data, hs1R0, hs1R1, hs1RN⟩ :=
    step_iterCheck_lt hWide C.input hPl.pIterCheck hIterB hPrepLt hInv.pc_eq
      hInv.r0_zero hInv.r1_one hInv.rN_scr hInv.scrD hInv.scrQ (by unfold scD; omega) hdLt
  obtain ⟨s2, hSt2, hs2PC, hs2Sz, hs2R0, hs2R1, hs2RN, hs2ND, hs2MD, hs2QS, hs2Fr⟩ :=
    prepOps_step C hPl (by rw [hs1Data]; exact hInv.data_sz) hs1PC hs1R0 hs1R1 hs1RN
      (by rw [hs1Data]; exact hInv.scrN) (by rw [hs1Data]; exact hInv.scrQ)
      (by rw [hs1Data]; exact hInv.scrSb) (by rw [hs1Data]; exact hInv.scrEmitBase)
      (by rw [hs1Data]; exact hInv.scrD) (fun a ha => by rw [hs1Data]; exact hInv.frame_prefix a ha) hdLt
  obtain ⟨s3, hSt3, hs3PC, hs3Data, hs3R0, hs3R1, hs3RN⟩ :=
    step_largeCheck_ge hWide C.input hPl.pLargeCheck hLargeB hSetupPreLt hs2PC hs2R0 hs2R1 hs2RN hs2ND
      (by unfold scND; omega) hLarge
  have hs3Sz : s3.data.size = workCap := by rw [hs3Data]; exact hs2Sz
  have hs3Fr : ∀ a, a ≠ 64 * C.sb + scND → a ≠ 64 * C.sb + scMD → a ≠ 64 * C.sb + scQStart →
      s3.data[a]? = s.data[a]? := fun a h1 h2 h3 => by rw [hs3Data, hs2Fr a h1 h2 h3, hs1Data]
  have hs3Pre : ∀ a, a < C.sb + C.dirRel → s3.data[a]? = C.s0.data[a]? := fun a ha => by
    dsimp only [OwnerLoopCtx.n, OwnerLoopCtx.m] at hDirLe hSbGe
    rw [hs3Fr a (by unfold scND; omega) (by unfold scMD; omega) (by unfold scQStart; omega)]
    exact hInv.frame_prefix a ha
  have hOc := off_le_chain hWide
  have hCopySrcLt : offCopySrc bits hWide < code.size := by rw [hCodeSz]; omega
  have hSetupPreB : offSetupPre bits hWide + ((setupPreOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offCopySrc at hCopySrcLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hCopySrcLt
  obtain ⟨hSPFits, hSP_0, hSP_1, hSP_2, hSP_3, hSP_4, hSP_5, hSP_regs, hSP_13, hSP_14, hSP_18, hSP_45,
      hSP_46, hSP_19, hSP_20, hSP_21, hSP_22, hSP_23, hSP_24, hSP_25, hSP_26, hSP_27, hSP_28,
      hSP_29, hSP_30, hSP_31, hSP_r0, hSP_r1, hSP_r2, hSP_fr⟩ :=
    setupPreOps_spec C hdLt hnD hmD hs3R0 hs3R1 hs3RN
      (by rw [hs3Fr _ (by unfold scN scND; omega) (by unfold scN scMD; omega) (by unfold scN scQStart; omega)]; exact hInv.scrN)
      (by rw [hs3Fr _ (by unfold scEmitBase scND; omega) (by unfold scEmitBase scMD; omega) (by unfold scEmitBase scQStart; omega)]; exact hInv.scrEmitBase)
      (by rw [hs3Fr _ (by unfold scSb scND; omega) (by unfold scSb scMD; omega) (by unfold scSb scQStart; omega)]; exact hInv.scrSb)
      (by rw [hs3Fr _ (by unfold scD scND; omega) (by unfold scD scMD; omega) (by unfold scD scQStart; omega)]; exact hInv.scrD)
      (by rw [hs3Data]; exact hs2ND) (by rw [hs3Data]; exact hs2MD) (by rw [hs3Data]; exact hs2QS)
      (by rw [hs3Fr _ (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega)]; exact hInv.scrWorkBaseVM)
      (by rw [hs3Fr _ (by unfold scRegBaseVM scND; omega) (by unfold scRegBaseVM scMD; omega) (by unfold scRegBaseVM scQStart; omega)]; exact hInv.scrRegBaseVM)
  obtain ⟨s4, hSt4, hs4PC, hs4Sz0, hs4Img⟩ :=
    steps_opsBlock C.input hPl.pSetupPre hSetupPreB hCopySrcLt hs3PC hSPFits
  have hs4Sz : s4.data.size = workCap := by rw [hs4Sz0, hs3Sz]
  have hs4Cell : ∀ a, (s4.data[a]?).map Fin.val =
      (eval (setupPreOps (bits := bits) hWide) (image s3)).cell a := fun a => by
    rw [← image_cell_eq, hs4Img]
  have hs4Fr : ∀ a, a < 66 * C.sb + 100 ∨ (66 * C.sb + 117 ≤ a ∧ a < 67 * C.sb + 13) ∨
      (67 * C.sb + 32 ≤ a ∧ a < 67 * C.sb + 45) ∨ (67 * C.sb + 47 ≤ a ∧ a < 69 * C.sb + 60) ∨
      69 * C.sb + 63 ≤ a → s4.data[a]? = s3.data[a]? := fun a ha =>
    getElem?_eq_of_map_fin_val (by
      have := hs4Cell a; rw [hSP_fr a (by rcases ha with h | h | h | h | h <;> omega), image_cell_eq] at this; exact this)
  refine ⟨s3, s4, _, rfl, ((hSt1.append hSt2).append hSt3).append hSt4, hs4PC, hs4Sz, hs3Sz,
    hs3Data ▸ hs2MD, hs3Data ▸ hs2QS,
    by change (image s4).reg 0 = 0; rw [hs4Img]; exact hSP_0,
    by change (image s4).reg 1 = 1; rw [hs4Img]; exact hSP_1,
    by change (image s4).reg 2 = 64 * C.sb; rw [hs4Img]; exact hSP_2,
    hs3Fr, hs3Pre, hs4Fr, fun k hk => by rw [hs4Cell, hSP_regs k hk],
    by rw [hs4Img]; exact hSP_3, by rw [hs4Img]; exact hSP_4, by rw [hs4Img]; exact hSP_5,
    by rw [hs4Cell]; exact hSP_13, by rw [hs4Cell]; exact hSP_14, by rw [hs4Cell]; exact hSP_18,
    by rw [hs4Cell]; exact hSP_45, by rw [hs4Cell]; exact hSP_46,
    by rw [hs4Cell]; exact hSP_19, by rw [hs4Cell]; exact hSP_20, by rw [hs4Cell]; exact hSP_21,
    by rw [hs4Cell]; exact hSP_22, by rw [hs4Cell]; exact hSP_23, by rw [hs4Cell]; exact hSP_24,
    by rw [hs4Cell]; exact hSP_25, by rw [hs4Cell]; exact hSP_26, by rw [hs4Cell]; exact hSP_27,
    by rw [hs4Cell]; exact hSP_28, by rw [hs4Cell]; exact hSP_29, by rw [hs4Cell]; exact hSP_30,
    by rw [hs4Cell]; exact hSP_31, by rw [hs4Cell]; exact hSP_r0, by rw [hs4Cell]; exact hSP_r1,
    by rw [hs4Cell]; exact hSP_r2⟩

private theorem step_large_preVM_copies1 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d steps retCur : Nat} (hInv : OwnerInv C s d steps retCur)
    (hdLt : d < C.Q) (hLarge : 3 ≤ (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount) :
    let dFin : Fin C.Q := ⟨d, hdLt⟩
    let H := C.S.ramQuotient dFin
    let nD := H.vertexCount
    let mD := H.arcCount
    ∃ (s3 s4 s9 : State (layout16 bits inputCap workCap hi hw)) (kMid : Nat),
      kMid ≤ 600 + 25 * mD ∧
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input kMid s s9 ∧
      s9.pc = offPrepRawSrc bits C.hWide ∧
      s9.data.size = workCap ∧
      s3.data.size = workCap ∧
      (reg s9 rZero).val = 0 ∧
      (reg s9 rOne).val = 1 ∧
      (reg s9 rN).val = 64 * C.sb ∧
      (∀ a, a < 70 * C.sb + 60 → s9.data[a]? = s4.data[a]?) ∧
      (∀ a, a ≠ 64 * C.sb + scND → a ≠ 64 * C.sb + scMD → a ≠ 64 * C.sb + scQStart →
        s3.data[a]? = s.data[a]?) ∧
      (∀ a, a < C.sb + C.dirRel → s3.data[a]? = C.s0.data[a]?) ∧
      (s3.data[64 * C.sb + scMD]?).map Fin.val = some mD ∧
      (s3.data[64 * C.sb + scQStart]?).map Fin.val = some (qStartFn C.S d) ∧
      (∀ a, a < 66 * C.sb + 100 ∨ (66 * C.sb + 117 ≤ a ∧ a < 67 * C.sb + 13) ∨
        (67 * C.sb + 32 ≤ a ∧ a < 67 * C.sb + 45) ∨ (67 * C.sb + 47 ≤ a ∧ a < 69 * C.sb + 60) ∨
        69 * C.sb + 63 ≤ a → s4.data[a]? = s3.data[a]?) ∧
      (∀ k < 17, (s4.data[66 * C.sb + 100 + k]?).map Fin.val = some 0) ∧
      (∀ j < mD,
        (s9.data[70 * C.sb + 60 + j]?).map Fin.val =
          (s4.data[C.emitBase + 3 * C.n + 1 + qStartFn C.S d + j]?).map Fin.val ∧
        (s9.data[70 * C.sb + 60 + mD + j]?).map Fin.val =
          (s4.data[C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d + j]?).map Fin.val ∧
        (s9.data[70 * C.sb + 60 + 2 * mD + j]?).map Fin.val =
          (s4.data[C.emitBase + 3 * C.n + 2 * C.g'.arcCount + 1 + qStartFn C.S d + j]?).map Fin.val) ∧
      (s4.data[67 * C.sb + 13]?).map Fin.val = some (60 * C.sb) ∧
      (s4.data[67 * C.sb + 14]?).map Fin.val = some (56 * C.sb) ∧
      (s4.data[67 * C.sb + 18]?).map Fin.val = some (2 * C.sb + 60) ∧
      (s4.data[67 * C.sb + 45]?).map Fin.val = some (2 * C.sb + 60) ∧
      (s4.data[67 * C.sb + 46]?).map Fin.val = some (4 * C.sb) ∧
      (s4.data[67 * C.sb + 19]?).map Fin.val = some (4 * C.sb) ∧
      (s4.data[67 * C.sb + 20]?).map Fin.val = some (3 * C.sb + 60) ∧
      (s4.data[67 * C.sb + 21]?).map Fin.val = some (3 * C.sb + 60 + mD) ∧
      (s4.data[67 * C.sb + 22]?).map Fin.val = some (3 * C.sb + 60 + 2 * mD) ∧
      (s4.data[67 * C.sb + 23]?).map Fin.val = some nD ∧
      (s4.data[67 * C.sb + 24]?).map Fin.val = some mD ∧
      (s4.data[67 * C.sb + 25]?).map Fin.val = some (4 * C.sb + (25 * nD + 7 * mD + 13)) ∧
      (s4.data[67 * C.sb + 26]?).map Fin.val = some (4 * C.sb + (32 * nD + 7 * mD + 17)) ∧
      (s4.data[67 * C.sb + 27]?).map Fin.val = some C.n ∧
      (s4.data[67 * C.sb + 28]?).map Fin.val = some d ∧
      (s4.data[67 * C.sb + 29]?).map Fin.val = some 58 ∧
      (s4.data[67 * C.sb + 30]?).map Fin.val = some (32 * nD + 7 * mD + 17) ∧
      (s4.data[67 * C.sb + 31]?).map Fin.val = some 0 ∧
      (s4.data[67 * C.sb + 2 * C.sb + 60]?).map Fin.val = some nD ∧
      (s4.data[67 * C.sb + 2 * C.sb + 61]?).map Fin.val = some mD ∧
      (s4.data[67 * C.sb + 2 * C.sb + 62]?).map Fin.val = some 0 := by
  intro dFin H nD mD
  have hWide := C.hWide; have hW5k := C.hW5k; have h24 := C.h24
  have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hEmitEnd := C.hEmitEnd
  have hDirLe := C.dirRel_le
  have hnD : nD ≤ C.n := dense_vertexCount_le C dFin
  have hmD : mD ≤ C.g'.arcCount := by
    have hM : (C.S.ramQuotient ⟨d, hdLt⟩).arcCount = (C.S.emittedArcs ⟨d, hdLt⟩).length :=
      ramQuotient_arcCount_eq C.S ⟨d, hdLt⟩
    have hQ : qStartFn C.S (d + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (d + 1)
    have hS := RamQuotientEmitter.qStartFn_succ C.S hdLt
    dsimp only [mD, H, dFin]
    omega
  have hQSLe : qStartFn C.S (d + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (d + 1)
  have hQSucc : qStartFn C.S d + mD = qStartFn C.S (d + 1) := by
    have hM : (C.S.ramQuotient ⟨d, hdLt⟩).arcCount = (C.S.emittedArcs ⟨d, hdLt⟩).length :=
      ramQuotient_arcCount_eq C.S ⟨d, hdLt⟩
    dsimp only [mD, H, dFin]
    rw [RamQuotientEmitter.qStartFn_succ C.S hdLt, ← hM]
  have hArcLe := C.hArcLe
  let code := realOwnerCode (hi := hi) hw hWide hW5k
  have hCodeSz : code.size = offHalt bits hWide + 1 := hPl.code_size
  have hOc := off_le_chain hWide
  obtain ⟨s3, s4, kSetup, hkSetupEq, hStSetup, hs4PC, hs4Sz, hs3Sz, hs3MD, hs3QS,
      hs4R0, hs4R1, hs4RN, hs3Fr, hs3Pre, hs4Fr, hs4_regs, hSP_3, hSP_4, hSP_5,
      hSP_13, hSP_14, hSP_18, hSP_45, hSP_46, hSP_19, hSP_20, hSP_21, hSP_22, hSP_23,
      hSP_24, hSP_25, hSP_26, hSP_27, hSP_28, hSP_29, hSP_30, hSP_31,
      hSP_r0, hSP_r1, hSP_r2⟩ := step_large_preVM_setup C hPl hInv hdLt hLarge
  have hCopySrcB : offCopySrc bits hWide + 9 ≤ code.size := by rw [hCodeSz]; omega
  have hPrepHeadLt : offPrepHead bits hWide < code.size := by rw [hCodeSz]; omega
  have hCopyHeadLt : offCopyHead bits hWide < code.size := by rw [hCodeSz]; omega
  have hPrepHeadB : offPrepHead bits hWide + ((prepHeadCopyOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offCopyHead at hCopyHeadLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hCopyHeadLt
  have hCopyHeadB : offCopyHead bits hWide + 9 ≤ code.size := by rw [hCodeSz]; omega
  have hPrepTailLt : offPrepTail bits hWide < code.size := by rw [hCodeSz]; omega
  have hCopyTailLt : offCopyTail bits hWide < code.size := by rw [hCodeSz]; omega
  have hPrepTailB : offPrepTail bits hWide + ((prepTailCopyOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offCopyTail at hCopyTailLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hCopyTailLt
  have hCopyTailB : offCopyTail bits hWide + 9 ≤ code.size := by rw [hCodeSz]; omega
  have hPrepRawSrcLt : offPrepRawSrc bits hWide < code.size := by rw [hCodeSz]; omega
  have hnEqDef : C.n = C.g.vertexCount := rfl
  have hmEqDef : C.m = C.g.arcCount := rfl
  have hQLeM : qStartFn C.S d + mD ≤ C.g'.arcCount := by rw [hQSucc]; exact hQSLe
  have hArcBnd1 : C.emitBase + 3 * C.n + 1 + qStartFn C.S d + mD ≤ C.sb := by rw [hnEqDef]; omega
  have hArcBnd2 : C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d + mD ≤ C.sb := by rw [hnEqDef]; omega
  have hArcBnd3 : C.emitBase + 3 * C.n + 2 * C.g'.arcCount + 1 + qStartFn C.S d + mD ≤ C.sb := by rw [hnEqDef]; omega
  have hSbLeWork : 71 * C.sb ≤ workCap := by omega
  have hmDLeSb : 3 * mD ≤ C.sb := by rw [hnEqDef, hmEqDef] at hSbGe; omega
  obtain ⟨s5, hSt5, hs5PC, hs5Sz, hs5Keep, hs5Copy, hs5Fr⟩ :=
    steps_copyBlock C.input hPl.pCopySrc hCopySrcB hPrepHeadLt
      (srcBase := C.emitBase + 3 * C.n + 1 + qStartFn C.S d) (dstBase := 70 * C.sb + 60) (len := mD)
      (by omega) (by omega) (Or.inl (by omega)) hs4PC
      hs4R0 hs4R1
      hSP_3
      (by change (image s4).reg 4 = _; rw [hSP_4]; omega)
      hSP_5
  have hs5R0 : (reg s5 rZero).val = 0 := by rw [hs5Keep rZero (by decide) (by decide) (by decide)]; exact hs4R0
  have hs5R1 : (reg s5 rOne).val = 1 := by rw [hs5Keep rOne (by decide) (by decide) (by decide)]; exact hs4R1
  have hs5RN : (reg s5 rN).val = 64 * C.sb := by rw [hs5Keep rN (by decide) (by decide) (by decide)]; exact hs4RN
  have hs5_scr : ∀ a, a < 70 * C.sb + 60 → s5.data[a]? = s4.data[a]? := fun a ha => hs5Fr a (Or.inl ha)
  have hPH := prepHeadCopyOps_spec C hdLt hmD hs5R0 hs5R1 hs5RN
    (by rw [hs5_scr _ (by unfold scN; omega), hs4Fr _ (Or.inl (by unfold scN; omega)), hs3Fr _ (by unfold scN scND; omega) (by unfold scN scMD; omega) (by unfold scN scQStart; omega)]; exact hInv.scrN)
    (by rw [hs5_scr _ (by unfold scM; omega), hs4Fr _ (Or.inl (by unfold scM; omega)), hs3Fr _ (by unfold scM scND; omega) (by unfold scM scMD; omega) (by unfold scM scQStart; omega)]; exact hInv.scrM)
    (by rw [hs5_scr _ (by unfold scEmitBase; omega), hs4Fr _ (Or.inl (by unfold scEmitBase; omega)), hs3Fr _ (by unfold scEmitBase scND; omega) (by unfold scEmitBase scMD; omega) (by unfold scEmitBase scQStart; omega)]; exact hInv.scrEmitBase)
    (by rw [hs5_scr _ (by unfold scSb; omega), hs4Fr _ (Or.inl (by unfold scSb; omega)), hs3Fr _ (by unfold scSb scND; omega) (by unfold scSb scMD; omega) (by unfold scSb scQStart; omega)]; exact hInv.scrSb)
    (by rw [hs5_scr _ (by unfold scMD; omega), hs4Fr _ (Or.inl (by unfold scMD; omega))]; exact hs3MD)
    (by rw [hs5_scr _ (by unfold scQStart; omega), hs4Fr _ (Or.inl (by unfold scQStart; omega))]; exact hs3QS)
    (by rw [hs5_scr _ (by unfold scWorkBaseVM; omega), hs4Fr _ (Or.inl (by unfold scWorkBaseVM; omega)), hs3Fr _ (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega)]; exact hInv.scrWorkBaseVM)
  obtain ⟨s6, hSt6, hs6PC, hs6Sz0, hs6Img⟩ := steps_opsBlock C.input hPl.pPrepHead hPrepHeadB hCopyHeadLt hs5PC hPH.1
  have hs6Sz : s6.data.size = workCap := by rw [hs6Sz0, hs5Sz]
  have hs6Data : s6.data = s5.data := Array.ext_getElem? fun a => getElem?_eq_of_map_fin_val (by
    have := image_cell_eq s6 a; rw [hs6Img, hPH.2.2.2.2.2.2.2, image_cell_eq] at this; exact this.symm)
  obtain ⟨s7, hSt7, hs7PC, hs7Sz, hs7Keep, hs7Copy, hs7Fr⟩ :=
    steps_copyBlock C.input hPl.pCopyHead hCopyHeadB hPrepTailLt
      (srcBase := C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d)
      (dstBase := 70 * C.sb + 60 + mD) (len := mD)
      (by omega) (by omega) (Or.inl (by omega)) hs6PC
      (by change (image s6).reg 0 = _; rw [hs6Img]; exact hPH.2.1)
      (by change (image s6).reg 1 = _; rw [hs6Img]; exact hPH.2.2.1)
      (by change (image s6).reg 3 = _; rw [hs6Img]; exact hPH.2.2.2.2.1)
      (by change (image s6).reg 4 = _; rw [hs6Img, hPH.2.2.2.2.2.1]; omega)
      (by change (image s6).reg 5 = _; rw [hs6Img]; exact hPH.2.2.2.2.2.2.1)
  have hs7R0 : (reg s7 rZero).val = 0 := by rw [hs7Keep rZero (by decide) (by decide) (by decide)]; change (image s6).reg 0 = _; rw [hs6Img]; exact hPH.2.1
  have hs7R1 : (reg s7 rOne).val = 1 := by rw [hs7Keep rOne (by decide) (by decide) (by decide)]; change (image s6).reg 1 = _; rw [hs6Img]; exact hPH.2.2.1
  have hs7RN : (reg s7 rN).val = 64 * C.sb := by rw [hs7Keep rN (by decide) (by decide) (by decide)]; change (image s6).reg 2 = _; rw [hs6Img]; exact hPH.2.2.2.1
  have hs7_scr : ∀ a, a < 70 * C.sb + 60 + mD → s7.data[a]? = s5.data[a]? := fun a ha => by
    rw [hs7Fr a (Or.inl ha), hs6Data]
  have hPT := prepTailCopyOps_spec C hdLt hmD hs7R0 hs7R1 hs7RN
    (by rw [hs7_scr _ (by unfold scN; omega), hs5_scr _ (by unfold scN; omega), hs4Fr _ (Or.inl (by unfold scN; omega)), hs3Fr _ (by unfold scN scND; omega) (by unfold scN scMD; omega) (by unfold scN scQStart; omega)]; exact hInv.scrN)
    (by rw [hs7_scr _ (by unfold scM; omega), hs5_scr _ (by unfold scM; omega), hs4Fr _ (Or.inl (by unfold scM; omega)), hs3Fr _ (by unfold scM scND; omega) (by unfold scM scMD; omega) (by unfold scM scQStart; omega)]; exact hInv.scrM)
    (by rw [hs7_scr _ (by unfold scEmitBase; omega), hs5_scr _ (by unfold scEmitBase; omega), hs4Fr _ (Or.inl (by unfold scEmitBase; omega)), hs3Fr _ (by unfold scEmitBase scND; omega) (by unfold scEmitBase scMD; omega) (by unfold scEmitBase scQStart; omega)]; exact hInv.scrEmitBase)
    (by rw [hs7_scr _ (by unfold scSb; omega), hs5_scr _ (by unfold scSb; omega), hs4Fr _ (Or.inl (by unfold scSb; omega)), hs3Fr _ (by unfold scSb scND; omega) (by unfold scSb scMD; omega) (by unfold scSb scQStart; omega)]; exact hInv.scrSb)
    (by rw [hs7_scr _ (by unfold scMD; omega), hs5_scr _ (by unfold scMD; omega), hs4Fr _ (Or.inl (by unfold scMD; omega))]; exact hs3MD)
    (by rw [hs7_scr _ (by unfold scQStart; omega), hs5_scr _ (by unfold scQStart; omega), hs4Fr _ (Or.inl (by unfold scQStart; omega))]; exact hs3QS)
    (by rw [hs7_scr _ (by unfold scWorkBaseVM; omega), hs5_scr _ (by unfold scWorkBaseVM; omega), hs4Fr _ (Or.inl (by unfold scWorkBaseVM; omega)), hs3Fr _ (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega)]; exact hInv.scrWorkBaseVM)
  obtain ⟨s8, hSt8, hs8PC, hs8Sz0, hs8Img⟩ := steps_opsBlock C.input hPl.pPrepTail hPrepTailB hCopyTailLt hs7PC hPT.1
  have hs8Sz : s8.data.size = workCap := by rw [hs8Sz0, hs7Sz]
  have hs8Data : s8.data = s7.data := Array.ext_getElem? fun a => getElem?_eq_of_map_fin_val (by
    have := image_cell_eq s8 a; rw [hs8Img, hPT.2.2.2.2.2.2.2, image_cell_eq] at this; exact this.symm)
  obtain ⟨s9, hSt9, hs9PC, hs9Sz, hs9Keep, hs9Copy, hs9Fr⟩ :=
    steps_copyBlock C.input hPl.pCopyTail hCopyTailB hPrepRawSrcLt
      (srcBase := C.emitBase + 3 * C.n + 2 * C.g'.arcCount + 1 + qStartFn C.S d)
      (dstBase := 70 * C.sb + 60 + 2 * mD) (len := mD)
      (by omega) (by omega) (Or.inl (by omega)) hs8PC
      (by change (image s8).reg 0 = _; rw [hs8Img]; exact hPT.2.1)
      (by change (image s8).reg 1 = _; rw [hs8Img]; exact hPT.2.2.1)
      (by change (image s8).reg 3 = _; rw [hs8Img]; exact hPT.2.2.2.2.1)
      (by change (image s8).reg 4 = _; rw [hs8Img, hPT.2.2.2.2.2.1]; omega)
      (by change (image s8).reg 5 = _; rw [hs8Img]; exact hPT.2.2.2.2.2.2.1)
  have hs9R0 : (reg s9 rZero).val = 0 := by rw [hs9Keep rZero (by decide) (by decide) (by decide)]; change (image s8).reg 0 = _; rw [hs8Img]; exact hPT.2.1
  have hs9R1 : (reg s9 rOne).val = 1 := by rw [hs9Keep rOne (by decide) (by decide) (by decide)]; change (image s8).reg 1 = _; rw [hs8Img]; exact hPT.2.2.1
  have hs9RN : (reg s9 rN).val = 64 * C.sb := by rw [hs9Keep rN (by decide) (by decide) (by decide)]; change (image s8).reg 2 = _; rw [hs8Img]; exact hPT.2.2.2.1
  have hs9_below : ∀ a, a < 70 * C.sb + 60 → s9.data[a]? = s4.data[a]? := fun a ha => by
    rw [hs9Fr a (Or.inl (by omega)), hs8Data, hs7Fr a (Or.inl (by omega)), hs6Data, hs5Fr a (Or.inl ha)]
  have hMidBnd : kSetup + ((7 * mD + 3) + ((prepHeadCopyOps (bits := bits) hWide).length + 1) + (7 * mD + 3) +
      ((prepTailCopyOps (bits := bits) hWide).length + 1) + (7 * mD + 3)) ≤ 600 + 25 * mD := by
    have b0 := prepOps_len_le hWide; have b1 := setupPreOps_len_le hWide
    have b2 := prepHeadCopyOps_len_le hWide; have b3 := prepTailCopyOps_len_le hWide
    rw [hkSetupEq]; omega
  refine ⟨s3, s4, s9, _, hMidBnd,
    (by simpa only [Nat.add_assoc] using
      hStSetup.append ((((hSt5.append hSt6).append hSt7).append hSt8).append hSt9)),
    hs9PC, hs9Sz, hs3Sz, hs9R0, hs9R1, hs9RN, hs9_below, hs3Fr, hs3Pre, hs3MD, hs3QS, hs4Fr, hs4_regs, ?_,
    hSP_13, hSP_14, hSP_18, hSP_45, hSP_46, hSP_19, hSP_20, hSP_21, hSP_22, hSP_23,
    hSP_24, hSP_25, hSP_26, hSP_27, hSP_28, hSP_29, hSP_30, hSP_31, hSP_r0, hSP_r1, hSP_r2⟩
  intro j hj
  refine ⟨?_, ?_, ?_⟩
  · rw [hs9Fr _ (Or.inl (by omega)), hs8Data, hs7Fr _ (Or.inl (by omega)), hs6Data, hs5Copy j hj]
  · rw [hs9Fr _ (Or.inl (by omega)), hs8Data, hs7Copy j hj, hs6Data, hs5Fr _ (Or.inl (by omega))]
  · rw [hs9Copy j hj, hs8Data, hs7Fr _ (Or.inl (by omega)), hs6Data, hs5Fr _ (Or.inl (by omega))]

private theorem step_large_preVM_copies {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d steps retCur : Nat} (hInv : OwnerInv C s d steps retCur)
    (hdLt : d < C.Q) (hLarge : 3 ≤ (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount) :
    let dFin : Fin C.Q := ⟨d, hdLt⟩
    let H := C.S.ramQuotient dFin
    let nD := H.vertexCount
    let mD := H.arcCount
    ∃ (s14 : State (layout16 bits inputCap workCap hi hw)) (kPre : Nat),
      kPre ≤ 800 + 40 * mD ∧
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input kPre s s14 ∧
      s14.pc = offVMPre bits C.hWide ∧
      s14.data.size = workCap ∧
      (reg s14 rZero).val = 0 ∧
      (reg s14 rOne).val = 1 ∧
      (reg s14 rN).val = 64 * C.sb ∧
      (image s14).reg 10 = 65 * C.sb ∧
      (image s14).reg 11 = 67 * C.sb ∧
      (image s14).reg 12 = 66 * C.sb + 100 ∧
      (∀ a, a < 66 * C.sb + 100 →
        a ≠ 64 * C.sb + scND → a ≠ 64 * C.sb + scMD → a ≠ 64 * C.sb + scQStart →
        s14.data[a]? = s.data[a]?) ∧
      (∀ k < 17, (s14.data[66 * C.sb + 100 + k]?).map Fin.val = some 0) ∧
      (s14.data[69 * C.sb + 60]?).map Fin.val = some nD ∧
      (s14.data[69 * C.sb + 61]?).map Fin.val = some mD ∧
      (s14.data[69 * C.sb + 62]?).map Fin.val = some H.root.val ∧
      (∀ j < mD,
        (s14.data[70 * C.sb + 60 + j]?).map Fin.val =
          (C.s0.data[C.emitBase + 3 * C.n + 1 + qStartFn C.S d + j]?).map Fin.val ∧
        (s14.data[70 * C.sb + 60 + mD + j]?).map Fin.val =
          (C.s0.data[C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d + j]?).map Fin.val ∧
        (s14.data[70 * C.sb + 60 + 2 * mD + j]?).map Fin.val =
          (C.s0.data[C.emitBase + 3 * C.n + 2 * C.g'.arcCount + 1 + qStartFn C.S d + j]?).map Fin.val ∧
        (s14.data[69 * C.sb + 63 + j]?).map Fin.val =
          (C.s0.data[C.emitBase + 3 * C.n + 1 + qStartFn C.S d + j]?).map Fin.val ∧
        (s14.data[69 * C.sb + 63 + mD + j]?).map Fin.val =
          (C.s0.data[C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d + j]?).map Fin.val) ∧
      (s14.data[67 * C.sb + 13]?).map Fin.val = some (60 * C.sb) ∧
      (s14.data[67 * C.sb + 14]?).map Fin.val = some (56 * C.sb) ∧
      (s14.data[67 * C.sb + 18]?).map Fin.val = some (2 * C.sb + 60) ∧
      (s14.data[67 * C.sb + 45]?).map Fin.val = some (2 * C.sb + 60) ∧
      (s14.data[67 * C.sb + 46]?).map Fin.val = some (4 * C.sb) ∧
      (s14.data[67 * C.sb + 19]?).map Fin.val = some (4 * C.sb) ∧
      (s14.data[67 * C.sb + 20]?).map Fin.val = some (3 * C.sb + 60) ∧
      (s14.data[67 * C.sb + 21]?).map Fin.val = some (3 * C.sb + 60 + mD) ∧
      (s14.data[67 * C.sb + 22]?).map Fin.val = some (3 * C.sb + 60 + 2 * mD) ∧
      (s14.data[67 * C.sb + 23]?).map Fin.val = some nD ∧
      (s14.data[67 * C.sb + 24]?).map Fin.val = some mD ∧
      (s14.data[67 * C.sb + 25]?).map Fin.val = some (4 * C.sb + (25 * nD + 7 * mD + 13)) ∧
      (s14.data[67 * C.sb + 26]?).map Fin.val = some (4 * C.sb + (32 * nD + 7 * mD + 17)) ∧
      (s14.data[67 * C.sb + 27]?).map Fin.val = some C.n ∧
      (s14.data[67 * C.sb + 28]?).map Fin.val = some d ∧
      (s14.data[67 * C.sb + 29]?).map Fin.val = some 58 ∧
      (s14.data[67 * C.sb + 30]?).map Fin.val = some (32 * nD + 7 * mD + 17) ∧
      (s14.data[67 * C.sb + 31]?).map Fin.val = some 0 := by
  intro dFin H nD mD
  have hWide := C.hWide; have hW5k := C.hW5k; have h24 := C.h24
  have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hEmitEnd := C.hEmitEnd
  have hDirLe := C.dirRel_le
  have hnD : nD ≤ C.n := dense_vertexCount_le C dFin
  have hmD : mD ≤ C.g'.arcCount := by
    have hM : (C.S.ramQuotient ⟨d, hdLt⟩).arcCount = (C.S.emittedArcs ⟨d, hdLt⟩).length :=
      ramQuotient_arcCount_eq C.S ⟨d, hdLt⟩
    have hQ : qStartFn C.S (d + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (d + 1)
    have hS := RamQuotientEmitter.qStartFn_succ C.S hdLt
    dsimp only [mD, H, dFin]
    omega
  have hQSLe : qStartFn C.S (d + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (d + 1)
  have hQSucc : qStartFn C.S d + mD = qStartFn C.S (d + 1) := by
    have hM : (C.S.ramQuotient ⟨d, hdLt⟩).arcCount = (C.S.emittedArcs ⟨d, hdLt⟩).length :=
      ramQuotient_arcCount_eq C.S ⟨d, hdLt⟩
    dsimp only [mD, H, dFin]
    rw [RamQuotientEmitter.qStartFn_succ C.S hdLt, ← hM]
  have hArcLe := C.hArcLe
  let code := realOwnerCode (hi := hi) hw hWide hW5k
  have hCodeSz : code.size = offHalt bits hWide + 1 := hPl.code_size
  have hOc := off_le_chain hWide
  obtain ⟨s3, s4, s9, kMid, hkMidBnd, hStMid, hs9PC, hs9Sz, hs3Sz, hs9R0, hs9R1, hs9RN,
      hs9_below, hs3Fr, hs3Pre, hs3MD, hs3QS, hs4Fr, hs4_regs, hs9_tri,
      hSP_13, hSP_14, hSP_18, hSP_45, hSP_46, hSP_19, hSP_20, hSP_21, hSP_22, hSP_23,
      hSP_24, hSP_25, hSP_26, hSP_27, hSP_28, hSP_29, hSP_30, hSP_31,
      hSP_r0, hSP_r1, hSP_r2⟩ := step_large_preVM_copies1 C hPl hInv hdLt hLarge
  have hPrepRawSrcLt : offPrepRawSrc bits hWide < code.size := by rw [hCodeSz]; omega
  have hCopyRawSrcLt : offCopyRawSrc bits hWide < code.size := by rw [hCodeSz]; omega
  have hPrepRawSrcB : offPrepRawSrc bits hWide + ((prepRawSrcOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offCopyRawSrc at hCopyRawSrcLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hCopyRawSrcLt
  have hCopyRawSrcB : offCopyRawSrc bits hWide + 9 ≤ code.size := by rw [hCodeSz]; omega
  have hPrepRawHeadLt : offPrepRawHead bits hWide < code.size := by rw [hCodeSz]; omega
  have hCopyRawHeadLt : offCopyRawHead bits hWide < code.size := by rw [hCodeSz]; omega
  have hPrepRawHeadB : offPrepRawHead bits hWide + ((prepRawHeadOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offCopyRawHead at hCopyRawHeadLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hCopyRawHeadLt
  have hCopyRawHeadB : offCopyRawHead bits hWide + 9 ≤ code.size := by rw [hCodeSz]; omega
  have hFinPreLt : offFinPre bits hWide < code.size := by rw [hCodeSz]; omega
  have hVMPreLt : offVMPre bits hWide < code.size := by rw [hCodeSz]; omega
  have hFinPreB : offFinPre bits hWide + ((finishPreSetupOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offVMPre at hVMPreLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hVMPreLt
  have hnEqDef : C.n = C.g.vertexCount := rfl
  have hmEqDef : C.m = C.g.arcCount := rfl
  have hQLeM : qStartFn C.S d + mD ≤ C.g'.arcCount := by rw [hQSucc]; exact hQSLe
  have hArcBnd1 : C.emitBase + 3 * C.n + 1 + qStartFn C.S d + mD ≤ C.sb := by rw [hnEqDef]; omega
  have hArcBnd2 : C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d + mD ≤ C.sb := by rw [hnEqDef]; omega
  have hSbLeWork : 71 * C.sb ≤ workCap := by omega
  have hmDLeSb : 3 * mD ≤ C.sb := by rw [hnEqDef, hmEqDef] at hSbGe; omega
  have hs9_scr : ∀ a, a < 70 * C.sb + 60 → s9.data[a]? = s4.data[a]? := hs9_below
  -- 3.4 prepRawSrc -> copyRawSrc
  have hPRS := prepRawSrcOps_spec C hdLt hmD hs9R0 hs9R1 hs9RN
    (by rw [hs9_scr _ (by unfold scN; omega), hs4Fr _ (Or.inl (by unfold scN; omega)), hs3Fr _ (by unfold scN scND; omega) (by unfold scN scMD; omega) (by unfold scN scQStart; omega)]; exact hInv.scrN)
    (by rw [hs9_scr _ (by unfold scEmitBase; omega), hs4Fr _ (Or.inl (by unfold scEmitBase; omega)), hs3Fr _ (by unfold scEmitBase scND; omega) (by unfold scEmitBase scMD; omega) (by unfold scEmitBase scQStart; omega)]; exact hInv.scrEmitBase)
    (by rw [hs9_scr _ (by unfold scSb; omega), hs4Fr _ (Or.inl (by unfold scSb; omega)), hs3Fr _ (by unfold scSb scND; omega) (by unfold scSb scMD; omega) (by unfold scSb scQStart; omega)]; exact hInv.scrSb)
    (by rw [hs9_scr _ (by unfold scMD; omega), hs4Fr _ (Or.inl (by unfold scMD; omega))]; exact hs3MD)
    (by rw [hs9_scr _ (by unfold scQStart; omega), hs4Fr _ (by unfold scQStart; omega)]; exact hs3QS)
    (by rw [hs9_scr _ (by unfold scWorkBaseVM; omega), hs4Fr _ (Or.inl (by unfold scWorkBaseVM; omega)), hs3Fr _ (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega)]; exact hInv.scrWorkBaseVM)
  obtain ⟨s10, hSt10, hs10PC, hs10Sz0, hs10Img⟩ := steps_opsBlock C.input hPl.pPrepRawSrc hPrepRawSrcB hCopyRawSrcLt hs9PC hPRS.1
  have hs10Sz : s10.data.size = workCap := by rw [hs10Sz0, hs9Sz]
  have hs10Data : s10.data = s9.data := Array.ext_getElem? fun a => getElem?_eq_of_map_fin_val (by
    have := image_cell_eq s10 a; rw [hs10Img, hPRS.2.2.2.2.2.2.2, image_cell_eq] at this; exact this.symm)
  obtain ⟨s11, hSt11, hs11PC, hs11Sz, hs11Keep, hs11Copy, hs11Fr⟩ :=
    steps_copyBlock C.input hPl.pCopyRawSrc hCopyRawSrcB hPrepRawHeadLt
      (srcBase := C.emitBase + 3 * C.n + 1 + qStartFn C.S d)
      (dstBase := 69 * C.sb + 63) (len := mD)
      (by omega) (by omega) (Or.inl (by omega)) hs10PC
      (by change (image s10).reg 0 = _; rw [hs10Img]; exact hPRS.2.1)
      (by change (image s10).reg 1 = _; rw [hs10Img]; exact hPRS.2.2.1)
      (by change (image s10).reg 3 = _; rw [hs10Img]; exact hPRS.2.2.2.2.1)
      (by change (image s10).reg 4 = _; rw [hs10Img, hPRS.2.2.2.2.2.1]; omega)
      (by change (image s10).reg 5 = _; rw [hs10Img]; exact hPRS.2.2.2.2.2.2.1)
  have hs11R0 : (reg s11 rZero).val = 0 := by rw [hs11Keep rZero (by decide) (by decide) (by decide)]; change (image s10).reg 0 = _; rw [hs10Img]; exact hPRS.2.1
  have hs11R1 : (reg s11 rOne).val = 1 := by rw [hs11Keep rOne (by decide) (by decide) (by decide)]; change (image s10).reg 1 = _; rw [hs10Img]; exact hPRS.2.2.1
  have hs11RN : (reg s11 rN).val = 64 * C.sb := by rw [hs11Keep rN (by decide) (by decide) (by decide)]; change (image s10).reg 2 = _; rw [hs10Img]; exact hPRS.2.2.2.1
  have hs11_pre : ∀ a, a < 69 * C.sb + 63 → s11.data[a]? = s9.data[a]? := fun a ha => by
    rw [hs11Fr a (Or.inl ha), hs10Data]
  have hs11_post : ∀ a, 69 * C.sb + 63 + mD ≤ a → s11.data[a]? = s9.data[a]? := fun a ha => by
    rw [hs11Fr a (Or.inr ha), hs10Data]
  -- 3.5 prepRawHead -> copyRawHead -> finishPreSetup
  have hPRH := prepRawHeadOps_spec C hdLt hmD hs11R0 hs11R1 hs11RN
    (by rw [hs11_pre _ (by unfold scN; omega), hs9_scr _ (by unfold scN; omega), hs4Fr _ (Or.inl (by unfold scN; omega)), hs3Fr _ (by unfold scN scND; omega) (by unfold scN scMD; omega) (by unfold scN scQStart; omega)]; exact hInv.scrN)
    (by rw [hs11_pre _ (by unfold scM; omega), hs9_scr _ (by unfold scM; omega), hs4Fr _ (Or.inl (by unfold scM; omega)), hs3Fr _ (by unfold scM scND; omega) (by unfold scM scMD; omega) (by unfold scM scQStart; omega)]; exact hInv.scrM)
    (by rw [hs11_pre _ (by unfold scEmitBase; omega), hs9_scr _ (by unfold scEmitBase; omega), hs4Fr _ (Or.inl (by unfold scEmitBase; omega)), hs3Fr _ (by unfold scEmitBase scND; omega) (by unfold scEmitBase scMD; omega) (by unfold scEmitBase scQStart; omega)]; exact hInv.scrEmitBase)
    (by rw [hs11_pre _ (by unfold scSb; omega), hs9_scr _ (by unfold scSb; omega), hs4Fr _ (Or.inl (by unfold scSb; omega)), hs3Fr _ (by unfold scSb scND; omega) (by unfold scSb scMD; omega) (by unfold scSb scQStart; omega)]; exact hInv.scrSb)
    (by rw [hs11_pre _ (by unfold scMD; omega), hs9_scr _ (by unfold scMD; omega), hs4Fr _ (Or.inl (by unfold scMD; omega))]; exact hs3MD)
    (by rw [hs11_pre _ (by unfold scQStart; omega), hs9_scr _ (by unfold scQStart; omega), hs4Fr _ (Or.inl (by unfold scQStart; omega))]; exact hs3QS)
    (by rw [hs11_pre _ (by unfold scWorkBaseVM; omega), hs9_scr _ (by unfold scWorkBaseVM; omega), hs4Fr _ (Or.inl (by unfold scWorkBaseVM; omega)), hs3Fr _ (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega)]; exact hInv.scrWorkBaseVM)
  obtain ⟨s12, hSt12, hs12PC, hs12Sz0, hs12Img⟩ := steps_opsBlock C.input hPl.pPrepRawHead hPrepRawHeadB hCopyRawHeadLt hs11PC hPRH.1
  have hs12Sz : s12.data.size = workCap := by rw [hs12Sz0, hs11Sz]
  have hs12Data : s12.data = s11.data := Array.ext_getElem? fun a => getElem?_eq_of_map_fin_val (by
    have := image_cell_eq s12 a; rw [hs12Img, hPRH.2.2.2.2.2.2.2, image_cell_eq] at this; exact this.symm)
  obtain ⟨s13, hSt13, hs13PC, hs13Sz, hs13Keep, hs13Copy, hs13Fr⟩ :=
    steps_copyBlock C.input hPl.pCopyRawHead hCopyRawHeadB hFinPreLt
      (srcBase := C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d)
      (dstBase := 69 * C.sb + 63 + mD) (len := mD)
      (by omega) (by omega) (Or.inl (by omega)) hs12PC
      (by change (image s12).reg 0 = _; rw [hs12Img]; exact hPRH.2.1)
      (by change (image s12).reg 1 = _; rw [hs12Img]; exact hPRH.2.2.1)
      (by change (image s12).reg 3 = _; rw [hs12Img]; exact hPRH.2.2.2.2.1)
      (by change (image s12).reg 4 = _; rw [hs12Img, hPRH.2.2.2.2.2.1]; omega)
      (by change (image s12).reg 5 = _; rw [hs12Img]; exact hPRH.2.2.2.2.2.2.1)
  have hs13R0 : (reg s13 rZero).val = 0 := by rw [hs13Keep rZero (by decide) (by decide) (by decide)]; change (image s12).reg 0 = _; rw [hs12Img]; exact hPRH.2.1
  have hs13R1 : (reg s13 rOne).val = 1 := by rw [hs13Keep rOne (by decide) (by decide) (by decide)]; change (image s12).reg 1 = _; rw [hs12Img]; exact hPRH.2.2.1
  have hs13RN : (reg s13 rN).val = 64 * C.sb := by rw [hs13Keep rN (by decide) (by decide) (by decide)]; change (image s12).reg 2 = _; rw [hs12Img]; exact hPRH.2.2.2.1
  have hs13_pre : ∀ a, a < 69 * C.sb + 63 + mD → s13.data[a]? = s11.data[a]? := fun a ha => by
    rw [hs13Fr a (Or.inl ha), hs12Data]
  have hs13_post : ∀ a, 69 * C.sb + 63 + 2 * mD ≤ a → s13.data[a]? = s11.data[a]? := fun a ha => by
    rw [hs13Fr a (Or.inr (by omega)), hs12Data]
  -- finishPreSetupOps
  have hFP := finishPreSetupOps_spec C hs13R0 hs13R1 hs13RN
    (by rw [hs13_pre _ (by unfold scInBaseVM; omega), hs11_pre _ (by unfold scInBaseVM; omega), hs9_scr _ (by unfold scInBaseVM; omega), hs4Fr _ (Or.inl (by unfold scInBaseVM; omega)), hs3Fr _ (by unfold scInBaseVM scND; omega) (by unfold scInBaseVM scMD; omega) (by unfold scInBaseVM scQStart; omega)]; exact hInv.scrInBaseVM)
    (by rw [hs13_pre _ (by unfold scWorkBaseVM; omega), hs11_pre _ (by unfold scWorkBaseVM; omega), hs9_scr _ (by unfold scWorkBaseVM; omega), hs4Fr _ (Or.inl (by unfold scWorkBaseVM; omega)), hs3Fr _ (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega)]; exact hInv.scrWorkBaseVM)
    (by rw [hs13_pre _ (by unfold scRegBaseVM; omega), hs11_pre _ (by unfold scRegBaseVM; omega), hs9_scr _ (by unfold scRegBaseVM; omega), hs4Fr _ (Or.inl (by unfold scRegBaseVM; omega)), hs3Fr _ (by unfold scRegBaseVM scND; omega) (by unfold scRegBaseVM scMD; omega) (by unfold scRegBaseVM scQStart; omega)]; exact hInv.scrRegBaseVM)
  obtain ⟨s14, hSt14, hs14PC, hs14Sz0, hs14Img⟩ := steps_opsBlock C.input hPl.pFinPre hFinPreB hVMPreLt hs13PC hFP.1
  have hs14Sz : s14.data.size = workCap := by rw [hs14Sz0, hs13Sz]
  have hs14Data : s14.data = s13.data := Array.ext_getElem? fun a => getElem?_eq_of_map_fin_val (by
    have := image_cell_eq s14 a; rw [hs14Img, hFP.2.2.2.2.2.2.2, image_cell_eq] at this; exact this.symm)
  -- Facts on s14.data preserved from s4 and earlier
  have hs14_low : ∀ a, a < 66 * C.sb + 100 → s14.data[a]? = s3.data[a]? := fun a ha => by
    rw [hs14Data, hs13_pre a (by omega), hs11_pre a (by omega), hs9_scr a (by omega), hs4Fr a (Or.inl ha)]
  have hs14_regs : ∀ k < 17, (s14.data[66 * C.sb + 100 + k]?).map Fin.val = some 0 := fun k hk => by
    rw [hs14Data, hs13_pre _ (by omega), hs11_pre _ (by omega), hs9_scr _ (by omega)]
    exact hs4_regs k hk
  have hs14_ctrl : ∀ a, 67 * C.sb ≤ a → a < 69 * C.sb + 63 → s14.data[a]? = s4.data[a]? := fun a ha1 ha2 => by
    rw [hs14Data, hs13_pre a (by omega), hs11_pre a ha2, hs9_scr a (by omega)]
  have hSbPast : 69 * C.sb + 63 + 2 * mD ≤ 70 * C.sb := by
    have hm2 : 2 * mD ≤ 2 * C.m := Nat.mul_le_mul_left 2 (Nat.le_trans hmD hArcLe)
    have h63a : 63 + 2 * mD ≤ 1400 * C.m + 1500 :=
      Nat.add_comm 1500 (1400 * C.m) ▸ Nat.add_le_add (by decide : 63 ≤ 1500)
        (Nat.le_trans hm2 (Nat.mul_le_mul_right C.m (by decide : 2 ≤ 1400)))
    have h63b : 1400 * C.m + 1500 ≤ 1500 * (C.n + C.m + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right C.m (by decide : 1400 ≤ 1500)) (Nat.le_add_left _ _)) (Nat.le_refl _)
    rw [show 70 * C.sb = 69 * C.sb + C.sb from Nat.succ_mul 69 C.sb, Nat.add_assoc]
    exact Nat.add_le_add_left (hSbGe ▸ Nat.le_trans h63a h63b) _
  have hRawPast : 69 * C.sb + 63 + mD ≤ 70 * C.sb :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right mD mD) (Nat.le_of_eq (Nat.two_mul mD).symm)) _) hSbPast
  have hs14_src : ∀ j < mD, (s14.data[70 * C.sb + 60 + j]?).map Fin.val =
      ((s4.data[C.emitBase + 3 * C.n + 1 + qStartFn C.S d + j]?).map Fin.val) := fun j hj => by
    have h13 : 69 * C.sb + 63 + 2 * mD ≤ 70 * C.sb + 60 + j :=
      Nat.le_trans hSbPast (Nat.le_trans (Nat.le_add_right _ 60) (Nat.le_add_right _ j))
    have h11 : 69 * C.sb + 63 + mD ≤ 70 * C.sb + 60 + j :=
      Nat.le_trans hRawPast (Nat.le_trans (Nat.le_add_right _ 60) (Nat.le_add_right _ j))
    rw [hs14Data, hs13_post _ h13, hs11_post _ h11]
    exact (hs9_tri j hj).1
  have hs14_head : ∀ j < mD, (s14.data[70 * C.sb + 60 + mD + j]?).map Fin.val =
      ((s4.data[C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d + j]?).map Fin.val) := fun j hj => by
    have h13 : 69 * C.sb + 63 + 2 * mD ≤ 70 * C.sb + 60 + mD + j :=
      Nat.le_trans hSbPast (Nat.le_trans (Nat.le_add_right _ 60) (Nat.le_trans (Nat.le_add_right _ mD) (Nat.le_add_right _ j)))
    have h11 : 69 * C.sb + 63 + mD ≤ 70 * C.sb + 60 + mD + j :=
      Nat.le_trans hRawPast (Nat.le_trans (Nat.le_add_right _ 60) (Nat.le_trans (Nat.le_add_right _ mD) (Nat.le_add_right _ j)))
    rw [hs14Data, hs13_post _ h13, hs11_post _ h11]
    exact (hs9_tri j hj).2.1
  have hs14_tail : ∀ j < mD, (s14.data[70 * C.sb + 60 + 2 * mD + j]?).map Fin.val =
      ((s4.data[C.emitBase + 3 * C.n + 2 * C.g'.arcCount + 1 + qStartFn C.S d + j]?).map Fin.val) := fun j hj => by
    have h13 : 69 * C.sb + 63 + 2 * mD ≤ 70 * C.sb + 60 + 2 * mD + j :=
      Nat.le_trans hSbPast (Nat.le_trans (Nat.le_add_right _ 60) (Nat.le_trans (Nat.le_add_right _ (2 * mD)) (Nat.le_add_right _ j)))
    have h11 : 69 * C.sb + 63 + mD ≤ 70 * C.sb + 60 + 2 * mD + j :=
      Nat.le_trans hRawPast (Nat.le_trans (Nat.le_add_right _ 60) (Nat.le_trans (Nat.le_add_right _ (2 * mD)) (Nat.le_add_right _ j)))
    rw [hs14Data, hs13_post _ h13, hs11_post _ h11]
    exact (hs9_tri j hj).2.2
  have hs14_rawSrc : ∀ j < mD, (s14.data[69 * C.sb + 63 + j]?).map Fin.val =
      ((s4.data[C.emitBase + 3 * C.n + 1 + qStartFn C.S d + j]?).map Fin.val) := fun j hj => by
    rw [hs14Data, hs13_pre _ (Nat.add_lt_add_left hj _), hs11Copy j hj, hs10Data, hs9_scr _ (by omega)]
  have hs14_rawHead : ∀ j < mD, (s14.data[69 * C.sb + 63 + mD + j]?).map Fin.val =
      ((s4.data[C.emitBase + 3 * C.n + C.g'.arcCount + 1 + qStartFn C.S d + j]?).map Fin.val) := fun j hj => by
    rw [hs14Data, hs13Copy j hj, hs12Data, hs11Fr _ (Or.inl (by omega)), hs10Data, hs9_scr _ (by omega)]
  have hEmit3 : ∀ a, C.emitBase ≤ a → a < C.sb + C.dirRel → s4.data[a]? = C.s0.data[a]? := fun a _ ha => by
    rw [hs4Fr a (Or.inl (by omega))]; exact hs3Pre a ha
  have hCopiesSteps := hStMid.append ((((hSt10.append hSt11).append hSt12).append hSt13).append hSt14)
  have hCopiesBnd : kMid + (((prepRawSrcOps (bits := bits) hWide).length + 1) + (7 * mD + 3) +
      ((prepRawHeadOps (bits := bits) hWide).length + 1) + (7 * mD + 3) +
      ((finishPreSetupOps (bits := bits) hWide).length + 1)) ≤ 800 + 40 * mD := by
    have b4 := prepRawSrcOps_len_le hWide; have b5 := prepRawHeadOps_len_le hWide
    have b6 := finishPreSetupOps_len_le hWide
    change kMid ≤ 600+25*mD at hkMidBnd
    omega
  refine ⟨s14, _, hCopiesBnd, hCopiesSteps, hs14PC, hs14Sz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs14_regs, ?_, ?_, ?_, ?_, ?_⟩
  · change (image s14).reg 0 = 0; rw [hs14Img]; exact hFP.2.1
  · change (image s14).reg 1 = 1; rw [hs14Img]; exact hFP.2.2.1
  · change (image s14).reg 2 = 64 * C.sb; rw [hs14Img]; exact hFP.2.2.2.1
  · rw [hs14Img]; exact hFP.2.2.2.2.1
  · rw [hs14Img]; exact hFP.2.2.2.2.2.1
  · rw [hs14Img]; exact hFP.2.2.2.2.2.2.1
  · intro a ha h1 h2 h3
    rw [hs14_low a ha, hs3Fr a h1 h2 h3]
  · rw [hs14_ctrl _ (by omega) (by omega), show (69 * C.sb + 60 : Nat) = 67 * C.sb + 2 * C.sb + 60 by omega]; exact hSP_r0
  · rw [hs14_ctrl _ (by omega) (by omega), show (69 * C.sb + 60 + 1 : Nat) = 67 * C.sb + 2 * C.sb + 61 by omega]; exact hSP_r1
  · rw [hs14_ctrl _ (by omega) (by omega), show (69 * C.sb + 60 + 2 : Nat) = 67 * C.sb + 2 * C.sb + 62 by omega]; exact hSP_r2
  · intro j hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (hs14_src j hj).trans (by rw [hEmit3 _ (by omega) (by omega)])
    · exact (hs14_head j hj).trans (by rw [hEmit3 _ (by omega) (by omega)])
    · exact (hs14_tail j hj).trans (by rw [hEmit3 _ (by omega) (by omega)])
    · exact (hs14_rawSrc j hj).trans (by rw [hEmit3 _ (by omega) (by omega)])
    · exact (hs14_rawHead j hj).trans (by rw [hEmit3 _ (by omega) (by omega)])
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hs14_ctrl _ (by omega) (by omega)]
    · exact hSP_13
    · exact hSP_14
    · exact hSP_18
    · exact hSP_45
    · exact hSP_46
    · exact hSP_19
    · exact hSP_20
    · exact hSP_21
    · exact hSP_22
    · exact hSP_23
    · exact hSP_24
    · exact hSP_25
    · exact hSP_26
    · exact hSP_27
    · exact hSP_28
    · exact hSP_29
    · exact hSP_30
    · exact hSP_31

set_option maxHeartbeats 3000000 in
private theorem step_large_preVM {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d steps retCur : Nat} (hInv : OwnerInv C s d steps retCur)
    (hdLt : d < C.Q) (hLarge : 3 ≤ (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount) :
    let dFin : Fin C.Q := ⟨d, hdLt⟩
    let H := C.S.ramQuotient dFin
    let nD := H.vertexCount
    let mD := H.arcCount
    let flat : H.IsFlat := C.hFlat dFin
    let caps := v_caps_lt (Nat.le_of_lt C.hWCLt) C.hWide C.hW5k
    let lIn := caps.2.2.1
    let lWork := caps.2.2.2.1
    ∃ (tPre : State (layout16 bits inputCap workCap hi hw)) (workPre : Nat)
      (rawInput : Input (RamWeightedSlices.outerLayout bits (vOwnerIn workCap) (vOwnerCap workCap) lIn lWork))
      (rank : ForestHead.Vertex H → Nat) (F : JumpForest) (origin data8 : Array (Word bits))
      (sweep : RamForestProgram.RawBuild.CompletedSweep H rank F origin)
      (hRankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v)
      (CS : ExitActualContract.ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank sweep.large
        sweep.reader (denseRank C.S) hRankArc flat bits C.g'.vertexCount)
      (banks : RamOwnerExitProducer.Banks sweep CS data8
        (RamOwnerExitEntry.tableAt (RamForestProgram.RawBuild.rawWorkCap nD mD)
          (RetainedProperLoss.packWordColumns sweep.reader
            (by have := dense_vertexCount_le C dFin; have := C.sb_ge; have := C.workCap_mul; have := C.hWCLt; dsimp only [H, nD, OwnerLoopCtx.n, OwnerLoopCtx.m] at *; omega : 1 + 18 * nD < 2 ^ bits)).wordCount mD +
          16 + workCap / 64)),
      let w := RetainedProperLoss.packWordColumns sweep.reader
        (by have := dense_vertexCount_le C dFin; have := C.sb_ge; have := C.workCap_mul; have := C.hWCLt; dsimp only [H, nD, OwnerLoopCtx.n, OwnerLoopCtx.m] at *; omega : 1 + 18 * nD < 2 ^ bits)
      let N := sweep.reader.out.tables.next
      let D := ((w.dictionary[0]?).map Fin.val).getD 0
      let offset0 := RamOwnerExitEntry.tableAt (RamForestProgram.RawBuild.rawWorkCap nD mD) w.wordCount mD + 16 + workCap / 64
      let mFloor := offset0 + 19 * N + 6 * nD
      workPre ≤ 800 + 40 * mD + 1000010 * ((nD + mD + 1) * OracleContract.L nD) ∧
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input workPre s tPre ∧
      tPre.pc = offSetupLookup bits C.hWide ∧
      tPre.data.size = workCap ∧
      (reg tPre rZero).val = 0 ∧
      (reg tPre rOne).val = 1 ∧
      (reg tPre rN).val = 64 * C.sb ∧
      (∀ addr < 64 * C.sb, tPre.data[addr]? = s.data[addr]?) ∧
      (∀ addr, 64 * C.sb ≤ addr → addr < 64 * C.sb + 21 →
        addr ≠ 64 * C.sb + scND → addr ≠ 64 * C.sb + scMD → addr ≠ 64 * C.sb + scQStart →
        tPre.data[addr]? = s.data[addr]?) ∧
      RamForestProgram.RawBuild.RawQuotientInput (RamQuotientSources.smallInput rawInput) H ∧
      (∀ j < vOwnerIn workCap, tPre.data[69 * C.sb + 60 + j]? = rawInput.words[j]?) ∧
      data8.size = 56 * C.sb ∧
      (∀ j < 56 * C.sb, tPre.data[71 * C.sb + j]? = data8[j]?) ∧
      N ≤ nD + 1 ∧ 2 * D ≤ mD ∧
      RamForestProgram.RawBuild.labelsBase nD mD + nD ≤ offset0 ∧
      offset0 + 19 * N + 6 * nD ≤ mFloor ∧
      mFloor + RamQuotientArena.extraWords CS.built.bundle.F.size + 16 +
        payloadSize H CS.built.bundle.F.size ≤ 56 * C.sb ∧
      RamOwnerCallEntry.MetadataAt tPre.data (67 * C.sb + 47)
        ⟨nD, mD, CS.built.bundle.F.size, mFloor, banks.bases.start, banks.records.base.val, max N C.g'.vertexCount⟩ := by
  intro dFin H nD mD flat caps lIn lWork
  have hWide := C.hWide; have hW5k := C.hW5k; have h24 := C.h24
  have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hSbEq : vSb workCap = C.sb := C.sb_eq_vSb.symm
  have hEmitEnd := C.hEmitEnd
  have hDirLe := C.dirRel_le
  have hnD : nD ≤ C.n := dense_vertexCount_le C dFin
  have hmD : mD ≤ C.g'.arcCount := by
    have hM : (C.S.ramQuotient ⟨d, hdLt⟩).arcCount = (C.S.emittedArcs ⟨d, hdLt⟩).length :=
      ramQuotient_arcCount_eq C.S ⟨d, hdLt⟩
    have hQ : qStartFn C.S (d + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (d + 1)
    have hS := RamQuotientEmitter.qStartFn_succ C.S hdLt
    dsimp only [mD, H, dFin]
    omega
  have hQSLe : qStartFn C.S (d + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (d + 1)
  have hQSucc : qStartFn C.S d + mD = qStartFn C.S (d + 1) := by
    have hM : (C.S.ramQuotient ⟨d, hdLt⟩).arcCount = (C.S.emittedArcs ⟨d, hdLt⟩).length :=
      ramQuotient_arcCount_eq C.S ⟨d, hdLt⟩
    dsimp only [mD, H, dFin]
    rw [RamQuotientEmitter.qStartFn_succ C.S hdLt, ← hM]
  have hArcLe := C.hArcLe
  let code := realOwnerCode (hi := hi) hw hWide hW5k
  have hCodeSz : code.size = offHalt bits hWide + 1 := hPl.code_size
  have hOc := off_le_chain hWide
  have hSetupLookupLt : offSetupLookup bits hWide < code.size := by rw [hCodeSz]; omega
  obtain ⟨s14, kPre, hkPreBnd, hStepsAll, hs14PC, hs14Sz, hs14R0, hs14R1, hs14RN, hs14R10, hs14R11, hs14R12,
      hs14_low, hs14_regs, hs14_r0, hs14_r1, hs14_r2, hs14_arcs,
      hSP_13, hSP_14, hSP_18, hSP_45, hSP_46, hSP_19, hSP_20, hSP_21, hSP_22, hSP_23,
      hSP_24, hSP_25, hSP_26, hSP_27, hSP_28, hSP_29, hSP_30, hSP_31⟩ :=
    step_large_preVM_copies C hPl hInv hdLt hLarge
  -- Step 4: Construct preInput, sSub0, rawInput, and call run_pre_retain
  have hPreInFit : 65 * C.sb + vOuterIn workCap ≤ workCap := by
    dsimp only [vOuterIn]; omega
  have hSubWorkFit : 67 * C.sb + vOuterCap workCap ≤ workCap := by
    dsimp only [vOuterCap]; rw [hSbEq]; omega
  have hRawInFit : 69 * C.sb + 60 + vOwnerIn workCap ≤ workCap := by
    dsimp only [vOwnerIn]; omega
  let flat : H.IsFlat := C.hFlat dFin
  let caps := v_caps_lt (Nat.le_of_lt C.hWCLt) hWide hW5k
  let oi := caps.1; let ow := Nat.le_of_lt caps.2.1
  let lIn := caps.2.2.1; let lWork := caps.2.2.2.1; let lExit := caps.2.2.2.2.1
  let preInput : Input (Layout.mk 17 (vOuterIn workCap) (vOuterCap workCap) oi ow) :=
    ⟨s14.data.extract (65 * C.sb) (65 * C.sb + vOuterIn workCap),
      extract_size_exact s14.data _ _ (by rw [hs14Sz]; exact hPreInFit)⟩
  let sSub0 : State (Layout.mk 17 (vOuterIn workCap) (vOuterCap workCap) oi ow) :=
    ⟨Array.replicate 17 0, s14.data.extract (67 * C.sb) (67 * C.sb + vOuterCap workCap), 0,
      by simp, extract_size_exact s14.data _ _ (by rw [hs14Sz]; exact hSubWorkFit)⟩
  let rawInput : Input (RamWeightedSlices.outerLayout bits (vOwnerIn workCap) (vOwnerCap workCap) lIn lWork) :=
    ⟨s14.data.extract (69 * C.sb + 60) (69 * C.sb + 60 + vOwnerIn workCap),
      extract_size_exact s14.data _ _ (by rw [hs14Sz]; exact hRawInFit)⟩
  have hRawWord : ∀ idx (hidx : idx < vOwnerIn workCap),
      rawInput.words[idx]? = s14.data[69 * C.sb + 60 + idx]? := fun idx hidx => by
    dsimp only [rawInput]
    rw [getElem?_extract_exact s14.data _ _ idx hidx (by rw [hs14Sz]; exact hRawInFit),
      ← Array.getElem?_eq_getElem (by rw [hs14Sz]; omega)]
  have hRaw : RamForestProgram.RawBuild.RawQuotientInput (RamQuotientSources.smallInput rawInput) H := by
    refine rawQuotientInput_of_countingSorted C.S dFin (RamQuotientSources.smallInput rawInput)
      (by change RamForestProgram.RawBuild.rawInputCap mD ≤ vOwnerIn workCap
          unfold RamForestProgram.RawBuild.rawInputCap vOwnerIn; omega)
      ?_ ?_ ?_ ?_
    · change (rawInput.words[0]?).map Fin.val = some nD
      rw [hRawWord 0 (by unfold vOwnerIn; omega), Nat.add_zero]; exact hs14_r0
    · change (rawInput.words[1]?).map Fin.val = some mD
      rw [hRawWord 1 (by unfold vOwnerIn; omega)]; exact hs14_r1
    · change (rawInput.words[2]?).map Fin.val = some H.root.val
      rw [hRawWord 2 (by unfold vOwnerIn; omega)]; exact hs14_r2
    · intro p hp
      have hp' : p < mD := by dsimp only [mD, H]; rwa [ramQuotient_arcCount_eq C.S dFin]
      have hEa := C.hEmitted dFin p hp
      dsimp only at hEa
      refine ⟨?_, ?_⟩
      · change (rawInput.words[3 + p]?).map Fin.val = _
        rw [hRawWord (3 + p) (by unfold vOwnerIn; omega),
          show 69 * C.sb + 60 + (3 + p) = 69 * C.sb + 63 + p by omega]
        exact (hs14_arcs p hp').2.2.2.1.trans (by simpa only [Nat.add_assoc] using hEa.1)
      · change (rawInput.words[3 + (C.S.emittedArcs dFin).length + p]?).map Fin.val = _
        have hEqLen : (C.S.emittedArcs dFin).length = mD := (ramQuotient_arcCount_eq C.S dFin).symm
        have hpM : 3 + (C.S.emittedArcs dFin).length + p = 3 + mD + p := by rw [hEqLen]
        rw [hpM, hRawWord (3 + mD + p) (by unfold vOwnerIn; omega),
          show 69 * C.sb + 60 + (3 + mD + p) = 69 * C.sb + 63 + mD + p by omega]
        exact (hs14_arcs p hp').2.2.2.2.trans (by simpa only [Nat.add_assoc] using hEa.2.1)
  -- Helper for sSub0.data[a]
  have hsSub_eq : ∀ a, a < vOuterCap workCap →
      sSub0.data[a]? = s14.data[67 * C.sb + a]? := fun a ha => by
    dsimp only [sSub0]
    rw [getElem?_extract_exact s14.data (67 * C.sb) (vOuterCap workCap) a ha (by rw [hs14Sz]; exact hSubWorkFit),
      ← Array.getElem?_eq_getElem (by rw [hs14Sz]; omega)]
  have hsSub_val : ∀ a x, a < 63 →
      (s14.data[67 * C.sb + a]?).map Fin.val = some x → RamLadder.atCell sSub0.data a x := by
    intro a x ha hx
    have hlt : a < vOuterCap workCap := by unfold vOuterCap; rw [hSbEq]; omega
    rw [RamLadder.atCell, hsSub_eq a hlt]
    exact hx
  have hHits : RamOwnerCompleteIter.IterSlotsAt sSub0.data (vIt workCap hW5k) (4 * C.sb)
      (3 * C.sb + 60) (3 * C.sb + 60 + mD) (3 * C.sb + 60 + 2 * mD) nD mD
      (4 * C.sb + (RamForestProgram.RawBuild.labelsBase nD mD + nD))
      (4 * C.sb + RamForestProgram.RawBuild.rawWorkCap nD mD)
      C.g'.vertexCount dFin.val 58 (RamForestProgram.RawBuild.rawWorkCap nD mD) 0 := by
    have h46 : (vOuterCap workCap) - (vOwnerCap workCap) = 4 * C.sb := by
      unfold vOuterCap vOwnerCap; rw [hSbEq]; omega
    have hLb := labelsBase_add_eq nD mD
    have hRw : RamForestProgram.RawBuild.rawWorkCap nD mD = 32 * nD + 7 * mD + 17 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply hsSub_val _ _ (by dsimp [vIt]; omega)
    · simpa [vIt, Nat.add_assoc] using hSP_19
    · simpa [vIt, Nat.add_assoc] using hSP_20
    · simpa [vIt, Nat.add_assoc] using hSP_21
    · simpa [vIt, Nat.add_assoc] using hSP_22
    · simpa [vIt, Nat.add_assoc] using hSP_23
    · simpa [vIt, Nat.add_assoc] using hSP_24
    · rw [hLb]; simpa [vIt, Nat.add_assoc] using hSP_25
    · rw [hRw]; simpa [vIt, Nat.add_assoc] using hSP_26
    · simpa only [show (vIt workCap hW5k).base + 8 = 27 from rfl, ← C.hnEq] using hSP_27
    · simpa [vIt, Nat.add_assoc] using hSP_28
    · simpa [vIt, Nat.add_assoc] using hSP_29
    · rw [hRw]; simpa [vIt, Nat.add_assoc] using hSP_30
    · simpa [vIt, Nat.add_assoc] using hSP_31
  have hSaved : RamOwnerExitEntry.SavedAt sSub0.data (vRow workCap hW5k)
      (vOuterCap workCap) (vOwnerCap workCap) (2 * C.sb + 60) := by
    have hOC : vOuterCap workCap = 60 * C.sb := by unfold vOuterCap; rw [hSbEq]
    have hWC : vOwnerCap workCap = 56 * C.sb := by unfold vOwnerCap; rw [hSbEq]
    have hv0 : (vRow workCap hW5k).base = 13 := rfl
    have hv1 : (vRow workCap hW5k).base + 1 = 14 := rfl
    have hv5 : (vRow workCap hW5k).base + 5 = 18 := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [RamLadder.atCell, hsSub_eq _ (by rw [hv0]; unfold vOuterCap; rw [hSbEq]; omega), hv0, hOC]
      exact hSP_13
    · rw [RamLadder.atCell, hsSub_eq _ (by rw [hv1]; unfold vOuterCap; rw [hSbEq]; omega), hv1, hWC]
      exact hSP_14
    · rw [RamLadder.atCell, hsSub_eq _ (by rw [hv5]; unfold vOuterCap; rw [hSbEq]; omega), hv5]
      exact hSP_18
  have hCfg : RamDataSliceAdapter.SliceConfig
      (RamWeightedSlices.outerLayout bits (vOwnerIn workCap) (vOwnerCap workCap) lIn lWork)
      (Layout.mk 17 (vOuterIn workCap) (vOuterCap workCap) oi ow)
      (vPins hWide).graphInput (vPins hWide).graphWork (2 * C.sb + 60) (4 * C.sb) rawInput sSub0.data := by
    refine ⟨by omega, by omega, by dsimp [vPins, vOuterCap]; rw [hSbEq]; omega,
      by dsimp [vPins, vOuterCap]; rw [hSbEq]; omega,
      by change 2*C.sb+60+vOwnerIn workCap ≤ vOuterCap workCap
         unfold vOwnerIn vOuterCap; rw [hSbEq]; omega,
      by change 4*C.sb+vOwnerCap workCap ≤ vOuterCap workCap
         unfold vOwnerCap vOuterCap; rw [hSbEq]; omega,
      ?_, ?_, Or.inl (by dsimp [vPins]; omega), Or.inl (by dsimp [vPins]; omega),
      Or.inl (by change 2*C.sb+60+vOwnerIn workCap ≤ 4*C.sb
                 change 2*C.sb+60+vSb workCap ≤ 4*C.sb
                 rw [hSbEq]
                 omega), ?_⟩
    · change sSub0.data[45]? = _
      rw [hsSub_eq 45 (by unfold vOuterCap; rw [hSbEq]; omega)]
      rcases Option.map_eq_some_iff.mp hSP_45 with ⟨w, hw, hwv⟩
      have heq : w = ⟨2 * C.sb + 60, by omega⟩ := Fin.ext hwv
      exact hw.trans (congrArg some heq)
    · change sSub0.data[46]? = _
      rw [hsSub_eq 46 (by unfold vOuterCap; rw [hSbEq]; omega)]
      rcases Option.map_eq_some_iff.mp hSP_46 with ⟨w, hw, hwv⟩
      have heq : w = ⟨4 * C.sb, by omega⟩ := Fin.ext hwv
      exact hw.trans (congrArg some heq)
    · intro j hj
      change j < vOwnerIn workCap at hj
      have jFit : 2*C.sb+60+j < vOuterCap workCap := by
        unfold vOwnerIn vOuterCap at *
        rw [hSbEq]
        omega
      rw [hsSub_eq (2 * C.sb + 60 + j) jFit,
        getElem?_extract_exact s14.data _ _ j (by unfold vOwnerIn; exact hj) (by rw [hs14Sz]; exact hRawInFit),
        ← Array.getElem?_eq_getElem (by rw [hs14Sz]; omega)]
      congr 1
      omega
  have hArcsAt : ∀ (k : Nat) (hk : k < (C.S.emittedArcs dFin).length),
      let a := (countingSortedArcs (1 + (C.S.childSlice dFin).length) (C.S.emittedArcs dFin))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (C.S.emittedArc_bounds dFin hx).2.1)]; exact hk)
      RamLadder.atCell sSub0.data (3 * C.sb + 60 + k) a.srcLocal ∧
      RamLadder.atCell sSub0.data (3 * C.sb + 60 + mD + k) a.headLocal ∧
      RamLadder.atCell sSub0.data (3 * C.sb + 60 + 2 * mD + k) a.tailEntry := by
    intro k hk
    have hk' : k < mD := by dsimp only [mD, H]; rwa [ramQuotient_arcCount_eq C.S dFin]
    have hEa := C.hEmitted dFin k hk
    dsimp only at hEa
    refine ⟨?_, ?_, ?_⟩
    · rw [RamLadder.atCell, hsSub_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      rw [show 67*C.sb+(3*C.sb+60+k) = 70*C.sb+60+k by omega]
      exact (hs14_arcs k hk').1.trans (by simpa only [Nat.add_assoc] using hEa.1)
    · rw [RamLadder.atCell, hsSub_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      rw [show 67*C.sb+(3*C.sb+60+mD+k) = 70*C.sb+60+mD+k by omega]
      exact (hs14_arcs k hk').2.1.trans (by simpa only [Nat.add_assoc] using hEa.2.1)
    · rw [RamLadder.atCell, hsSub_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      rw [show 67*C.sb+(3*C.sb+60+2*mD+k) = 70*C.sb+60+2*mD+k by omega]
      exact (hs14_arcs k hk').2.2.1.trans (by simpa only [Nat.add_assoc] using hEa.2.2)
  have hStageCap : 4 + nD + 4 * (nD + 1) + 3 * mD ≤ workCap / 64 := by omega
  have hExitCap : RamProgram.ExitSummaryBuild.exitWorkCap nD mD ≤ vExitCap workCap := by
    unfold RamProgram.ExitSummaryBuild.exitWorkCap vExitCap; omega
  have hDisjCtrl : ((vCtrl workCap hW5k).base + 3 ≤ (vIt workCap hW5k).base ∨ (vIt workCap hW5k).base + 13 ≤ (vCtrl workCap hW5k).base) ∧
      ((vCtrl workCap hW5k).base + 3 ≤ (vRow workCap hW5k).base ∨ (vRow workCap hW5k).base + 6 ≤ (vCtrl workCap hW5k).base) := by
    dsimp [vCtrl, vIt, vRow]; omega
  have hPinDisj : (vPins hWide).graphInput.val ≠ (vPins hWide).graphWork.val ∧
      ((vPins hWide).graphInput.val < (vRow workCap hW5k).base ∨ (vRow workCap hW5k).base + 6 ≤ (vPins hWide).graphInput.val) ∧
      ((vPins hWide).graphWork.val < (vRow workCap hW5k).base ∨ (vRow workCap hW5k).base + 6 ≤ (vPins hWide).graphWork.val) ∧
      ((vPins hWide).graphInput.val < (vSlots workCap hWide hW5k).args ∨ (vSlots workCap hWide hW5k).args + 11 ≤ (vPins hWide).graphInput.val) ∧
      ((vPins hWide).graphWork.val < (vSlots workCap hWide hW5k).args ∨ (vSlots workCap hWide hW5k).args + 11 ≤ (vPins hWide).graphWork.val) ∧
      ((vPins hWide).graphInput.val < 58 + 2 * d ∨ 58 + 2 * d + 2 ≤ (vPins hWide).graphInput.val) ∧
      ((vPins hWide).graphWork.val < 58 + 2 * d ∨ 58 + 2 * d + 2 ≤ (vPins hWide).graphWork.val) := by
    dsimp [vPins, vRow, vSlots]; omega
  have hLocalPins : (vPins hWide).localInput.val < RamForestProgram.RawBuild.ranksBase nD mD ∧
      (vPins hWide).localWork.val < RamForestProgram.RawBuild.ranksBase nD mD ∧
      (vPins hWide).localInput.val ≠ (vPins hWide).localWork.val ∧
      (vPins hWide).localInput.val ≠ RamForestProgram.Sweep.slNext ∧
      (vPins hWide).localWork.val ≠ RamForestProgram.Sweep.slNext := by
    dsimp [vPins, RamForestProgram.RawBuild.ranksBase, RamForestProgram.RawBuild.orderBase,
      RamForestProgram.RawBuild.stampsBase, RamForestProgram.RawBuild.indegBase,
      RamForestProgram.RawBuild.csrArenaWords, RamForestProgram.Sweep.slNext]
    omega
  have hWidth : 1 + 18 * nD < 2 ^ bits := by omega
  have hAcycQ := C.S.ramQuotient_isAcyclic C.hAcyc dFin
  have arenaSplit : vOuterCap workCap-vOwnerCap workCap = 4*C.sb := by
    unfold vOuterCap vOwnerCap
    rw [hSbEq]
    omega
  have inputSize : vOwnerIn workCap = C.sb := hSbEq
  have sbRoom : 60 + 3*mD ≤ C.sb := by
    have hs := C.sb_ge
    have hm := Nat.le_trans hmD C.hArcLe
    change mD ≤ C.m at hm
    omega
  have ownerId := dFin.isLt
  have denseLe := C.hQLe
  have hPreRetain := RamOwnerCompleteIter.run_pre_retain (hi := lIn) (hw := lWork) (hn := lExit)
    C.S dFin flat hAcycQ hLarge hWidth #[] (vIt workCap hW5k) (vCtrl workCap hW5k)
    (vRow workCap hW5k) (vSlots workCap hWide hW5k) (vPins hWide)
    ⟨workCap / 64, Nat.lt_of_le_of_lt (by unfold vExitCap vSb; omega) caps.2.2.2.2.2⟩
    caps.2.1 hWide #[.halt] Nat.zero_lt_one preInput sSub0 rawInput hRaw
    (src := 3 * C.sb + 60) (head := 3 * C.sb + 60 + mD) (tail := 3 * C.sb + 60 + 2 * mD)
    (dirBase := 58) (cursor := vOuterCap workCap) (inBase := 2 * C.sb + 60)
    (by rw [arenaSplit]; exact hHits)
    hSaved hDisjCtrl (by dsimp [vCtrl, vSlots]; omega)
    (by rw [arenaSplit]; dsimp [vCtrl]; omega)
    (by dsimp [vRow, vSlots]; omega) (by dsimp [vSlots]; omega)
    (by change d < C.Q at ownerId; omega)
    (by rw [arenaSplit]; change d < C.Q at ownerId; omega)
    (by rw [arenaSplit]; dsimp [vIt]; omega)
    (by rw [arenaSplit]; change _ + mD ≤ _ ∧ _ + mD ≤ _ ∧ _ + mD ≤ _; omega)
    (Or.inl (by rw [arenaSplit,inputSize]; omega))
    (Or.inl (by dsimp [vCtrl]; omega)) (Or.inl (by dsimp [vRow]; omega)) (Or.inl (by dsimp [vSlots]; omega))
    (by change RamForestProgram.RawBuild.rawWorkCap nD mD + (1 + 18*nD) + 3*mD ≤ vOwnerCap workCap
        unfold RamForestProgram.RawBuild.rawWorkCap vOwnerCap
        rw [hSbEq]; omega)
    (Nat.le_refl _) (by unfold vOuterCap vOwnerCap; rw [hSbEq]; omega)
    (by rw [arenaSplit]; exact hCfg)
    (by rw [arenaSplit]; dsimp [vPins]; omega)
    (by dsimp [vPins]; omega) hPinDisj hLocalPins hStageCap hExitCap hArcsAt
    (fun N D hN h2D => large_arena_fit C dFin N D hN h2D) rfl
  rcases hPreRetain with ⟨t9, work9, rank, F, origin, data8, sweep, hRankArc, CS, banks,
    hw9Le, hNLe, h2DLe, hs9Pre, ht9pc, hwWords, hdata8Sz, hWorkSlice9, hFrame9, hRawWords9,
    hAfterForest', hAfterExit', hArena', hMeta9'⟩
  -- Step 5: run halt_compileVM on vPreCode
  have hPreRel : VMStateRel preInput (65 * C.sb) (67 * C.sb) (66 * C.sb + 100)
      (offVMPre bits hWide) sSub0 s14 := by
    refine ⟨by simpa only [sSub0, Nat.mul_zero, Nat.add_zero] using hs14PC, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (image s14).reg 10 = _; exact hs14R10
    · change (image s14).reg 11 = _; exact hs14R11
    · change (image s14).reg 12 = _; exact hs14R12
    · intro r
      have hr0 : readReg sSub0 r = 0 := by simp [readReg, sSub0]
      rw [hr0]
      have hm := hs14_regs r.val r.isLt
      rcases Option.map_eq_some_iff.mp hm with ⟨w, hw, hw0⟩
      have heq : w = 0 := Fin.ext hw0
      rwa [← heq]
    · intro j hj
      change s14.data[65*C.sb+j]? = some (preInput.words[j]'(by rw [preInput.size_eq]; exact hj))
      rw [← Array.getElem?_eq_getElem (by rw [preInput.size_eq]; exact hj)]
      change s14.data[65*C.sb+j]? = (s14.data.extract (65*C.sb) (65*C.sb+vOuterIn workCap))[j]?
      rw [getElem?_extract_exact s14.data (65 * C.sb) (vOuterIn workCap) j hj (by rw [hs14Sz]; exact hPreInFit),
        ← Array.getElem?_eq_getElem (by rw [hs14Sz]; omega)]
    · intro j hj
      change s14.data[67*C.sb+j]? = some (sSub0.data[j]'(by rw [sSub0.data_size]; exact hj))
      rw [← Array.getElem?_eq_getElem (by rw [sSub0.data_size]; exact hj)]
      change s14.data[67*C.sb+j]? = (s14.data.extract (67*C.sb) (67*C.sb+vOuterCap workCap))[j]?
      rw [getElem?_extract_exact s14.data (67 * C.sb) (vOuterCap workCap) j hj (by rw [hs14Sz]; exact hSubWorkFit),
        ← Array.getElem?_eq_getElem (by rw [hs14Sz]; omega)]
  have hPreRoom : offVMPre bits hWide + vmStride * (vPreCode hw hWide hW5k).size ≤ code.size := by
    rw [vPreCode_size_const]
    change offSetupLookup bits hWide ≤ code.size
    exact Nat.le_of_lt hSetupLookupLt
  have ht9Halt : (vPreCode hw hWide hW5k)[t9.pc]? = some .halt := by
    have pcAtHalt : t9.pc = (vPreCode hw hWide hW5k).size - 1 := by
      unfold vPreCode
      exact ht9pc
    rw [pcAtHalt]
    exact vPreCode_halt_at hw hWide hW5k
  have preTrace : Steps (vPreCode hw hWide hW5k) preInput work9 sSub0 t9 := by
    unfold vPreCode
    exact hs9Pre
  have preIn : vOuterIn workCap = C.sb := hSbEq
  obtain ⟨wVMPre, tPre, hwVMPreLe, hsVMPre, htPrePC, htPreReg, _, _, htPreWork, htPreFr⟩ :=
    halt_compileVM h24 (by decide : 17 ≤ 17) (offVMPre bits hWide) (offSetupLookup bits hWide)
      hPl.vPre hPreRoom hSetupLookupLt preInput C.input
      hPreInFit hSubWorkFit (by omega) hWCLt
      (Or.inl (by omega)) (Or.inr (by rw [preIn]; omega)) (Or.inr (by rw [preIn]; omega))
      hPreRel preTrace ht9Halt
  -- Total steps from s to tPre
  have hTotalSteps := hStepsAll.append hsVMPre
  have htPreSz : tPre.data.size = workCap := tPre.data_size
  have htPreR0 : (reg tPre rZero).val = 0 := by
    change (readReg tPre rZero).val = 0; rw [htPreReg rZero (by decide)]; exact hs14R0
  have htPreR1 : (reg tPre rOne).val = 1 := by
    change (readReg tPre rOne).val = 1; rw [htPreReg rOne (by decide)]; exact hs14R1
  have htPreRN : (reg tPre rN).val = 64 * C.sb := by
    change (readReg tPre rN).val = 64 * C.sb; rw [htPreReg rN (by decide)]; exact hs14RN
  have htPreLow : ∀ a, a < 66 * C.sb + 100 →
      a ≠ 64 * C.sb + scND → a ≠ 64 * C.sb + scMD → a ≠ 64 * C.sb + scQStart →
      tPre.data[a]? = s.data[a]? := fun a ha h1 h2 h3 => by
    rw [htPreFr a (Or.inl ha) (Or.inl (by omega)), hs14_low a ha h1 h2 h3]
  have htPreWork_eq : ∀ j < vOuterCap workCap, tPre.data[67*C.sb+j]? = t9.data[j]? := by
    intro j hj
    rw [htPreWork j hj, Array.getElem?_eq_getElem (by rw [t9.data_size]; exact hj)]
  have hBoundPre : kPre + wVMPre ≤ 800 + 40 * mD + 1000010 * ((nD + mD + 1) * OracleContract.L nD) := by
    let mass := (nD + mD + 1) * OracleContract.L nD
    have one : 1 ≤ mass := Nat.le_trans (by omega : 1 ≤ nD+mD+1)
      (Nat.le_mul_of_pos_right _ (one_le_L nD))
    have kBound : kPre ≤ 800 + 40*mD := hkPreBnd
    have preBound : work9 ≤ 100000*mass := hw9Le
    have vmBound : wVMPre ≤ 10*(work9+1) := hwVMPreLe
    change kPre+wVMPre ≤ 800+40*mD+1000010*mass
    omega
  have hdata8Size : data8.size = 56 * C.sb := by
    rw [hdata8Sz]
    unfold vOwnerCap
    rw [hSbEq]
  refine ⟨tPre, _, rawInput, rank, F, origin, data8, sweep, hRankArc, CS, banks,
    hBoundPre, hTotalSteps, htPrePC, htPreSz, htPreR0, htPreR1, htPreRN, ?_, ?_, hRaw, ?_, hdata8Size, ?_,
    hNLe, h2DLe, hAfterForest', hAfterExit', ?_, ?_⟩
  · intro addr ha
    exact htPreLow addr (by omega) (by unfold scND; omega) (by unfold scMD; omega) (by unfold scQStart; omega)
  · intro addr hlo hhi h1 h2 h3
    exact htPreLow addr (by omega) h1 h2 h3
  · intro j hj
    have localFit : 2*C.sb+60+j < vOuterCap workCap := by
      have hj' : j < C.sb := inputSize ▸ hj
      unfold vOuterCap
      rw [hSbEq]
      omega
    have stored := htPreWork_eq _ localFit
    rw [show 67*C.sb+(2*C.sb+60+j) = 69*C.sb+60+j by omega] at stored
    exact stored.trans (hRawWords9 j hj)
  · intro j hj
    have capEq : vOwnerCap workCap = 56*C.sb := by unfold vOwnerCap; rw [hSbEq]
    have hjOwner : j < vOwnerCap workCap := capEq.symm ▸ hj
    have localFit : 4*C.sb+j < vOuterCap workCap := by unfold vOuterCap; rw [hSbEq]; omega
    have stored := htPreWork_eq _ localFit
    rw [show 67*C.sb+(4*C.sb+j) = 71*C.sb+j by omega] at stored
    have copied := hWorkSlice9 j hjOwner
    rw [arenaSplit] at copied
    exact stored.trans copied
  · have hWC : vOwnerCap workCap = 56 * C.sb := by unfold vOwnerCap; rw [hSbEq]
    simpa only [hWC] using hArena'
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [RamLadder.atCell, show 67 * C.sb + 47 + 1 = 67 * C.sb + (47 + 1) by omega,
        htPreWork_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      exact hMeta9'.vertices
    · rw [RamLadder.atCell, show 67 * C.sb + 47 + 3 = 67 * C.sb + (47 + 3) by omega,
        htPreWork_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      exact hMeta9'.arcs
    · rw [RamLadder.atCell, show 67 * C.sb + 47 + 4 = 67 * C.sb + (47 + 4) by omega,
        htPreWork_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      exact hMeta9'.nodes
    · rw [RamLadder.atCell, show 67 * C.sb + 47 + 5 = 67 * C.sb + (47 + 5) by omega,
        htPreWork_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      exact hMeta9'.floor
    · rw [RamLadder.atCell, show 67 * C.sb + 47 + 6 = 67 * C.sb + (47 + 6) by omega,
        htPreWork_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      exact hMeta9'.bases
    · rw [RamLadder.atCell, show 67 * C.sb + 47 + 7 = 67 * C.sb + (47 + 7) by omega,
        htPreWork_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      exact hMeta9'.maps
    · rw [RamLadder.atCell, show 67 * C.sb + 47 + 8 = 67 * C.sb + (47 + 8) by omega,
        htPreWork_eq _ (by unfold vOuterCap; rw [hSbEq]; omega)]
      exact hMeta9'.top

private theorem step_large_buildRetainVM {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {dFin : Fin C.Q}
    (hLarge : 3 ≤ (C.S.ramQuotient dFin).vertexCount)
    {tPre : State (layout16 bits inputCap workCap hi hw)}
    {rawInput : Input (RamWeightedSlices.outerLayout bits (vOwnerIn workCap) (vOwnerCap workCap)
      (v_caps_lt (Nat.le_of_lt C.hWCLt) C.hWide C.hW5k).2.2.1 (v_caps_lt (Nat.le_of_lt C.hWCLt) C.hWide C.hW5k).2.2.2.1)}
    {rank : ForestHead.Vertex (C.S.ramQuotient dFin) → Nat} {F : JumpForest} {origin data8 : Array (Word bits)}
    (sweep : RamForestProgram.RawBuild.CompletedSweep (C.S.ramQuotient dFin) rank F origin)
    {hRankArc : ∀ u v, (C.S.ramQuotient dFin).HasQuotientArc u v → rank u < rank v}
    (CS : ExitActualContract.ActualSealedContract (C.S.ramQuotient dFin) sweep.rows sweep.order sweep.orderSize
      rank sweep.large sweep.reader (denseRank C.S) hRankArc (C.hFlat dFin) bits C.g'.vertexCount)
    {offset0 : Nat}
    (hoff0 : offset0 =
      RamOwnerExitEntry.tableAt (RamForestProgram.RawBuild.rawWorkCap (C.S.ramQuotient dFin).vertexCount (C.S.ramQuotient dFin).arcCount)
        (RetainedProperLoss.packWordColumns sweep.reader
          (by have := dense_vertexCount_le C dFin; have := C.sb_ge; have := C.workCap_mul; have := C.hWCLt; omega :
            1 + 18 * (C.S.ramQuotient dFin).vertexCount < 2 ^ bits)).wordCount
        (C.S.ramQuotient dFin).arcCount + 16 + workCap / 64)
    (banks : RamOwnerExitProducer.Banks sweep CS data8 offset0)
    (htPrePC : tPre.pc = offSetupLookup bits C.hWide)
    (htPreSz : tPre.data.size = workCap)
    (htPreR0 : (reg tPre rZero).val = 0)
    (htPreR1 : (reg tPre rOne).val = 1)
    (htPreRN : (reg tPre rN).val = 64 * C.sb)
    (hScrSb : (tPre.data[64 * C.sb + scSb]?).map Fin.val = some C.sb)
    (hScrWork : (tPre.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb))
    (hScrReg : (tPre.data[64 * C.sb + scRegBaseVM]?).map Fin.val = some (66 * C.sb + 100))
    (hRaw : RamForestProgram.RawBuild.RawQuotientInput (RamQuotientSources.smallInput rawInput) (C.S.ramQuotient dFin))
    (hInSlice : ∀ j < vOwnerIn workCap, tPre.data[69 * C.sb + 60 + j]? = rawInput.words[j]?)
    (hdata8Sz : data8.size = 56 * C.sb)
    (hWorkSlice : ∀ j < 56 * C.sb, tPre.data[71 * C.sb + j]? = data8[j]?)
    (hNLe : sweep.reader.out.tables.next ≤ (C.S.ramQuotient dFin).vertexCount + 1)
    (hAfterForest : RamForestProgram.RawBuild.labelsBase (C.S.ramQuotient dFin).vertexCount (C.S.ramQuotient dFin).arcCount +
      (C.S.ramQuotient dFin).vertexCount ≤ offset0)
    (hMeta : RamOwnerCallEntry.MetadataAt tPre.data (67 * C.sb + 47)
      ⟨(C.S.ramQuotient dFin).vertexCount, (C.S.ramQuotient dFin).arcCount, CS.built.bundle.F.size,
       offset0 + 19 * sweep.reader.out.tables.next + 6 * (C.S.ramQuotient dFin).vertexCount,
       banks.bases.start, banks.records.base.val, max sweep.reader.out.tables.next C.g'.vertexCount⟩)
    (hArena : (offset0 + 19 * sweep.reader.out.tables.next + 6 * (C.S.ramQuotient dFin).vertexCount) +
      RamQuotientArena.extraWords CS.built.bundle.F.size + 16 +
      payloadSize (C.S.ramQuotient dFin) CS.built.bundle.F.size ≤ 56 * C.sb) :
    let H := C.S.ramQuotient dFin
    let nD := H.vertexCount
    let _mD := H.arcCount
    let fSz := CS.built.bundle.F.size
    let N := sweep.reader.out.tables.next
    let mFloor := offset0 + 19 * N + 6 * nD
    let table := mFloor + (16021 * fSz + 5950)
    let dst := table + 16
    let payWords := 16026 * fSz + 8 * nD + 5969
    let geo := RamOwnerExitHandoff.geometry banks hAfterForest (Nat.le_refl _)
    let hOwnerCap : vOwnerCap workCap = 56 * C.sb := by unfold vOwnerCap; rw [C.sb_eq_vSb.symm]
    let hOwnerLt : vOwnerCap workCap < 2 ^ bits := by
      have := C.hWCLt; have := C.sb_ge; have := C.workCap_mul; rw [hOwnerCap]; omega
    let X := fromFloor H CS.built.bundle.F mFloor banks.bases.start banks.records.base.val hLarge
      (Occurrence.ActualBuiltBank.numbering CS.built).positive banks.forestColumns.occupied
      geo.columns geo.maps (Nat.le_trans (by decide : 22 ≤ 33) geo.basesAbove) geo.baseEnd
      (by rw [hOwnerCap]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hArena))
      hOwnerLt
    let fitD : RamWeightedSlices.sliceWords fSz < 2 ^ bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) hOwnerLt
    let fitO : RamWeightedSlices.sliceWords (4 * fSz + 1) < 2 ^ bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) hOwnerLt
    ∃ (tRet : State (layout16 bits inputCap workCap hi hw))
      (tB : State (RamWeightedSlices.outerLayout bits (vOwnerIn workCap) (vOwnerCap workCap)
        (v_caps_lt (Nat.le_of_lt C.hWCLt) C.hWide C.hW5k).2.2.1 (v_caps_lt (Nat.le_of_lt C.hWCLt) C.hWide C.hW5k).2.2.2.1))
      (wBR : Nat),
      wBR ≤ 2700 + 444018210 * (nD * OracleContract.L nD) + 60 * payWords ∧
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input wBR tPre tRet ∧
      tRet.pc = offPrepDesc bits C.hWide ∧
      tRet.data.size = workCap ∧
      (reg tRet rZero).val = 0 ∧
      (reg tRet rOne).val = 1 ∧
      (reg tRet rN).val = 64 * C.sb ∧
      (tRet.data[64 * C.sb + scTable]?).map Fin.val = some table ∧
      (tRet.data[64 * C.sb + scDst]?).map Fin.val = some dst ∧
      (tRet.data[64 * C.sb + scPayWords]?).map Fin.val = some payWords ∧
      (∀ addr < 64 * C.sb, tRet.data[addr]? = tPre.data[addr]?) ∧
      (∀ addr, 64 * C.sb ≤ addr → addr < 64 * C.sb + 21 →
        addr ≠ 64 * C.sb + scTable → addr ≠ 64 * C.sb + scDst → addr ≠ 64 * C.sb + scPayWords →
        tRet.data[addr]? = tPre.data[addr]?) ∧
      Prepared CS.built X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 5969) C.hWide) fitD fitO (max N C.g'.vertexCount) banks.bases.start tB ∧
      Descriptors tRet.data (71 * C.sb + table) (lookupSpans X) ∧
      RamOwnerRetention.PackedAt tB.data tRet.data (71 * C.sb + dst) (lookupSpans X) ∧
      payWords = RamOwnerRetention.payloadWords (lookupSpans X) := by
  intro H nD mD fSz N mFloor table dst payWords geo hOwnerCap hOwnerLt X fitD fitO
  have hWide := C.hWide; have hW5k := C.hW5k; have h24 := C.h24
  have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1; have hWCLt := C.hWCLt
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hSbEq : vSb workCap = C.sb := C.sb_eq_vSb.symm
  have hnD : nD ≤ C.n := dense_vertexCount_le C dFin
  have hmD : mD ≤ C.g'.arcCount := by
    have hM : H.arcCount = (C.S.emittedArcs dFin).length :=
      ramQuotient_arcCount_eq C.S dFin
    have hQ : qStartFn C.S (dFin.val + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (dFin.val + 1)
    have hS := RamQuotientEmitter.qStartFn_succ C.S dFin.isLt
    rw [show (⟨dFin.val, dFin.isLt⟩ : Fin C.Q) = dFin from rfl] at hS
    dsimp only [mD]
    omega
  have hfSzEq : fSz = N := CS.built.bundle.G.size_eq
  have hfSzLe : fSz ≤ nD + 1 := by rw [hfSzEq]; exact hNLe
  let caps := v_caps_lt (Nat.le_of_lt C.hWCLt) hWide hW5k
  let lIn := caps.2.2.1; let lWork := caps.2.2.2.1
  let code := realOwnerCode (hi := hi) hw hWide hW5k
  have hCodeSz : code.size = offHalt bits hWide + 1 := hPl.code_size
  have hOc := off_le_chain hWide
  have hVMLookupLt : offVMLookup bits hWide < code.size := by rw [hCodeSz]; omega
  have hSetupRetainLt : offSetupRetain bits hWide < code.size := by rw [hCodeSz]; omega
  have hVMRetainLt : offVMRetain bits hWide < code.size := by rw [hCodeSz]; omega
  have hPrepDescLt : offPrepDesc bits hWide < code.size := by rw [hCodeSz]; omega
  have hSetupLookupB : offSetupLookup bits hWide + ((setupLookupOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offVMLookup at hVMLookupLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hVMLookupLt
  have hSetupRetainB : offSetupRetain bits hWide + ((setupRetainOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offVMRetain at hVMRetainLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hVMRetainLt
  have hAtCellMap : ∀ a v, RamLadder.atCell tPre.data a v → (tPre.data[a]?).map Fin.val = some v :=
    fun _ _ h => h
  -- 1. setupLookupOps
  obtain ⟨hSLF, hSL0, hSL1, hSL2, hSL10, hSL11, hSL12, hSLc0, hSLc1, hSLc2, hSLc3, hSLc4, hSLFr⟩ :=
    setupLookupOps_spec C htPreR0 htPreR1 htPreRN hScrWork hScrSb hScrReg
      (hAtCellMap _ _ hMeta.nodes) (hAtCellMap _ _ hMeta.floor) (hAtCellMap _ _ hMeta.bases)
      (hAtCellMap _ _ hMeta.maps) (hAtCellMap _ _ hMeta.top)
  obtain ⟨u1, hU1, hu1PC, hu1Sz0, hu1Img⟩ :=
    steps_opsBlock C.input hPl.pSetupLookup hSetupLookupB hVMLookupLt htPrePC hSLF
  have hu1Sz : u1.data.size = workCap := by rw [hu1Sz0, htPreSz]
  have hu1Fr : ∀ a, a < 66 * C.sb + 100 ∨ 66 * C.sb + 105 ≤ a → u1.data[a]? = tPre.data[a]? := fun a ha =>
    getElem?_eq_of_map_fin_val (by
      have := image_cell_eq u1 a; rw [hu1Img, hSLFr a ha, image_cell_eq] at this; exact this.symm)
  -- 2. run_fromRegisters on vBuildCode
  have hTopLt : max N C.g'.vertexCount < 2 ^ bits := by
    rw [C.hnEq]
    dsimp only [N, OwnerLoopCtx.n, OwnerLoopCtx.m] at *; omega
  let topW : Word bits := ⟨max N C.g'.vertexCount, hTopLt⟩
  let sB : State (RamWeightedSlices.outerLayout bits (vOwnerIn workCap) (vOwnerCap workCap) lIn lWork) :=
    ⟨Array.ofFn (fun i : Fin 16 => (u1.data[66 * C.sb + 100 + i.val]?).getD 0),
      data8, 0, by simp [RamWeightedSlices.outerLayout],
      by dsimp [RamWeightedSlices.outerLayout, vOwnerCap]; rw [hSbEq]; exact hdata8Sz⟩
  have hSB_reg : ∀ i : Fin 16, u1.data[66 * C.sb + 100 + i.val]? = some (readReg sB i) := fun i => by
    have hlt : 66 * C.sb + 100 + i.val < u1.data.size := by rw [hu1Sz]; omega
    rw [Array.getElem?_eq_getElem hlt]
    simp only [readReg, sB, Array.getElem_ofFn, Array.getElem?_eq_getElem hlt, Option.getD_some]
  have hSB_meta : RamOwnerLookupPlacement.Registers sB fSz mFloor banks.records.base.val banks.bases.start topW.val := by
    have hr : ∀ i : Fin 15, (image sB).reg i = ((eval (setupLookupOps (bits := bits) hWide) (image tPre)).cell (66 * C.sb + 100 + i.val)).getD 0 := fun i => by
      have hi16 : i.val < 16 := Nat.lt_trans i.isLt (by decide)
      have h1 : (image u1).cell (66 * C.sb + 100 + i.val) = some (readReg sB ⟨i.val, hi16⟩).val := by
        rw [image_cell_eq, hSB_reg ⟨i.val, hi16⟩]; rfl
      rw [← hu1Img, h1]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hr 0, (show (66 * C.sb + 100 + (0 : Fin 15).val) = 66 * C.sb + 100 from rfl), hSLc0]; rfl
    · rw [hr 1, (show (66 * C.sb + 100 + (1 : Fin 15).val) = 66 * C.sb + 101 from rfl), hSLc1]; rfl
    · rw [hr 2, (show (66 * C.sb + 100 + (2 : Fin 15).val) = 66 * C.sb + 102 from rfl), hSLc2]; rfl
    · rw [hr 3, (show (66 * C.sb + 100 + (3 : Fin 15).val) = 66 * C.sb + 103 from rfl), hSLc3]; rfl
    · rw [hr 4, (show (66 * C.sb + 100 + (4 : Fin 15).val) = 66 * C.sb + 104 from rfl), hSLc4]; rfl
  have hCapB : mFloor + RamQuotientArena.extraWords fSz ≤ vOwnerCap workCap := by
    rw [hOwnerCap]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hArena)
  have hRunB := RamOwnerLookupComplete.run_fromRegisters (hi := lIn) (hw := lWork)
    CS.built rawInput hRaw sB banks.forestColumns banks.numbered banks.records banks.decoded topW banks.bounds
    ⟨CS.wFit, fun v => ⟨ExitMap.Retention.rankBound_mono (Nat.le_max_right _ _) (CS.baseBound v).1,
        ExitMap.Retention.rankBound_mono (Nat.le_max_right _ _) (CS.baseBound v).2⟩,
      banks.bases, banks.sealed, rfl⟩
    geo.columns geo.maps (Nat.le_trans (by decide : 22 ≤ 33) geo.basesAbove) geo.baseEnd hCapB hOwnerLt
    (Nat.lt_trans (by decide : 2500 < 5969) hWide) geo.floorAbove hSB_meta geo.mapsAbove geo.basesAbove geo.depthAbove
  rcases hRunB with ⟨tB, wB, _, hwBLe, hRunBEq, _, _, _, hPrepB⟩
  have hBRel : VMStateRel rawInput (69 * C.sb + 60) (71 * C.sb) (66 * C.sb + 100)
      (offVMLookup bits hWide) (Phase.initial sB) u1 := by
    refine ⟨by rw [hu1PC]; simp [Phase.initial, sB], ?_, ?_, ?_, hSB_reg, ?_, ?_⟩
    · change (image u1).reg 10 = _; rw [hu1Img]; exact hSL10
    · change (image u1).reg 11 = _; rw [hu1Img]; exact hSL11
    · change (image u1).reg 12 = _; rw [hu1Img]; exact hSL12
    · intro j hj
      rw [hu1Fr _ (Or.inr (by dsimp [vOwnerIn] at *; omega)), hInSlice j hj,
        Array.getElem?_eq_getElem (by rw [rawInput.size_eq]; exact hj)]
    · intro j hj
      have hj56 : j < 56 * C.sb := by unfold vOwnerCap at hj; rw [hSbEq] at hj; exact hj
      rw [hu1Fr _ (Or.inr (by omega)), hWorkSlice j hj56]
      simp [Phase.initial, sB]
  have hBRoom : offVMLookup bits hWide + vmStride * (vBuildCode hw hWide hW5k).size ≤ code.size := by
    have hEqOff : offVMLookup bits hWide + vmStride * 25131 = offSetupRetain bits hWide := rfl
    rw [vBuildCode_size_const, hCodeSz, hEqOff]; omega
  rw [← vBuildCode_eq hw hWide hW5k] at hRunBEq
  obtain ⟨wVMB, u2, hwVMBLe, hU2, hu2PC, hu2Reg, _, hu2In, hu2Work, hu2Fr⟩ :=
    run_compileVM h24 (by decide : 16 ≤ 17) (offVMLookup bits hWide) (offSetupRetain bits hWide)
      hPl.vBuild hBRoom hSetupRetainLt rawInput C.input
      (by dsimp [vOwnerIn]; omega) (by dsimp [vOwnerCap]; rw [hSbEq]; omega) (by omega) hWCLt
      (Or.inl (by omega)) (Or.inr (by dsimp [vOwnerIn]; omega)) (Or.inl (by omega))
      hBRel hRunBEq
  have hu2Sz : u2.data.size = workCap := u2.data_size
  have hu2R0 : (reg u2 rZero).val = 0 := by
    change (readReg u2 rZero).val = 0; rw [hu2Reg rZero (by decide)]
    change (image u1).reg 0 = 0; rw [hu1Img]; exact hSL0
  have hu2R1 : (reg u2 rOne).val = 1 := by
    change (readReg u2 rOne).val = 1; rw [hu2Reg rOne (by decide)]
    change (image u1).reg 1 = 1; rw [hu1Img]; exact hSL1
  have hu2RN : (reg u2 rN).val = 64 * C.sb := by
    change (readReg u2 rN).val = 64 * C.sb; rw [hu2Reg rN (by decide)]
    change (image u1).reg 2 = 64 * C.sb; rw [hu1Img]; exact hSL2
  have hu2Low : ∀ a, a < 66 * C.sb + 100 → u2.data[a]? = tPre.data[a]? := fun a ha => by
    rw [hu2Fr a (Or.inl ha) (Or.inl (by omega)), hu1Fr a (Or.inl ha)]
  have hu2Meta : ∀ a, 67 * C.sb + 48 ≤ a → a ≤ 67 * C.sb + 55 → u2.data[a]? = tPre.data[a]? := fun a ha1 ha2 => by
    rw [hu2Fr a (Or.inr (by omega)) (Or.inl (by omega)), hu1Fr a (Or.inr (by omega))]
  -- 3. setupRetainOps
  have hfLt : fSz < 2 ^ bits := by omega
  have h56Lt : 56 * C.sb < 2 ^ bits := by rw [← hOwnerCap]; exact hOwnerLt
  have hFloorFit : mFloor + (16021 * fSz + 5950) + 16 < 2 ^ bits := by
    rw [← extraWords_eq fSz]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ (payloadSize H fSz)) hArena) h56Lt
  have hPayFit : 16026 * fSz + 8 * nD + 5969 < 2 ^ bits := by
    change 16026 * fSz + 8 * H.vertexCount + 5969 < 2 ^ bits
    rw [← RamOwnerExitHandoff.payloadSize_eq H fSz]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hArena) h56Lt
  have hSR := setupRetainOps_spec C hnD hmD (Nat.le_trans hfSzLe (Nat.add_le_add_right hnD 1)) hfLt hFloorFit hPayFit hu2R0 hu2R1 hu2RN
    (by rw [hu2Low _ (by unfold scWorkBaseVM; omega)]; exact hScrWork)
    (by rw [hu2Low _ (by unfold scSb; omega)]; exact hScrSb)
    (by rw [hu2Low _ (by unfold scRegBaseVM; omega)]; exact hScrReg)
    (by rw [hu2Meta _ (by omega) (by omega)]; exact hAtCellMap _ _ hMeta.vertices)
    (by rw [hu2Meta _ (by omega) (by omega)]; exact hAtCellMap _ _ hMeta.arcs)
    (by rw [hu2Meta _ (by omega) (by omega)]; exact hAtCellMap _ _ hMeta.nodes)
    (by rw [hu2Meta _ (by omega) (by omega)]; exact hAtCellMap _ _ hMeta.floor)
    (by rw [hu2Meta _ (by omega) (by omega)]; exact hAtCellMap _ _ hMeta.bases)
  obtain ⟨u3, hU3, hu3PC, hu3Sz0, hu3Img⟩ :=
    steps_opsBlock C.input hPl.pSetupRetain hSetupRetainB hVMRetainLt hu2PC hSR.1
  have hu3Sz : u3.data.size = workCap := by rw [hu3Sz0, hu2Sz]
  have hu3Fr : ∀ a, a ≠ 64 * C.sb + scTable → a ≠ 64 * C.sb + scDst → a ≠ 64 * C.sb + scPayWords →
      (a < 66 * C.sb + 100 ∨ 66 * C.sb + 107 ≤ a) → u3.data[a]? = u2.data[a]? := fun a h1 h2 h3 h4 =>
    getElem?_eq_of_map_fin_val (by
      have := image_cell_eq u3 a; rw [hu3Img, hSR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a h1 h2 h3 h4, image_cell_eq] at this
      exact this.symm)
  -- 4. run_retainFromRegisters on vRetainCode
  let sR : State (RamWeightedSlices.outerLayout bits (vOwnerIn workCap) (vOwnerCap workCap) lIn lWork) :=
    ⟨Array.ofFn (fun i : Fin 16 => (u3.data[66 * C.sb + 100 + i.val]?).getD 0),
      tB.data, 0, by simp [RamWeightedSlices.outerLayout], tB.data_size⟩
  have hsR_reg : ∀ i : Fin 16, u3.data[66 * C.sb + 100 + i.val]? = some (readReg sR i) := fun i => by
    have hlt : 66 * C.sb + 100 + i.val < u3.data.size := by rw [hu3Sz]; omega
    rw [Array.getElem?_eq_getElem hlt]
    simp only [readReg, sR, Array.getElem_ofFn, Array.getElem?_eq_getElem hlt, Option.getD_some]
  have hsR_meta : RamOwnerRetention.RetentionRegisters sR table dst nD mD fSz mFloor banks.bases.start := by
    have hr : ∀ i : Fin 15, (image sR).reg i = ((eval (setupRetainOps (bits := bits) hWide) (image u2)).cell (66 * C.sb + 100 + i.val)).getD 0 := fun i => by
      have hi16 : i.val < 16 := Nat.lt_trans i.isLt (by decide)
      have h1 : (image u3).cell (66 * C.sb + 100 + i.val) = some (readReg sR ⟨i.val, hi16⟩).val := by
        rw [image_cell_eq, hsR_reg ⟨i.val, hi16⟩]; rfl
      rw [← hu3Img, h1]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr 0, (show (66 * C.sb + 100 + (0 : Fin 15).val) = 66 * C.sb + 100 from rfl), hSR.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hr 1, (show (66 * C.sb + 100 + (1 : Fin 15).val) = 66 * C.sb + 101 from rfl), hSR.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hr 2, (show (66 * C.sb + 100 + (2 : Fin 15).val) = 66 * C.sb + 102 from rfl), hSR.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hr 3, (show (66 * C.sb + 100 + (3 : Fin 15).val) = 66 * C.sb + 103 from rfl), hSR.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hr 4, (show (66 * C.sb + 100 + (4 : Fin 15).val) = 66 * C.sb + 104 from rfl), hSR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hr 5, (show (66 * C.sb + 100 + (5 : Fin 15).val) = 66 * C.sb + 105 from rfl), hSR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · rw [hr 6, (show (66 * C.sb + 100 + (6 : Fin 15).val) = 66 * C.sb + 106 from rfl), hSR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  have hArenaRet : mFloor + RamQuotientArena.extraWords fSz ≤ table := by
    rw [extraWords_eq fSz]; exact Nat.le_refl _
  have hDstFit : dst + RamQuotientArena.extraWords fSz + 8 * nD + 5 * fSz + 19 ≤ vOwnerCap workCap := by
    have h1 := extraWords_eq fSz
    have h2 := RamOwnerExitHandoff.payloadSize_eq H fSz
    have hSub : RamQuotientArena.extraWords fSz + 8 * nD + 5 * fSz + 19 = payloadSize H fSz := by
      dsimp only [nD] at *; omega
    have hEq : dst + RamQuotientArena.extraWords fSz + 8 * nD + 5 * fSz + 19 =
        mFloor + RamQuotientArena.extraWords fSz + 16 + payloadSize H fSz := by
      dsimp only [dst, table]; rw [← hSub, h1]
      omega
    rw [hOwnerCap, hEq]
    exact hArena
  have hPosF : 0 < fSz := (Occurrence.ActualBuiltBank.numbering CS.built).positive
  have hRunR := RamOwnerRetention.run_retainFromRegisters (hi := lIn) (hw := lWork) H CS.built.bundle.F
    hLarge hPosF hfSzLe geo.columns geo.maps (Nat.le_trans (by decide : 22 ≤ 33) geo.basesAbove) geo.baseEnd
    hArenaRet (Nat.le_refl _) hOwnerLt (Nat.lt_trans (by decide : 5950 < 5969) hWide)
    rawInput sR hsR_meta hDstFit
  rcases hRunR with ⟨tR, _, hRunREq, _, _, hDescR, hPackR, _⟩
  have hRRel : VMStateRel rawInput (69 * C.sb + 60) (71 * C.sb) (66 * C.sb + 100)
      (offVMRetain bits hWide) (Phase.initial sR) u3 := by
    refine ⟨by rw [hu3PC]; simp [Phase.initial, sR], ?_, ?_, ?_, hsR_reg, ?_, ?_⟩
    · change (image u3).reg 10 = _; rw [hu3Img]; exact hSR.2.2.2.2.1
    · change (image u3).reg 11 = _; rw [hu3Img]; exact hSR.2.2.2.2.2.1
    · change (image u3).reg 12 = _; rw [hu3Img]; exact hSR.2.2.2.2.2.2.1
    · intro j hj
      rw [hu3Fr _ (by unfold scTable; omega) (by unfold scDst; omega) (by unfold scPayWords; omega) (Or.inr (by dsimp [vOwnerIn] at *; omega)),
        hu2In j hj]
    · intro j hj
      rw [hu3Fr _ (by unfold scTable; omega) (by unfold scDst; omega) (by unfold scPayWords; omega) (Or.inr (by omega)),
        hu2Work j hj]
      simp [Phase.initial, sR]
  have hRRoom : offVMRetain bits hWide + vmStride * (vRetainCode hw hWide hW5k).size ≤ code.size := by
    have hEqOff : offVMRetain bits hWide + vmStride * 218 = offPrepDesc bits hWide := rfl
    rw [vRetainCode_size_const, hCodeSz, hEqOff]; omega
  rw [← vRetainCode_eq hw hWide hW5k] at hRunREq
  obtain ⟨wVMR, tRet, hwVMRLe, hTRet, htRetPC, htRetReg, _, _, htRetWork, htRetFr⟩ :=
    run_compileVM h24 (by decide : 16 ≤ 17) (offVMRetain bits hWide) (offPrepDesc bits hWide)
      hPl.vRetain hRRoom hPrepDescLt rawInput C.input
      (by dsimp [vOwnerIn]; omega) (by dsimp [vOwnerCap]; rw [hSbEq]; omega) (by omega) hWCLt
      (Or.inl (by omega)) (Or.inr (by dsimp [vOwnerIn]; omega)) (Or.inl (by omega))
      hRRel hRunREq
  have htRetSz : tRet.data.size = workCap := tRet.data_size
  have htRetLow : ∀ a, a ≠ 64 * C.sb + scTable → a ≠ 64 * C.sb + scDst → a ≠ 64 * C.sb + scPayWords →
      a < 66 * C.sb + 100 → tRet.data[a]? = tPre.data[a]? := fun a h1 h2 h3 ha => by
    rw [htRetFr a (Or.inl ha) (Or.inl (by omega)), hu3Fr a h1 h2 h3 (Or.inl ha), hu2Low a ha]
  have htRetScrCell : ∀ a v, a < 21 →
      (eval (setupRetainOps (bits := bits) hWide) (image u2)).cell (64 * C.sb + a) = some v →
      (tRet.data[64 * C.sb + a]?).map Fin.val = some v := by
    intro a v ha hv
    rw [htRetFr _ (Or.inl (by omega)) (Or.inl (by omega)), ← image_cell_eq, hu3Img, hv]
  have hPayWordsEq : payWords = RamOwnerRetention.payloadWords (lookupSpans X) := by
    rw [RamOwnerRetention.lookupSpans_words X]
    change payWords = RamQuotientArena.extraWords fSz + 8 * nD + 5 * fSz + 19
    rw [extraWords_eq fSz]
    dsimp only [payWords]
    omega
  have hBoundBR : ((setupLookupOps (bits := bits) hWide).length + 1) + wVMB +
      ((setupRetainOps (bits := bits) hWide).length + 1) + wVMR ≤
      2700 + 444018210 * (nD * OracleContract.L nD) + 60 * payWords := by
    have b1 := setupLookupOps_len_le hWide
    have b2 := setupRetainOps_len_le hWide
    have hwB' : wVMB ≤ 10 * wB := by unfold vmStride at hwVMBLe; exact hwVMBLe
    have hwR' : wVMR ≤ 10 * (6 * RamOwnerRetention.payloadWords (lookupSpans X) + 178) := by
      unfold vmStride at hwVMRLe; exact hwVMRLe
    rw [← hPayWordsEq] at hwR'
    have buildBound : wB ≤ 59 + 44401821 * (nD * OracleContract.L nD) := hwBLe
    omega
  refine ⟨tRet, tB, _, hBoundBR, ((hU1.append hU2).append hU3).append hTRet, htRetPC, htRetSz,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPayWordsEq⟩
  · change (readReg tRet rZero).val = 0
    rw [htRetReg rZero (by decide)]
    change (image u3).reg 0 = _
    rw [hu3Img]
    exact hSR.2.1
  · change (readReg tRet rOne).val = 1
    rw [htRetReg rOne (by decide)]
    change (image u3).reg 1 = _
    rw [hu3Img]
    exact hSR.2.2.1
  · change (readReg tRet rN).val = 64 * C.sb
    rw [htRetReg rN (by decide)]
    change (image u3).reg 2 = _
    rw [hu3Img]
    exact hSR.2.2.2.1
  · exact htRetScrCell scTable table (by unfold scTable; omega) hSR.2.2.2.2.2.2.2.1
  · exact htRetScrCell scDst dst (by unfold scDst; omega) hSR.2.2.2.2.2.2.2.2.1
  · exact htRetScrCell scPayWords payWords (by unfold scPayWords; omega) hSR.2.2.2.2.2.2.2.2.2.1
  · intro addr ha
    exact htRetLow addr (by unfold scTable; omega) (by unfold scDst; omega) (by unfold scPayWords; omega) (by omega)
  · intro addr hlo hhi h1 h2 h3
    exact htRetLow addr h1 h2 h3 (by omega)
  · exact hPrepB
  · refine descriptors_of_copy hDescR (fun j hj => ?_)
    have hjO : table + j < vOwnerCap workCap := by
      have hlen : (lookupSpans X).length = 8 := by simp [lookupSpans]
      rw [hlen] at hj; rw [hOwnerCap]; have := extraWords_eq fSz; have := RamOwnerExitHandoff.payloadSize_eq H fSz; omega
    rw [show 71 * C.sb + table + j = 71 * C.sb + (table + j) by omega, htRetWork _ hjO]
    exact (Array.getElem?_eq_getElem (by rw [tR.data_size]; exact hjO)).symm
  · have localPack : RamOwnerRetention.PackedAt tB.data tR.data dst (lookupSpans X) := hPackR
    refine packedAt_of_copy localPack (outBase := 71 * C.sb + dst) (fun j hj => ?_)
    have hPayFitLocal : dst + payWords ≤ vOwnerCap workCap := by
      have payGeometry : payWords = RamQuotientArena.extraWords fSz + 8 * nD + 5 * fSz + 19 :=
        hPayWordsEq.trans (RamOwnerRetention.lookupSpans_words X)
      calc
        dst + payWords = dst + (RamQuotientArena.extraWords fSz + 8 * nD + 5 * fSz + 19) :=
          congrArg (dst + ·) payGeometry
        _ ≤ vOwnerCap workCap := by simpa only [Nat.add_assoc] using hDstFit
    have hjO : dst + j < vOwnerCap workCap :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hPayWordsEq.symm ▸ hj) dst) hPayFitLocal
    rw [Nat.add_assoc, htRetWork _ hjO]
    exact (Array.getElem?_eq_getElem (by rw [tR.data_size]; exact hjO)).symm

private theorem step_large_steps_bound
    {steps workPre wBR payWords nD mD fSz b1 b2 b3 b4 Lnd Lcn lus d : Nat}
    (hLarge : 3 ≤ nD) (hfSz : fSz ≤ nD + 1) (hPw : payWords = 16026 * fSz + 8 * nD + 5969)
    (hInvB : steps ≤ 100 + 200 * d + 446600000 * (lus * Lcn))
    (hPreB : workPre ≤ 800 + 40 * mD + 1000010 * ((nD + mD + 1) * Lnd))
    (hBRB : wBR ≤ 2700 + 444018210 * (nD * Lnd) + 60 * payWords)
    (hb1 : b1 ≤ 40) (hb2 : b2 ≤ 40) (hb3 : b3 ≤ 40) (hb4 : b4 ≤ 40)
    (hLmono : Lnd ≤ Lcn) (hL1 : 1 ≤ Lcn) :
    steps + (workPre + wBR + (b1 + 1) + (7 * 16 + 3) + (b2 + 1) + (7 * payWords + 3) +
      (b3 + 1) + (b4 + 1)) ≤
      100 + 200 * (d + 1) + 446600000 * ((lus + (nD + mD + 1)) * Lcn) := by
  have hLnD : nD * Lnd ≤ (nD + mD + 1) * Lcn := Nat.mul_le_mul (by omega) hLmono
  have hLsum : (nD + mD + 1) * Lnd ≤ (nD + mD + 1) * Lcn := Nat.mul_le_mul_left _ hLmono
  have hMulPre : 1000010 * ((nD + mD + 1) * Lnd) ≤ 1000010 * ((nD + mD + 1) * Lcn) :=
    Nat.mul_le_mul_left _ hLsum
  have hMulB : 444018210 * (nD * Lnd) ≤ 444018210 * ((nD + mD + 1) * Lcn) :=
    Nat.mul_le_mul_left _ hLnD
  have hPayBnd : payWords ≤ 23371 * nD := by rw [hPw]; omega
  have hPayL : nD ≤ (nD + mD + 1) * Lcn :=
    Nat.le_trans (by omega : nD ≤ nD + mD + 1) (Nat.le_mul_of_pos_right _ hL1)
  have hPayMul : 67 * payWords ≤ 1565857 * ((nD + mD + 1) * Lcn) :=
    Nat.le_trans (by omega : 67 * payWords ≤ 1565857 * nD) (Nat.mul_le_mul_left _ hPayL)
  have hMisc : 800 + 40 * mD + 2700 + (b1 + b2 + b3 + b4 + 122) ≤ 14000 * ((nD + mD + 1) * Lcn) :=
    Nat.le_trans (by omega : 800 + 40 * mD + 2700 + (b1 + b2 + b3 + b4 + 122) ≤ 14000 * (nD + mD + 1))
      (Nat.mul_le_mul_left 14000 (Nat.le_mul_of_pos_right (nD + mD + 1) hL1))
  rw [Nat.add_mul, Nat.mul_add]
  omega

private theorem step_large_copyDir {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s tPre tRet : State (layout16 bits inputCap workCap hi hw)}
    {d steps retCur table dst payWords : Nat}
    (hInv : OwnerInv C s d steps retCur)
    (hdLt : d < C.Q)
    (hTableBnd : table < 56 * C.sb)
    (hDstBnd : dst < 56 * C.sb)
    (hDstPayEnd : dst + payWords ≤ 56 * C.sb)
    (hRetNextLt : retCur + 16 + payWords < 64 * C.sb)
    (htPreLow : ∀ addr, addr < 64 * C.sb → tPre.data[addr]? = s.data[addr]?)
    (htPreScr : ∀ a, 64 * C.sb ≤ a → a < 64 * C.sb + 21 →
      a ≠ 64 * C.sb + scND → a ≠ 64 * C.sb + scMD → a ≠ 64 * C.sb + scQStart →
      tPre.data[a]? = s.data[a]?)
    (htRetPC : tRet.pc = offPrepDesc bits C.hWide)
    (htRetSz : tRet.data.size = workCap)
    (htRetR0 : (reg tRet rZero).val = 0)
    (htRetR1 : (reg tRet rOne).val = 1)
    (htRetRN : (reg tRet rN).val = 64 * C.sb)
    (hScrTab : (tRet.data[64 * C.sb + scTable]?).map Fin.val = some table)
    (hScrDst : (tRet.data[64 * C.sb + scDst]?).map Fin.val = some dst)
    (hScrPW : (tRet.data[64 * C.sb + scPayWords]?).map Fin.val = some payWords)
    (htRetLow : ∀ addr, addr < 64 * C.sb → tRet.data[addr]? = tPre.data[addr]?)
    (htRetScr : ∀ a, 64 * C.sb ≤ a → a < 64 * C.sb + 21 →
      a ≠ 64 * C.sb + scTable → a ≠ 64 * C.sb + scDst → a ≠ 64 * C.sb + scPayWords →
      tRet.data[a]? = tPre.data[a]?) :
    ∃ (s' : State (layout16 bits inputCap workCap hi hw)),
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input
        (((prepDescCopyOps (bits := bits) C.hWide).length + 1) + (7 * 16 + 3) +
         ((prepPayCopyOps (bits := bits) C.hWide).length + 1) + (7 * payWords + 3) +
         ((dirUpdateOps (bits := bits) C.hWide).length + 1) + ((nextIterOps (bits := bits) C.hWide).length + 1)) tRet s' ∧
      s'.pc = offIter bits C.hWide ∧
      s'.data.size = workCap ∧
      (reg s' rZero).val = 0 ∧ (reg s' rOne).val = 1 ∧ (reg s' rN).val = 64 * C.sb ∧
      (s'.data[64 * C.sb + scD]?).map Fin.val = some (d + 1) ∧
      (s'.data[64 * C.sb + scDirPtr]?).map Fin.val = some (C.sb + C.dirRel + 2 * (d + 1)) ∧
      (s'.data[64 * C.sb + scRetCur]?).map Fin.val = some (retCur + 16 + payWords) ∧
      (s'.data[C.sb + C.dirRel + 2 * d]?).map Fin.val = some retCur ∧
      (s'.data[C.sb + C.dirRel + 2 * d + 1]?).map Fin.val = some (retCur + 16) ∧
      (∀ j < 16, s'.data[retCur + j]? = tRet.data[71 * C.sb + table + j]?) ∧
      (∀ j < payWords, s'.data[retCur + 16 + j]? = tRet.data[71 * C.sb + dst + j]?) ∧
      (∀ a, C.retBase ≤ a → a < retCur → s'.data[a]? = s.data[a]?) ∧
      (∀ a, a < C.sb + C.dirRel + 2 * d → s'.data[a]? = s.data[a]?) ∧
      (∀ a, C.sb + C.dirRel + 2 * d + 2 ≤ a → a < retCur → s'.data[a]? = s.data[a]?) ∧
      (∀ a, 64 * C.sb ≤ a → a < 64 * C.sb + 21 →
        a ≠ 64 * C.sb + scND → a ≠ 64 * C.sb + scMD → a ≠ 64 * C.sb + scQStart →
        a ≠ 64 * C.sb + scTable → a ≠ 64 * C.sb + scDst → a ≠ 64 * C.sb + scPayWords →
        a ≠ 64 * C.sb + scRetCur → a ≠ 64 * C.sb + scD → a ≠ 64 * C.sb + scDirPtr →
        s'.data[a]? = s.data[a]?) := by
  have hWide := C.hWide; have hW5k := C.hW5k; have hWCLt := C.hWCLt
  have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hDirLe : C.dirRel ≤ 776 * C.n + 796 := C.dirRel_le
  have hRetLt : C.retBase < 4 * C.sb := C.retBase_lt
  have hRetDir : C.sb + C.dirRel + 2 * C.Q ≤ retCur := hInv.retBase_le
  have hDirEndLt : C.sb + C.dirRel + 2 * C.Q < 64 * C.sb := by
    change C.retBase < 64 * C.sb; omega
  have hRet16 : retCur + 16 < 64 * C.sb := by omega
  have hRetScr : ∀ a, 64 * C.sb ≤ a → a < 64 * C.sb + 21 →
      a ≠ 64 * C.sb + scND → a ≠ 64 * C.sb + scMD → a ≠ 64 * C.sb + scQStart →
      a ≠ 64 * C.sb + scTable → a ≠ 64 * C.sb + scDst → a ≠ 64 * C.sb + scPayWords →
      tRet.data[a]? = s.data[a]? := fun a h1 h2 hnd hmd hqs htb hds hpw => by
    rw [htRetScr a h1 h2 htb hds hpw, htPreScr a h1 h2 hnd hmd hqs]
  have htRetSb : (tRet.data[64 * C.sb + scSb]?).map Fin.val = some C.sb := by
    rw [hRetScr _ (by unfold scSb; omega) (by unfold scSb; omega)
      (by unfold scSb scND; omega) (by unfold scSb scMD; omega) (by unfold scSb scQStart; omega)
      (by unfold scSb scTable; omega) (by unfold scSb scDst; omega) (by unfold scSb scPayWords; omega)]
    exact hInv.scrSb
  have htRetWorkVM : (tRet.data[64 * C.sb + scWorkBaseVM]?).map Fin.val = some (67 * C.sb) := by
    rw [hRetScr _ (by unfold scWorkBaseVM; omega) (by unfold scWorkBaseVM; omega)
      (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega)
      (by unfold scWorkBaseVM scTable; omega) (by unfold scWorkBaseVM scDst; omega) (by unfold scWorkBaseVM scPayWords; omega)]
    exact hInv.scrWorkBaseVM
  have htRetRetCur : (tRet.data[64 * C.sb + scRetCur]?).map Fin.val = some retCur := by
    rw [hRetScr _ (by unfold scRetCur; omega) (by unfold scRetCur; omega)
      (by unfold scRetCur scND; omega) (by unfold scRetCur scMD; omega) (by unfold scRetCur scQStart; omega)
      (by unfold scRetCur scTable; omega) (by unfold scRetCur scDst; omega) (by unfold scRetCur scPayWords; omega)]
    exact hInv.scrRetCur
  let code := realOwnerCode (hi := hi) hw hWide hW5k
  have hCodeSz : code.size = offHalt bits hWide + 1 := hPl.code_size
  have hOc := off_le_chain hWide
  have hCopyDescLt : offCopyDesc bits hWide < code.size := by rw [hCodeSz]; omega
  have hPrepDescB : offPrepDesc bits hWide + ((prepDescCopyOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offCopyDesc at hCopyDescLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hCopyDescLt
  have hCopyDescB : offCopyDesc bits hWide + 9 ≤ code.size := by rw [hCodeSz]; omega
  have hPrepPayLt : offPrepPay bits hWide < code.size := by rw [hCodeSz]; omega
  have hCopyPayLt : offCopyPay bits hWide < code.size := by rw [hCodeSz]; omega
  have hPrepPayB : offPrepPay bits hWide + ((prepPayCopyOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offCopyPay at hCopyPayLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hCopyPayLt
  have hCopyPayB : offCopyPay bits hWide + 9 ≤ code.size := by rw [hCodeSz]; omega
  have hDirUpdLt : offDirUpd bits hWide < code.size := by rw [hCodeSz]; omega
  have hNextIterLt : offNextIter bits hWide < code.size := by rw [hCodeSz]; omega
  have hDirUpdB : offDirUpd bits hWide + ((dirUpdateOps (bits := bits) hWide).length + 1) ≤ code.size := by
    unfold offNextIter at hNextIterLt; rw [← Nat.add_assoc]; exact Nat.le_of_lt hNextIterLt
  have hPD := prepDescCopyOps_spec C hTableBnd hRet16 htRetR0 htRetR1 htRetRN htRetWorkVM htRetSb hScrTab htRetRetCur
  obtain ⟨u1, hU1, hu1PC, hu1Sz0, hu1Img⟩ := steps_opsBlock C.input hPl.pPrepDesc hPrepDescB hCopyDescLt htRetPC hPD.1
  have hu1Data : u1.data = tRet.data := Array.ext_getElem? fun a => getElem?_eq_of_map_fin_val (by
    have := image_cell_eq u1 a; rw [hu1Img, hPD.2.2.2.2.2.2.2, image_cell_eq] at this; exact this.symm)
  obtain ⟨u2, hU2, hu2PC, hu2Sz, hu2Keep, hu2Copy, hu2Fr⟩ :=
    steps_copyBlock C.input hPl.pCopyDesc hCopyDescB hPrepPayLt
      (srcBase := 71 * C.sb + table) (dstBase := retCur) (len := 16)
      (by omega) (by omega) (Or.inr (by omega)) hu1PC
      (by change (image u1).reg 0 = _; rw [hu1Img]; exact hPD.2.1)
      (by change (image u1).reg 1 = _; rw [hu1Img]; exact hPD.2.2.1)
      (by change (image u1).reg 3 = _; rw [hu1Img]; exact hPD.2.2.2.2.1)
      (by change (image u1).reg 4 = _; rw [hu1Img]; exact hPD.2.2.2.2.2.1)
      (by change (image u1).reg 5 = _; rw [hu1Img]; exact hPD.2.2.2.2.2.2.1)
  have hu2R0 : (reg u2 rZero).val = 0 := by rw [hu2Keep rZero (by decide) (by decide) (by decide)]; change (image u1).reg 0 = _; rw [hu1Img]; exact hPD.2.1
  have hu2R1 : (reg u2 rOne).val = 1 := by rw [hu2Keep rOne (by decide) (by decide) (by decide)]; change (image u1).reg 1 = _; rw [hu1Img]; exact hPD.2.2.1
  have hu2RN : (reg u2 rN).val = 64 * C.sb := by rw [hu2Keep rN (by decide) (by decide) (by decide)]; change (image u1).reg 2 = _; rw [hu1Img]; exact hPD.2.2.2.1
  have hu2_nonRet : ∀ a, a < retCur ∨ retCur + 16 ≤ a → u2.data[a]? = tRet.data[a]? := fun a ha => by
    rw [hu2Fr a ha, hu1Data]
  have hPP := prepPayCopyOps_spec C (payWords := payWords) hDstBnd hRet16 (by omega) hu2R0 hu2R1 hu2RN
    (by rw [hu2_nonRet _ (Or.inr (by unfold scWorkBaseVM; omega))]; exact htRetWorkVM)
    (by rw [hu2_nonRet _ (Or.inr (by unfold scSb; omega))]; exact htRetSb)
    (by rw [hu2_nonRet _ (Or.inr (by unfold scDst; omega))]; exact hScrDst)
    (by rw [hu2_nonRet _ (Or.inr (by unfold scRetCur; omega))]; exact htRetRetCur)
    (by rw [hu2_nonRet _ (Or.inr (by unfold scPayWords; omega))]; exact hScrPW)
  obtain ⟨u3, hU3, hu3PC, hu3Sz0, hu3Img⟩ := steps_opsBlock C.input hPl.pPrepPay hPrepPayB hCopyPayLt hu2PC hPP.1
  have hu3Data : u3.data = u2.data := Array.ext_getElem? fun a => getElem?_eq_of_map_fin_val (by
    have := image_cell_eq u3 a; rw [hu3Img, hPP.2.2.2.2.2.2.2, image_cell_eq] at this; exact this.symm)
  obtain ⟨u4, hU4, hu4PC, hu4Sz, hu4Keep, hu4Copy, hu4Fr⟩ :=
    steps_copyBlock C.input hPl.pCopyPay hCopyPayB hDirUpdLt
      (srcBase := 71 * C.sb + dst) (dstBase := retCur + 16) (len := payWords)
      (by omega) (by omega) (Or.inr (by omega)) hu3PC
      (by change (image u3).reg 0 = _; rw [hu3Img]; exact hPP.2.1)
      (by change (image u3).reg 1 = _; rw [hu3Img]; exact hPP.2.2.1)
      (by change (image u3).reg 3 = _; rw [hu3Img]; exact hPP.2.2.2.2.1)
      (by change (image u3).reg 4 = _; rw [hu3Img]; exact hPP.2.2.2.2.2.1)
      (by change (image u3).reg 5 = _; rw [hu3Img]; exact hPP.2.2.2.2.2.2.1)
  have hu4R0 : (reg u4 rZero).val = 0 := by rw [hu4Keep rZero (by decide) (by decide) (by decide)]; change (image u3).reg 0 = _; rw [hu3Img]; exact hPP.2.1
  have hu4R1 : (reg u4 rOne).val = 1 := by rw [hu4Keep rOne (by decide) (by decide) (by decide)]; change (image u3).reg 1 = _; rw [hu3Img]; exact hPP.2.2.1
  have hu4RN : (reg u4 rN).val = 64 * C.sb := by rw [hu4Keep rN (by decide) (by decide) (by decide)]; change (image u3).reg 2 = _; rw [hu3Img]; exact hPP.2.2.2.1
  have hu4_nonPay : ∀ a, a < retCur + 16 ∨ retCur + 16 + payWords ≤ a → u4.data[a]? = u2.data[a]? := fun a ha => by
    rw [hu4Fr a ha, hu3Data]
  have hDU := dirUpdateOps_spec C hdLt hRetNextLt hu4R0 hu4R1 hu4RN
    (by rw [hu4_nonPay _ (Or.inr (by unfold scRetCur; omega)), hu2_nonRet _ (Or.inr (by unfold scRetCur; omega))]; exact htRetRetCur)
    (by rw [hu4_nonPay _ (Or.inr (by unfold scDirPtr; omega)), hu2_nonRet _ (Or.inr (by unfold scDirPtr; omega)),
          hRetScr _ (by unfold scDirPtr; omega) (by unfold scDirPtr; omega)
            (by unfold scDirPtr scND; omega) (by unfold scDirPtr scMD; omega) (by unfold scDirPtr scQStart; omega)
            (by unfold scDirPtr scTable; omega) (by unfold scDirPtr scDst; omega) (by unfold scDirPtr scPayWords; omega)]; exact hInv.scrDirPtr)
    (by rw [hu4_nonPay _ (Or.inr (by unfold scPayWords; omega)), hu2_nonRet _ (Or.inr (by unfold scPayWords; omega))]; exact hScrPW)
  obtain ⟨u5, hU5, hu5PC, hu5Sz0, hu5Img⟩ := steps_opsBlock C.input hPl.pDirUpd hDirUpdB hNextIterLt hu4PC hDU.1
  have hu5Sz : u5.data.size = workCap := by rw [hu5Sz0, hu4Sz]
  have hu5R0 : (reg u5 rZero).val = 0 := by change (image u5).reg 0 = _; rw [hu5Img]; exact hDU.2.1
  have hu5R1 : (reg u5 rOne).val = 1 := by change (image u5).reg 1 = _; rw [hu5Img]; exact hDU.2.2.1
  have hu5RN : (reg u5 rN).val = 64 * C.sb := by change (image u5).reg 2 = _; rw [hu5Img]; exact hDU.2.2.2.1
  have hu5Fr : ∀ a, a ≠ C.sb + C.dirRel + 2 * d → a ≠ C.sb + C.dirRel + 2 * d + 1 →
      a ≠ 64 * C.sb + scRetCur → u5.data[a]? = u4.data[a]? := fun a h1 h2 h3 =>
    getElem?_eq_of_map_fin_val (by
      have := image_cell_eq u5 a; rw [hu5Img, hDU.2.2.2.2.2.2.2 a h1 h2 h3, image_cell_eq] at this; exact this.symm)
  have hu5Cell : ∀ a, (u5.data[a]?).map Fin.val =
      (eval (dirUpdateOps (bits := bits) hWide) (image u4)).cell a := fun a => by
    rw [← image_cell_eq, hu5Img]
  have hu5ScrD : (u5.data[64 * C.sb + scD]?).map Fin.val = some d := by
    rw [hu5Fr _ (by unfold scD; omega) (by unfold scD; omega) (by unfold scD scRetCur; omega),
      hu4_nonPay _ (Or.inr (by unfold scD; omega)), hu2_nonRet _ (Or.inr (by unfold scD; omega)),
      hRetScr _ (by unfold scD; omega) (by unfold scD; omega)
        (by unfold scD scND; omega) (by unfold scD scMD; omega) (by unfold scD scQStart; omega)
        (by unfold scD scTable; omega) (by unfold scD scDst; omega) (by unfold scD scPayWords; omega)]
    exact hInv.scrD
  have hu5ScrDir : (u5.data[64 * C.sb + scDirPtr]?).map Fin.val = some (C.sb + C.dirRel + 2 * d) := by
    rw [hu5Fr _ (by unfold scDirPtr; omega) (by unfold scDirPtr; omega) (by unfold scDirPtr scRetCur; omega),
      hu4_nonPay _ (Or.inr (by unfold scDirPtr; omega)), hu2_nonRet _ (Or.inr (by unfold scDirPtr; omega)),
      hRetScr _ (by unfold scDirPtr; omega) (by unfold scDirPtr; omega)
        (by unfold scDirPtr scND; omega) (by unfold scDirPtr scMD; omega) (by unfold scDirPtr scQStart; omega)
        (by unfold scDirPtr scTable; omega) (by unfold scDirPtr scDst; omega) (by unfold scDirPtr scPayWords; omega)]
    exact hInv.scrDirPtr
  obtain ⟨s', hNext, hs'PC, hs'Sz, hs'R0, hs'R1, hs'RN, hs'D, hs'Dir, hs'Fr⟩ :=
    nextIterOps_step C hPl hdLt hu5Sz hu5PC hu5R0 hu5R1 hu5RN hu5ScrD hu5ScrDir
  refine ⟨s', ?_,
    hs'PC, hs'Sz, hs'R0, hs'R1, hs'RN, hs'D, hs'Dir, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using ((((hU1.append hU2).append hU3).append hU4).append hU5).append hNext
  · rw [hs'Fr _ (by unfold scRetCur scD; omega) (by unfold scRetCur scDirPtr; omega), hu5Cell]; exact hDU.2.2.2.2.2.2.1
  · rw [hs'Fr _ (by unfold scD; omega) (by unfold scDirPtr; omega), hu5Cell]; exact hDU.2.2.2.2.1
  · rw [hs'Fr _ (by unfold scD; omega) (by unfold scDirPtr; omega), hu5Cell]; exact hDU.2.2.2.2.2.1
  · intro j hj
    rw [hs'Fr _ (by unfold scD; omega) (by unfold scDirPtr; omega),
      hu5Fr _ (by omega) (by omega) (by unfold scRetCur; omega),
      hu4_nonPay _ (Or.inl (by omega)), hu2Copy j hj, hu1Data]
  · intro j hj
    rw [hs'Fr _ (by unfold scD; omega) (by unfold scDirPtr; omega),
      hu5Fr _ (by omega) (by omega) (by unfold scRetCur; omega),
      hu4Copy j hj, hu3Data, hu2_nonRet _ (Or.inr (by omega))]
  · intro a ha1 ha2
    rw [hs'Fr a (by unfold scD; omega) (by unfold scDirPtr; omega),
      hu5Fr a (by dsimp [OwnerLoopCtx.retBase] at ha1; omega) (by dsimp [OwnerLoopCtx.retBase] at ha1; omega) (by unfold scRetCur; omega),
      hu4_nonPay a (Or.inl (by omega)), hu2_nonRet a (Or.inl ha2), htRetLow a (by omega), htPreLow a (by omega)]
  · intro a ha
    rw [hs'Fr a (by unfold scD; omega) (by unfold scDirPtr; omega),
      hu5Fr a (by omega) (by omega) (by unfold scRetCur; omega),
      hu4_nonPay a (Or.inl (by omega)), hu2_nonRet a (Or.inl (by omega)), htRetLow a (by omega), htPreLow a (by omega)]
  · intro a ha1 ha2
    rw [hs'Fr a (by unfold scD; omega) (by unfold scDirPtr; omega),
      hu5Fr a (by omega) (by omega) (by unfold scRetCur; omega),
      hu4_nonPay a (Or.inl (by omega)), hu2_nonRet a (Or.inl ha2), htRetLow a (by omega), htPreLow a (by omega)]
  · intro a h1 h2 hnd hmd hqs htb hds hpw hrc hd hdp
    rw [hs'Fr a hd hdp, hu5Fr a (by omega) (by omega) hrc, hu4_nonPay a (Or.inr (by omega)),
      hu2_nonRet a (Or.inr (by omega)), hRetScr a h1 h2 hnd hmd hqs htb hds hpw]

private theorem step_large_iter {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {d steps retCur : Nat} (hInv : OwnerInv C s d steps retCur)
    (hdLt : d < C.Q) (hLarge : 3 ≤ (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount) :
    ∃ s' steps' retCur',
      Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input steps' s s' ∧
      OwnerInv C s' (d + 1) (steps + steps') retCur' := by
  let dFin : Fin C.Q := ⟨d, hdLt⟩
  let H := C.S.ramQuotient dFin
  let nD := H.vertexCount
  let mD := H.arcCount
  have hWide := C.hWide; have hW5k := C.hW5k; have hWCLt := C.hWCLt
  have hScrFit := C.scrFits.1; have hBig := C.scrFits.2.1
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hSbEq : vSb workCap = C.sb := C.sb_eq_vSb.symm
  have hDirLe : C.dirRel ≤ 776 * C.n + 796 := C.dirRel_le
  have hRetLt : C.retBase < 4 * C.sb := C.retBase_lt
  have hDirEndLt : C.sb + C.dirRel + 2 * C.Q < 64 * C.sb := by
    change C.retBase < 64 * C.sb; omega
  have hnD : nD ≤ C.n := dense_vertexCount_le C dFin
  have hmD : mD ≤ C.g'.arcCount := by
    have hM : H.arcCount = (C.S.emittedArcs dFin).length := ramQuotient_arcCount_eq C.S dFin
    have hQ : qStartFn C.S (dFin.val + 1) ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S (dFin.val + 1)
    have hS := RamQuotientEmitter.qStartFn_succ C.S dFin.isLt
    rw [show (⟨dFin.val, dFin.isLt⟩ : Fin C.Q) = dFin from rfl] at hS
    dsimp only [mD]
    omega
  obtain ⟨tPre, workPre, rawInput, rank, F, origin, data8, sweep, hRankArc, CS, banks,
      hwPreB, hsPre, htPrePC, htPreSz, htPreR0, htPreR1, htPreRN, htPreLow, htPreScr,
      hRaw, hInSlice, hdata8Sz, hWorkSlice, hNLe, h2DLe, hAfterForest, hAfterExit, hArena, hMeta⟩ :=
    step_large_preVM C hPl hInv hdLt hLarge
  obtain ⟨tRet, tB, wBR, hwBRB, hsBR, htRetPC, htRetSz, htRetR0, htRetR1, htRetRN,
      hScrTab, hScrDst, hScrPW, htRetLow, htRetScr, hPrepB, hDescRet, hPackRet, hPayWordsEq⟩ :=
    step_large_buildRetainVM C hPl hLarge sweep CS banks (hoff0 := rfl) htPrePC htPreSz htPreR0 htPreR1 htPreRN
      (by rw [htPreScr _ (by unfold scSb; omega) (by unfold scSb; omega) (by unfold scSb scND; omega) (by unfold scSb scMD; omega) (by unfold scSb scQStart; omega)]; exact hInv.scrSb)
      (by rw [htPreScr _ (by unfold scWorkBaseVM; omega) (by unfold scWorkBaseVM; omega) (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega)]; exact hInv.scrWorkBaseVM)
      (by rw [htPreScr _ (by unfold scRegBaseVM; omega) (by unfold scRegBaseVM; omega) (by unfold scRegBaseVM scND; omega) (by unfold scRegBaseVM scMD; omega) (by unfold scRegBaseVM scQStart; omega)]; exact hInv.scrRegBaseVM)
      hRaw hInSlice hdata8Sz hWorkSlice hNLe hAfterForest hMeta hArena
  -- CopyBack + DirUpdate + NextIter
  let fSz := CS.built.bundle.F.size
  let N := sweep.reader.out.tables.next
  let width : 1 + 18 * nD < 2 ^ bits := by
    have := C.sb_ge; have := C.workCap_mul; dsimp only [H, nD, dFin, OwnerLoopCtx.n, OwnerLoopCtx.m] at *; omega
  let offset0 := RamOwnerExitEntry.tableAt (RamForestProgram.RawBuild.rawWorkCap nD mD)
    (RetainedProperLoss.packWordColumns sweep.reader width).wordCount mD + 16 + workCap / 64
  let mFloor := offset0 + 19 * N + 6 * nD
  let table := mFloor + (16021 * fSz + 5950)
  let dst := table + 16
  let payWords := 16026 * fSz + 8 * nD + 5969
  have hfSzEq : fSz = N := CS.built.bundle.G.size_eq
  have hfSzLe : fSz ≤ nD + 1 := by rw [hfSzEq]; exact hNLe
  have ⟨hCurBound, hRetNextLt⟩ := large_retCur_next_bound C hdLt hLarge hfSzLe hInv.retCur_bound
  have hRetEndLe : retCur + 16 + payWords ≤ 64 * C.sb := Nat.le_of_lt hRetNextLt
  have hEx := extraWords_eq fSz
  have hPs := RamOwnerExitHandoff.payloadSize_eq H fSz
  have hArenaMF : mFloor + extraWords fSz + 16 + payloadSize H fSz ≤ 56 * C.sb := hArena
  have hTableBnd : table < 56 * C.sb := by
    have h1 : mFloor + extraWords fSz < mFloor + extraWords fSz + 16 + payloadSize H fSz := by omega
    have h2 := Nat.lt_of_lt_of_le h1 hArenaMF
    simpa only [table, ← hEx] using h2
  have hDstBnd : dst < 56 * C.sb := by
    have h1 : mFloor + extraWords fSz + 16 < mFloor + extraWords fSz + 16 + payloadSize H fSz := by omega
    have h2 := Nat.lt_of_lt_of_le h1 hArenaMF
    simpa only [dst, table, ← hEx] using h2
  have hDstPayEnd : dst + payWords ≤ 56 * C.sb := by
    rw [hPs] at hArenaMF
    have hEq : dst + payWords = mFloor + extraWords fSz + 16 + (16026 * fSz + 8 * H.vertexCount + 5969) := by
      dsimp only [dst, table, payWords, nD]; rw [hEx]
    change dst + payWords ≤ 56 * C.sb
    rw [hEq]
    exact hArenaMF
  have geo := RamOwnerExitHandoff.geometry banks hAfterForest (Nat.le_refl _)
  have hOwnerCap : vOwnerCap workCap = 56 * C.sb := by unfold vOwnerCap; rw [C.sb_eq_vSb.symm]
  have hOwnerLt : vOwnerCap workCap < 2 ^ bits := by
    have := C.hWCLt; have := C.sb_ge; have := C.workCap_mul; rw [hOwnerCap]; omega
  let X := fromFloor H CS.built.bundle.F mFloor banks.bases.start banks.records.base.val hLarge
    (Occurrence.ActualBuiltBank.numbering CS.built).positive banks.forestColumns.occupied
    geo.columns geo.maps (Nat.le_trans (by decide : 22 ≤ 33) geo.basesAbove) geo.baseEnd
    (by rw [hOwnerCap]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hArena))
    hOwnerLt
  have fitD : RamWeightedSlices.sliceWords fSz < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) hOwnerLt
  have fitO : RamWeightedSlices.sliceWords (4 * fSz + 1) < 2 ^ bits :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) hOwnerLt
  obtain ⟨s', hsCopyDir, hs'PC, hs'Sz, hs'R0, hs'R1, hs'RN,
      hs'D, hs'Dir, hs'RetCur, hDir0_s', hDir1_s', hDescCopy, hPayCopy, hRet_eq_all,
      hDirPrefix, hDirMid, hs'Scr⟩ :=
    step_large_copyDir C hPl hInv hdLt hTableBnd hDstBnd hDstPayEnd hRetNextLt
      htPreLow htPreScr htRetPC htRetSz htRetR0 htRetR1 htRetRN
      hScrTab hScrDst hScrPW htRetLow htRetScr
  let retCur' := retCur + 16 + payWords
  have hRetDir : C.sb + C.dirRel + 2 * C.Q ≤ retCur := hInv.retBase_le
  have hRetSb : C.sb ≤ retCur := Nat.le_trans (Nat.le_add_right C.sb C.dirRel) (Nat.le_trans (Nat.le_add_right _ (2 * C.Q)) hRetDir)
  have hDesc_s' : Descriptors s'.data retCur (lookupSpans X) := by
    refine descriptors_of_copy hDescRet (fun j hj => ?_)
    have hj16 : j < 16 := by simp [lookupSpans] at hj; omega
    exact hDescCopy j hj16
  have hPack_s' : RamOwnerRetention.PackedAt tB.data s'.data (retCur + 16) (lookupSpans X) := by
    refine packedAt_of_copy hPackRet (fun j hj => ?_)
    rw [← hPayWordsEq] at hj
    exact hPayCopy j hj
  have hRetView_s' : RetainedView tB.data s'.data (retCur + 16) (lookupSpans X) :=
    retainedView_of_packedAt hPack_s'
  have hWitnessD : OwnerRetainedWitness C s'.data retCur' dFin := by
    intro _
    have hVlt : H.vertexCount < 2 ^ bits := by
      have := C.sb_ge; have := C.workCap_mul; have := C.hWCLt
      dsimp only [H, nD, dFin, OwnerLoopCtx.n, OwnerLoopCtx.m] at *; omega
    have hFlt : 4 * fSz + 1 ≤ 2 ^ bits := by
      have := C.sb_ge; have := C.workCap_mul; have := C.hWCLt
      dsimp only [H, nD, dFin, OwnerLoopCtx.n, OwnerLoopCtx.m] at *; omega
    refine ⟨retCur - C.sb, retCur + 16 - C.sb, sweep.rows, sweep.order, sweep.orderSize,
      rank, hLarge, sweep.reader, hRankArc, CS.built, mFloor, banks.bases.start,
      banks.records.base.val, max N C.g'.vertexCount, banks.forestColumns.occupied,
      geo.columns, geo.maps, Nat.le_trans (by decide : 22 ≤ 33) geo.basesAbove, geo.baseEnd,
      by rw [hOwnerCap]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hArena),
      hOwnerLt, fitD, fitO,
      banks.bounds,
      hVlt, hFlt, tB, payWords, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPayWordsEq, ?_, C.hnEq.symm ▸ (Nat.le_max_right N C.g'.vertexCount)⟩
    · exact Nat.le_sub_of_add_le (by have := hInv.retBase_le; dsimp [OwnerLoopCtx.retBase, OwnerLoopCtx.dirRel, OwnerLoopCtx.gtBase] at this ⊢; omega)
    · have : C.sb + (retCur - C.sb) = retCur := Nat.add_sub_of_le hRetSb
      have : C.sb + (retCur + 16 - C.sb) = retCur + 16 := Nat.add_sub_of_le (Nat.le_trans hRetSb (Nat.le_add_right _ 16))
      omega
    · rw [Nat.add_sub_of_le (Nat.le_trans hRetSb (Nat.le_add_right _ 16))]; exact Nat.le_refl _
    · rw [Nat.add_sub_of_le hRetSb]; exact hDir0_s'
    · rw [Nat.add_sub_of_le (Nat.le_trans hRetSb (Nat.le_add_right _ 16))]; exact hDir1_s'
    · exact hPrepB
    · rw [Nat.add_sub_of_le hRetSb]; exact hDesc_s'
    · rw [Nat.add_sub_of_le (Nat.le_trans hRetSb (Nat.le_add_right _ 16))]; exact hRetView_s'
    · intro sp hsp
      have hDirFit56 : X.L.read.drops.directory + 9 ≤ 56 * C.sb :=
        have hoc : vOwnerCap workCap = 56 * C.sb := hOwnerCap
        hoc ▸ X.L.read.drops.dirFit
      have hspLt : sp.start + sp.words ≤ 56 * C.sb :=
        RamOwnerRetention.lookupSpans_before X (Nat.le_trans (Nat.le_add_right _ 9) hDirFit56)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hArenaMF))
          sp hsp
      exact Nat.lt_of_le_of_lt hspLt (hOwnerCap ▸ hOwnerLt)
  have hStepsAll := (hsPre.append hsBR).append hsCopyDir
  have hUnitSucc : largeUnitSum C.S (d + 1) = largeUnitSum C.S d + (nD + mD + 1) := by
    have hNeq : ownerN C.S d = nD := ownerN_eq_vertexCount C.S hdLt
    have hMeq : ownerM C.S d = mD := ownerM_eq_arcCount C.S hdLt
    dsimp only [largeUnitSum]
    rw [hNeq, hMeq, ite_eq_left hLarge]
  have hStepsBnd : steps + (workPre + wBR + (((prepDescCopyOps (bits := bits) C.hWide).length + 1) + (7 * 16 + 3) +
      ((prepPayCopyOps (bits := bits) C.hWide).length + 1) + (7 * payWords + 3) +
      ((dirUpdateOps (bits := bits) C.hWide).length + 1) + ((nextIterOps (bits := bits) C.hWide).length + 1))) ≤
      100 + 200 * (d + 1) + 446600000 * (largeUnitSum C.S (d + 1) * OracleContract.L C.n) := by
    rw [hUnitSucc]
    dsimp only [payWords, nD, mD, H, dFin]
    simpa only [Nat.add_assoc] using step_large_steps_bound hLarge hfSzLe rfl hInv.steps_bound hwPreB hwBRB
      (prepDescCopyOps_len_le hWide) (prepPayCopyOps_len_le hWide)
      (dirUpdateOps_len_le hWide) (nextIterOps_len_le hWide) (L_mono hnD) (one_le_L C.n)
  refine ⟨s', _, retCur', hStepsAll,
    { d_le := hdLt
      pc_eq := hs'PC
      data_sz := hs'Sz
      r0_zero := hs'R0
      r1_one := hs'R1
      rN_scr := hs'RN
      scrN := by rw [hs'Scr _ (by unfold scN; omega) (by unfold scN; omega) (by unfold scN scND; omega) (by unfold scN scMD; omega) (by unfold scN scQStart; omega) (by unfold scN scTable; omega) (by unfold scN scDst; omega) (by unfold scN scPayWords; omega) (by unfold scN scRetCur; omega) (by unfold scN scD; omega) (by unfold scN scDirPtr; omega)]; exact hInv.scrN
      scrM := by rw [hs'Scr _ (by unfold scM; omega) (by unfold scM; omega) (by unfold scM scND; omega) (by unfold scM scMD; omega) (by unfold scM scQStart; omega) (by unfold scM scTable; omega) (by unfold scM scDst; omega) (by unfold scM scPayWords; omega) (by unfold scM scRetCur; omega) (by unfold scM scD; omega) (by unfold scM scDirPtr; omega)]; exact hInv.scrM
      scrRoot := by rw [hs'Scr _ (by unfold scRoot; omega) (by unfold scRoot; omega) (by unfold scRoot scND; omega) (by unfold scRoot scMD; omega) (by unfold scRoot scQStart; omega) (by unfold scRoot scTable; omega) (by unfold scRoot scDst; omega) (by unfold scRoot scPayWords; omega) (by unfold scRoot scRetCur; omega) (by unfold scRoot scD; omega) (by unfold scRoot scDirPtr; omega)]; exact hInv.scrRoot
      scrQ := by rw [hs'Scr _ (by unfold scQ; omega) (by unfold scQ; omega) (by unfold scQ scND; omega) (by unfold scQ scMD; omega) (by unfold scQ scQStart; omega) (by unfold scQ scTable; omega) (by unfold scQ scDst; omega) (by unfold scQ scPayWords; omega) (by unfold scQ scRetCur; omega) (by unfold scQ scD; omega) (by unfold scQ scDirPtr; omega)]; exact hInv.scrQ
      scrTreeBase := by rw [hs'Scr _ (by unfold scTreeBase; omega) (by unfold scTreeBase; omega) (by unfold scTreeBase scND; omega) (by unfold scTreeBase scMD; omega) (by unfold scTreeBase scQStart; omega) (by unfold scTreeBase scTable; omega) (by unfold scTreeBase scDst; omega) (by unfold scTreeBase scPayWords; omega) (by unfold scTreeBase scRetCur; omega) (by unfold scTreeBase scD; omega) (by unfold scTreeBase scDirPtr; omega)]; exact hInv.scrTreeBase
      scrEmitBase := by rw [hs'Scr _ (by unfold scEmitBase; omega) (by unfold scEmitBase; omega) (by unfold scEmitBase scND; omega) (by unfold scEmitBase scMD; omega) (by unfold scEmitBase scQStart; omega) (by unfold scEmitBase scTable; omega) (by unfold scEmitBase scDst; omega) (by unfold scEmitBase scPayWords; omega) (by unfold scEmitBase scRetCur; omega) (by unfold scEmitBase scD; omega) (by unfold scEmitBase scDirPtr; omega)]; exact hInv.scrEmitBase
      scrLoopBase := by rw [hs'Scr _ (by unfold scLoopBase; omega) (by unfold scLoopBase; omega) (by unfold scLoopBase scND; omega) (by unfold scLoopBase scMD; omega) (by unfold scLoopBase scQStart; omega) (by unfold scLoopBase scTable; omega) (by unfold scLoopBase scDst; omega) (by unfold scLoopBase scPayWords; omega) (by unfold scLoopBase scRetCur; omega) (by unfold scLoopBase scD; omega) (by unfold scLoopBase scDirPtr; omega)]; exact hInv.scrLoopBase
      scrSb := by rw [hs'Scr _ (by unfold scSb; omega) (by unfold scSb; omega) (by unfold scSb scND; omega) (by unfold scSb scMD; omega) (by unfold scSb scQStart; omega) (by unfold scSb scTable; omega) (by unfold scSb scDst; omega) (by unfold scSb scPayWords; omega) (by unfold scSb scRetCur; omega) (by unfold scSb scD; omega) (by unfold scSb scDirPtr; omega)]; exact hInv.scrSb
      scrD := hs'D
      scrDirPtr := by simpa only [Nat.mul_add, Nat.add_assoc] using hs'Dir
      scrRetBase := by rw [hs'Scr _ (by unfold scRetBase; omega) (by unfold scRetBase; omega) (by unfold scRetBase scND; omega) (by unfold scRetBase scMD; omega) (by unfold scRetBase scQStart; omega) (by unfold scRetBase scTable; omega) (by unfold scRetBase scDst; omega) (by unfold scRetBase scPayWords; omega) (by unfold scRetBase scRetCur; omega) (by unfold scRetBase scD; omega) (by unfold scRetBase scDirPtr; omega)]; exact hInv.scrRetBase
      scrRetCur := hs'RetCur
      scrInBaseVM := by rw [hs'Scr _ (by unfold scInBaseVM; omega) (by unfold scInBaseVM; omega) (by unfold scInBaseVM scND; omega) (by unfold scInBaseVM scMD; omega) (by unfold scInBaseVM scQStart; omega) (by unfold scInBaseVM scTable; omega) (by unfold scInBaseVM scDst; omega) (by unfold scInBaseVM scPayWords; omega) (by unfold scInBaseVM scRetCur; omega) (by unfold scInBaseVM scD; omega) (by unfold scInBaseVM scDirPtr; omega)]; exact hInv.scrInBaseVM
      scrWorkBaseVM := by rw [hs'Scr _ (by unfold scWorkBaseVM; omega) (by unfold scWorkBaseVM; omega) (by unfold scWorkBaseVM scND; omega) (by unfold scWorkBaseVM scMD; omega) (by unfold scWorkBaseVM scQStart; omega) (by unfold scWorkBaseVM scTable; omega) (by unfold scWorkBaseVM scDst; omega) (by unfold scWorkBaseVM scPayWords; omega) (by unfold scWorkBaseVM scRetCur; omega) (by unfold scWorkBaseVM scD; omega) (by unfold scWorkBaseVM scDirPtr; omega)]; exact hInv.scrWorkBaseVM
      scrRegBaseVM := by rw [hs'Scr _ (by unfold scRegBaseVM; omega) (by unfold scRegBaseVM; omega) (by unfold scRegBaseVM scND; omega) (by unfold scRegBaseVM scMD; omega) (by unfold scRegBaseVM scQStart; omega) (by unfold scRegBaseVM scTable; omega) (by unfold scRegBaseVM scDst; omega) (by unfold scRegBaseVM scPayWords; omega) (by unfold scRegBaseVM scRetCur; omega) (by unfold scRegBaseVM scD; omega) (by unfold scRegBaseVM scDirPtr; omega)]; exact hInv.scrRegBaseVM
      frame_prefix := fun addr ha => by
        rw [hDirPrefix addr (by omega)]
        exact hInv.frame_prefix addr ha
      dir_small := fun d' hd' hSmall => by
        have hdlt : d'.val < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hd') (fun heq => by
          have hdeq : d' = ⟨d, hdLt⟩ := Fin.ext heq
          have hveq : (C.S.ramQuotient d').vertexCount = (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount :=
            congrArg (fun x => (C.S.ramQuotient x).vertexCount) hdeq
          omega)
        rw [hDirPrefix _ (by omega), hDirPrefix _ (by omega)]
        exact hInv.dir_small d' hdlt hSmall
      dir_large := fun d' hd' => by
        by_cases heq : d'.val = d
        · have hf : d' = dFin := Fin.ext heq
          rw [hf]; exact hWitnessD
        · have hdlt : d'.val < d := by omega
          refine ownerRetainedWitness_mono (hInv.dir_large d' hdlt) (by omega) ?_ ?_
          · exact ⟨hDirPrefix _ (by omega), hDirPrefix _ (by omega)⟩
          · exact hRet_eq_all
      dir_future := fun j hj1 hj2 => by
        rw [hDirMid _ (by omega) (by omega), hDirMid _ (by omega) (by omega)]
        exact hInv.dir_future j (by omega) hj2
      retBase_le := Nat.le_trans hInv.retBase_le (by omega)
      retCur_bound := hCurBound
      retCur_lt_scr := hRetNextLt
      steps_bound := hStepsBnd }⟩

private theorem loop_ind {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k)) :
    ∀ k d s steps retCur, d + k = C.Q → OwnerInv C s d steps retCur →
      ∃ sEnd kEnd retEnd,
        Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input kEnd s sEnd ∧
        OwnerInv C sEnd C.Q (steps + kEnd) retEnd := by
  intro k
  induction k with
  | zero =>
      intro d s steps retCur hEq hInv
      have hd : d = C.Q := by omega
      subst hd
      exact ⟨s, 0, retCur, Steps.zero _, hInv⟩
  | succ k ih =>
      intro d s steps retCur hEq hInv
      have hdLt : d < C.Q := by omega
      by_cases hBig : 3 ≤ (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount
      · obtain ⟨s1, steps1, ret1, hSt1, hInv1⟩ := step_large_iter C hPl hInv hdLt hBig
        obtain ⟨sEnd, kEnd, retEnd, hSt2, hInv2⟩ := ih (d + 1) s1 (steps + steps1) ret1 (by omega) hInv1
        refine ⟨sEnd, steps1 + kEnd, retEnd, hSt1.append hSt2, ?_⟩
        simpa [Nat.add_assoc] using hInv2
      · have hSmall : (C.S.ramQuotient ⟨d, hdLt⟩).vertexCount < 3 := Nat.lt_of_not_le hBig
        obtain ⟨s1, steps1, hSt1, hInv1⟩ := step_small_iter C hPl hInv hdLt hSmall
        obtain ⟨sEnd, kEnd, retEnd, hSt2, hInv2⟩ := ih (d + 1) s1 (steps + steps1) retCur (by omega) hInv1
        refine ⟨sEnd, steps1 + kEnd, retEnd, hSt1.append hSt2, ?_⟩
        simpa [Nat.add_assoc] using hInv2

private theorem run_ownerCode {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (hPl : OwnerPlacements C.hWide C.hW5k C.h24 (realOwnerCode (hi := hi) hw C.hWide C.hW5k)) :
    ∃ (steps : Nat) (t : State (layout16 bits inputCap workCap hi hw)) (ownerUsed : Nat),
      steps ≤ 900000000 * ((C.n + C.m + 1) * OracleContract.L C.n) ∧
      ownerUsed ≤ 150000 * C.n ∧
      C.sb + C.dirRel + 2 * C.Q + ownerUsed ≤ workCap ∧
      run (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input steps (Phase.initial C.s0) = some ⟨t, steps⟩ ∧
      t.pc = offHalt bits C.hWide ∧
      t.data.size = workCap ∧
      ConstRegs C.n C.g'.arcCount C.r.val t ∧
      (reg t r5).val = C.Q ∧ (reg t r6).val = C.treeBase ∧
      (reg t r8).val = ownerUsed ∧ (reg t r9).val = C.sb ∧
      (∀ addr < C.sb + C.dirRel, t.data[addr]? = C.s0.data[addr]?) ∧
      (∀ d' : Fin C.Q, (C.S.ramQuotient d').vertexCount < 3 →
        (t.data[C.sb + C.dirRel + 2 * d'.val]?).map Fin.val = some 0 ∧
        (t.data[C.sb + C.dirRel + 2 * d'.val + 1]?).map Fin.val = some 0) ∧
      (∀ d' : Fin C.Q, 3 ≤ (C.S.ramQuotient d').vertexCount →
        OwnerRetainedWitness C t.data (C.retBase + ownerUsed) d') ∧
      (∀ j < 2*C.Q, ∃ w : Word bits, t.data[C.sb+C.dirRel+j]? = some w ∧
        (w.val = 0 ∨ (C.retBase ≤ w.val ∧ w.val < C.retBase+ownerUsed))) := by
  obtain ⟨s1, k1, hSt1, hInv1⟩ := init_establishes_inv C hPl
  obtain ⟨sEnd, kLoop, retEnd, hStLoop, hInvEnd⟩ := loop_ind C hPl C.Q 0 s1 k1 C.retBase (Nat.zero_add _) hInv1
  obtain ⟨t, total, hTotBnd, hStEpi, htPC, htData, htConst, ht5, ht6, ht8, ht9⟩ :=
    epi_finishes C hPl hInvEnd
  have hSteps : Steps (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input (k1 + kLoop + total)
      (Phase.initial C.s0) t := by
    simpa [Nat.add_assoc] using (hSt1.append hStLoop).append hStEpi
  have hHalt : (realOwnerCode (hi := hi) hw C.hWide C.hW5k)[t.pc]? = some .halt := by
    rw [htPC]; exact hPl.halt_end
  have hRun : run (realOwnerCode (hi := hi) hw C.hWide C.hW5k) C.input (k1 + kLoop + total + 1)
      (Phase.initial C.s0) = some ⟨t, k1 + kLoop + total + 1⟩ :=
    hSteps.halts (step_halt_at hHalt)
  -- Bound steps and ownerUsed
  have hWide := C.hWide
  have hSbGe : 1500 * (C.n + C.m + 1) = C.sb := C.sb_ge
  have hWCMul : workCap = 250000 * (C.n + C.m + 1) := C.workCap_mul
  have hRetBaseLe : C.retBase ≤ retEnd := hInvEnd.retBase_le
  have hVertSum : 2 * largeVertSum C.S C.Q ≤ 3 * C.S.childStart C.Q := largeVertSum_bound C.S (Nat.le_refl _)
  have hChildEnd : C.S.childStart C.Q = C.Q - 1 := C.S.childStart_end
  have hUnitSum : largeUnitSum C.S C.Q ≤ 2 * C.S.childStart C.Q + qStartFn C.S C.Q :=
    largeUnitSum_bound C.S (Nat.le_refl _)
  have hQStartEnd : qStartFn C.S C.Q ≤ C.g'.arcCount := RamQuotientEmitter.qStartFn_le_arcCount C.S C.Q
  have hArcLe := C.hArcLe
  have hQLe : C.Q ≤ C.n := C.hQLe
  have hQPos : 1 ≤ C.Q := C.hQPos
  have hL1 : 1 ≤ OracleContract.L C.n := one_le_L C.n
  have hEpiLe := epiOps_len_le hWide
  have hEndSteps := hInvEnd.steps_bound
  have hOwnerUsedBnd : retEnd - C.retBase ≤ 150000 * C.n := by
    have := hInvEnd.retCur_bound
    rw [hChildEnd] at hVertSum
    dsimp only [OwnerLoopCtx.Q, OwnerLoopCtx.n] at *
    omega
  have hTotalStepsBnd : k1 + kLoop + total + 1 ≤ 900000000 * ((C.n + C.m + 1) * OracleContract.L C.n) := by
    have hUS : largeUnitSum C.S C.Q ≤ 2 * C.n + C.m := by
      rw [hChildEnd] at hUnitSum
      dsimp only [OwnerLoopCtx.Q, OwnerLoopCtx.n, OwnerLoopCtx.m] at *
      omega
    have hUSMul : largeUnitSum C.S C.Q * OracleContract.L C.n ≤
        2 * ((C.n + C.m + 1) * OracleContract.L C.n) := by
      calc largeUnitSum C.S C.Q * OracleContract.L C.n
          ≤ (2 * C.n + C.m) * OracleContract.L C.n := Nat.mul_le_mul_right _ hUS
        _ ≤ (2 * (C.n + C.m + 1)) * OracleContract.L C.n := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((C.n + C.m + 1) * OracleContract.L C.n) := by rw [Nat.mul_assoc]
    have hk12 : 100 + 200 * C.Q + 7 + ((epiOps (bits := bits) hWide).length + 1) + 1 ≤
        1000 * ((C.n + C.m + 1) * OracleContract.L C.n) := by
      have h1 : 100 + 200 * C.Q + 7 + ((epiOps (bits := bits) hWide).length + 1) + 1 ≤
          1000 * (C.n + C.m + 1) := by omega
      have h2 : 1000 * (C.n + C.m + 1) ≤ 1000 * ((C.n + C.m + 1) * OracleContract.L C.n) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hL1)
      exact Nat.le_trans h1 h2
    have h446 := Nat.mul_le_mul_left 446600000 hUSMul
    omega
  have hRetSumEq : C.retBase + (retEnd - C.retBase) = retEnd := Nat.add_sub_cancel' hRetBaseLe
  have hWorkFit : C.sb + C.dirRel + 2 * C.Q + (retEnd - C.retBase) ≤ workCap := by
    change C.retBase + (retEnd - C.retBase) ≤ workCap
    rw [hRetSumEq]
    have := hInvEnd.retCur_lt_scr
    have := C.scrFits.1
    omega
  refine ⟨k1 + kLoop + total + 1, t, retEnd - C.retBase, hTotalStepsBnd, hOwnerUsedBnd, hWorkFit,
    hRun, htPC, ?_, htConst, ht5, ht6, ht8, ht9, ?_, ?_, ?_, ?_⟩
  · rw [htData]; exact hInvEnd.data_sz
  · intro addr ha; rw [htData]; exact hInvEnd.frame_prefix addr ha
  · intro d' hSmall; rw [htData]; exact hInvEnd.dir_small d' d'.isLt hSmall
  · intro d' _; rw [htData, hRetSumEq]; exact hInvEnd.dir_large d' d'.isLt
  · apply ownerDirectory_bounds C t.data (retEnd-C.retBase)
    · intro d' hSmall
      rw [htData]
      exact hInvEnd.dir_small d' d'.isLt hSmall
    · intro d' _
      rw [htData,hRetSumEq]
      exact hInvEnd.dir_large d' d'.isLt





/-- The next-depth ancestor of a queried vertex is an actual child of
the owner. This identifies the three local slots used by dispatch. -/
private theorem mem_childSlice_of_query_ancestor {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {d u target : Fin dense.length}
    (hd : LabelledQuotient.IsForestAncestor S.domParent d target)
    (hu : LabelledQuotient.IsForestAncestor S.domParent u target)
    (depth : S.domDepth u = S.domDepth d+1) :
    u ∈ S.childSlice d := by
  let root : Fin dense.length := ⟨0,S.qPos⟩
  have tree : LabelledQuotient.ValidDepthTree root S.domParent S.domDepth :=
    ⟨Fin.ext S.domParent_root,S.domDepth_root,fun v nonroot =>
      S.domDepth_step v (by
        have ne : v.val ≠ 0 := fun h => nonroot (Fin.ext h)
        omega)⟩
  have nonroot : u ≠ root := by
    intro same
    rw [same,tree.depth_root] at depth
    omega
  have above : LabelledQuotient.IsForestAncestor S.domParent (S.domParent u) target :=
    LabelledQuotient.IsForestAncestor.trans (.step u .refl) hu
  have sameDepth : S.domDepth (S.domParent u) = S.domDepth d := by
    have := tree.depth_step u nonroot
    omega
  exact (S.mem_childSlice_iff d u).mpr
    ⟨fun h => nonroot (Fin.ext h),tree.eq_of_ancestors_same_depth above hd sameDepth⟩

/-- Dispatch with three distinct child blocks always uses a populated
owner record. The zero-directory branch is unreachable in this case. -/
private theorem owner_large_of_three_children {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {d u v : Fin dense.length}
    (hu : u ∈ S.childSlice d) (hv : v ∈ S.childSlice d) (distinct : u ≠ v) :
    3 ≤ (S.ramQuotient d).vertexCount := by
  cases hs : S.childSlice d with
  | nil => simp [hs] at hu
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [hs,List.mem_singleton] at hu hv
      exact (distinct (hu.trans hv.symm)).elim
    | cons y ys =>
      change 3 ≤ 1+(S.childSlice d).length
      rw [hs]
      simp only [List.length_cons]
      omega

/-- An emitted child slot denotes a nonroot quotient vertex. Distinct
children of the same owner denote distinct quotient vertices. -/
private theorem childSlotsFromWords {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {d u v y : Fin dense.length}
    (hu : u ∈ S.childSlice d) (hv : v ∈ S.childSlice d) (hy : y ∈ S.childSlice d)
    (different : u ≠ v) {uw vw yw : Word bits}
    (uval : uw.val = S.selfSlotFn u) (vval : vw.val = S.selfSlotFn v)
    (yval : yw.val = S.selfSlotFn y) :
    ∃ a b t : ForestHead.Vertex (S.ramQuotient d),
      a ≠ (S.ramQuotient d).root ∧ b ≠ (S.ramQuotient d).root ∧ a ≠ b ∧
      uw.val = a.val ∧ vw.val = b.val ∧ yw.val = t.val := by
  have slot (x : Fin dense.length) (hx : x ∈ S.childSlice d) :
      S.selfSlotFn x = (S.childSlice d).idxOf x+1 := by
    obtain ⟨nonroot,parent⟩ := (S.mem_childSlice_iff d x).mp hx
    rw [StaticTreeSlice.selfSlotFn,dite_eq_right nonroot]
    simp only [parent]
  have bound (x : Fin dense.length) (hx : x ∈ S.childSlice d) :
      S.selfSlotFn x < (S.ramQuotient d).vertexCount := by
    rw [slot x hx]
    change (S.childSlice d).idxOf x+1 < 1+(S.childSlice d).length
    have := List.idxOf_lt_length_of_mem hx
    omega
  let a : ForestHead.Vertex (S.ramQuotient d) := ⟨S.selfSlotFn u,bound u hu⟩
  let b : ForestHead.Vertex (S.ramQuotient d) := ⟨S.selfSlotFn v,bound v hv⟩
  let t : ForestHead.Vertex (S.ramQuotient d) := ⟨S.selfSlotFn y,bound y hy⟩
  have nonzero (x : Fin dense.length) (hx : x ∈ S.childSlice d) : S.selfSlotFn x ≠ 0 := by
    rw [slot x hx]
    omega
  refine ⟨a,b,t,?_,?_,?_,uval,vval,yval⟩
  · exact fun e => nonzero u hu (congrArg Fin.val e)
  · exact fun e => nonzero v hv (congrArg Fin.val e)
  · intro same
    have valEq := congrArg Fin.val same
    change S.selfSlotFn u = S.selfSlotFn v at valEq
    rw [slot u hu,slot v hv] at valEq
    have idxEq : (S.childSlice d).idxOf u = (S.childSlice d).idxOf v := by omega
    have getU := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
    have getV := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
    let read (i : Fin (S.childSlice d).length) : Fin dense.length := (S.childSlice d)[i.val]
    have readsEqual : (S.childSlice d)[(S.childSlice d).idxOf u]'(List.idxOf_lt_length_of_mem hu) =
        (S.childSlice d)[(S.childSlice d).idxOf v]'(List.idxOf_lt_length_of_mem hv) :=
      congrArg read (show
        (⟨(S.childSlice d).idxOf u,List.idxOf_lt_length_of_mem hu⟩ :
          Fin (S.childSlice d).length) =
        ⟨(S.childSlice d).idxOf v,List.idxOf_lt_length_of_mem hv⟩ from Fin.ext idxEq)
    exact different (getU.symm.trans (readsEqual.trans getV))

/-- Link the three dispatched words to the actual quotient vertices
using the global ancestry witnesses and the sealed self-slot column. -/
private theorem queryOwnerSlots {bits : Nat}
    {mem final index : Array (Word bits)} {treeBase sb dirRel slotBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {d a b t u v y : Fin dense.length}
    (da : LabelledQuotient.IsForestAncestor S.domParent d a)
    (db : LabelledQuotient.IsForestAncestor S.domParent d b)
    (dt : LabelledQuotient.IsForestAncestor S.domParent d t)
    (ua : LabelledQuotient.IsForestAncestor S.domParent u a)
    (vb : LabelledQuotient.IsForestAncestor S.domParent v b)
    (yt : LabelledQuotient.IsForestAncestor S.domParent y t)
    (ud : S.domDepth u = S.domDepth d+1)
    (vd : S.domDepth v = S.domDepth d+1)
    (yd : S.domDepth y = S.domDepth d+1) (different : u ≠ v)
    (header : RamV14QueryDispatch.hdrRetainedWords < slotBase)
    (beforeDir : slotBase+dense.length ≤ dirRel)
    (slotAt : ∀ j : Fin dense.length,
      (mem[sb+slotBase+j.val]?).map Fin.val = some (S.selfSlotFn j))
    (preserved : ∀ j < sb+dirRel, final[j]? = mem[j]?)
    (sealed : ∀ j < index.size, j ≠ RamV14QueryDispatch.hdrRetainedWords →
      j < dirRel → index[j]? = final[sb+j]?)
    {uw vw yw : Word bits}
    (readU : index[slotBase+u.val]? = some uw)
    (readV : index[slotBase+v.val]? = some vw)
    (readY : index[slotBase+y.val]? = some yw) :
    3 ≤ (S.ramQuotient d).vertexCount ∧
    ∃ aH bH tH : ForestHead.Vertex (S.ramQuotient d),
      aH ≠ (S.ramQuotient d).root ∧ bH ≠ (S.ramQuotient d).root ∧ aH ≠ bH ∧
      uw.val = aH.val ∧ vw.val = bH.val ∧ yw.val = tH.val := by
  have hu := mem_childSlice_of_query_ancestor S da ua ud
  have hv := mem_childSlice_of_query_ancestor S db vb vd
  have hy := mem_childSlice_of_query_ancestor S dt yt yd
  exact ⟨owner_large_of_three_children S hu hv different,
    childSlotsFromWords S hu hv hy different
      (sealedSelfSlot header beforeDir slotAt preserved sealed u readU)
      (sealedSelfSlot header beforeDir slotAt preserved sealed v readV)
      (sealedSelfSlot header beforeDir slotAt preserved sealed y readY)⟩

/-- A retained exit summary tests the common-dominator condition on
the physical exit tails, including the empty-tail case. -/
private theorem ownerExitSummaryTest {H : LabelledQuotient} {m : Nat}
    (W : BuiltExit.Model H m) (cut : CutPair H) (target : Fin H.vertexCount)
    (side : Fin 2) {g : Digraph} (root failure : Fin g.vertexCount)
    (orig : H.origVertexCount = g.vertexCount) (entry stop : Nat)
    (interval : ∀ x, H.ExitTailMem cut (W.endpoint cut side) target x →
      (entry ≤ W.rank x ∧ W.rank x < stop ↔ g.Dominates root failure (Fin.cast orig x))) :
    ExitSummary.endpointsInside entry stop (ExitMap.Two.get (W.ref cut target) side) = true ↔
      ∀ x, H.ExitTailMem cut (W.endpoint cut side) target x →
        g.Dominates root failure (Fin.cast orig x) := by
  have summarySpec : BuiltExit.Test entry stop (ExitMap.Two.get (W.ref cut target) side) ↔
      ExitSummary.endpointsInside entry stop (ExitMap.Two.get (W.ref cut target) side) = true := by
    cases ExitMap.Two.get (W.ref cut target) side <;> simp [BuiltExit.Test, ExitSummary.endpointsInside]
  rw [← summarySpec, W.ref_test]
  exact ⟨fun fits x hx => (interval x hx).mp (fits x hx),
    fun dom x hx => (interval x hx).mpr (dom x hx)⟩

/-- For an original vertex represented in the reachable tree, its
owner-bank rank is the entry time used in the global interval test. -/
private theorem denseRank_dominates_iff {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) (a : Fin dense.length)
    {x : Fin g.vertexCount} (reachable : g.InitiallyReachable r x) :
    (S.entry a ≤ denseRank S x ∧ denseRank S x < S.stop a) ↔
      g.Dominates r dense[a.val] x := by
  have member := S.mem_reach x reachable
  let v : Fin dense.length := ⟨dense.idxOf x,List.idxOf_lt_length_of_mem member⟩
  have atV : dense[v.val] = x := List.getElem_idxOf v.isLt
  have rankV : denseRank S x = S.entry v := by
    unfold denseRank
    rw [dite_eq_left member]
  rw [rankV, ← S.dominates_iff_interval a v, atV]

/-- Every physical exit tail was emitted from the reachable vertex
list, irrespective of which route made the exit usable. -/
private theorem ownerTail_reachable {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) (d : Fin dense.length)
    {cut : CutPair (S.ramQuotient d)} {side target : ForestHead.Vertex (S.ramQuotient d)}
    {x : Fin g.vertexCount}
    (tail : (S.ramQuotient d).ExitTailMem cut side target x) :
    g.InitiallyReachable r x := by
  obtain ⟨arc,present,tailEq,_⟩ := tail
  obtain ⟨u,_,_,_,_,_,atTail⟩ := (S.mem_outArcs_ramQuotient_iff d side arc).mp present
  rw [← tailEq, ← atTail]
  exact S.reach_mem u.val u.isLt

/-- Interpret the actual bank's two tests using the original
dominator tree and the physical tails of the routed quotient. -/
private theorem actualOwnerExitTest {bits endpoints : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) (d failure : Fin dense.length)
    [DecidableEq (CutPair (S.ramQuotient d))]
    {p : ForestDictionary.Rows (S.ramQuotient d)}
    {order : Array (ForestHead.Vertex (S.ramQuotient d))}
    {size : order.size = (S.ramQuotient d).vertexCount}
    {rank : ForestHead.Vertex (S.ramQuotient d) → Nat}
    {large : 3 ≤ (S.ramQuotient d).vertexCount}
    {reader : OrderedReaderResult p order size rank large}
    {rankArc : ∀ u v, (S.ramQuotient d).HasQuotientArc u v → rank u < rank v}
    {flat : (S.ramQuotient d).IsFlat}
    (B : ExitActualContract.ActualBuiltBank (S.ramQuotient d) p order size rank large reader
      (denseRank S) rankArc flat bits endpoints)
    (cut : CutPair (S.ramQuotient d))
    (target : ForestHead.Vertex (S.ramQuotient d)) (side : Fin 2) :
    ExitSummary.endpointsInside (S.entry failure) (S.stop failure)
      (ExitMap.Two.get (B.model.ref cut target) side) = true ↔
      ∀ x, (S.ramQuotient d).ExitTailMem cut (B.model.endpoint cut side) target x →
        g.Dominates r dense[failure.val] x := by
  have rankEq (x : Fin g.vertexCount) : B.model.rank x = denseRank S x := by
    rw [B.model_eq]
    rfl
  have test := ownerExitSummaryTest B.model cut target side r dense[failure.val]
    (rfl : (S.ramQuotient d).origVertexCount = g.vertexCount)
    (S.entry failure) (S.stop failure) (fun x hx => by
      rw [rankEq]
      exact denseRank_dominates_iff S failure (ownerTail_reachable S d hx))
  exact test

/-- The two coordinates in the retained bank follow the cut pair's
declared endpoint order. -/
private theorem actualOwnerEndpointOrder {bits endpoints : Nat}
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {p : ForestDictionary.Rows H} {order : Array (ForestHead.Vertex H)}
    {size : order.size = H.vertexCount} {rank : ForestHead.Vertex H → Nat}
    {large : 3 ≤ H.vertexCount} {reader : OrderedReaderResult p order size rank large}
    {entryRank : Fin H.origVertexCount → Nat}
    {rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v} {flat : H.IsFlat}
    (B : ExitActualContract.ActualBuiltBank H p order size rank large reader
      entryRank rankArc flat bits endpoints) (cut : CutPair H) :
    B.model.endpoint cut 0 = cut.fst ∧ B.model.endpoint cut 1 = cut.snd := by
  rw [B.model_eq]
  exact ⟨rfl,rfl⟩

/-- Convert the physical last-exit disjunction into the Boolean test
returned by the uniform reader. The target belongs to neither failed slot. -/
private theorem ownerAnswer_iff {H : LabelledQuotient} {m : Nat}
    (W : BuiltExit.Model H m) (cut : CutPair H)
    (target : Fin H.vertexCount) (outside : ¬ cut.Mem target)
    (entryA stopA entryB stopB : Nat) {leftDominates rightDominates survives : Prop}
    (left : ExitSummary.endpointsInside entryA stopA (ExitMap.Two.get (W.ref cut target) 0) =
      true ↔ leftDominates)
    (right : ExitSummary.endpointsInside entryB stopB (ExitMap.Two.get (W.ref cut target) 1) =
      true ↔ rightDominates)
    (lastExit : survives ↔
      H.SurvivingPath cut.Mem H.root target ∨ ¬ leftDominates ∨ ¬ rightDominates) :
    (¬ H.ProperLoss cut target ∨
      ExitSummary.endpointsInside entryA stopA (ExitMap.Two.get (W.ref cut target) 0) = false ∨
      ExitSummary.endpointsInside entryB stopB (ExitMap.Two.get (W.ref cut target) 1) = false) ↔
      survives := by
  classical
  have clean : (¬ H.ProperLoss cut target) ↔ H.SurvivingPath cut.Mem H.root target := by
    simp [LabelledQuotient.ProperLoss, LabelledQuotient.Lost, outside]
  rw [lastExit, clean, ← left, ← right]
  simp only [Bool.not_eq_true]

/-- Relate the physical quotient to the mathematical dense quotient,
preserving the endpoints and original label of every arc occurrence. -/
private theorem ownerExactAdj {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {order : List (Fin g.vertexCount)} {len : order.length = g.vertexCount}
    {topo : g.IsTopologicalList order} {S : StaticTreeSlice mem treeBase g r dense}
    (bridge : RamStaticReaderBridge.StaticReaderBridge g r order len topo S)
    (d : Fin dense.length) :
    let d' : Fin bridge.q.count := Fin.cast bridge.count_eq.symm d
    let H := S.ramQuotient d
    let K := PaperB.EX44.ActualOnlineOracle.denseQuotient bridge.progress bridge.injRank
      bridge.q bridge.originalRows bridge.hRows bridge.rows bridge.childOK d'
    ∃ eq : H.vertexCount = K.vertexCount,
      Fin.cast eq H.root = K.root ∧
      LabelledQuotient.Transport.ExactAdj (Fin.cast eq)
        (rfl : H.origVertexCount = K.origVertexCount) := by
  intro d' H K
  have eq : H.vertexCount = K.vertexCount := by
    change 1+(S.childSlice d).length = bridge.rows.length d'
    rw [bridge.rows.length_exact, bridge.buckets_eq d, List.length_map]
    omega
  refine ⟨eq,Fin.ext rfl,?_⟩
  intro u v x
  exact bridge.matchesReader.mem_outArcs_denseQuotient_iff bridge.progress bridge.injRank
    bridge.originalRows bridge.hRows bridge.rows bridge.childOK bridge.buckets_eq d u ⟨v,x⟩

/-- Transport the clean-path branch and both labelled-tail branches of
the last-exit test from the emitted quotient to the dense quotient. -/
private theorem ownerQuotientLastExit {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {order : List (Fin g.vertexCount)} {len : order.length = g.vertexCount}
    {topo : g.IsTopologicalList order} {S : StaticTreeSlice mem treeBase g r dense}
    (bridge : RamStaticReaderBridge.StaticReaderBridge g r order len topo S)
    (d : Fin dense.length) :
    let d' : Fin bridge.q.count := Fin.cast bridge.count_eq.symm d
    let H := S.ramQuotient d
    let K := PaperB.EX44.ActualOnlineOracle.denseQuotient bridge.progress bridge.injRank
      bridge.q bridge.originalRows bridge.hRows bridge.rows bridge.childOK d'
    ∀ (cut : CutPair H) (target : Fin H.vertexCount),
      ∃ (cut' : CutPair K) (target' : Fin K.vertexCount),
        cut'.fst.val = cut.fst.val ∧ cut'.snd.val = cut.snd.val ∧
        target'.val = target.val ∧
        (H.SurvivingPath cut.Mem H.root target ↔
          K.SurvivingPath cut'.Mem K.root target') ∧
        (∀ x : Fin g.vertexCount, H.ExitTailMem cut cut.fst target x ↔
          K.ExitTailMem cut' cut'.fst target' x) ∧
        (∀ x : Fin g.vertexCount, H.ExitTailMem cut cut.snd target x ↔
          K.ExitTailMem cut' cut'.snd target' x) := by
  intro d' H K cut target
  obtain ⟨eq, root, edges⟩ := ownerExactAdj bridge d
  let f : Fin H.vertexCount → Fin K.vertexCount := Fin.cast eq
  have injective : ∀ ⦃u v⦄, f u = f v → u = v := by
    intro u v equal
    exact Fin.ext (congrArg (fun z : Fin K.vertexCount => z.val) equal)
  have mapsRoot : f H.root = K.root := root
  have onto : ∀ v, ∃ u, f u = v := fun v => ⟨Fin.cast eq.symm v, Fin.ext rfl⟩
  let cut' := LabelledQuotient.Transport.cutPair f injective mapsRoot cut
  refine ⟨cut',f target,rfl,rfl,rfl,?_,?_,?_⟩
  · have clean := LabelledQuotient.Transport.cutPath_iff f injective mapsRoot onto rfl edges cut H.root target
    rw [mapsRoot] at clean
    exact clean
  · intro x
    exact LabelledQuotient.Transport.exitTailMem_iff f injective mapsRoot onto rfl edges cut cut.fst target x
  · intro x
    exact LabelledQuotient.Transport.exitTailMem_iff f injective mapsRoot onto rfl edges cut cut.snd target x

/-- The dense owner quotient represents the original sibling quotient
with the same labelled arcs and an invertible vertex renumbering. -/
private theorem denseOwnerSiblingAdj {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {order : List (Fin g.vertexCount)} {len : order.length = g.vertexCount}
    {topo : g.IsTopologicalList order} {S : StaticTreeSlice mem treeBase g r dense}
    (bridge : RamStaticReaderBridge.StaticReaderBridge g r order len topo S)
    (d : Fin bridge.q.count) :
    let K := PaperB.EX44.ActualOnlineOracle.denseQuotient bridge.progress bridge.injRank
      bridge.q bridge.originalRows bridge.hRows bridge.rows bridge.childOK d
    let Q := Digraph.finiteSiblingQuotient bridge.progress bridge.injRank
      bridge.q.parentSpec (bridge.q.ids.original_reachable d)
    ∃ f : Fin K.vertexCount → Fin Q.vertexCount,
      (∀ a b, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b) ∧ f K.root = Q.root ∧
      LabelledQuotient.Transport.ExactAdj f
        (rfl : K.origVertexCount = Q.origVertexCount) ∧
      ∀ (slot : Fin K.vertexCount) (child : Fin bridge.q.count),
        (bridge.rows.decode d slot).val = .inr child →
        (Digraph.decodeSiblingBlockKey g r (bridge.q.ids.originals.read d)
          bridge.q.parent (f slot)).val = bridge.q.ids.originals.read child := by
  intro K Q
  have child (c : Fin bridge.q.count) :
      c ∈ bridge.buckets.get d ↔ bridge.q.input.parent.read c = d ∧ c ≠ d := by
    constructor
    · intro hc
      obtain ⟨nonroot,parent⟩ := (bridge.childOK d c).mp hc
      refine ⟨parent,?_⟩
      intro same
      have self : bridge.q.input.parent.read c = c := parent.trans same.symm
      have depth := bridge.q.reader.input_ok.depth_step c nonroot
      rw [self] at depth
      omega
    · rintro ⟨parent,different⟩
      refine (bridge.childOK d c).mpr ⟨?_,parent⟩
      intro same
      subst c
      exact different (bridge.q.reader.input_ok.parent_root.symm.trans parent)
  let f : Fin K.vertexCount → Fin Q.vertexCount :=
    DenseOriginalQuotient.Transport.denseToOld bridge.q d child bridge.rows
  let back : Fin Q.vertexCount → Fin K.vertexCount :=
    DenseOriginalQuotient.Transport.oldToDense bridge.q d child bridge.rows
  have backF (i : Fin K.vertexCount) : back (f i) = i :=
    DenseOriginalQuotient.Transport.oldToDense_denseToOld bridge.q d child bridge.rows i
  have fBack (i : Fin Q.vertexCount) : f (back i) = i :=
    DenseOriginalQuotient.Transport.denseToOld_oldToDense bridge.q d child bridge.rows i
  have rowPos : 0 < bridge.rows.length d := by rw [bridge.rows.length_exact]; omega
  refine ⟨f, fun a b eq => (backF a).symm.trans ((congrArg back eq).trans (backF b)),
    fun x => ⟨back x,fBack x⟩, ?_, ?_, ?_⟩
  · exact DenseOriginalQuotient.Transport.denseToOld_build_root bridge.progress bridge.injRank
      bridge.q bridge.originalRows bridge.hRows d (bridge.q.ids.original_reachable d)
      (bridge.q.ids.slot_of_original d) bridge.rows bridge.childOK rowPos bridge.q.parentSpec
  · exact DenseOriginalQuotient.Transport.exactAdj_build_denseToOld bridge.progress bridge.injRank
      bridge.q bridge.originalRows bridge.hRows d (bridge.q.ids.original_reachable d)
      (bridge.q.ids.slot_of_original d) bridge.rows bridge.childOK rowPos bridge.q.parentSpec

  · intro slot c childKey
    change (Digraph.decodeSiblingBlockKey g r _ bridge.q.parent
      (DenseOriginalQuotient.Transport.denseToOld bridge.q d child bridge.rows slot)).val = _
    unfold DenseOriginalQuotient.Transport.denseToOld DenseQuotientRows.positionToOriginal
    rw [Digraph.decodeSiblingBlockKey_encodeSiblingBlockKey]
    rcases key : bridge.rows.decode d slot with ⟨sum,member⟩
    cases sum with
    | inl u => simp [key] at childKey
    | inr v =>
      have equal : v = c := by simpa [key] using childKey
      exact congrArg bridge.q.ids.originals.read equal

/-- The dense row's decoded key at an emitted self-slot is the
same child, with only its dense identifier cast to the reader layout. -/
private theorem denseSlotChild {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {order : List (Fin g.vertexCount)} {len : order.length = g.vertexCount}
    {topo : g.IsTopologicalList order} {S : StaticTreeSlice mem treeBase g r dense}
    (bridge : RamStaticReaderBridge.StaticReaderBridge g r order len topo S)
    (d c : Fin dense.length) (child : c ∈ S.childSlice d) :
    let owner : Fin bridge.q.count := Fin.cast bridge.count_eq.symm d
    let localChild : Fin bridge.q.count := Fin.cast bridge.count_eq.symm c
    ∀ slot : Fin (bridge.rows.length owner), slot.val = S.selfSlotFn c →
      (bridge.rows.decode owner slot).val = .inr localChild := by
  intro owner localChild slot value
  let j := (S.childSlice d).idxOf c
  have jFits : j < (S.childSlice d).length := List.idxOf_lt_length_of_mem child
  have childAt : (S.childSlice d)[j] = c := List.getElem_idxOf jFits
  have bucketFits : j < (bridge.buckets.get owner).length := by
    change j < (bridge.buckets.get (Fin.cast bridge.count_eq.symm d)).length
    rw [bridge.buckets_eq d,List.length_map]
    exact jFits
  have bucketAt : (bridge.buckets.get owner)[j] = localChild := by
    have eq := bridge.buckets_eq d
    change bridge.buckets.get owner = (S.childSlice d).map (Fin.cast bridge.count_eq.symm) at eq
    have mappedFits : j < ((S.childSlice d).map (Fin.cast bridge.count_eq.symm)).length := by
      simpa only [List.length_map] using jFits
    have readEq := congrArg (fun xs : List (Fin bridge.q.count) => xs[j]?) eq
    rw [List.getElem?_eq_getElem bucketFits,List.getElem?_eq_getElem mappedFits] at readEq
    rw [Option.some.inj readEq,List.getElem_map,childAt]
  obtain ⟨nonroot,parent⟩ := (S.mem_childSlice_iff d c).mp child
  have slotVal : slot.val = j+1 := by
    rw [value,StaticTreeSlice.selfSlotFn,dite_eq_right nonroot]
    simp only [parent,j]
  let atJ : Fin (bridge.rows.length owner) := ⟨j+1,by rw [bridge.rows.length_exact]; omega⟩
  have same : slot = atJ := Fin.ext slotVal
  change bridge.rows.key owner slot = .inr localChild
  have keyAt : bridge.rows.key owner atJ = .inr (bridge.buckets.get owner)[j] :=
    bridge.rows.key_succ owner j bucketFits
  rw [same,keyAt,bucketAt]

/-- Ancestor facts used by the dispatcher imply dominance in the
original graph, using only the certified immediate-dominator column. -/
private theorem sliceAncestor_dominates {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {a v : Fin dense.length}
    (ancestor : LabelledQuotient.IsForestAncestor S.domParent a v) :
    g.Dominates r dense[a.val] dense[v.val] := by
  induction ancestor with
  | refl => exact Digraph.dominates_refl
  | step v _ ih =>
    apply Digraph.dominates_trans ih
    by_cases zero : v.val = 0
    · have same : S.domParent v = v := by
        have root : v = ⟨0,S.qPos⟩ := Fin.ext zero
        exact Fin.ext (by rw [root]; exact S.domParent_root)
      rw [same]
      exact Digraph.dominates_refl
    · exact (S.domParent_spec v (Nat.pos_of_ne_zero zero)).2.1

/-- Identifying the decoded leader with a dominating child also
identifies the encoded sibling slot used in the last-exit theorem. -/
private theorem siblingSlot_of_dominating_child
    {g : Digraph} {r d : Fin g.vertexCount} {rank : Fin g.vertexCount → Nat}
    {parent : Fin g.vertexCount → Fin g.vertexCount}
    (progress : ∀ x y, g.HasArc x y → rank x < rank y)
    (injRank : ∀ ⦃x y⦄, rank x = rank y → x = y)
    (spec : Digraph.ParentSpec g r parent) (hd : g.InitiallyReachable r d)
    (target : Digraph.SiblingVertex g r d) (child : Fin g.vertexCount)
    (parentEq : parent child = d) (nonroot : child ≠ d)
    (reachable : g.InitiallyReachable r child) (dom : g.Dominates r child target.val)
    (slot : Fin (Digraph.siblingBlockKeys g r d parent).length)
    (decode : (Digraph.decodeSiblingBlockKey g r d parent slot).val = child) :
    slot = Digraph.encodeSiblingBlockKey g r d parent
      ((Digraph.siblingBlockSystem progress injRank spec hd).block target) ∧
    ((Digraph.siblingBlockSystem progress injRank spec hd).block target).val = child := by
  let key : Digraph.SiblingBlockKey g r d parent :=
    ⟨child,Or.inr ⟨parentEq,nonroot,reachable⟩⟩
  have block : (Digraph.siblingBlockSystem progress injRank spec hd).block target = key :=
    (Digraph.siblingBlockOf_eq_child_iff progress injRank spec target key nonroot).mpr dom
  have same : Digraph.decodeSiblingBlockKey g r d parent slot =
      (Digraph.siblingBlockSystem progress injRank spec hd).block target :=
    (Subtype.ext decode).trans block.symm
  refine ⟨?_,congrArg Subtype.val block⟩
  simpa only [Digraph.encodeSiblingBlockKey_decodeSiblingBlockKey] using
    congrArg (Digraph.encodeSiblingBlockKey g r d parent) same

/-- The reader's parent on original IDs agrees with the parent
stored in the dispatch tree. -/
private theorem ownerOriginalParent {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {order : List (Fin g.vertexCount)} {len : order.length = g.vertexCount}
    {topo : g.IsTopologicalList order} {S : StaticTreeSlice mem treeBase g r dense}
    (bridge : RamStaticReaderBridge.StaticReaderBridge g r order len topo S)
    (d c : Fin dense.length) (child : c ∈ S.childSlice d) :
    bridge.q.parent dense[c.val] = dense[d.val] ∧ dense[c.val] ≠ dense[d.val] := by
  obtain ⟨nonroot,parent⟩ := (S.mem_childSlice_iff d c).mp child
  let cast : Fin dense.length → Fin bridge.q.count := Fin.cast bridge.count_eq.symm
  have pc : bridge.q.input.parent.read (cast c) = cast d := by
    apply Fin.ext
    have valEq := bridge.matchesReader.parent_eq c
    change (bridge.q.input.parent.read (cast c)).val = (S.domParent c).val at valEq
    rw [parent] at valEq
    exact valEq
  have orig (i : Fin dense.length) : bridge.q.ids.originals.read (cast i) = dense[i.val] :=
    bridge.matchesReader.originals_eq i
  constructor
  · rw [← orig c, bridge.q.parent_at_original, pc, orig d]
  · intro same
    have eq := S.dense_injective same
    have dec := S.domParent_lt c (Nat.pos_of_ne_zero nonroot)
    rw [parent,← eq] at dec
    exact (Nat.lt_irrefl _ dec).elim

/-- Compose both quotient renumberings and preserve the child named
by each emitted slot under the resulting map. -/
private theorem physicalOwnerSiblingAdj {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {order : List (Fin g.vertexCount)} {len : order.length = g.vertexCount}
    {topo : g.IsTopologicalList order} {S : StaticTreeSlice mem treeBase g r dense}
    (bridge : RamStaticReaderBridge.StaticReaderBridge g r order len topo S)
    (d : Fin dense.length) :
    let d' : Fin bridge.q.count := Fin.cast bridge.count_eq.symm d
    let H := S.ramQuotient d
    let Q := Digraph.finiteSiblingQuotient bridge.progress bridge.injRank
      bridge.q.parentSpec (bridge.q.ids.original_reachable d')
    ∃ f : Fin H.vertexCount → Fin Q.vertexCount,
      (∀ a b, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b) ∧ f H.root = Q.root ∧
      LabelledQuotient.Transport.ExactAdj f (rfl : H.origVertexCount = Q.origVertexCount) ∧
      ∀ (slot : Fin H.vertexCount) (child : Fin dense.length),
        child ∈ S.childSlice d → slot.val = S.selfSlotFn child →
        (Digraph.decodeSiblingBlockKey g r (bridge.q.ids.originals.read d')
          bridge.q.parent (f slot)).val = dense[child.val] := by
  intro d' H Q
  obtain ⟨count,root,arcs⟩ := ownerExactAdj bridge d
  obtain ⟨f,one,onto,fRoot,fArcs,fChild⟩ := denseOwnerSiblingAdj bridge d'
  refine ⟨fun x => f (Fin.cast count x),?_,?_,?_,?_,?_⟩
  · intro a b equal
    have h := one _ _ equal
    have same := congrArg (fun x => x.val) h
    exact Fin.ext same
  · intro b
    obtain ⟨a,found⟩ := onto b
    have roundtrip : Fin.cast count (Fin.cast count.symm a) = a := Fin.ext rfl
    exact ⟨Fin.cast count.symm a,(congrArg f roundtrip).trans found⟩
  · exact (congrArg f root).trans fRoot
  · intro u v x
    exact (arcs u v x).trans (fArcs _ _ x)
  · intro slot child member value
    have key := denseSlotChild bridge d child member (Fin.cast count slot) value
    exact (fChild _ _ key).trans (bridge.matchesReader.originals_eq child)

/-- Apply the original last-exit theorem through an exact labelled
renumbering of the sibling quotient. -/
private theorem ownerLastExit_transport
    {g : Digraph} {r d : Fin g.vertexCount} {rank : Fin g.vertexCount → Nat}
    {parent : Fin g.vertexCount → Fin g.vertexCount}
    (progress : ∀ x y, g.HasArc x y → rank x < rank y)
    (injRank : ∀ ⦃x y⦄, rank x = rank y → x = y)
    (spec : Digraph.ParentSpec g r parent) (hd : g.InitiallyReachable r d)
    {H : LabelledQuotient} (orig : H.origVertexCount = g.vertexCount)
    (a b t : Digraph.SiblingVertex g r d) (cut : CutPair H) (target : Fin H.vertexCount)
    (aNe : a.val ≠ d) (bNe : b.val ≠ d) :
    let S := Digraph.siblingBlockSystem progress injRank spec hd
    let Q := Digraph.finiteSiblingQuotient progress injRank spec hd
    let slot := fun v : Digraph.SiblingVertex g r d =>
      Digraph.encodeSiblingBlockKey g r d parent (S.block v)
    ∀ (f : Fin H.vertexCount → Fin Q.vertexCount)
      (_inj : ∀ ⦃u v⦄, f u = f v → u = v) (_onto : ∀ v, ∃ u, f u = v),
      f H.root = Q.root → LabelledQuotient.Transport.ExactAdj f orig →
      f cut.fst = slot a → f cut.snd = slot b → f target = slot t →
      (S.block a).val ≠ d → (S.block b).val ≠ d → S.block a ≠ S.block b →
      S.block t ≠ S.block a → S.block t ≠ S.block b →
      (g.SurvivingPath (fun v => v = a.val ∨ v = b.val) r t.val ↔
        H.SurvivingPath cut.Mem H.root target ∨
        (¬ ∀ x, H.ExitTailMem cut cut.fst target x → g.Dominates r a.val (Fin.cast orig x)) ∨
        (¬ ∀ x, H.ExitTailMem cut cut.snd target x → g.Dominates r b.val (Fin.cast orig x))) := by
  intro S Q slot f inj onto root edges fst snd atTarget aBlock bBlock different outsideA outsideB
  let mapped := LabelledQuotient.Transport.cutPair f inj root cut
  have branch := Digraph.lemma22_third_survivingPath_iff_not_all_tail_dominates
    progress injRank spec hd mapped a b t aNe bNe aBlock bBlock different fst snd outsideA outsideB
  have clean := LabelledQuotient.Transport.cutPath_iff f inj root onto orig edges cut H.root target
  rw [root,atTarget] at clean
  have tail (i : Fin H.vertexCount) (failure : Fin g.vertexCount) :
      g.CommonDominator r (Digraph.lemma22ExitTails Q mapped (f i) (slot t)) failure ↔
        ∀ x, H.ExitTailMem cut i target x → g.Dominates r failure (Fin.cast orig x) := by
    constructor
    · intro dominates x present
      have transported := (LabelledQuotient.Transport.exitTailMem_iff f inj root onto orig edges cut i target x).mp present
      rw [atTarget] at transported
      exact dominates _ (Digraph.mem_lemma22ExitTails.mpr transported)
    · intro dominates x present
      let preimage : Fin H.origVertexCount := Fin.cast orig.symm x
      have castEq : Fin.cast orig preimage = x := Fin.ext rfl
      have transported := Digraph.mem_lemma22ExitTails.mp present
      rw [← atTarget, ← castEq] at transported
      rw [← castEq]
      exact dominates preimage
        ((LabelledQuotient.Transport.exitTailMem_iff f inj root onto orig edges cut i target preimage).mpr transported)
  rw [branch]
  change (Q.SurvivingPath mapped.Mem Q.root (slot t) ∨
    ¬ g.CommonDominator r (Digraph.lemma22ExitTails Q mapped (f cut.fst) (slot t)) a.val ∨
    ¬ g.CommonDominator r (Digraph.lemma22ExitTails Q mapped (f cut.snd) (slot t)) b.val) ↔ _
  change (_ ↔ Q.SurvivingPath mapped.Mem Q.root (slot t)) at clean
  rw [← clean, tail cut.fst a.val, tail cut.snd b.val]

/-- Apply the last-exit theorem to exactly the physical quotient
vertices named by the three routed child slots. -/
private theorem routedLastExit {bits : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {order : List (Fin g.vertexCount)} {len : order.length = g.vertexCount}
    {topo : g.IsTopologicalList order} {S : StaticTreeSlice mem treeBase g r dense}
    (bridge : RamStaticReaderBridge.StaticReaderBridge g r order len topo S)
    {d a b t u v y : Fin dense.length}
    (da : IsForestAncestor S.domParent d a) (db : IsForestAncestor S.domParent d b)
    (dt : IsForestAncestor S.domParent d t)
    (ua : IsForestAncestor S.domParent u a) (vb : IsForestAncestor S.domParent v b)
    (yt : IsForestAncestor S.domParent y t)
    (ud : S.domDepth u = S.domDepth d+1) (vd : S.domDepth v = S.domDepth d+1)
    (yd : S.domDepth y = S.domDepth d+1)
    (uv : u ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (aNe : a ≠ d) (bNe : b ≠ d)
    (cut : CutPair (S.ramQuotient d)) (target : Fin (S.ramQuotient d).vertexCount)
    (fst : cut.fst.val = S.selfSlotFn u) (snd : cut.snd.val = S.selfSlotFn v)
    (targetSlot : target.val = S.selfSlotFn y) :
    g.SurvivingPath (fun z => z = dense[a.val] ∨ z = dense[b.val]) r dense[t.val] ↔
      (S.ramQuotient d).SurvivingPath cut.Mem (S.ramQuotient d).root target ∨
      (¬ ∀ x, (S.ramQuotient d).ExitTailMem cut cut.fst target x → g.Dominates r dense[a.val] x) ∨
      (¬ ∀ x, (S.ramQuotient d).ExitTailMem cut cut.snd target x → g.Dominates r dense[b.val] x) := by
  let d' : Fin bridge.q.count := Fin.cast bridge.count_eq.symm d
  let origD := bridge.q.ids.originals.read d'
  have orig : origD = dense[d.val] := bridge.matchesReader.originals_eq d
  have atOwner {z : Fin dense.length} (h : IsForestAncestor S.domParent d z) :
      g.Dominates r origD dense[z.val] := by
    rw [orig]
    exact sliceAncestor_dominates S h
  let asSibling (z : Fin dense.length) (h : IsForestAncestor S.domParent d z) :
      Digraph.SiblingVertex g r origD := ⟨dense[z.val], S.reach_mem z.val z.isLt, atOwner h⟩
  let A := asSibling a da
  let B := asSibling b db
  let T := asSibling t dt
  have A_ne : A.val ≠ origD := fun eq => aNe (S.dense_injective (eq.trans orig))
  have B_ne : B.val ≠ origD := fun eq => bNe (S.dense_injective (eq.trans orig))
  obtain ⟨f,inj,onto,root,edges,names⟩ := physicalOwnerSiblingAdj bridge d
  let reachable := bridge.q.ids.original_reachable d'
  let Sibs := Digraph.siblingBlockSystem bridge.progress bridge.injRank bridge.q.parentSpec reachable
  have named {c z : Fin dense.length}
      (zc : IsForestAncestor S.domParent d z)
      (cz : IsForestAncestor S.domParent c z) (cd : S.domDepth c = S.domDepth d+1)
      (slot : Fin (S.ramQuotient d).vertexCount) (value : slot.val = S.selfSlotFn c) :
      f slot = Digraph.encodeSiblingBlockKey g r origD bridge.q.parent (Sibs.block (asSibling z zc)) ∧
        (Sibs.block (asSibling z zc)).val = dense[c.val] := by
    have child := mem_childSlice_of_query_ancestor S zc cz cd
    obtain ⟨parent,ne⟩ := ownerOriginalParent bridge d c child
    exact siblingSlot_of_dominating_child bridge.progress bridge.injRank bridge.q.parentSpec
      reachable (asSibling z zc) dense[c.val] (parent.trans orig.symm)
      (fun eq => ne (eq.trans orig)) (S.reach_mem c.val c.isLt)
      (sliceAncestor_dominates S cz) (f slot) (names slot c child value)
  obtain ⟨slotA,blockA⟩ := named da ua ud cut.fst fst
  obtain ⟨slotB,blockB⟩ := named db vb vd cut.snd snd
  obtain ⟨slotT,blockT⟩ := named dt yt yd target targetSlot
  have A_child : (Sibs.block A).val ≠ origD := by
    change (Sibs.block (asSibling a da)).val ≠ origD
    rw [blockA,orig]
    exact (ownerOriginalParent bridge d u (mem_childSlice_of_query_ancestor S da ua ud)).2
  have B_child : (Sibs.block B).val ≠ origD := by
    change (Sibs.block (asSibling b db)).val ≠ origD
    rw [blockB,orig]
    exact (ownerOriginalParent bridge d v (mem_childSlice_of_query_ancestor S db vb vd)).2
  have distinct {x z : Digraph.SiblingVertex g r origD} {i j : Fin dense.length}
      (xi : (Sibs.block x).val = dense[i.val]) (zj : (Sibs.block z).val = dense[j.val])
      (ne : i ≠ j) : Sibs.block x ≠ Sibs.block z :=
    fun eq => ne (S.dense_injective (xi.symm.trans ((congrArg Subtype.val eq).trans zj)))
  exact ownerLastExit_transport bridge.progress bridge.injRank bridge.q.parentSpec reachable
    rfl A B T cut target A_ne B_ne f (by intro u v eq; exact inj u v eq) onto root edges
    slotA slotB slotT A_child B_child (distinct blockA blockB uv)
    (distinct blockT blockA yu) (distinct blockT blockB yv)

/-- The Boolean expression returned by the bank agrees with
surviving reachability on the graph used to build the index. -/
private theorem routedBankAnswer {bits endpoints : Nat}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {order : List (Fin g.vertexCount)} {len : order.length = g.vertexCount}
    {topo : g.IsTopologicalList order} {S : StaticTreeSlice mem treeBase g r dense}
    (bridge : RamStaticReaderBridge.StaticReaderBridge g r order len topo S)
    {d a b t u v y : Fin dense.length}
    (da : IsForestAncestor S.domParent d a) (db : IsForestAncestor S.domParent d b)
    (dt : IsForestAncestor S.domParent d t)
    (ua : IsForestAncestor S.domParent u a) (vb : IsForestAncestor S.domParent v b)
    (yt : IsForestAncestor S.domParent y t)
    (ud : S.domDepth u = S.domDepth d+1) (vd : S.domDepth v = S.domDepth d+1)
    (yd : S.domDepth y = S.domDepth d+1)
    (uv : u ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (aNe : a ≠ d) (bNe : b ≠ d)
    [DecidableEq (CutPair (S.ramQuotient d))]
    {p : ForestDictionary.Rows (S.ramQuotient d)}
    {rows : Array (ForestHead.Vertex (S.ramQuotient d))}
    {size : rows.size = (S.ramQuotient d).vertexCount}
    {rank : ForestHead.Vertex (S.ramQuotient d) → Nat}
    {large : 3 ≤ (S.ramQuotient d).vertexCount}
    {reader : OrderedReaderResult p rows size rank large}
    {rankArc : ∀ i j, (S.ramQuotient d).HasQuotientArc i j → rank i < rank j}
    {flat : (S.ramQuotient d).IsFlat}
    (bank : ExitActualContract.ActualBuiltBank (S.ramQuotient d) p rows size rank
      large reader (denseRank S) rankArc flat bits endpoints)
    (cut : CutPair (S.ramQuotient d)) (target : Fin (S.ramQuotient d).vertexCount)
    (fst : cut.fst.val = S.selfSlotFn u) (snd : cut.snd.val = S.selfSlotFn v)
    (targetSlot : target.val = S.selfSlotFn y)
    (outside : ¬ cut.Mem target) :
    (¬ (S.ramQuotient d).ProperLoss cut target ∨
      ExitSummary.endpointsInside (S.entry a) (S.stop a)
        (ExitMap.Two.get (bank.model.ref cut target) 0) = false ∨
      ExitSummary.endpointsInside (S.entry b) (S.stop b)
        (ExitMap.Two.get (bank.model.ref cut target) 1) = false) ↔
      g.SurvivingPath (fun z => z = dense[a.val] ∨ z = dense[b.val]) r dense[t.val] := by
  obtain ⟨leftSide,rightSide⟩ := actualOwnerEndpointOrder bank cut
  have left := actualOwnerExitTest S d a bank cut target 0
  have right := actualOwnerExitTest S d b bank cut target 1
  rw [leftSide] at left
  rw [rightSide] at right
  exact ownerAnswer_iff bank.model cut target outside _ _ _ _ left right
    (routedLastExit bridge da db dt ua vb yt ud vd yd uv yu yv aNe bNe cut target fst snd targetSlot)

/-- Translate the two failed dense IDs back to the original IDs.
The graph-reachability bridge then applies to the same two failures. -/
private theorem ownerDenseReach {g gDag : Digraph}
    {dense : List (Fin g.vertexCount)} (distinct : dense.Nodup)
    {r : Fin g.vertexCount} (qPos : 0 < dense.length)
    (vertices : gDag.vertexCount = dense.length)
    (preserved : ∀ (failed : Fin g.vertexCount → Prop) (target : Fin dense.length),
      gDag.SurvivingPath
        (fun x => failed (dense[x.val]'(Nat.lt_of_lt_of_eq x.isLt vertices)))
        ⟨0,Nat.lt_of_lt_of_eq qPos vertices.symm⟩
        ⟨target.val,Nat.lt_of_lt_of_eq target.isLt vertices.symm⟩ ↔
      g.SurvivingPath failed r dense[target.val])
    (a b t : Fin dense.length) :
    gDag.SurvivingPath (fun x => x.val = a.val ∨ x.val = b.val)
      ⟨0,Nat.lt_of_lt_of_eq qPos vertices.symm⟩
      ⟨t.val,Nat.lt_of_lt_of_eq t.isLt vertices.symm⟩ ↔
    g.SurvivingPath (fun x => x = dense[a.val] ∨ x = dense[b.val]) r dense[t.val] := by
  have inj {i j : Fin dense.length} (eq : dense[i.val] = dense[j.val]) :
      i.val = j.val := by
    have pair := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp distinct)
    apply Classical.byContradiction
    intro unequal
    rcases Nat.lt_or_gt_of_ne unequal with before | after
    · exact pair _ _ i.isLt j.isLt before eq
    · exact pair _ _ j.isLt i.isLt after eq.symm
  have equiv (x : Fin gDag.vertexCount) (y : Fin dense.length) :
      dense[x.val]'(Nat.lt_of_lt_of_eq x.isLt vertices) = dense[y.val] ↔
        x.val = y.val := by
    constructor
    · exact fun eq => inj (i := Fin.cast vertices x) (j := y) eq
    · intro eq
      have castEq : Fin.cast vertices x = y := Fin.ext eq
      change dense[(Fin.cast vertices x).val] = dense[y.val]
      exact congrArg (fun i : Fin dense.length => dense[i.val]) castEq
  have same : (fun x : Fin gDag.vertexCount => x.val = a.val ∨ x.val = b.val) =
      (fun x : Fin gDag.vertexCount =>
        dense[x.val]'(Nat.lt_of_lt_of_eq x.isLt vertices) = dense[a.val] ∨
        dense[x.val]'(Nat.lt_of_lt_of_eq x.isLt vertices) = dense[b.val]) := by
    funext x
    exact propext (or_congr (equiv x a).symm (equiv x b).symm)
  rw [same]
  exact preserved (fun x => x = dense[a.val] ∨ x = dense[b.val]) t

/-- The owner reader in the published query ROM is the uniform
reader, with its return address pointing at the query halt. -/
private theorem uniformReaderPlacement (bits : Nat) (h24 : 24 < 2^bits) :
    let P := computeLayoutPCs bits h24 uniformOwnerLookup.codeLen
    let code := v14QueryArray bits h24 uniformOwnerLookup
    CodeAt code (uniformOwnerCode bits h24 P.offOwner P.offHalt) P.offOwner ∧
      P.offHalt < code.size := by
  intro P code
  have codeSize : code.size = P.offHalt + 1 :=
    RamV14QueryDispatch.v14QueryArray_size h24 uniformOwnerLookup
  have segSize : (uniformOwnerCode bits h24 P.offOwner P.offHalt).size =
      uniformOwnerLookup.codeLen := uniformOwnerCode_size bits h24 P.offOwner P.offHalt
  have beforeHalt : P.offOwner + uniformOwnerLookup.codeLen ≤ P.offHalt := by
    dsimp only [P,computeLayoutPCs]
    omega
  refine ⟨⟨by rw [segSize]; omega,?_⟩,by omega⟩
  intro i hi
  rw [segSize] at hi
  exact getElem?_v14_owner h24 uniformOwnerLookup hi

set_option maxHeartbeats 3500000 in
/-- Execute the uniform reader on the exact index produced by the owner
loop and relate its result to the two failed vertices in the dense DAG. -/
private theorem ownerBridge {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw))
    (t : State (layout16 bits inputCap workCap hi hw)) (ownerUsed : Nat)
    (fits : C.retBase+ownerUsed ≤ workCap)
    (frame : ∀ addr < C.sb+C.dirRel, t.data[addr]? = C.s0.data[addr]?)
    (retained : ∀ d : Fin C.Q, 3 ≤ (C.S.ramQuotient d).vertexCount →
      OwnerRetainedWitness C t.data (C.retBase+ownerUsed) d) :
    let Q := C.Q
    let n := C.n
    let gtBase := C.gtBase
    let dirRel := C.dirRel
    let sb := C.sb
    let h24 := C.h24
    let S := C.S
    let hnEq := C.hnEq
    let g := C.g
    let g' := C.g'
    let r := C.r
    let order := C.order
    let hTopo := C.hTopo
    ∀ (Iwords : Array (Word bits)) (hI : Iwords.size ≤ 2 ^ bits)
  (hWork : OracleContractV14.queryWorkCapV14 ≤ 2 ^ bits)
  (gtBaseW dirBaseW : Word bits)
  {gDag : Digraph} (dagVC : gDag.vertexCount = Q)
  (_hDagReach : ∀ (failed : Fin g.vertexCount → Prop) (tD : Fin Q),
    gDag.SurvivingPath
      (fun x => failed ⟨((RamDagReach.denseVertices g' r order hTopo)[x.val]'(Nat.lt_of_lt_of_eq x.isLt dagVC)).val,
        Nat.lt_of_lt_of_eq ((RamDagReach.denseVertices g' r order hTopo)[x.val]'(Nat.lt_of_lt_of_eq x.isLt dagVC)).isLt hnEq⟩)
      ⟨0, Nat.lt_of_lt_of_eq S.qPos dagVC.symm⟩ ⟨tD.val, Nat.lt_of_lt_of_eq tD.isLt dagVC.symm⟩ ↔
      g'.SurvivingPath (fun x => failed ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hnEq⟩) r
        ((RamDagReach.denseVertices g' r order hTopo)[tD.val]'tD.isLt)),
  Iwords.size = dirRel + 2 * Q + ownerUsed →
  gtBaseW.val = gtBase →
  dirBaseW.val = dirRel →
  (∀ j < Iwords.size, j ≠ RamV14QueryDispatch.hdrRetainedWords → (j < dirRel ∨ dirRel + 2 * Q ≤ j) →
    Iwords[j]? = t.data[sb + j]?) →
  (∀ j < 2 * Q, ∃ w₀ w₁ : Word bits,
    t.data[sb + dirRel + j]? = some w₀ ∧ Iwords[dirRel + j]? = some w₁ ∧
    w₁.val = if w₀.val = 0 then 0 else w₀.val - sb) →
  ∀ {d a b tD u v y : Fin Q} {uSlotW vSlotW ySlotW : Word bits},
    Iwords[(24 + n + Q) + u.val]? = some uSlotW →
    Iwords[(24 + n + Q) + v.val]? = some vSlotW →
    Iwords[(24 + n + Q) + y.val]? = some ySlotW →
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
      st.pc = (computeLayoutPCs bits h24 uniformOwnerLookup.codeLen).offOwner →
      st.data.size = 64 →
      (readReg st rZero).val = d.val →
      readReg st rOne = uSlotW →
      readReg st (2 : Fin 16) = vSlotW →
      readReg st (3 : Fin 16) = ySlotW →
      readReg st (4 : Fin 16) = dirBaseW →
      readReg st r15 = gtBaseW →
      ∀ {aW bW : Word bits},
        aW.val = a.val → bW.val = b.val →
        st.data[RamV14QueryDispatch.scA]? = some aW → st.data[RamV14QueryDispatch.scB]? = some bW →
        ∃ res k, k ≤ uniformOwnerLookup.stepBound ∧
        Steps (v14QueryArray bits h24 uniformOwnerLookup) ⟨Iwords, rfl⟩ k st res ∧
        res.pc = (computeLayoutPCs bits h24 uniformOwnerLookup.codeLen).offHalt ∧
        ((readReg res rZero).val ≠ 0 ↔
          gDag.SurvivingPath (fun w => w.val = a.val ∨ w.val = b.val)
            ⟨0, Nat.lt_of_lt_of_eq S.qPos dagVC.symm⟩ ⟨tD.val, Nat.lt_of_lt_of_eq tD.isLt dagVC.symm⟩) := by
  intro Q n gtBase dirRel sb h24 S hnEq g g' r order hTopo
  intro Iwords hI hWork gtBaseW dirBaseW gDag dagVC dagReach size gtVal dirVal copy relocated
  intro d a b tD u v y uW vW yW readU readV readY nab nba da db dt _ _ _ _
    ua ud vb vd yt yd uv yu yv st pc sz rd ru rv ry rdir _ aW bW aVal bVal readA readB
  have qPos : 0 < Q := S.qPos
  have gtLen : 11*Q ≤ C.gtLen := C.hGtLenMin
  have dirEq : dirRel = gtBase+C.gtLen := rfl
  have gtEq : gtBase = 24+n+3*Q := rfl
  have workLt := C.hWCLt
  have idxLt : Iwords.size < 2^bits := by
    change sb+dirRel+2*Q+ownerUsed ≤ workCap at fits
    omega
  have preCopy : ∀ j < Iwords.size, j ≠ RamV14QueryDispatch.hdrRetainedWords →
      j < dirRel → Iwords[j]? = t.data[sb+j]? :=
    fun j inside header before => copy j inside header (Or.inl before)
  have kept : ∀ j < sb+dirRel, t.data[j]? = C.s0.data[j]? := frame
  have headerRead (k : Nat) (before : k < dirRel)
      (header : k ≠ RamV14QueryDispatch.hdrRetainedWords) :
      Iwords[k]? = C.s0.data[sb+k]? :=
    (preCopy k (by omega) header before).trans (kept (sb+k) (by omega))
  have eHeader : (Iwords[RamV14QueryDispatch.hdrEntryBase]?).map Fin.val = some (gtBase+4*Q) := by
    rw [headerRead RamV14QueryDispatch.hdrEntryBase
      (by change 16 < dirRel; omega) (by decide)]
    exact C.hHdrEntry
  have sHeader : (Iwords[RamV14QueryDispatch.hdrStopBase]?).map Fin.val = some (gtBase+5*Q) := by
    rw [headerRead RamV14QueryDispatch.hdrStopBase
      (by change 17 < dirRel; omega) (by decide)]
    exact C.hHdrStop
  have gtRead : ∀ j < 11*Q, C.s0.data[sb+gtBase+j]? = C.s0.data[C.treeBase+j]? := by
    intro j hj
    change C.s0.data[C.sb+(24+C.n+3*C.Q)+j]? = C.s0.data[C.treeBase+j]?
    exact C.hGtCopy j hj
  have eCol : ∀ z : Fin Q, (Iwords[gtBase+4*Q+z.val]?).map Fin.val = some (S.entry z) :=
    sealedTreeColumn (gtBase := gtBase) (offset := 4*Q) (q := Q)
      (by change 15 < gtBase; omega) (by omega) (by omega)
      (fun z => by have := z.isLt; simpa only [Nat.add_assoc] using gtRead (4*Q+z.val) (by omega))
      kept preCopy S.entry_mem
  have sCol : ∀ z : Fin Q, (Iwords[gtBase+5*Q+z.val]?).map Fin.val = some (S.stop z) :=
    sealedTreeColumn (gtBase := gtBase) (offset := 5*Q) (q := Q)
      (by change 15 < gtBase; omega) (by omega) (by omega)
      (fun z => by have := z.isLt; simpa only [Nat.add_assoc] using gtRead (5*Q+z.val) (by omega))
      kept preCopy S.stop_mem
  obtain ⟨ePtr,sPtr,eA,sA,eh,sh,eAc,sAc,eAf,sAf,eAv,sAv⟩ :=
    sealedFailureInterval Iwords eHeader sHeader eCol sCol hI a aW aVal
  obtain ⟨ePtr',sPtr',eB,sB,eh',sh',eBc,sBc,eBf,sBf,eBv,sBv⟩ :=
    sealedFailureInterval Iwords eHeader sHeader eCol sCol hI b bW bVal
  have sameE : ePtr' = ePtr := Option.some.inj (eh'.symm.trans eh)
  have sameS : sPtr' = sPtr := Option.some.inj (sh'.symm.trans sh)
  subst ePtr'; subst sPtr'
  have slotLo : RamV14QueryDispatch.hdrRetainedWords < 24+n+Q := by
    change 15 < 24+n+Q
    omega
  have slotHi : 24+n+Q+Q ≤ dirRel := by omega
  have slotColumn : ∀ j : Fin Q, (C.s0.data[sb+(24+n+Q)+j.val]?).map Fin.val =
      some (S.selfSlotFn j) := fun j => by
    simpa only [Nat.add_assoc] using C.hSelfSlot j
  obtain ⟨isLarge,uH,vH,yH,nonrootU,nonrootV,different,slotU,slotV,slotY⟩ :=
    queryOwnerSlots S da db dt ua vb yt ud vd yd uv slotLo slotHi
      slotColumn kept preCopy readU readV readY
  have namedU := sealedSelfSlot slotLo slotHi slotColumn kept preCopy u readU
  have namedV := sealedSelfSlot slotLo slotHi slotColumn kept preCopy v readV
  have namedY := sealedSelfSlot slotLo slotHi slotColumn kept preCopy y readY
  let bridge := RamStaticReaderBridge.StaticReaderBridge.ofSlice g' r order C.hLen hTopo S C.hMatches
  have distinctSlots {i j : Fin Q} (hi : i ∈ S.childSlice d) (hj : j ∈ S.childSlice d)
      (same : S.selfSlotFn i = S.selfSlotFn j) : i = j := by
    obtain ⟨eq,_,_⟩ := ownerExactAdj bridge d
    let w : Fin (bridge.rows.length (Fin.cast bridge.count_eq.symm d)) :=
      ⟨S.selfSlotFn i, by
        have h := S.selfSlotFn_lt i
        rw [((S.mem_childSlice_iff d i).mp hi).2] at h
        have physical : S.selfSlotFn i < (S.ramQuotient d).vertexCount := by
          change S.selfSlotFn i < 1+(S.childSlice d).length
          omega
        exact Nat.lt_of_lt_of_eq physical eq⟩
    have ki := denseSlotChild bridge d i hi w rfl
    have kj := denseSlotChild bridge d j hj w same
    exact Fin.ext (congrArg (fun z : Fin bridge.q.count => z.val) (Sum.inr.inj (ki.symm.trans kj)))
  have yuH : yH ≠ uH := fun e => yu (distinctSlots
    (mem_childSlice_of_query_ancestor S dt yt yd) (mem_childSlice_of_query_ancestor S da ua ud)
    (namedY.symm.trans (slotY.trans ((congrArg Fin.val e).trans (slotU.symm.trans namedU)))))
  have yvH : yH ≠ vH := fun e => yv (distinctSlots
    (mem_childSlice_of_query_ancestor S dt yt yd) (mem_childSlice_of_query_ancestor S db vb vd)
    (namedY.symm.trans (slotY.trans ((congrArg Fin.val e).trans (slotV.symm.trans namedV)))))
  obtain ⟨packedD,packedV,_,_,_,_,large,_,_,bank,floor,bases,mapsAt,top,occupied,columns,maps,
    baseLo,baseHi,capacity,ownerLt,fitD,fitO,rankBound,keyFit,sitesFit,built,payWords,
    tableLo,payloadAt,payloadEnd,atD,atV,ready,desc,view,payEq,spanFit,topGe⟩ := retained d isLarge isLarge
  let X := fromFloor (S.ramQuotient d) bank.bundle.F floor bases mapsAt large
    bank.bundle.hRoot.choose occupied columns maps baseLo baseHi capacity ownerLt
  have rowsCount : (lookupSpans X).length = 8 := rfl
  have positive : 0 < RamOwnerRetention.payloadWords (lookupSpans X) := by
    rw [RamOwnerRetention.lookupSpans_words]
    omega
  have payloadFit : packedV+RamOwnerRetention.payloadWords (lookupSpans X) ≤ Iwords.size := by
    change sb+packedV+payWords ≤ sb+dirRel+2*Q+ownerUsed at payloadEnd
    rw [size,← payEq]
    omega
  obtain ⟨countW,payloadW,dAt,vAt,dVal,vVal,dPos,dFit,dirFit,descFinal,viewFinal⟩ :=
    sealedOwnerEntry d size hI tableLo (by rw [rowsCount]; exact payloadAt) positive payloadFit
      (by omega) desc view copy relocated atD atV
  obtain ⟨codeAt,returnFits⟩ := uniformReaderPlacement bits h24
  have topFits : Q ≤ top := Nat.le_trans (show Q ≤ n from C.hQLe) topGe
  have eFit (z : Fin Q) : S.entry z < top :=
    Nat.lt_of_lt_of_le (S.entry_lt_stop z).1
      (Nat.le_trans (show S.stop z ≤ Q from (S.entry_lt_stop z).2) topFits)
  have eAfit : eA.val < top := eAv.symm ▸ eFit a
  have eBfit : eB.val < top := eBv.symm ▸ eFit b
  have sApos : 0 < sA.val := by have h := S.entry_lt_stop a; omega
  have sBpos : 0 < sB.val := by have h := S.entry_lt_stop b; omega
  obtain ⟨res,k,bound,trace,returnPC,answer⟩ :=
    uniformOwnerCode_run_bank h24 (hiPhy := hI) (h64 := hWork) ⟨Iwords,rfl⟩ codeAt returnFits
      bank occupied columns maps baseLo baseHi capacity ownerLt idxLt fitD fitO rankBound keyFit sitesFit ready
      pc sz rd (by omega) ru rv ry ((congrArg Fin.val rdir).trans dirVal) dirFit dAt vAt dVal dPos vVal
      (by rw [rowsCount] at dFit; exact dFit)
      descFinal viewFinal payloadFit spanFit readA readB eh sh eAc sAc eBc sBc eAf sAf eBf sBf
      nonrootU nonrootV different slotU slotV slotY eAfit sApos eBfit sBpos
  have aNe : a ≠ d := fun h => nab (h.symm ▸ db)
  have bNe : b ≠ d := fun h => nba (h.symm ▸ da)
  let vertex (z : Fin Q) : Fin g'.vertexCount :=
    (RamDagReach.denseVertices g' r order hTopo)[z.val]'z.isLt
  have semantics : (readReg res rZero).val ≠ 0 ↔
      g'.SurvivingPath (fun x => x = vertex a ∨ x = vertex b) r (vertex tD) := by
    by_cases ord : uH.val < vH.val
    · let cut : CutPair (S.ramQuotient d) := ⟨uH,vH,nonrootU,nonrootV,different⟩
      have bankAnswer := routedBankAnswer bridge da db dt ua vb yt ud vd yd uv yu yv aNe bNe bank
        cut yH (slotU.symm.trans namedU) (slotV.symm.trans namedV) (slotY.symm.trans namedY)
        (fun hit => hit.elim yuH yvH)
      simp only [dite_eq_left ord,ite_eq_left ord,eAv,sAv,eBv,sBv] at answer
      exact answer.trans bankAnswer
    · let cut : CutPair (S.ramQuotient d) := ⟨vH,uH,nonrootV,nonrootU,different.symm⟩
      have bankAnswer := routedBankAnswer bridge db da dt vb ua yt vd ud yd uv.symm yv yu bNe aNe bank
        cut yH (slotV.symm.trans namedV) (slotU.symm.trans namedU) (slotY.symm.trans namedY)
        (fun hit => hit.elim yvH yuH)
      simp only [dite_eq_right ord,ite_eq_right ord,eAv,sAv,eBv,sBv] at answer
      have flipped := answer.trans bankAnswer
      have sameFailures : (fun x : Fin g'.vertexCount => x = vertex b ∨ x = vertex a) =
          (fun x : Fin g'.vertexCount => x = vertex a ∨ x = vertex b) :=
        funext (fun _ => propext or_comm)
      rw [← sameFailures]
      exact flipped
  have graphTransfer := ownerDenseReach S.nodup S.qPos dagVC
    (fun failed target => dagReach (fun x => failed (Fin.cast hnEq.symm x)) target)
    a b tD
  exact ⟨res,k,bound,trace,returnPC,semantics.trans graphTransfer.symm⟩

/-- The concrete owner builder and uniform reader satisfy the global
oracle's owner-loop contract. -/
def ownerLoopContractUniform : OwnerLoopContract uniformOwnerLookup where
  codeLen := ownerCodeLen
  codeLen_pos := ownerCodeLen_pos
  stepFactor := 900000000
  stepFactor_le := by decide
  retainedFactor := 150000
  retainedFactor_le := Nat.le_refl _
  ownerCode := ownerCode
  size_eq := ownerCode_size
  halt_at := ownerCode_halt_at
  run_spec := by
    intro bits inputCap workCap hi hw h24 h32 input g g' r hnEq hmLe acyc order len topo
      treeBase emitBase loopBase sb gtLen forestUsed hWorkCap hBits hSbEq hForestLe s
    intro Q gtBase dirRel
    intro hSz hQPos hQLe hConst hR5 hR6 hR7 hR8 hR9 S packedLayout flat records qStart arcs
      hdrQ hdrSelf hdrEntry hdrStop hdrDepth hdrDir hdrCount selfSlots dirZero gtCopy
      countCopy lengthMin lengthMax emitEnd dirFits
    let C : OwnerLoopCtx (hi := hi) (hw := hw) :=
      { h24 := h24, h32 := h32, input := input, g := g, g' := g', r := r
        hnEq := hnEq, hArcLe := hmLe, hAcyc := acyc, order := order, hLen := len, hTopo := topo
        treeBase := treeBase, emitBase := emitBase, loopBase := loopBase, sb := sb
        gtLen := gtLen, forestUsed := forestUsed, hWC := hWorkCap, hWCLt := hBits
        hSb := hSbEq, hForestUsed := hForestLe, s0 := s, hS0Sz := hSz
        hQPos := hQPos, hQLe := hQLe, hConst0 := hConst
        hR5 := hR5, hR6 := hR6, hR7 := hR7, hR8 := hR8, hR9 := hR9
        S := S, hMatches := packedLayout, hFlat := flat, hForestRec := records, hQStart := qStart
        hEmitted := arcs, hHdrQ := hdrQ, hHdrSelf := hdrSelf, hHdrEntry := hdrEntry
        hHdrStop := hdrStop, hHdrDepth := hdrDepth, hHdrDir := hdrDir, hHdrCnt := hdrCount
        hSelfSlot := selfSlots, hDirZero := dirZero, hGtCopy := gtCopy, hCountCopy := countCopy
        hGtLenMin := lengthMin, hGtLen := lengthMax, hEmitEnd := emitEnd, hDirFit := dirFits }
    obtain ⟨steps,t,used,cost,storage,fits,ran,pc,data,constants,r5At,r6At,r8At,r9At,frame,
      _,banks,directory⟩ := run_ownerCode C (mkOwnerPlacements hw C.hWide C.hW5k)
    have codeEq : ownerCode (hi := hi) (hw := hw) h24 = realOwnerCode (hi := hi) hw C.hWide C.hW5k := by
      unfold ownerCode
      rw [dite_eq_left (And.intro C.hWide C.hW5k)]
    have last : offHalt bits C.hWide = ownerCodeLen-1 := by
      have length := realOwnerCode_size_eq_offHalt (hi := hi) hw C.hWide C.hW5k
      rw [← codeEq, ownerCode_size] at length
      omega
    rw [← codeEq] at ran
    exact ⟨steps,t,used,cost,storage,fits,ran,pc.trans last,data,constants,
      r5At,r6At,r8At,r9At,frame,directory,ownerBridge C t used fits frame banks⟩

/-- Paper B v1.4 Theorem 1.1 for the concrete word-RAM builder and
uniform two-failure query program. -/
theorem theorem11 :
    OracleContractV14.OracleContractV14 (OracleContractV14.fixedInterfaceV14
      (RamV14GlobalBuild.v14BuildCode uniformOwnerLookup ownerLoopContractUniform)
      (RamV14QueryDispatch.v14QueryCode uniformOwnerLookup)) :=
  RamV14GlobalBuild.oracleContractV14_of_owner uniformOwnerLookup ownerLoopContractUniform
    (by decide)

end OwnerLoopProof

end PaperB.StaticLookup.RamOwnerFamilyLoop
