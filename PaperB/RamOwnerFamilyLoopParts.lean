module

public import PaperB.RamOwnerCompleteIter
public import PaperB.RamOwnerUniformVM
public import PaperB.RamV14GlobalBuild
public import PaperB.RamStaticReaderBridge
public import PaperB.LastExitIntervals
public import PaperB.RamOwnerLookupComplete
public import PaperB.RamOwnerRetentionEntry
public import Lean

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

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
  simp [RamLayoutStraight.phase, RamForestProgram.Sweep.mkPhase, Phase.ofLast]

end SubBlock

section OwnerProgram

def vSb (workCap : Nat) : Nat := 3 * (workCap / 500)
def vOuterIn (workCap : Nat) : Nat := 3 * (workCap / 500)
def vOuterCap (workCap : Nat) : Nat := 60 * vSb workCap
def vOwnerIn (workCap : Nat) : Nat := 3 * (workCap / 500)
def vOwnerCap (workCap : Nat) : Nat := 56 * vSb workCap
def vExitCap (workCap : Nat) : Nat := 3 * vSb workCap

theorem v_caps_lt {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (_hW5k : 5000 ≤ workCap) :
    vOuterIn workCap ≤ 2 ^ bits ∧ vOuterCap workCap < 2 ^ bits ∧
    vOwnerIn workCap ≤ 2 ^ bits ∧ vOwnerCap workCap ≤ 2 ^ bits ∧
    vExitCap workCap ≤ 2 ^ bits ∧ vExitCap workCap < 2 ^ bits := by
  unfold vOuterIn vOuterCap vOwnerIn vOwnerCap vExitCap vSb
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem v_outer_ge58 {workCap : Nat} (hW5k : 5000 ≤ workCap) :
    58 ≤ vOuterCap workCap := by
  unfold vOuterCap vSb; omega

def vCtrl (workCap : Nat) (hW5k : 5000 ≤ workCap) : RamOwnerExitEntry.Control (vOuterCap workCap) :=
  ⟨10, by have := v_outer_ge58 hW5k; omega⟩

def vRow (workCap : Nat) (hW5k : 5000 ≤ workCap) : RamOwnerCallEntry.LookupResumeRow (vOuterCap workCap) :=
  ⟨13, by have := v_outer_ge58 hW5k; omega⟩

def vIt (workCap : Nat) (hW5k : 5000 ≤ workCap) : RamOwnerCompleteIter.IterSlots (vOuterCap workCap) :=
  ⟨19, by have := v_outer_ge58 hW5k; omega⟩

def vPins {bits : Nat} (hWide : 5969 < 2 ^ bits) : RamOwnerExitEntry.Pins bits :=
  ⟨⟨45, by omega⟩, ⟨46, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩

def vSlots {bits : Nat} (workCap : Nat) (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    RamOwnerCallEntry.Slots bits (vOuterCap workCap) :=
  ⟨⟨45, by omega⟩, ⟨46, by omega⟩, 47, by dsimp; omega, by dsimp; omega, by have := v_outer_ge58 hW5k; omega⟩

def vPreCode {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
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

private meta def foldNatAdd (a b : Expr) : Expr :=
  match a.nat?, b.nat? with | some x, some y => mkNatLit (x + y) | _, _ => mkNatAdd a b

private meta def foldNatSub (a b : Expr) : Expr :=
  match a.nat?, b.nat? with | some x, some y => mkNatLit (x - y) | _, _ => mkApp2 (mkConst ``Nat.sub) a b

private meta def foldNatMul (a b : Expr) : Expr :=
  match a.nat?, b.nat? with | some x, some y => mkNatLit (x * y) | _, _ => mkNatMul a b

private meta def foldNatMin (a b : Expr) : MetaM Expr := do
  match a.nat?, b.nat? with
  | some x, some y => return mkNatLit (min x y)
  | _, _ => mkAppM ``Min.min #[a, b]

mutual
private meta partial def natExprProof (e : Expr) : MetaM (Expr × Expr) := do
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

private meta partial def listLenProof (lenExpr : Expr) : MetaM (Expr × Expr) := do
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

private meta partial def progSizeProof (sizeExpr : Expr) : MetaM (Expr × Expr) := do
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

theorem vPreCode_size_const {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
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
def mulConstOps {bits : Nat} (dst src : Fin 15) (c : Nat) : List (Op bits) :=
  mulConstOpsAux 16 dst src c

/-- Load `[baseReg + off]` into `dst` using `tmp` (`tmp ≠ baseReg`). -/
def loadOffOps {bits : Nat} (hWide : 5969 < 2 ^ bits) (baseReg dst tmp : Fin 15)
    (off : Nat) (hoff : off ≤ 5969) : List (Op bits) :=
  [.constant tmp ⟨off, by omega⟩, .add tmp baseReg tmp, .read dst tmp]

/-- Store `valReg` to `[baseReg + off]` using `tmp` (`tmp ≠ baseReg`, `tmp ≠ valReg`). -/
def storeOffOps {bits : Nat} (hWide : 5969 < 2 ^ bits) (baseReg valReg tmp : Fin 15)
    (off : Nat) (hoff : off ≤ 5969) : List (Op bits) :=
  [.constant tmp ⟨off, by omega⟩, .add tmp baseReg tmp, .store tmp valReg]

abbrev scN : Nat := 0
abbrev scM : Nat := 1
abbrev scRoot : Nat := 2
abbrev scQ : Nat := 3
abbrev scTreeBase : Nat := 4
abbrev scEmitBase : Nat := 5
abbrev scLoopBase : Nat := 6
abbrev scSb : Nat := 7
abbrev scD : Nat := 8
abbrev scDirPtr : Nat := 9
abbrev scRetBase : Nat := 10
abbrev scRetCur : Nat := 11
abbrev scND : Nat := 12
abbrev scMD : Nat := 13
abbrev scQStart : Nat := 14
abbrev scTable : Nat := 15
abbrev scDst : Nat := 16
abbrev scPayWords : Nat := 17
abbrev scInBaseVM : Nat := 18
abbrev scWorkBaseVM : Nat := 19
abbrev scRegBaseVM : Nat := 20

def initOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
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

def prepOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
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

def zeroRegLoopOps {bits : Nat} : List (Op bits) :=
  (List.replicate 17 ([.store 11 0, .add 11 11 1] : List (Op bits))).flatten

def setupPreP1 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scRegBaseVM (by decide) ++
  zeroRegLoopOps ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 4 14 scND (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide)

def setupPreP2 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  mulConstOps 7 4 32 ++
  mulConstOps 13 5 7 ++
  [.add 7 7 13, .constant 14 ⟨17, by omega⟩, .add 7 7 14] ++
  mulConstOps 8 4 25 ++
  [.add 8 8 13, .constant 14 ⟨13, by omega⟩, .add 8 8 14] ++
  mulConstOps 10 6 60 ++
  mulConstOps 12 6 56 ++
  [.add 13 6 6, .constant 14 ⟨60, by omega⟩, .add 13 13 14]

def setupPreP3 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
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

def setupPreP4 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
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

def setupPreOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  setupPreP1 hWide ++ setupPreP2 hWide ++ setupPreP3 hWide ++ setupPreP4 hWide

def prepHeadCopyOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  loadOffOps hWide 2 9 14 scM (by decide) ++
  loadOffOps hWide 2 10 14 scQStart (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide) ++
  [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 9, .add 3 3 1, .add 3 3 10,
   .add 4 11 6, .add 4 4 6, .add 4 4 6, .constant 14 ⟨60, by omega⟩, .add 4 4 14, .add 4 4 5]

def prepTailCopyOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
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

def prepRawSrcOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  loadOffOps hWide 2 10 14 scQStart (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide) ++
  [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 1, .add 3 3 10,
   .add 4 11 6, .add 4 4 6, .constant 14 ⟨63, by omega⟩, .add 4 4 14]

def prepRawHeadOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 7 14 scEmitBase (by decide) ++
  loadOffOps hWide 2 8 14 scN (by decide) ++
  loadOffOps hWide 2 9 14 scM (by decide) ++
  loadOffOps hWide 2 10 14 scQStart (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 5 14 scMD (by decide) ++
  [.add 3 7 8, .add 3 3 8, .add 3 3 8, .add 3 3 9, .add 3 3 1, .add 3 3 10,
   .add 4 11 6, .add 4 4 6, .constant 14 ⟨63, by omega⟩, .add 4 4 14, .add 4 4 5]

def finishPreSetupOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 10 14 scInBaseVM (by decide) ++
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 12 14 scRegBaseVM (by decide)

def setupLookupOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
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

def setupRetainP1 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 12 14 scRegBaseVM (by decide) ++
  loadOffOps hWide 11 4 14 48 (by decide) ++
  loadOffOps hWide 11 5 14 50 (by decide) ++
  loadOffOps hWide 11 7 14 51 (by decide) ++
  loadOffOps hWide 11 8 14 52 (by decide) ++
  loadOffOps hWide 11 13 14 53 (by decide)

def setupRetainP2 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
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

def setupRetainP3 {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  mulConstOps 9 7 16026 ++
  mulConstOps 13 4 8 ++
  [.add 9 9 13, .constant 14 ⟨5969, hWide⟩, .add 9 9 14] ++
  storeOffOps hWide 2 9 14 scPayWords (by decide) ++
  [.add 10 11 6, .add 10 10 6, .constant 14 ⟨60, Nat.lt_trans (by decide : 60 < 5969) hWide⟩, .add 10 10 14,
   .add 11 11 6, .add 11 11 6, .add 11 11 6, .add 11 11 6]

def setupRetainOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  setupRetainP1 hWide ++ setupRetainP2 hWide ++ setupRetainP3 hWide

def prepDescCopyOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 7 14 scTable (by decide) ++
  loadOffOps hWide 2 4 14 scRetCur (by decide) ++
  [.add 3 11 6, .add 3 3 6, .add 3 3 6, .add 3 3 6, .add 3 3 7,
   .constant 5 ⟨16, by omega⟩]

def prepPayCopyOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 11 14 scWorkBaseVM (by decide) ++
  loadOffOps hWide 2 6 14 scSb (by decide) ++
  loadOffOps hWide 2 7 14 scDst (by decide) ++
  loadOffOps hWide 2 4 14 scRetCur (by decide) ++
  loadOffOps hWide 2 5 14 scPayWords (by decide) ++
  [.add 3 11 6, .add 3 3 6, .add 3 3 6, .add 3 3 6, .add 3 3 7,
   .constant 14 ⟨16, by omega⟩, .add 4 4 14]

def dirUpdateOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 3 14 scRetCur (by decide) ++
  loadOffOps hWide 2 4 14 scDirPtr (by decide) ++
  loadOffOps hWide 2 5 14 scPayWords (by decide) ++
  [.store 4 3, .add 4 4 1,
   .constant 14 ⟨16, by omega⟩, .add 6 3 14,
   .store 4 6,
   .add 6 6 5] ++
  storeOffOps hWide 2 6 14 scRetCur (by decide)

def nextIterOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 3 14 scD (by decide) ++
  loadOffOps hWide 2 4 14 scDirPtr (by decide) ++
  [.add 3 3 1, .add 4 4 1, .add 4 4 1] ++
  storeOffOps hWide 2 3 14 scD (by decide) ++
  storeOffOps hWide 2 4 14 scDirPtr (by decide)

def epiOps {bits : Nat} (hWide : 5969 < 2 ^ bits) : List (Op bits) :=
  loadOffOps hWide 2 3 14 scM (by decide) ++
  loadOffOps hWide 2 4 14 scRoot (by decide) ++
  loadOffOps hWide 2 5 14 scQ (by decide) ++
  loadOffOps hWide 2 6 14 scTreeBase (by decide) ++
  loadOffOps hWide 2 9 14 scSb (by decide) ++
  loadOffOps hWide 2 10 14 scRetBase (by decide) ++
  loadOffOps hWide 2 11 14 scRetCur (by decide) ++
  [.subtract 8 11 10] ++
  loadOffOps hWide 2 2 14 scN (by decide)

def offIter (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := (initOps (bits := bits) hWide).length + 1
def offPrep (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offIter bits hWide + 7
def offLarge (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrep bits hWide + (prepOps (bits := bits) hWide).length + 1
def offSetupPre (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offLarge bits hWide + 5
def offCopySrc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offSetupPre bits hWide + (setupPreOps (bits := bits) hWide).length + 1
def offPrepHead (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopySrc bits hWide + 9
def offCopyHead (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepHead bits hWide + (prepHeadCopyOps (bits := bits) hWide).length + 1
def offPrepTail (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyHead bits hWide + 9
def offCopyTail (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepTail bits hWide + (prepTailCopyOps (bits := bits) hWide).length + 1
def offPrepRawSrc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyTail bits hWide + 9
def offCopyRawSrc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepRawSrc bits hWide + (prepRawSrcOps (bits := bits) hWide).length + 1
def offPrepRawHead (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyRawSrc bits hWide + 9
def offCopyRawHead (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepRawHead bits hWide + (prepRawHeadOps (bits := bits) hWide).length + 1
def offFinPre (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyRawHead bits hWide + 9
def offVMPre (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offFinPre bits hWide + (finishPreSetupOps (bits := bits) hWide).length + 1
def offSetupLookup (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offVMPre bits hWide + vmStride * 41746
def offVMLookup (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offSetupLookup bits hWide + (setupLookupOps (bits := bits) hWide).length + 1
def offSetupRetain (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offVMLookup bits hWide + vmStride * 25131
def offVMRetain (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offSetupRetain bits hWide + (setupRetainOps (bits := bits) hWide).length + 1
def offPrepDesc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offVMRetain bits hWide + vmStride * 218
def offCopyDesc (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepDesc bits hWide + (prepDescCopyOps (bits := bits) hWide).length + 1
def offPrepPay (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyDesc bits hWide + 9
def offCopyPay (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offPrepPay bits hWide + (prepPayCopyOps (bits := bits) hWide).length + 1
def offDirUpd (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offCopyPay bits hWide + 9
def offNextIter (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offDirUpd bits hWide + (dirUpdateOps (bits := bits) hWide).length + 1
def offEpi (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offNextIter bits hWide + (nextIterOps (bits := bits) hWide).length + 1
def offHalt (bits : Nat) (hWide : 5969 < 2 ^ bits) : Nat := offEpi bits hWide + (epiOps (bits := bits) hWide).length + 1

def vBuildCode {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    Program (Layout.mk 16 (vOwnerIn workCap) (vOwnerCap workCap)
      (v_caps_lt hw hWide hW5k).2.2.1 (v_caps_lt hw hWide hW5k).2.2.2.1) :=
  RamOwnerLookupComplete.buildFromRegisters
    (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
    (Nat.lt_trans (by decide : 2500 < 5969) hWide)

def vRetainCode {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    Program (Layout.mk 16 (vOwnerIn workCap) (vOwnerCap workCap)
      (v_caps_lt hw hWide hW5k).2.2.1 (v_caps_lt hw hWide hW5k).2.2.2.1) :=
  (RamOwnerRetention.retainFromRegisters
    (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
    (Nat.lt_trans (by decide : 5950 < 5969) hWide)).code

theorem vBuildCode_size_const {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (vBuildCode hw hWide hW5k).size = 25131 :=
  vBuild_size_const _

theorem vRetainCode_size_const {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (vRetainCode hw hWide hW5k).size = 218 :=
  vRetain_size_const _

theorem vBuildCode_eq {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    vBuildCode hw hWide hW5k =
      RamOwnerLookupComplete.buildFromRegisters
        (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
        (Nat.lt_trans (by decide : 2500 < 5969) hWide) := rfl

theorem vRetainCode_eq {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    vRetainCode hw hWide hW5k =
      (RamOwnerRetention.retainFromRegisters
        (hi := (v_caps_lt hw hWide hW5k).2.2.1) (hw := (v_caps_lt hw hWide hW5k).2.2.2.1)
        (Nat.lt_trans (by decide : 5950 < 5969) hWide)).code := rfl

def realOwnerCode {bits inputCap workCap : Nat}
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

theorem realOwnerCode_size_eq_offHalt {bits inputCap workCap : Nat}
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

structure OwnerPlacements {bits inputCap workCap : Nat}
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

theorem mkOwnerPlacements {bits inputCap workCap : Nat}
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

theorem steps_opsBlock {bits inputCap workCap : Nat}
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

theorem steps_copyBlock {bits inputCap workCap : Nat}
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

theorem step_iterCheck_lt {bits inputCap workCap : Nat}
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

theorem step_iterCheck_ge {bits inputCap workCap : Nat}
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

theorem step_largeCheck_lt {bits inputCap workCap : Nat}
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

theorem step_largeCheck_ge {bits inputCap workCap : Nat}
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

theorem eval_append {bits : Nat} (xs ys : List (Op bits)) (I : Image) :
    eval (xs ++ ys) I = eval ys (eval xs I) := by
  simp [eval, List.foldl_append]

theorem fits_append {bits workCap : Nat} (xs ys : List (Op bits)) (I : Image) :
    Fits workCap (xs ++ ys) I ↔ Fits workCap xs I ∧ Fits workCap ys (eval xs I) := by
  induction xs generalizing I with
  | nil => simp [Fits, eval]
  | cons x rest ih => simp [Fits, eval, ih, and_assoc]

theorem image_setReg_reg_same (I : Image) (d : Fin 15) (v : Nat) :
    (I.setReg d v).reg d = v := by
  simp [Image.setReg]

theorem image_setReg_reg_ne (I : Image) (d r : Fin 15) (v : Nat) (hne : r ≠ d) :
    (I.setReg d v).reg r = I.reg r := by
  simp [Image.setReg, hne]

theorem image_setReg_cell (I : Image) (d : Fin 15) (v : Nat) :
    (I.setReg d v).cell = I.cell := rfl

theorem image_setCell_reg (I : Image) (a v : Nat) :
    (I.setCell a v).reg = I.reg := rfl

theorem image_setCell_cell_same (I : Image) (a v : Nat) :
    (I.setCell a v).cell a = some v := by
  simp [Image.setCell]

theorem image_setCell_cell_ne (I : Image) (a b v : Nat) (hne : b ≠ a) :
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

theorem mulConstOps_spec {bits workCap : Nat} (dst src : Fin 15)
    (hne : dst ≠ src) (c : Nat) (hc : c < 2 ^ 16) (I : Image) (hFit : I.reg src * c < 2 ^ bits) :
    Fits workCap (mulConstOps (bits := bits) dst src c) I ∧
    (eval (mulConstOps (bits := bits) dst src c) I).reg dst = I.reg src * c ∧
    (∀ r : Fin 15, r ≠ dst → (eval (mulConstOps (bits := bits) dst src c) I).reg r = I.reg r) ∧
    (eval (mulConstOps (bits := bits) dst src c) I).cell = I.cell :=
  mulConstOpsAux_spec 16 dst src hne c hc I hFit

theorem loadOffOps_spec {bits workCap : Nat} (hWide : 5969 < 2 ^ bits)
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

theorem storeOffOps_spec {bits workCap : Nat} (hWide : 5969 < 2 ^ bits)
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

theorem zeroRegLoopOps_spec {bits workCap : Nat} (k : Nat) (I : Image)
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

theorem descriptors_of_copy {bits : Nat} {src dst : Array (Word bits)}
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

theorem packedAt_of_copy {bits : Nat} {src buf out : Array (Word bits)}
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

theorem retainedView_of_packedAt {bits : Nat} {src out : Array (Word bits)}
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

theorem initOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (initOps (bits := bits) hWide).length ≤ 60 := by
  rw [initOps_len hWide]; decide

theorem prepOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepOps (bits := bits) hWide).length ≤ 80 := by
  rw [prepOps_len hWide]; decide

theorem setupPreOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupPreOps (bits := bits) hWide).length ≤ 300 := by
  rw [setupPreOps_len hWide]; decide

theorem prepHeadCopyOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepHeadCopyOps (bits := bits) hWide).length ≤ 60 := by
  rw [prepHeadCopyOps_len hWide]; decide

theorem prepTailCopyOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepTailCopyOps (bits := bits) hWide).length ≤ 60 := by
  rw [prepTailCopyOps_len hWide]; decide

theorem prepRawSrcOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepRawSrcOps (bits := bits) hWide).length ≤ 60 := by
  rw [prepRawSrcOps_len hWide]; decide

theorem prepRawHeadOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepRawHeadOps (bits := bits) hWide).length ≤ 60 := by
  rw [prepRawHeadOps_len hWide]; decide

theorem finishPreSetupOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (finishPreSetupOps (bits := bits) hWide).length ≤ 20 := by
  rw [finishPreSetupOps_len hWide]; decide

theorem setupLookupOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupLookupOps (bits := bits) hWide).length ≤ 80 := by
  rw [setupLookupOps_len hWide]; decide

theorem setupRetainOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (setupRetainOps (bits := bits) hWide).length ≤ 180 := by
  rw [setupRetainOps_len hWide]; decide

theorem prepDescCopyOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepDescCopyOps (bits := bits) hWide).length ≤ 40 := by
  rw [prepDescCopyOps_len hWide]; decide

theorem prepPayCopyOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (prepPayCopyOps (bits := bits) hWide).length ≤ 40 := by
  rw [prepPayCopyOps_len hWide]; decide

theorem dirUpdateOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (dirUpdateOps (bits := bits) hWide).length ≤ 40 := by
  rw [dirUpdateOps_len hWide]; decide

theorem nextIterOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (nextIterOps (bits := bits) hWide).length ≤ 40 := by
  rw [nextIterOps_len hWide]; decide

theorem epiOps_len_le {bits : Nat} (hWide : 5969 < 2 ^ bits) :
    (epiOps (bits := bits) hWide).length ≤ 40 := by
  rw [epiOps_len hWide]; decide

theorem one_le_L (n : Nat) : 1 ≤ OracleContract.L n := by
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

theorem L_mono {a b : Nat} (h : a ≤ b) : OracleContract.L a ≤ OracleContract.L b := by
  unfold OracleContract.L
  exact Nat.add_le_add_right (log2_mono (Nat.add_le_add_right h 1)) 1

theorem labelsBase_add_eq (n m : Nat) :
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

def ownerN {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) (i : Nat) : Nat :=
  if h : i < dense.length then 1 + (S.childSlice ⟨i, h⟩).length else 0

def ownerM {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) (i : Nat) : Nat :=
  if h : i < dense.length then (S.emittedArcs ⟨i, h⟩).length else 0

def largeVertSum {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) : Nat → Nat
  | 0 => 0
  | d + 1 => largeVertSum S d + (if 3 ≤ ownerN S d then ownerN S d else 0)

def largeUnitSum {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) : Nat → Nat
  | 0 => 0
  | d + 1 => largeUnitSum S d + (if 3 ≤ ownerN S d then ownerN S d + ownerM S d + 1 else 0)

theorem ownerN_eq_vertexCount {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {i : Nat} (hi : i < dense.length) :
    ownerN S i = (S.ramQuotient ⟨i, hi⟩).vertexCount := by
  simp only [ownerN, dite_eq_left hi]

theorem ownerM_eq_arcCount {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {r : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g r dense) {i : Nat} (hi : i < dense.length) :
    ownerM S i = (S.ramQuotient ⟨i, hi⟩).arcCount := by
  simp only [ownerM, dite_eq_left hi]
  exact (ramQuotient_arcCount_eq S ⟨i, hi⟩).symm

theorem largeVertSum_bound {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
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

theorem largeUnitSum_bound {bits : Nat} {mem : Array (Word bits)} {treeBase : Nat}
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

theorem vPreCode_halt_at {bits workCap : Nat} (hw : workCap ≤ 2 ^ bits)
    (hWide : 5969 < 2 ^ bits) (hW5k : 5000 ≤ workCap) :
    (vPreCode hw hWide hW5k)[(vPreCode hw hWide hW5k).size - 1]? = some .halt := by
  unfold vPreCode RamOwnerCompleteIter.preProgram RamOwnerGraphROM.preRetain_with_entry
    RamOwnerGraphROM.assemblePreRetain
  rw [Array.size_append, show (#[Instr.halt] : Program _).size = 1 from rfl, Nat.add_sub_cancel,
    Array.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

structure OwnerLoopCtx {bits inputCap workCap : Nat}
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

abbrev n {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := C.g.vertexCount

abbrev m {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := C.g.arcCount

abbrev Q {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat :=
  (RamDagReach.denseVertices C.g' C.r C.order C.hTopo).length

abbrev gtBase {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := 24 + C.n + 3 * C.Q

abbrev dirRel {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := C.gtBase + C.gtLen

abbrev retBase {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : Nat := C.sb + C.dirRel + 2 * C.Q

theorem hW5k {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : 5000 ≤ workCap := by
  have := C.hWC; unfold masterWorkCapV14 at this; omega

theorem hWide {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : 5969 < 2 ^ bits := by
  have h1 := C.hWC; unfold masterWorkCapV14 at h1; have h2 := C.hWCLt; omega

theorem sb_eq_vSb {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : C.sb = vSb workCap := by
  have h1 := C.hSb; have h2 := C.hWC
  have hv : vSb workCap = vSb (masterWorkCapV14 C.g.vertexCount C.g.arcCount) := congrArg vSb h2
  rw [h1, hv]; unfold sealedBaseV14 masterWorkCapV14 vSb; omega

theorem sb_ge {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : 1500 * (C.n + C.m + 1) = C.sb := by
  rw [C.hSb]; rfl

theorem workCap_mul {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : workCap = 250000 * (C.n + C.m + 1) :=
  C.hWC

theorem dirRel_le {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : C.dirRel ≤ 776 * C.n + 796 := by
  have h1 := C.hQLe; have h2 := C.hGtLen
  dsimp only [dirRel, gtBase, n, Q] at *
  unfold gtSubWorkCapV14 at h2; omega

theorem retBase_lt {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) : C.retBase < 4 * C.sb := by
  have h1 := C.dirRel_le; have h2 := C.hQLe; have h3 := C.sb_ge
  dsimp only [retBase, n, m, Q] at *
  omega

theorem scrFits {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (C : OwnerLoopCtx (hi := hi) (hw := hw)) :
    64 * C.sb + 21 ≤ workCap ∧ 127 * C.sb ≤ workCap ∧
    67 * C.sb = 64 * C.sb + C.sb + C.sb + C.sb := by
  have h1 := C.sb_ge; have h2 := C.workCap_mul; omega

end OwnerLoopCtx

def OwnerRetainedWitness {bits inputCap workCap : Nat}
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
theorem ownerDirectory_bounds {bits inputCap workCap : Nat}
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
theorem sealedOwnerEntry {bits q : Nat}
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
theorem sealedTreeColumn {bits : Nat}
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
theorem sealedFailureInterval {bits q : Nat}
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
theorem sealedSelfSlot {bits q : Nat}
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

structure OwnerInv {bits inputCap workCap : Nat}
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

theorem ownerRetainedWitness_mono {bits inputCap workCap : Nat}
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

end PaperB.StaticLookup.RamOwnerFamilyLoop
