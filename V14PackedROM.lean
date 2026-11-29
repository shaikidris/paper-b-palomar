module

public import PaperB.RamV14Contract

public import Challenge

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamProgram.PackedROM

open Machine (Word)

/-- Fixed instruction record. The opcode and each of the four fields
occupy one word. Unused fields are zero. -/
structure Row (bits : Nat) where
  opcode : Word bits
  a : Word bits
  b : Word bits
  c : Word bits
  d : Word bits

private def cell (bits : Nat) (x : Nat) : Word bits := Fin.ofNat (2 ^ bits) x

private theorem cell_val {bits x : Nat} (fits : x < 2 ^ bits) :
    (cell bits x).val = x :=
  Nat.mod_eq_of_lt fits

private def row (bits tag a b c d : Nat) : Row bits :=
  ⟨cell bits tag, cell bits a, cell bits b, cell bits c, cell bits d⟩

/-- Encode a static instruction. An invalid destination is encoded by the
code length. Both the original destination and the sentinel are rejected
by the ordinary successor check. -/
def encode {bits : Nat} (size : Nat) : Instr bits 16 → Row bits
  | .imm dst value => row bits 0 dst.val value.val 0 0
  | .mov dst src => row bits 1 dst.val src.val 0 0
  | .add dst lhs rhs => row bits 2 dst.val lhs.val rhs.val 0
  | .sub dst lhs rhs => row bits 3 dst.val lhs.val rhs.val 0
  | .band dst lhs rhs => row bits 4 dst.val lhs.val rhs.val 0
  | .loadInput dst addr => row bits 5 dst.val addr.val 0 0
  | .loadData dst addr => row bits 6 dst.val addr.val 0 0
  | .storeData addr src => row bits 7 addr.val src.val 0 0
  | .branchLt lhs rhs yes no => row bits 8 lhs.val rhs.val (min yes size) (min no size)
  | .goto target => row bits 9 (min target size) 0 0 0
  | .halt => row bits 10 0 0 0 0
  | .shr1 dst src => row bits 11 dst.val src.val 0 0

private def regIndex {bits : Nat} (x : Word bits) : Fin 16 := Fin.ofNat 16 x.val

/-- Interpret a record using its opcode and at most four operand reads. -/
def decode {bits : Nat} (x : Row bits) : Option (Instr bits 16) :=
  match x.opcode.val with
  | 0 => some (.imm (regIndex x.a) x.b)
  | 1 => some (.mov (regIndex x.a) (regIndex x.b))
  | 2 => some (.add (regIndex x.a) (regIndex x.b) (regIndex x.c))
  | 3 => some (.sub (regIndex x.a) (regIndex x.b) (regIndex x.c))
  | 4 => some (.band (regIndex x.a) (regIndex x.b) (regIndex x.c))
  | 5 => some (.loadInput (regIndex x.a) (regIndex x.b))
  | 6 => some (.loadData (regIndex x.a) (regIndex x.b))
  | 7 => some (.storeData (regIndex x.a) (regIndex x.b))
  | 8 => some (.branchLt (regIndex x.a) (regIndex x.b) x.c.val x.d.val)
  | 9 => some (.goto x.a.val)
  | 10 => some .halt
  | 11 => some (.shr1 (regIndex x.a) (regIndex x.b))
  | _ => none

def clipped {bits : Nat} (size : Nat) : Instr bits 16 → Instr bits 16
  | .branchLt lhs rhs yes no => .branchLt lhs rhs (min yes size) (min no size)
  | .goto target => .goto (min target size)
  | op => op

private theorem reg_roundtrip {bits : Nat} (wide : 16 ≤ 2 ^ bits) (r : Fin 16) :
    regIndex (cell bits r.val) = r := by
  apply Fin.ext
  change (cell bits r.val).val % 16 = r.val
  rw [cell_val (Nat.lt_of_lt_of_le r.isLt wide), Nat.mod_eq_of_lt r.isLt]

private theorem value_roundtrip {bits : Nat} (v : Word bits) :
    cell bits v.val = v := Fin.ext (cell_val v.isLt)

theorem decode_encode {bits : Nat} (size : Nat) (wide : 16 ≤ 2 ^ bits)
    (fit : size < 2 ^ bits) (op : Instr bits 16) :
    decode (encode size op) = some (clipped size op) := by
  have literal (n : Nat) (small : n < 16) : (cell bits n).val = n :=
    cell_val (Nat.lt_of_lt_of_le small wide)
  have dest (n : Nat) : (cell bits (min n size)).val = min n size :=
    cell_val (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) fit)
  cases op <;> simp (discharger := decide) only
    [encode, decode, row, clipped, literal, dest, reg_roundtrip wide, value_roundtrip]

/-- The fixed compiler lays one five-word record per resident instruction. -/
def pack {bits : Nat} (code : Array (Instr bits 16)) : Array (Row bits) :=
  code.map (encode code.size)

def storageWords {bits : Nat} (rom : Array (Row bits)) : Nat := 5 * rom.size

theorem pack_storage {bits : Nat} (code : Array (Instr bits 16)) :
    storageWords (pack code) = 5 * code.size := by simp [storageWords, pack]

theorem fetch_pack {bits : Nat} (code : Array (Instr bits 16)) (i : Nat)
    (wide : 16 ≤ 2 ^ bits) (fit : code.size < 2 ^ bits) :
    ((pack code)[i]?).bind decode = code[i]?.map (clipped code.size) := by
  simp only [pack, Array.getElem?_map]
  cases code[i]? with
  | none => rfl
  | some op => exact decode_encode code.size wide fit op

private def advanceAt {bits : Nat} {L : Layout bits} (size : Nat)
    (s : State L) (pc : Nat) : Option (Transition L) :=
  if pc < size then some (.next { s with pc := pc }) else none

private theorem advance_clip {bits : Nat} {L : Layout bits} (size : Nat) (s : State L)
    (pc : Nat) : advanceAt size s (min pc size) = advanceAt size s pc := by
  unfold advanceAt
  by_cases good : pc < size
  · rw [Nat.min_eq_left (Nat.le_of_lt good)]
  · rw [Nat.min_eq_right (Nat.le_of_not_gt good)]
    simp [good]

/-- One transition given a single fetched instruction. In particular it
does not take a function producing a bytecode array. -/
def stepFrom {bits : Nat} {L : Layout bits} (size : Nat) (input : Input L)
    (s : State L) (fetched : Option (Instr bits L.registerCount)) :
    Option (Transition L) := do
  let op ← fetched
  let put (dst : Fin L.registerCount) (w : Word bits) :=
    advanceAt size (writeReg s dst w) (s.pc + 1)
  match op with
  | .imm dst value => put dst value
  | .mov dst src => put dst (readReg s src)
  | .add dst x y => put dst (WordOps.add (readReg s x) (readReg s y))
  | .sub dst x y => put dst (WordOps.sub (readReg s x) (readReg s y))
  | .band dst x y => put dst (WordOps.band (readReg s x) (readReg s y))
  | .loadInput dst addr => do
      let w ← input.words[(readReg s addr).val]?
      put dst w
  | .loadData dst addr => do
      let w ← s.data[(readReg s addr).val]?
      put dst w
  | .storeData addr src =>
    let i := (readReg s addr).val
    if h : i < s.data.size then
      advanceAt size
        {s with data := s.data.set i (readReg s src) h,
                data_size := by simp only [Array.size_set, s.data_size]} (s.pc + 1)
    else none
  | .branchLt x y yes no =>
    advanceAt size s (if WordOps.ltb (readReg s x) (readReg s y) then yes else no)
  | .goto pc => advanceAt size s pc
  | .halt => some (.halted s)
  | .shr1 dst src => put dst (shr1Word (readReg s src))

theorem stepFrom_fetch_eq {bits : Nat} {L : Layout bits} (code : Program L)
    (input : Input L) (s : State L) :
    stepFrom code.size input s code[s.pc]? = step code input s := rfl

open RamDagReach (layout16)

/-- The native layout fixes the register-file size, so ROM decoding returns
instructions with exactly the register type consumed by the machine. -/
def stepPacked {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (rom : Array (Row bits))
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) :
    Option (Transition (layout16 bits inputCap workCap hi hw)) :=
  stepFrom rom.size input s ((rom[s.pc]?).bind decode)

theorem stepPacked_pack {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw))
    (wide : 16 ≤ 2 ^ bits) (fit : code.size < 2 ^ bits) :
    stepPacked (pack code) input s = step code input s := by
  rw [stepPacked, fetch_pack code s.pc wide fit, ← stepFrom_fetch_eq]
  simp only [pack, Array.size_map]
  cases code[s.pc]? with
  | none => rfl
  | some op =>
    cases op <;> try rfl
    · unfold stepFrom
      simp only [Option.map_some, bind, Option.bind, clipped]
      split <;> exact advance_clip _ _ _
    · exact advance_clip _ _ _

def widenCell {small big : Nat} (width : small ≤ big)
    (x : Word small) : Word big :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) width)⟩

def Row.widen {small big : Nat} (width : small ≤ big) (x : Row small) : Row big :=
  ⟨widenCell width x.opcode, widenCell width x.a, widenCell width x.b,
   widenCell width x.c, widenCell width x.d⟩

/-- Resident execution fetches and widens one five-word record. No
instruction-array generation or mapping occurs in the step function. -/
def stepResident {small bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rom : Array (Row small)) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) :
    Option (Transition (layout16 bits inputCap workCap hi hw)) :=
  stepFrom rom.size input s ((rom[s.pc]?).bind fun x => decode (x.widen width))

theorem stepResident_eq {small bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rom : Array (Row small)) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) :
    stepResident rom width input s = stepPacked (rom.map (Row.widen width)) input s := by
  simp only [stepResident, stepPacked, Array.size_map, Array.getElem?_map]
  cases rom[s.pc]? <;> rfl

private def runFrom {bits : Nat} {L : Layout bits}
    (next : State L → Option (Transition L)) : Nat → State L → Option (Result L)
  | 0, _ => none
  | k + 1, s =>
    match next s with
    | none => none
    | some (.halted t) => some ⟨t, 1⟩
    | some (.next t) =>
      (runFrom next k t).map fun out => { out with executed := out.executed + 1 }

/-- Iterate with only the current state and two counters live. The
recursive call is in tail position, with no suspended result updates. -/
def runAccum {bits : Nat} {L : Layout bits} (next : State L → Option (Transition L)) :
    Nat → Nat → State L → Option (Result L)
  | 0, _, _ => none
  | k + 1, count, s =>
    match next s with
    | none => none
    | some (.halted t) => some ⟨t, count + 1⟩
    | some (.next t) => runAccum next k (count + 1) t

private theorem runAccum_eq {bits : Nat} {L : Layout bits}
    (next : State L → Option (Transition L)) (fuel count : Nat) (s : State L) :
    runAccum next fuel count s =
      (runFrom next fuel s).map fun out => {out with executed := count + out.executed} := by
  induction fuel generalizing count s with
  | zero => rfl
  | succ k ih =>
    unfold runAccum runFrom
    cases next s with
    | none => rfl
    | some step =>
      cases step with
      | halted => rfl
      | next t =>
        change runAccum next k (count + 1) t =
          ((runFrom next k t).map fun out => {out with executed := out.executed + 1}).map
            (fun out => {out with executed := count + out.executed})
        rw [ih]
        cases ran : runFrom next k t with
        | none => rfl
        | some out =>
          cases out with
          | mk state executed =>
            change some (⟨state, count + 1 + executed⟩ : Result L) =
              some ⟨state, count + (executed + 1)⟩
            rw [Nat.add_right_comm count 1 executed, Nat.add_assoc]

private theorem runAccum_zero {bits : Nat} {L : Layout bits}
    (next : State L → Option (Transition L)) (fuel : Nat) (s : State L) :
    runAccum next fuel 0 s = runFrom next fuel s := by
  rw [runAccum_eq]
  cases runFrom next fuel s with
  | none => rfl
  | some result => cases result; simp

def runResident {small bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rom : Array (Row small)) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (fuel : Nat) (s : State (layout16 bits inputCap workCap hi hw)) :
    Option (Result (layout16 bits inputCap workCap hi hw)) :=
  runAccum (stepResident rom width input) fuel 0 s

private theorem runFrom_eq {bits : Nat} {L : Layout bits} (code : Program L)
    (input : Input L) (next : State L → Option (Transition L))
    (agrees : ∀ s, next s = step code input s) (fuel : Nat) (s : State L) :
    runFrom next fuel s = run code input fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [runFrom, agrees, run]
    split
    next h => simp only [h]
    next _ h => simp only [h]
    next t h =>
      rw [h, ih]
      cases hr : run code input k t <;> simp only [hr, Option.map_none, Option.map_some]

/-- A packed-image identity is verified outside the execution. The running
algorithm uses the resident ROM directly, one record per instruction. -/
theorem runResident_eq {small bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rom : Array (Row small)) (width : small ≤ bits)
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    (wide : 16 ≤ 2 ^ bits) (fit : code.size < 2 ^ bits)
    (image : rom.map (Row.widen width) = pack code)
    (fuel : Nat) (s : State (layout16 bits inputCap workCap hi hw)) :
    runResident rom width input fuel s = run code input fuel s := by
  unfold runResident
  rw [runAccum_zero]
  apply runFrom_eq
  intro s
  rw [stepResident_eq, image, stepPacked_pack code input s wide fit]

/-- A fixed literal instruction is interpreted at a larger width without
changing any register index or branch target. -/
def widenInstr {small big : Nat} (width : small ≤ big) : Instr small 16 → Instr big 16
  | .imm d w => .imm d (widenCell width w)
  | .mov d r => .mov d r
  | .add d x y => .add d x y
  | .sub d x y => .sub d x y
  | .band d x y => .band d x y
  | .loadInput d a => .loadInput d a
  | .loadData d a => .loadData d a
  | .storeData a r => .storeData a r
  | .branchLt x y p q => .branchLt x y p q
  | .goto pc => .goto pc
  | .halt => .halt
  | .shr1 d r => .shr1 d r

theorem encode_widen {small big : Nat} (width : small ≤ big) (size : Nat)
    (wide : 16 ≤ 2 ^ small) (fit : size < 2 ^ small) (op : Instr small 16) :
    (encode size op).widen width = encode size (widenInstr width op) := by
  have cellWidth (x : Nat) (h : x < 2 ^ small) :
      widenCell width (cell small x) = cell big x := by
    apply Fin.ext
    change (cell small x).val = (cell big x).val
    rw [cell_val h, cell_val (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) width))]
  have regWidth (r : Fin 16) : widenCell width (cell small r.val) = cell big r.val :=
    cellWidth r.val (Nat.lt_of_lt_of_le r.isLt wide)
  have opWidth (x : Nat) (smallx : x < 16) : widenCell width (cell small x) = cell big x :=
    cellWidth x (Nat.lt_of_lt_of_le smallx wide)
  have targetWidth (pc : Nat) : widenCell width (cell small (min pc size)) = cell big (min pc size) :=
    cellWidth _ (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) fit)
  have valueWidth (x : Word small) :
      widenCell width (cell small x.val) = cell big (widenCell width x).val :=
    cellWidth x.val x.isLt
  cases op <;> simp (discharger := decide) only
    [encode, row, Row.widen, widenInstr, regWidth, opWidth, targetWidth, valueWidth]

theorem pack_widen {small big : Nat} (width : small ≤ big)
    (code : Array (Instr small 16)) (wide : 16 ≤ 2 ^ small) (fit : code.size < 2 ^ small) :
    (pack code).map (Row.widen width) = pack (code.map (widenInstr width)) := by
  simp only [pack, Array.map_map, Array.size_map]
  congr 1
  exact funext (encode_widen width code.size wide fit)

/-- The graph-dependent data are three words computed at preprocessing.
They do not contain instructions, pointers to instructions, or generators. -/
structure Parameters (bits : Nat) where
  filteredArena : Word bits
  treePointer : Word bits
  ownerCapacity : Word bits

/-- One extra word selects a literal or one of the three parameter words. -/
structure TemplateRow (bits : Nat) where
  fixed : Row bits
  parameter : Fin 4

def TemplateRow.resolve {small bits : Nat} (width : small ≤ bits) (p : Parameters bits)
    (entry : TemplateRow small) : Row bits :=
  let row := entry.fixed.widen width
  match entry.parameter.val with
  | 1 => { row with b := p.filteredArena }
  | 2 => { row with b := p.treePointer }
  | 3 => { row with b := p.ownerCapacity }
  | _ => row

def stepTemplate {small bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rom : Array (TemplateRow small)) (width : small ≤ bits) (p : Parameters bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) :
    Option (Transition (layout16 bits inputCap workCap hi hw)) :=
  stepFrom rom.size input s ((rom[s.pc]?).bind fun x => decode (x.resolve width p))

def runTemplate {small bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rom : Array (TemplateRow small)) (width : small ≤ bits) (p : Parameters bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) (fuel : Nat)
    (s : State (layout16 bits inputCap workCap hi hw)) :
    Option (Result (layout16 bits inputCap workCap hi hw)) :=
  runAccum (stepTemplate rom width p input) fuel 0 s

/-- Refinement for a static image with parameters. The mapped array
appears in the proof premise only. Execution resolves the fetched row. -/
theorem runTemplate_eq {small bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (rom : Array (TemplateRow small)) (width : small ≤ bits) (p : Parameters bits)
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    (wide : 16 ≤ 2 ^ bits) (fit : code.size < 2 ^ bits)
    (image : rom.map (TemplateRow.resolve width p) = pack code)
    (fuel : Nat) (s : State (layout16 bits inputCap workCap hi hw)) :
    runTemplate rom width p input fuel s = run code input fuel s := by
  unfold runTemplate
  rw [runAccum_zero]
  apply runFrom_eq
  intro s
  have stepEq : stepTemplate rom width p input s = stepPacked (rom.map (TemplateRow.resolve width p)) input s := by
    simp only [stepTemplate, stepPacked, Array.size_map, Array.getElem?_map]
    cases rom[s.pc]? <;> rfl
  rw [stepEq, image, stepPacked_pack code input s wide fit]

def templateStorageWords {bits : Nat} (rom : Array (TemplateRow bits)) : Nat :=
  6 * rom.size + 3

theorem padding_charged {bits : Nat} (code : Array (Instr bits 16)) (n : Nat) :
    storageWords (pack (code ++ Array.replicate (2 ^ n) .halt)) =
      storageWords (pack code) + 5 * 2 ^ n := by
  simp [pack_storage, Nat.mul_add]

open OracleContract OracleContractV14

/-- Even the construction fuel fits in two RAM words at the paper's
unchanged word width. The loop's executed counter never exceeds its
initial fuel. -/
theorem buildFuel_two_words (n m : Nat) :
    masterBuildFuelV14 n m < (2 ^ wordBits oracleWordSlackV14 n m) ^ 2 := by
  let top := 2 ^ L (n+m)
  have room : n + m + 1 ≤ top := by
    unfold top L
    exact Nat.le_of_lt Nat.lt_log2_self
  have steps : L n ≤ top := by
    have le : L n ≤ L (n+m) := by
      unfold L
      exact Nat.add_le_add_right ((Nat.le_log2 (by omega)).mpr
        (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))) 1
    exact Nat.le_trans le (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    masterBuildFuelV14 n m ≤ 1000000000 * (top * top) := by
      unfold masterBuildFuelV14
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul room steps)
    _ < 2 ^ 40 * (top * top) := by
      apply Nat.mul_lt_mul_of_pos_right (by decide : 1000000000 < 2 ^ 40)
      unfold top
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    _ = (2 ^ wordBits oracleWordSlackV14 n m) ^ 2 := by
      unfold top wordBits oracleWordSlackV14
      rw [Nat.pow_add]
      have square (v : Nat) : v ^ 2 = v * v := by simp [Nat.pow_succ]
      rw [square (2 ^ L (n + m) * 2 ^ 20)]
      have constant : 2 ^ 40 = (2 : Nat) ^ 20 * 2 ^ 20 := by decide
      rw [constant]
      ac_rfl

/-- Split a two-word counter into the physical low and high words. -/
def splitCounter (bits count : Nat) (fits : count < (2 ^ bits) ^ 2) : Word bits × Word bits :=
  (⟨count % 2 ^ bits, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
    ⟨count / 2 ^ bits, Nat.div_lt_of_lt_mul (by simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using fits)⟩)

theorem join_splitCounter (bits count : Nat) (fits : count < (2 ^ bits) ^ 2) :
    let fields := splitCounter bits count fits
    fields.1.val + 2 ^ bits * fields.2.val = count :=
  Nat.mod_add_div _ _

end PaperB.RamProgram.PackedROM

#print axioms PaperB.RamProgram.PackedROM.fetch_pack
#print axioms PaperB.RamProgram.PackedROM.stepPacked_pack
#print axioms PaperB.RamProgram.PackedROM.runResident_eq
#print axioms PaperB.RamProgram.PackedROM.pack_widen
#print axioms PaperB.RamProgram.PackedROM.runTemplate_eq
#print axioms PaperB.RamProgram.PackedROM.padding_charged

#print axioms PaperB.RamProgram.PackedROM.buildFuel_two_words
