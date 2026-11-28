module

public import PaperB.RamOwnerSourceCopy
public import PaperB.RamOwnerExitSlice
public import PaperB.RamOwnerCallEntry

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamOwnerExitEntry

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamOwnerCallEntry (Slots LookupResumeRow MetadataAt Metadata)
open RamOwnerPrefixSources (graphCode graphImage graphSnapshot run_native_in_graph)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "Graph" => (Layout.mk 17 inputCap workCap hi hw)

/-- Fixed graph and owner-local pointer cells for the two lift levels. -/
structure Pins (bits : Nat) where
  graphInput : Word bits
  graphWork : Word bits
  localInput : Word bits
  localWork : Word bits

/-- The three runtime values not already in the checked lookup rows.
The forest offset and width describe the copied forest in the owner
workspace, and the global count is read by exit-summary construction. -/
structure Control (cap : Nat) where
  base : Nat
  fits : base+3 ≤ cap

structure ControlsAt (memory : Array (Word bits)) {cap : Nat} (row : Control cap)
    (forest words global : Nat) : Prop where
  forestAt : atCell memory row.base forest
  wordsAt : atCell memory (row.base+1) words
  globalAt : atCell memory (row.base+2) global

structure SavedAt (memory : Array (Word bits)) {cap : Nat} (row : LookupResumeRow cap)
    (cursor ownerCap inputBase : Nat) : Prop where
  cursorAt : atCell memory row.base cursor
  capAt : atCell memory (row.base+1) ownerCap
  inputAt : atCell memory (row.base+5) inputBase

private def cell (base : Nat) {width : Nat} (fits : base+width ≤ workCap)
    (i : Fin width) : Word bits :=
  ⟨base+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (Nat.le_trans fits hw)⟩

private def load (addr : Word bits) (dst : Fin 15) : List (Op bits) :=
  [.constant 14 addr,.read dst 14]

private def loads (row : Control workCap) (saved : LookupResumeRow workCap)
    (slots : Slots bits workCap) : List (Op bits) :=
  load (cell (hw := hw) row.base row.fits 0) 6 ++ load (cell (hw := hw) row.base row.fits 1) 7 ++
  load (cell (hw := hw) row.base row.fits 2) 5 ++ load (cell (hw := hw) slots.args slots.fits 1) 1 ++
  load (cell (hw := hw) slots.args slots.fits 3) 3 ++ load (cell (hw := hw) slots.args slots.fits 4) 4 ++
  load (cell (hw := hw) saved.base saved.fits 0) 10 ++ load (cell (hw := hw) saved.base saved.fits 1) 11 ++
  load (cell (hw := hw) saved.base saved.fits 5) 12

/-- All local workspace coordinates are computed from the end of the
four copied ranges. Only the staged-input capacity is fixed in the ROM. -/
private def offsets (stageCap : Word bits) (wide : 16 < 2^bits) : List (Op bits) :=
  [.subtract 10 10 11,.add 7 6 7,.add 8 7 3,.add 9 8 3,.add 0 9 3,
   .constant 14 ⟨16,wide⟩,.add 2 0 14,.constant 14 stageCap,.add 11 2 14]

private def stores (pins : Pins bits) : List (Op bits) :=
  [.constant 14 pins.graphInput,.store 14 12,
   .constant 14 pins.graphWork,.store 14 10,
   .constant 14 pins.localInput,.add 14 10 14,.store 14 2,
   .constant 14 pins.localWork,.add 14 10 14,.store 14 11]

def program (row : Control workCap) (saved : LookupResumeRow workCap) (slots : Slots bits workCap)
    (pins : Pins bits) (stageCap : Word bits) (wide : 16 < 2^bits) : Phase M :=
  opsPhase (loads (hw := hw) row saved slots ++ offsets stageCap wide ++ stores pins)

private theorem fit_append (x y : List (Op bits)) (I : Image)
    (front : Fits workCap x I) (back : Fits workCap y (eval x I)) : Fits workCap (x ++ y) I := by
  induction x generalizing I with
  | nil => exact back
  | cons a as ih => exact ⟨front.1,ih _ front.2 back⟩

private theorem loads_fits (I : Image) (row : Control workCap) (saved : LookupResumeRow workCap)
    (slots : Slots bits workCap) (m : Metadata) {memory : Array (Word bits)}
    (cells : I.cell = fun j => (memory[j]?).map Fin.val)
    {forest words global cursor cap inputBase : Nat}
    (control : ControlsAt memory row forest words global) (metadata : MetadataAt memory slots.args m)
    (caller : SavedAt memory saved cursor cap inputBase) :
    Fits workCap (loads (hw := hw) row saved slots) I := by
  have a := row.fits
  have b := slots.fits
  have c := saved.fits
  obtain ⟨forestAt,wordsAt,globalAt⟩ := control
  obtain ⟨verticesAt,arcsAt,nodesAt,_,_,_,_⟩ := metadata
  obtain ⟨cursorAt,capAt,inputAt⟩ := caller
  simp only [atCell] at forestAt wordsAt globalAt verticesAt arcsAt nodesAt cursorAt capAt inputAt
  simp [loads,load,cell,Fits,Op.fits,Op.eval,Image.setReg,cells,
    show (3 : Fin 11).val = 3 from rfl,show (4 : Fin 11).val = 4 from rfl,show (5 : Fin 6).val = 5 from rfl,
    forestAt,wordsAt,globalAt,verticesAt,arcsAt,nodesAt,cursorAt,capAt,inputAt] <;> omega

private theorem loads_values (I : Image) (row : Control workCap) (saved : LookupResumeRow workCap)
    (slots : Slots bits workCap) (m : Metadata) {memory : Array (Word bits)}
    (cells : I.cell = fun j => (memory[j]?).map Fin.val)
    {forest words global cursor cap inputBase : Nat}
    (control : ControlsAt memory row forest words global) (metadata : MetadataAt memory slots.args m)
    (caller : SavedAt memory saved cursor cap inputBase) :
    let J := eval (loads (hw := hw) row saved slots) I
    J.reg 6 = forest ∧ J.reg 7 = words ∧ J.reg 5 = global ∧
      J.reg 1 = m.vertices ∧ J.reg 3 = m.arcs ∧ J.reg 4 = m.nodes ∧
      J.reg 10 = cursor ∧ J.reg 11 = cap ∧ J.reg 12 = inputBase ∧ J.cell = I.cell := by
  obtain ⟨forestAt,wordsAt,globalAt⟩ := control
  obtain ⟨verticesAt,arcsAt,nodesAt,_,_,_,_⟩ := metadata
  obtain ⟨cursorAt,capAt,inputAt⟩ := caller
  simp only [atCell] at forestAt wordsAt globalAt verticesAt arcsAt nodesAt cursorAt capAt inputAt
  simp [loads,load,cell,eval,Op.eval,Image.setReg,cells,
    show (3 : Fin 11).val = 3 from rfl,show (4 : Fin 11).val = 4 from rfl,show (5 : Fin 6).val = 5 from rfl,
    forestAt,wordsAt,globalAt,verticesAt,arcsAt,nodesAt,cursorAt,capAt,inputAt]

private theorem offsets_fits (I : Image) (stageCap : Word bits) (wide : 16 < 2^bits)
    (available : I.reg 11 ≤ I.reg 10)
    (fit : I.reg 6+I.reg 7+3*I.reg 3+16+stageCap.val < 2^bits) :
    Fits workCap (offsets stageCap wide) I := by
  simp [offsets,Fits,Op.fits,Op.eval,Image.setReg] <;> omega

private theorem stores_fits (I : Image) (pins : Pins bits) (limit : workCap ≤ 2^bits)
    (graphInputFit : pins.graphInput.val < workCap) (graphWorkFit : pins.graphWork.val < workCap)
    (localInFit : I.reg 10+pins.localInput.val < workCap)
    (localWorkFit : I.reg 10+pins.localWork.val < workCap) :
    Fits workCap (stores pins) I := by
  simp [stores,Fits,Op.fits,Op.eval,Image.setReg,Image.setCell,graphInputFit,graphWorkFit] <;> omega

private theorem stored (I : Image) (pins : Pins bits)
    (graphInputBelow : pins.graphInput.val < I.reg 10) (graphWorkBelow : pins.graphWork.val < I.reg 10)
    (apart : pins.graphInput.val ≠ pins.graphWork.val)
    (localApart : pins.localInput.val ≠ pins.localWork.val) :
    let J := eval (stores pins) I
    J.cell pins.graphInput.val = some (I.reg 12) ∧
      J.cell pins.graphWork.val = some (I.reg 10) ∧
      J.cell (I.reg 10+pins.localInput.val) = some (I.reg 2) ∧
      J.cell (I.reg 10+pins.localWork.val) = some (I.reg 11) := by
  have iA : pins.graphInput.val ≠ I.reg 10+pins.localInput.val := by omega
  have iB : pins.graphInput.val ≠ I.reg 10+pins.localWork.val := by omega
  have wA : pins.graphWork.val ≠ I.reg 10+pins.localInput.val := by omega
  have wB : pins.graphWork.val ≠ I.reg 10+pins.localWork.val := by omega
  simp [stores,eval,Op.eval,Image.setReg,Image.setCell,iA,iB,wA,wB,apart,localApart]

private theorem store_frame (I : Image) (pins : Pins bits) {j : Nat}
    (outsideInput : j ≠ pins.graphInput.val) (outsideWork : j ≠ pins.graphWork.val)
    (outsideLocalIn : j ≠ I.reg 10+pins.localInput.val)
    (outsideLocalWork : j ≠ I.reg 10+pins.localWork.val) :
    (eval (stores pins) I).cell j = I.cell j := by
  simp [stores,eval,Op.eval,Image.setReg,Image.setCell,
    outsideInput,outsideWork,outsideLocalIn,outsideLocalWork]

/-- Interior addresses for the table, staged input and exit output.
The formula also covers an owner with no emitted arcs. -/
def tableAt (forest words arcs : Nat) : Nat := forest+words+3*arcs

/-- The 38-instruction native phase loads the already saved dimensions
and slice coordinates and installs both levels of pointer cells. -/
theorem run_prepare (input : Input M) (s : State M)
    (row : Control workCap) (saved : LookupResumeRow workCap) (slots : Slots bits workCap)
    (pins : Pins bits) (stageCap : Word bits) (wide : 16 < 2^bits)
    (m : Metadata) {forest words global cursor cap inputBase : Nat}
    (controls : ControlsAt s.data row forest words global)
    (savedWords : SavedAt s.data saved cursor cap inputBase)
    (metadata : MetadataAt s.data slots.args m)
    (word : workCap < 2^bits) (cursorFits : cursor ≤ workCap) (available : cap ≤ cursor)
    (layoutFits : tableAt forest words m.arcs+16+stageCap.val ≤ cap)
    (graphInputBelow : pins.graphInput.val < cursor-cap) (graphWorkBelow : pins.graphWork.val < cursor-cap)
    (localInputInside : pins.localInput.val < cap) (localWorkInside : pins.localWork.val < cap)
    (graphApart : pins.graphInput.val ≠ pins.graphWork.val)
    (localApart : pins.localInput.val ≠ pins.localWork.val) :
    let base := cursor-cap
    let table := tableAt forest words m.arcs
    let staged := table+16
    let exit := staged+stageCap.val
    ∃ t, run (program (hi := hi) (hw := hw) row saved slots pins stageCap wide).code input 38
        (Phase.initial s) = some ⟨t,38⟩ ∧
      RamOwnerExitSetup.Registers t table staged m.vertices m.arcs m.nodes global
        forest (forest+words) (forest+words+m.arcs) (forest+words+m.arcs+m.arcs) ∧
      atCell t.data pins.graphInput.val inputBase ∧ atCell t.data pins.graphWork.val base ∧
      atCell t.data (base+pins.localInput.val) staged ∧ atCell t.data (base+pins.localWork.val) exit ∧
      (∀ j : Nat, j ≠ pins.graphInput.val → j ≠ pins.graphWork.val →
        j ≠ base+pins.localInput.val → j ≠ base+pins.localWork.val → t.data[j]? = s.data[j]?) := by
  intro base table staged exit
  let I := image s
  let J := eval (loads (hw := hw) row saved slots) I
  let K := eval (offsets stageCap wide) J
  let L := eval (stores pins) K
  have readFit := loads_fits (hw := hw) I row saved slots m rfl controls metadata savedWords
  obtain ⟨f,w,g,n,a,N,c,q,b,frameJ⟩ := loads_values (hw := hw) I row saved slots m rfl controls metadata savedWords
  change J.reg 6 = forest at f
  change J.reg 7 = words at w
  change J.reg 5 = global at g
  change J.reg 1 = m.vertices at n
  change J.reg 3 = m.arcs at a
  change J.reg 4 = m.nodes at N
  change J.reg 10 = cursor at c
  change J.reg 11 = cap at q
  change J.reg 12 = inputBase at b
  change J.cell = I.cell at frameJ
  have geomFit := offsets_fits (workCap := workCap) J stageCap wide (by rwa [q,c]) (by
    rw [f,w,a]
    unfold tableAt at layoutFits
    omega)
  have addr : K.reg 10 = base := by simp [K,offsets,eval,Op.eval,Image.setReg,c,q,base]
  have raw : K.reg 12 = inputBase := by simp [K,offsets,eval,Op.eval,Image.setReg,b]
  have args : K.reg 0 = table ∧ K.reg 2 = staged ∧ K.reg 11 = exit ∧
      K.reg 1 = m.vertices ∧ K.reg 3 = m.arcs ∧ K.reg 4 = m.nodes ∧ K.reg 5 = global ∧
      K.reg 6 = forest ∧ K.reg 7 = forest+words ∧ K.reg 8 = forest+words+m.arcs ∧
      K.reg 9 = forest+words+m.arcs+m.arcs := by
    simp [K,offsets,eval,Op.eval,Image.setReg,f,w,g,n,a,N,table,staged,exit,tableAt] <;> omega
  have writesFit := stores_fits K pins hw (by omega) (by omega)
    (by rw [addr]; omega) (by rw [addr]; omega)
  have ready := fit_append _ _ I (fit_append _ _ I readFit geomFit) (by
    rw [show eval (loads (hw := hw) row saved slots ++ offsets stageCap wide) I = K from List.foldl_append]
    exact writesFit)
  obtain ⟨t,ran,actual⟩ := run_ops input s (loads (hw := hw) row saved slots ++ offsets stageCap wide ++ stores pins) ready
  have finish : image t = L := by
    rw [actual]
    change List.foldl _ _ ((_ ++ _) ++ _) = _
    rw [List.foldl_append,List.foldl_append]
    rfl
  obtain ⟨r0,r2,r11,r1,r3,r4,r5,r6,r7,r8,r9⟩ := args
  have live : RamOwnerExitSetup.Registers t table staged m.vertices m.arcs m.nodes global
      forest (forest+words) (forest+words+m.arcs) (forest+words+m.arcs+m.arcs) := by
    have stable (r : Fin 15) (other : r ≠ 14) : (image t).reg r = K.reg r := by
      rw [finish]
      simp [L,stores,eval,Op.eval,Image.setReg,Image.setCell,other]
    exact ⟨(stable 0 (by decide)).trans r0,(stable 1 (by decide)).trans r1,
      (stable 2 (by decide)).trans r2,(stable 3 (by decide)).trans r3,(stable 4 (by decide)).trans r4,
      (stable 5 (by decide)).trans r5,(stable 6 (by decide)).trans r6,(stable 7 (by decide)).trans r7,
      (stable 8 (by decide)).trans r8,(stable 9 (by decide)).trans r9⟩
  obtain ⟨gin,gwork,lin,lwork⟩ :=
    stored K pins (by rwa [addr]) (by rwa [addr]) graphApart localApart
  rw [raw] at gin
  rw [addr] at gwork
  rw [addr,r2] at lin
  rw [addr,r11] at lwork
  refine ⟨t,ran,live,?_,?_,?_,?_,?_⟩
  · change (image t).cell _ = _
    rwa [finish]
  · change (image t).cell _ = _
    rwa [finish]
  · change (image t).cell _ = _
    rwa [finish]
  · change (image t).cell _ = _
    rwa [finish]
  · intro j noIn noWork noLocalIn noLocalWork
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    change (image t).cell j = I.cell j
    rw [finish,store_frame K pins noIn noWork (by rwa [addr]) (by rwa [addr])]
    exact congrFun frameJ j

end PaperB.StaticLookup.RamOwnerExitEntry
