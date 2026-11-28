module

public import PaperB.RamOwnerExitEntry

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamOwnerExitGraphEntry

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image)
open RamOwnerCallEntry (Slots LookupResumeRow MetadataAt Metadata)
open RamOwnerPrefixSources (graphCode graphImage graphSnapshot graphSnapshot_reg run_native_in_graph)
open RamOwnerExitEntry (Pins Control ControlsAt SavedAt tableAt program run_prepare)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "Graph" => (Layout.mk 17 inputCap workCap hi hw)

/-- Install a returning graph phase as the straight-line slot preceding
the exit slice in the graph ROM. -/
def block (body : Program Graph) (entry : Nat) : List (Instr bits 17) :=
  (RamOwnerReturn.returningBlock body entry (entry+body.size)).toList

theorem block_length (body : Program Graph) (entry : Nat) : (block body entry).length = body.size := by
  simp [block,RamOwnerReturn.returningBlock]

theorem block_installed {body loop : Program Graph} {entry : Nat}
    (placed : Placed loop entry (block body entry)) (room : entry+body.size < loop.size) :
    RamOwnerReturn.Installed body loop entry (entry+body.size) := by
  refine ⟨room,?_⟩
  intro i instruction found
  apply placed i
  rw [block,Array.getElem?_toList,RamOwnerReturn.returningBlock,Array.getElem?_map,found]
  rfl

private theorem cell_word {memory : Array (Word bits)} {j value : Nat} (word : value < 2^bits)
    (stored : atCell memory j value) : memory[j]? = some ⟨value,word⟩ := by
  obtain ⟨w,found,equal⟩ := Option.map_eq_some_iff.mp stored
  exact found.trans (congrArg some (Fin.ext equal))

section GraphEntry

variable {ownerIn ownerCap : Nat}
variable {ownerInFit : ownerIn ≤ 2^bits} {ownerFit : ownerCap ≤ 2^bits}
local notation "Owner" => outerLayout bits ownerIn ownerCap ownerInFit ownerFit

private theorem view_reg (s : State Graph) {base : Nat} (fit : base+ownerCap ≤ workCap) (r : Fin 15) :
    (image (RamOwnerExitSlice.entryView (hi := ownerInFit) (hw := ownerFit) s base fit)).reg r =
      (graphImage s).reg r := by
  let q : Fin 16 := ⟨r.val,Nat.lt_trans r.isLt (by decide)⟩
  let view := RamOwnerExitSlice.entryView (hi := ownerInFit) (hw := ownerFit) s base fit
  have physFit : q.val < s.regs.size := by
    rw [s.regs_size]
    exact Nat.lt_succ_of_lt q.isLt
  have ownerRegFit : q.val < view.regs.size := by
    rw [view.regs_size]
    exact q.isLt
  have pair := (RamOwnerExitSlice.entryView_sim (hi := ownerInFit) (hw := ownerFit) s fit rfl).regs_eq q
  change s.regs[q.val]? = view.regs[q.val]? at pair
  rw [Array.getElem?_eq_getElem physFit,Array.getElem?_eq_getElem ownerRegFit] at pair
  have localReg : reg view q = reg s (RamDataSliceAdapter.liftReg q) := (Option.some.inj pair).symm
  change (reg view q).val = (reg (graphSnapshot s) q).val
  exact congrArg Fin.val (localReg.trans (graphSnapshot_reg s q).symm)

/-- Execute exit preparation inside the graph ROM. The raw owner input
is preserved and the two graph pointers establish the exact slice
configuration of the resulting physical state. -/
theorem run_in_graph (input : Input Graph) (s : State Graph) {loop : Program Graph} {entry continuation : Nat}
    (row : Control workCap) (saved : LookupResumeRow workCap) (slots : Slots bits workCap)
    (pins : Pins bits) (stageCap : Word bits) (wide : 16 < 2^bits)
    (m : Metadata) (rawInput : Input Owner) {forest words global cursor inputBase : Nat}
    (installed : RamOwnerReturn.Installed (graphCode (program (hi := hi) (hw := hw) row saved slots
      pins stageCap wide).code) loop entry continuation) (pc : s.pc = entry)
    (controls : ControlsAt s.data row forest words global)
    (savedWords : SavedAt s.data saved cursor ownerCap inputBase)
    (metadata : MetadataAt s.data slots.args m)
    (word : workCap < 2^bits) (cursorFits : cursor ≤ workCap) (available : ownerCap ≤ cursor)
    (layoutFits : tableAt forest words m.arcs+16+stageCap.val ≤ ownerCap)
    (graphInputBelow : pins.graphInput.val < cursor-ownerCap)
    (graphWorkBelow : pins.graphWork.val < cursor-ownerCap)
    (localInputInside : pins.localInput.val < ownerCap) (localWorkInside : pins.localWork.val < ownerCap)
    (graphApart : pins.graphInput.val ≠ pins.graphWork.val) (localApart : pins.localInput.val ≠ pins.localWork.val)
    (rawFits : inputBase+ownerIn ≤ workCap)
    (rawApart : inputBase+ownerIn ≤ cursor-ownerCap ∨ cursor ≤ inputBase)
    (pinBelowRaw : pins.graphInput.val < inputBase ∧ pins.graphWork.val < inputBase)
    (rawWords : ∀ j < ownerIn, s.data[inputBase+j]? = rawInput.words[j]?) :
    let base := cursor-ownerCap
    let fit : base+ownerCap ≤ workCap := by dsimp only [base]; rwa [Nat.sub_add_cancel available]
    let table := tableAt forest words m.arcs
    let staged := table+16
    let exit := staged+stageCap.val
    ∃ (t : State Graph), Steps loop input 38 s t ∧ t.pc = continuation ∧
      let owner := RamOwnerExitSlice.entryView (hi := ownerInFit) (hw := ownerFit) t base fit
      RamOwnerExitSetup.Registers owner table staged m.vertices m.arcs m.nodes global
        forest (forest+words) (forest+words+m.arcs) (forest+words+m.arcs+m.arcs) ∧
      RamDataSliceAdapter.SliceConfig Owner Graph pins.graphInput pins.graphWork
        inputBase base rawInput t.data ∧
      atCell owner.data pins.localInput.val staged ∧ atCell owner.data pins.localWork.val exit ∧
      (∀ j : Nat, j ≠ pins.graphInput.val → j ≠ pins.graphWork.val →
        j ≠ base+pins.localInput.val → j ≠ base+pins.localWork.val → t.data[j]? = s.data[j]?) := by
  intro base fit table staged exit
  let original := graphSnapshot s
  let projected : Input M := ⟨input.words,input.size_eq⟩
  obtain ⟨native,ran,args,gin,gwork,lin,lwork,frame⟩ :=
    run_prepare projected original row saved slots pins stageCap wide m controls savedWords metadata
      word cursorFits available layoutFits graphInputBelow graphWorkBelow localInputInside localWorkInside graphApart localApart
  obtain ⟨t,traced,next,registers,memory,_⟩ := run_native_in_graph input s installed pc ran
  let owner := RamOwnerExitSlice.entryView (hi := ownerInFit) (hw := ownerFit) t base fit
  have localReg (r : Fin 15) : (image owner).reg r = (image native).reg r := by
    rw [view_reg t fit r,registers]
  have loaded : RamOwnerExitSetup.Registers owner table staged m.vertices m.arcs m.nodes global
      forest (forest+words) (forest+words+m.arcs) (forest+words+m.arcs+m.arcs) :=
    ⟨(localReg 0).trans args.tableAt,(localReg 1).trans args.verticesAt,(localReg 2).trans args.inputAt,
      (localReg 3).trans args.arcsAt,(localReg 4).trans args.nodesAt,(localReg 5).trans args.globalAt,
      (localReg 6).trans args.forestAt,(localReg 7).trans args.srcAt,(localReg 8).trans args.headAt,
      (localReg 9).trans args.tailAt⟩
  have keep (j : Nat) (a : j ≠ pins.graphInput.val) (b : j ≠ pins.graphWork.val)
      (c : j ≠ base+pins.localInput.val) (d : j ≠ base+pins.localWork.val) : t.data[j]? = s.data[j]? := by
    rw [memory]
    exact frame j a b c d
  have actualInput : inputBase < 2^bits := by omega
  have actualBase : base < 2^bits := by omega
  have disjoint : inputBase+ownerIn ≤ base ∨ base+ownerCap ≤ inputBase := by
    simpa only [base,Nat.sub_add_cancel available] using rawApart
  have config : RamDataSliceAdapter.SliceConfig Owner Graph pins.graphInput pins.graphWork
      inputBase base rawInput t.data := by
    have pin1 : pins.graphInput.val < workCap := by omega
    have pin2 : pins.graphWork.val < workCap := by omega
    refine ⟨actualInput,actualBase,pin1,pin2,rawFits,fit,?_,?_,
      .inl graphInputBelow,.inl graphWorkBelow,disjoint,?_⟩
    · exact cell_word actualInput (memory.symm ▸ gin)
    · exact cell_word actualBase (memory.symm ▸ gwork)
    · intro j inside
      change j < ownerIn at inside
      have noIn : inputBase+j ≠ pins.graphInput.val := by have := pinBelowRaw.1; omega
      have noWork : inputBase+j ≠ pins.graphWork.val := by have := pinBelowRaw.2; omega
      have noLocal (p : Word bits) (localFit : p.val < ownerCap) : inputBase+j ≠ base+p.val := by
        rcases disjoint with before | after <;> omega
      rw [keep (inputBase+j) noIn noWork (noLocal _ localInputInside) (noLocal _ localWorkInside)]
      exact rawWords j inside
  have localCell (p : Word bits) (inside : p.val < ownerCap) {value : Nat}
      (written : atCell native.data (base+p.val) value) : atCell owner.data p.val value := by
    change ((t.data.extract base (base+ownerCap))[p.val]?).map Fin.val = _
    rw [Array.getElem?_extract,t.data_size,Nat.min_eq_left fit,Nat.add_sub_cancel_left,ite_eq_left inside,memory]
    exact written
  exact ⟨t,traced,next,loaded,config,localCell _ localInputInside lin,localCell _ localWorkInside lwork,keep⟩

end GraphEntry

end PaperB.StaticLookup.RamOwnerExitGraphEntry
