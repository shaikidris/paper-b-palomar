module

public import PaperB.RamOwnerPrefixSources

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerReaderEntry

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamOwnerPrefixSources (Entry graphCode graphImage graphSnapshot run_native_in_graph)
open RamFamilyForestLoop (ownerForestPtrsBase forestArenaEnd_eq forestArenaBase loopWorkWords)
open RamPrefixAndForestLoop (loopBaseOf emitBaseOf OwnerForestPackedRecord)
open RamQuotientEmitter
open RamLadder (atCell)
open RetainedProperLoss (WordColumns)
open RamForestProgram.Finish (packedPayload)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw
local notation "Graph" => (Layout.mk 17 inputCap workCap hi hw)

private theorem directory_formula (base n m : Nat) :
    ownerForestPtrsBase base n m = base+34*n+10*m+37 := by
  have finish := forestArenaEnd_eq base n m
  unfold forestArenaBase loopWorkWords at finish
  omega

private def setupOps (loopBase emitBase : Word bits) (wide : 37 < 2^bits) : List (Op bits) :=
  [.constant 0 loopBase,.constant 3 emitBase,
   .add 12 1 1,.add 13 12 12,.add 13 13 13,.add 13 13 13,.add 13 13 13,.add 12 12 13,
   .add 13 2 2,.add 14 13 13,.add 14 14 14,.add 13 13 14,
   .add 0 0 12,.add 0 0 13,.constant 14 ⟨37,wide⟩,.add 0 0 14]

/-- Prepare the prefix source reader from the live graph dimensions
and owner ID. The two quarter bases are fixed for a prefix arena. -/
def program (loopBase emitBase : Word bits) (wide : 37 < 2^bits) : Phase M :=
  opsPhase (setupOps loopBase emitBase wide)

theorem run_native (input : Input M) (s : State M) (loopBase emitBase : Word bits)
    (wide : 37 < 2^bits) {n m owner : Nat}
    (nAt : (image s).reg 1 = n) (mAt : (image s).reg 2 = m) (ownerAt : (image s).reg 4 = owner)
    (fits : ownerForestPtrsBase loopBase.val n m < 2^bits) :
    ∃ t, run (program (hi := hi) (hw := hw) loopBase emitBase wide).code input 17
        (Phase.initial s) = some ⟨t,17⟩ ∧
      Entry (image t) (ownerForestPtrsBase loopBase.val n m) emitBase.val n m owner ∧ t.data = s.data := by
  have safe : Fits workCap (setupOps loopBase emitBase wide) (image s) := by
    rw [directory_formula] at fits
    simp [setupOps,Fits,Op.fits,Op.eval,Image.setReg,nAt,mAt] <;> omega
  obtain ⟨t,ran,result⟩ := run_ops input s (setupOps loopBase emitBase wide) safe
  have regs : Entry (eval (setupOps loopBase emitBase wide) (image s))
      (ownerForestPtrsBase loopBase.val n m) emitBase.val n m owner := by
    have all :
        let I := eval (setupOps loopBase emitBase wide) (image s)
        I.reg 0 = ownerForestPtrsBase loopBase.val n m ∧ I.reg 1 = n ∧ I.reg 2 = m ∧
          I.reg 3 = emitBase.val ∧ I.reg 4 = owner := by
      simp [setupOps,eval,Op.eval,Image.setReg,directory_formula,nAt,mAt,ownerAt] <;> omega
    exact ⟨all.1,all.2.1,all.2.2.1,all.2.2.2.1,all.2.2.2.2⟩
  have data : t.data = s.data := by
    apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    change (image t).cell j = (image s).cell j
    rw [result]
    rfl
  exact ⟨t,ran,result.symm ▸ regs,data⟩

/-- The 17-instruction reader entry in the graph machine, with its safe
directory address derived from the published prefix arena budget. -/
theorem run_in_graph (input : Input Graph) (s : State Graph) {loop : Program Graph}
    {entry continuation prefixCap n m owner : Nat}
    (wide : 37 < 2^bits) (word : workCap < 2^bits)
    (prefixFits : prefixCap ≤ workCap) (budget : 512*(n+m+1) ≤ prefixCap) (ownerFits : owner < n)
    (pc : s.pc = entry) (nAt : (graphImage s).reg 1 = n) (mAt : (graphImage s).reg 2 = m)
    (ownerAt : (graphImage s).reg 4 = owner)
    (installed : RamOwnerReturn.Installed
      (graphCode (program (hi := hi) (hw := hw)
        ⟨loopBaseOf prefixCap,by unfold loopBaseOf RamBuildPrefix.prefixQuarter; omega⟩
        ⟨emitBaseOf prefixCap,by unfold emitBaseOf RamBuildPrefix.prefixQuarter; omega⟩ wide).code)
      loop entry continuation) :
    ∃ t, Steps loop input 17 s t ∧ t.pc = continuation ∧
      Entry (graphImage t) (ownerForestPtrsBase (loopBaseOf prefixCap) n m) (emitBaseOf prefixCap) n m owner ∧
      t.data = s.data := by
  let loopBase : Word bits := ⟨loopBaseOf prefixCap,by unfold loopBaseOf RamBuildPrefix.prefixQuarter; omega⟩
  let emitBase : Word bits := ⟨emitBaseOf prefixCap,by unfold emitBaseOf RamBuildPrefix.prefixQuarter; omega⟩
  have bounds := RamOwnerPrefixSources.prefixRoom budget ownerFits
  have fits : ownerForestPtrsBase loopBase.val n m < 2^bits := by
    change ownerForestPtrsBase (loopBaseOf prefixCap) n m < 2^bits
    have directory := bounds.1
    omega
  let native := graphSnapshot s
  let projected : Input M := ⟨input.words,input.size_eq⟩
  obtain ⟨u,ran,regs,data⟩ := run_native projected native loopBase emitBase wide nAt mAt ownerAt fits
  obtain ⟨t,traced,next,fields,mem,_⟩ := run_native_in_graph input s installed pc ran
  exact ⟨t,traced,next,fields.symm ▸ regs,mem.trans data⟩

/-- Prepare the reader and read the actual prefix rows in one graph
trace. The same forest payload is still present when the trace returns. -/
theorem run_read (input : Input Graph) (s : State Graph) {loop : Program Graph}
    {entry readerEntry continuation prefixCap forestUsed : Nat}
    (wide : 37 < 2^bits) (word : workCap < 2^bits) (prefixFits : prefixCap ≤ workCap)
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {mem : Array (Word bits)} {treeBase : Nat}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    (budget : 512*(g.vertexCount+g.arcCount+1) ≤ prefixCap) (pc : s.pc = entry)
    (nAt : (graphImage s).reg 1 = g.vertexCount) (mAt : (graphImage s).reg 2 = g.arcCount)
    (ownerAt : (graphImage s).reg 4 = d.val)
    (preparation : RamOwnerReturn.Installed
      (graphCode (program (hi := hi) (hw := hw)
        ⟨loopBaseOf prefixCap,by unfold loopBaseOf RamBuildPrefix.prefixQuarter; omega⟩
        ⟨emitBaseOf prefixCap,by unfold emitBaseOf RamBuildPrefix.prefixQuarter; omega⟩ wide).code)
      loop entry readerEntry)
    (reader : RamOwnerReturn.Installed
      (RamOwnerPrefixSources.graphProgram (hi := hi) (hw := hw) (Nat.lt_trans (by decide : 4 < 37) wide))
      loop readerEntry continuation)
    (large : 3 ≤ 1+(S.childSlice d).length)
    (packed : OwnerForestPackedRecord S d (loopBaseOf prefixCap)
      g.vertexCount g.arcCount forestUsed s.data)
    (offsets : ∀ j ≤ dense.length, atCell s.data (emitBaseOf prefixCap+2*g.vertexCount+j) (qStartFn S j)) :
    let src := emitBaseOf prefixCap+3*g.vertexCount+1+qStartFn S d.val
    ∃ (t : State Graph) (forest : Nat) (w : WordColumns bits),
      Steps loop input 45 s t ∧ t.pc = continuation ∧
      RamOwnerPrefixSources.Sources (graphImage t) forest w.entry.size src
        (src+g.arcCount) (src+2*g.arcCount) (S.ramQuotient d).arcCount ∧
      (graphImage t).reg 1 = g.vertexCount ∧
      RamForestProgram.RawBuild.SerializedProperLossIndex (S.ramQuotient d) w ∧
      RamOwnerPrefixSources.PackedFrom (S.ramQuotient d) w ∧
      forest+w.wordCount ≤ forestArenaBase (loopBaseOf prefixCap) g.vertexCount g.arcCount+forestUsed ∧
      (∀ k < w.wordCount, t.data[forest+k]? = (packedPayload w)[k]?) ∧
      ∀ j : Nat, t.data[j]? = s.data[j]? := by
  intro src
  have ownerFits : d.val < g.vertexCount := Nat.lt_of_lt_of_le d.isLt S.length_le
  obtain ⟨u,prepTrace,atReader,regs,memory⟩ :=
    run_in_graph input s wide word prefixFits budget ownerFits pc nAt mAt ownerAt preparation
  obtain ⟨forestRoom,arcRoom⟩ := RamOwnerPrefixSources.prefixRoom budget ownerFits
  obtain ⟨t,forest,w,readTrace,next,sources,global,serialized,packedForm,within,words,frame,_⟩ :=
    RamOwnerPrefixSources.run_in_graph (Nat.lt_trans (by decide : 4 < 37) wide) word input u S d
      reader atReader regs (Nat.le_trans forestRoom prefixFits) (Nat.le_trans arcRoom prefixFits)
      large (memory.symm ▸ packed) (memory.symm ▸ offsets)
  exact ⟨t,forest,w,prepTrace.append readTrace,next,sources,global,serialized,packedForm,within,words,
    fun j => (frame j).trans (congrArg (fun data => data[j]?) memory)⟩

end PaperB.StaticLookup.RamOwnerReaderEntry
