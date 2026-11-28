module

public import PaperB.RamOwnerLiveForest
public import PaperB.RamOwnerSourceCopy
public import PaperB.RamOwnerCallEntry

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamOwnerLiveStage

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram.RawBuild
open ForestHead (Vertex)
open LabelledQuotient
open RamOwnerPrefixSources (graphCode graphImage graphImage_reg Sources)
open RamOwnerCallEntry (LookupMetadataRegisters Metadata)
open RamOwnerSourceCopy (rows forestWords packed_forestWords)
open RamForestProgram.Finish (packedPrefix packedPayload)
open RetainedProperLoss (WordColumns packWordColumns packWordColumns_count_le)
open RamExitFamilyLoop (wordCols_sizes)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "Graph" => (Layout.mk 17 inputCap workCap hi hw)

/-- The local copy descriptors can follow the rank, jump, and label
banks, below the space reserved for staging. -/
theorem table_bounds {n m : Nat} (large : 3 ≤ n) :
    1+18*n ≤ labelsBase n m+n ∧ labelsBase n m+n+16 ≤ rawWorkCap n m := by
  unfold labelsBase backSndBase backFstBase jumpBase dictBase candSndBBase candFstBBase
    candSndABase candFstABase predBufBase rowEndBase rowStartBase ranksBase orderBase stampsBase
    indegBase csrArenaWords rawWorkCap
  omega

private theorem packed_read {mem : Array (Word bits)} {w : WordColumns bits}
    (fits : w.wordCount ≤ mem.size) (payload : mem.extract 0 w.wordCount = packedPayload w)
    (j : Nat) (useful : j < w.wordCount) : mem[j]? = (packedPayload w)[j]? := by
  rw [← payload,Array.getElem?_extract,Nat.min_eq_left fits,Nat.sub_zero,ite_eq_left useful,Nat.zero_add]

private theorem dictionary_head {w : WordColumns bits} (positive : 0 < w.dictionary.size) :
    (packedPayload w)[0]? = w.dictionary[0]? := by
  simp only [packedPayload,packedPrefix]
  repeat' rw [Array.getElem?_append_left
    (by first | exact positive | simp only [Array.size_append] <;> omega)]

/-- Stage the forest produced in the active owner arena, and copy the
graph's three emitted arc ranges into the same staged payload. The
installed copier leaves the live columns of that very sweep intact. -/
theorem run_from_live (input : Input Graph) (s : State Graph) {loop : Program Graph}
    {entry continuation workBase cap src head tail : Nat}
    {H : LabelledQuotient} [DecidableEq (CutPair H)] {rank : Vertex H → Nat} {F : JumpForest}
    {origin packed : Array (Word bits)} (sweep : CompletedSweep H rank F origin)
    (width : 1+18*H.vertexCount < 2^bits)
    (word : workCap < 2^bits) (wide : 3 < 2^bits)
    (installed : RamOwnerReturn.Installed
      (graphCode (RamOwnerSourceCopy.program (hi := hi) (hw := hw) wide).code)
      loop entry continuation)
    (pc : s.pc = entry)
    (source : Sources (graphImage s) workBase sweep.reader.out.tables.next src head tail H.arcCount)
    (nAt : (graphImage s).reg 5 = H.vertexCount)
    (tableAt : (graphImage s).reg 0 = workBase+(labelsBase H.vertexCount H.arcCount+H.vertexCount))
    (dstAt : (graphImage s).reg 2 = workBase+rawWorkCap H.vertexCount H.arcCount)
    (size : packed.size = cap)
    (payload : packed.extract 0 (packWordColumns sweep.reader width).wordCount =
      packedPayload (packWordColumns sweep.reader width))
    (live : ∀ j : Nat, ranksBase H.vertexCount H.arcCount ≤ j → packed[j]? = origin[j]?)
    (inGraph : ∀ j < cap, s.data[workBase+j]? = packed[j]?)
    (owned : workBase+cap ≤ workCap)
    (room : rawWorkCap H.vertexCount H.arcCount+(packWordColumns sweep.reader width).wordCount+
      3*H.arcCount ≤ cap)
    (arcsBefore : src+H.arcCount ≤ workBase ∧ head+H.arcCount ≤ workBase ∧ tail+H.arcCount ≤ workBase) :
    let w := packWordColumns sweep.reader width
    let offset := rawWorkCap H.vertexCount H.arcCount
    let work := 6*(w.wordCount+3*H.arcCount)+135
    ∃ t, Steps loop input work s t ∧ t.pc = continuation ∧
      let localData := t.data.extract workBase (workBase+cap)
      (∀ k < w.wordCount, localData[offset+k]? = (packedPayload w)[k]?) ∧
      (∀ k < H.arcCount, localData[offset+w.wordCount+k]? = s.data[src+k]?) ∧
      (∀ k < H.arcCount, localData[offset+w.wordCount+H.arcCount+k]? = s.data[head+k]?) ∧
      (∀ k < H.arcCount, localData[offset+w.wordCount+H.arcCount+H.arcCount+k]? = s.data[tail+k]?) ∧
      (∀ j : Nat, ranksBase H.vertexCount H.arcCount ≤ j →
        j < labelsBase H.vertexCount H.arcCount+H.vertexCount → localData[j]? = origin[j]?) ∧
      reg t 16 = reg s 16 ∧
      (∀ j : Nat,
        j < workBase + (labelsBase H.vertexCount H.arcCount + H.vertexCount) ∨
          workBase + (labelsBase H.vertexCount H.arcCount + H.vertexCount) + 16 ≤ j →
        j < workBase + offset ∨ workBase + offset + w.wordCount + 3 * H.arcCount ≤ j →
        t.data[j]? = s.data[j]?) := by
  intro w offset work
  let D := ((w.dictionary[0]?).map Fin.val).getD 0
  let bankEnd := labelsBase H.vertexCount H.arcCount+H.vertexCount
  have wordsFit : w.wordCount ≤ packed.size := by rw [size]; dsimp only [w] at room ⊢; omega
  have wordsLocal (k : Nat) (inside : k < w.wordCount) :
      s.data[workBase+k]? = (packedPayload w)[k]? :=
    (inGraph k (by omega)).trans (packed_read wordsFit payload k inside)
  obtain ⟨dict,_,_,_,entrySize,_,_⟩ := wordCols_sizes sweep.reader width
  have dictSize : w.dictionary.size = 1+3*D := dict
  have dictPos : 0 < w.dictionary.size := by omega
  have wordsPos : 0 < w.wordCount := by unfold WordColumns.wordCount; omega
  have dictionary : atCell s.data workBase D := by
    unfold atCell
    rw [← Nat.add_zero workBase,wordsLocal 0 wordsPos,dictionary_head dictPos]
    change (w.dictionary[0]?).map Fin.val = some (((w.dictionary[0]?).map Fin.val).getD 0)
    rw [Array.getElem?_eq_getElem dictPos]
    rfl
  have length : w.wordCount = forestWords D H.vertexCount sweep.reader.out.tables.next :=
    packed_forestWords sweep.reader width
  obtain ⟨fitsForest,fitsTable⟩ := table_bounds (m := H.arcCount) sweep.large
  have forestEnd : workBase+forestWords D H.vertexCount sweep.reader.out.tables.next ≤ workBase+bankEnd := by
    rw [← length]
    exact Nat.add_le_add_left (Nat.le_trans (packWordColumns_count_le sweep.reader width) fitsForest) _
  have arcFits : src+H.arcCount ≤ workBase+bankEnd ∧ head+H.arcCount ≤ workBase+bankEnd ∧
      tail+H.arcCount ≤ workBase+bankEnd :=
    ⟨Nat.le_trans arcsBefore.1 (Nat.le_add_right _ _),Nat.le_trans arcsBefore.2.1 (Nat.le_add_right _ _),
      Nat.le_trans arcsBefore.2.2 (Nat.le_add_right _ _)⟩
  have fit : offset+forestWords D H.vertexCount sweep.reader.out.tables.next+3*H.arcCount ≤ cap := by
    rw [← length]
    exact room
  have localBound : bankEnd+16 ≤ offset := fitsTable
  have copyTableFit : workBase+bankEnd+16 ≤ workBase+offset := by omega
  obtain ⟨t,trace,next,copied,frame,scratch⟩ := RamOwnerSourceCopy.run_in_graph wide word input s installed pc
    source nAt tableAt dstAt dictionary copyTableFit forestEnd arcFits owned fit
  rw [← length] at trace copied frame
  rcases copied with ⟨copyForest,copySrc,copyHead,copyTail,_⟩
  refine ⟨t,trace,next,fun k inside => (copyForest k inside).trans (wordsLocal k inside),
    copySrc,copyHead,copyTail,?_,scratch,?_⟩
  · intro j lo upper
    change j < bankEnd at upper
    have inside : j < cap := by omega
    have beforeTable : workBase+j < workBase+bankEnd := by omega
    have beforeCopy : workBase+j < workBase+offset := by omega
    rw [Array.getElem?_extract,t.data_size,Nat.min_eq_left owned,Nat.add_sub_cancel_left,ite_eq_left inside]
    exact (frame (workBase+j) (.inl beforeTable) (.inl beforeCopy)).trans
      ((inGraph j inside).trans (live j lo))
  · intro j h1 h2
    exact frame j h1 h2

private def low (r : Fin 15) : Fin 17 := ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩

private def putReg (s : State Graph) (d : Fin 17) (w : Word bits) : State Graph :=
  let hd : d.val < s.regs.size := by simpa only [s.regs_size] using d.isLt
  { s with
    regs := s.regs.set d.val w hd
    pc := s.pc + 1
    regs_size := by simp only [Array.size_set, s.regs_size] }

private theorem reg_putReg (s : State Graph) (d r : Fin 17) (w : Word bits) :
    reg (putReg s d w) r = if r = d then w else reg s r := by
  have hd : d.val < s.regs.size := by simpa only [s.regs_size] using d.isLt
  have hr : r.val < s.regs.size := by simpa only [s.regs_size] using r.isLt
  change (s.regs.set d.val w hd)[r.val]'(by simpa only [Array.size_set] using hr) =
    if r = d then w else s.regs[r.val]'hr
  by_cases he : r = d
  · subst r; simp
  · have hv : r.val ≠ d.val := fun h => he (Fin.ext h)
    simp only [he, ite_false]
    exact Array.getElem_set_ne hd hr hv.symm

private theorem step_mov_at {code : Program Graph} {input : Input Graph} {s : State Graph}
    {d src : Fin 17} (hf : code[s.pc]? = some (.mov d src)) (hn : s.pc + 1 < code.size) :
    ∃ t : State Graph, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧
      reg t d = reg s src ∧ (∀ r : Fin 17, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  refine ⟨putReg s d (reg s src), ?_, rfl, ?_, ?_, rfl⟩
  · unfold step
    rw [hf]
    change (if s.pc + 1 < code.size then some (Transition.next (putReg s d (reg s src))) else none) = _
    rw [ite_eq_left hn]
  · simp [reg_putReg]
  · intro r hr
    simp [reg_putReg, hr]

private theorem kept_low {v u s : State Graph}
    (keepV : ∀ r : Fin 17, r ≠ 16 → reg v r = reg u r)
    (keepU : ∀ r : Fin 17, r ≠ 11 → reg u r = reg s r)
    (r : Fin 15) (notNode : r ≠ 11) : reg v (low r) = reg s (low r) := by
  have notScratch : low r ≠ 16 := by
    intro eq
    have value := congrArg Fin.val eq
    simp only [low] at value
    omega
  have notEleven : low r ≠ 11 := by
    intro eq
    have hval : (low r).val = (11 : Fin 17).val := congrArg Fin.val eq
    simp only [low] at hval
    exact notNode (Fin.ext (by change r.val = 11; omega))
  rw [keepV _ notScratch, keepU _ notEleven]

private theorem image_kept {v u s : State Graph}
    (keepV : ∀ r : Fin 17, r ≠ 16 → reg v r = reg u r)
    (keepU : ∀ r : Fin 17, r ≠ 11 → reg u r = reg s r)
    (r : Fin 15) (notNode : r ≠ 11) : (graphImage v).reg r = (graphImage s).reg r := by
  rw [graphImage_reg, graphImage_reg]
  exact congrArg Fin.val (kept_low keepV keepU r notNode)

/-- Move the occupied count from register 15 into the copier's node
register, and park the same value in register 16. The copier restores
register 16, so the lookup metadata can read it after staging. -/
theorem run_from_counted (input : Input Graph) (s : State Graph) {loop : Program Graph}
    {continuation workBase cap src head tail : Nat}
    {H : LabelledQuotient} [DecidableEq (CutPair H)] {rank : Vertex H → Nat} {F : JumpForest}
    {origin packed : Array (Word bits)} (sweep : CompletedSweep H rank F origin)
    (width : 1+18*H.vertexCount < 2^bits)
    (word : workCap < 2^bits) (wide : 3 < 2^bits)
    (countAt : (reg s 15).val = sweep.reader.out.tables.next)
    (forestAt : (graphImage s).reg 6 = workBase)
    (srcAt : (graphImage s).reg 7 = src)
    (headAt : (graphImage s).reg 8 = head)
    (tailAt : (graphImage s).reg 9 = tail)
    (arcsAt : (graphImage s).reg 10 = H.arcCount)
    (nAt : (graphImage s).reg 5 = H.vertexCount)
    (tableAt : (graphImage s).reg 0 = workBase+(labelsBase H.vertexCount H.arcCount+H.vertexCount))
    (dstAt : (graphImage s).reg 2 = workBase+rawWorkCap H.vertexCount H.arcCount)
    (feed : loop[s.pc]? = some (.mov 11 15))
    (park : loop[s.pc+1]? = some (.mov 16 15))
    (room : s.pc+2 < loop.size)
    (installed : RamOwnerReturn.Installed
      (graphCode (RamOwnerSourceCopy.program (hi := hi) (hw := hw) wide).code)
      loop (s.pc+2) continuation)
    (size : packed.size = cap)
    (payload : packed.extract 0 (packWordColumns sweep.reader width).wordCount =
      packedPayload (packWordColumns sweep.reader width))
    (live : ∀ j : Nat, ranksBase H.vertexCount H.arcCount ≤ j → packed[j]? = origin[j]?)
    (inGraph : ∀ j < cap, s.data[workBase+j]? = packed[j]?)
    (owned : workBase+cap ≤ workCap)
    (capacity : rawWorkCap H.vertexCount H.arcCount+(packWordColumns sweep.reader width).wordCount+
      3*H.arcCount ≤ cap)
    (arcsBefore : src+H.arcCount ≤ workBase ∧ head+H.arcCount ≤ workBase ∧ tail+H.arcCount ≤ workBase) :
    let w := packWordColumns sweep.reader width
    let offset := rawWorkCap H.vertexCount H.arcCount
    let work := 6*(w.wordCount+3*H.arcCount)+137
    ∃ t, Steps loop input work s t ∧ t.pc = continuation ∧
      let localData := t.data.extract workBase (workBase+cap)
      (∀ k < w.wordCount, localData[offset+k]? = (packedPayload w)[k]?) ∧
      (∀ k < H.arcCount, localData[offset+w.wordCount+k]? = s.data[src+k]?) ∧
      (∀ k < H.arcCount, localData[offset+w.wordCount+H.arcCount+k]? = s.data[head+k]?) ∧
      (∀ k < H.arcCount, localData[offset+w.wordCount+H.arcCount+H.arcCount+k]? = s.data[tail+k]?) ∧
      (∀ j : Nat, ranksBase H.vertexCount H.arcCount ≤ j →
        j < labelsBase H.vertexCount H.arcCount+H.vertexCount → localData[j]? = origin[j]?) ∧
      (reg t 16).val = sweep.reader.out.tables.next ∧
      (∀ j : Nat,
        j < workBase + (labelsBase H.vertexCount H.arcCount + H.vertexCount) ∨
          workBase + (labelsBase H.vertexCount H.arcCount + H.vertexCount) + 16 ≤ j →
        j < workBase + offset ∨ workBase + offset + w.wordCount + 3 * H.arcCount ≤ j →
        t.data[j]? = s.data[j]?) := by
  intro w offset work
  obtain ⟨u,feedStep,pcU,fed,keepU,dataU⟩ := step_mov_at (input := input) feed (by omega)
  have parkFetch : loop[u.pc]? = some (.mov 16 15) := by rw [pcU]; exact park
  obtain ⟨v,parkStep,pcV,parked,keepV,dataV⟩ := step_mov_at (input := input) parkFetch (by omega)
  have preSteps : Steps loop input 2 s v := .cons feedStep (.cons parkStep (.zero _))
  have nodeNow : (reg v 11).val = sweep.reader.out.tables.next := by
    rw [keepV 11 (by intro h; have hv := congrArg Fin.val h; change 11 = 16 at hv; omega), fed]
    exact countAt
  have source : Sources (graphImage v) workBase sweep.reader.out.tables.next src head tail H.arcCount := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [image_kept keepV keepU 6 (Fin.ne_of_val_ne (by decide))]; exact forestAt
    · rw [graphImage_reg]
      exact nodeNow
    · rw [image_kept keepV keepU 7 (Fin.ne_of_val_ne (by decide))]; exact srcAt
    · rw [image_kept keepV keepU 8 (Fin.ne_of_val_ne (by decide))]; exact headAt
    · rw [image_kept keepV keepU 9 (Fin.ne_of_val_ne (by decide))]; exact tailAt
    · rw [image_kept keepV keepU 10 (Fin.ne_of_val_ne (by decide))]; exact arcsAt
  have readyPC : v.pc = s.pc+2 := by omega
  have inReady : ∀ j < cap, v.data[workBase+j]? = packed[j]? := by
    intro j hj
    rw [dataV, dataU]
    exact inGraph j hj
  obtain ⟨t,staged,next,forestCopy,srcCopy,headCopy,tailCopy,banks,scratch,frame⟩ :=
    run_from_live input v sweep width word wide installed readyPC source
      (by rw [image_kept keepV keepU 5 (Fin.ne_of_val_ne (by decide))]; exact nAt)
      (by rw [image_kept keepV keepU 0 (Fin.ne_of_val_ne (by decide))]; exact tableAt)
      (by rw [image_kept keepV keepU 2 (Fin.ne_of_val_ne (by decide))]; exact dstAt)
      size payload live inReady owned capacity arcsBefore
  have stagedCount : Steps loop input (6*(w.wordCount+3*H.arcCount)+135) v t := staged
  have traced := preSteps.append stagedCount
  have workEq : 2+(6*(w.wordCount+3*H.arcCount)+135) = work := by
    simp only [work]
    omega
  rw [workEq] at traced
  have countKept : (reg t 16).val = sweep.reader.out.tables.next := by
    rw [scratch, parked]
    have fifteen : reg u 15 = reg s 15 :=
      keepU 15 (by intro h; have hv := congrArg Fin.val h; change 15 = 11 at hv; omega)
    rw [fifteen]
    exact countAt
  refine ⟨t, traced, next, forestCopy, ?_, ?_, ?_, banks, countKept, ?_⟩
  · intro k inside
    have preserved : v.data[src+k]? = s.data[src+k]? := by rw [dataV, dataU]
    rw [srcCopy k inside, preserved]
  · intro k inside
    have preserved : v.data[head+k]? = s.data[head+k]? := by rw [dataV, dataU]
    rw [headCopy k inside, preserved]
  · intro k inside
    have preserved : v.data[tail+k]? = s.data[tail+k]? := by rw [dataV, dataU]
    rw [tailCopy k inside, preserved]
  · intro j h1 h2
    exact (frame j h1 h2).trans (by rw [dataV, dataU])

/-- Write the parked node count into the lookup metadata's node register.
The other six metadata registers are already the caller's values. -/
theorem connect_node_metadata (input : Input Graph) {loop : Program Graph}
    {s : State Graph} (m : Metadata)
    (countAt : (reg s 16).val = m.nodes)
    (vertices : (reg s 4).val = m.vertices)
    (arcs : (reg s 5).val = m.arcs)
    (floor : (reg s 7).val = m.floor)
    (bases : (reg s 8).val = m.bases)
    (maps : (reg s 11).val = m.maps)
    (top : (reg s 12).val = m.top)
    (fetch : loop[s.pc]? = some (.mov 6 16))
    (room : s.pc+1 < loop.size) :
    ∃ t, Steps loop input 1 s t ∧ t.pc = s.pc+1 ∧ LookupMetadataRegisters t m ∧
      t.data = s.data ∧ (reg t 16).val = m.nodes := by
  obtain ⟨t,moved,pc,written,keep,data⟩ := step_mov_at (input := input) fetch room
  have nodes : (reg t 6).val = m.nodes := by rw [written, countAt]
  have keepVal (r : Fin 17) (different : r ≠ 6) {v : Nat} (value : (reg s r).val = v) :
      (reg t r).val = v := by rw [keep r different, value]
  refine ⟨t, .cons moved (.zero _), pc, ⟨?_, ?_, nodes, ?_, ?_, ?_, ?_⟩, data, ?_⟩
  · exact keepVal 4 (by decide) vertices
  · exact keepVal 5 (by decide) arcs
  · exact keepVal 7 (by decide) floor
  · exact keepVal 8 (by decide) bases
  · exact keepVal 11 (by decide) maps
  · exact keepVal 12 (by decide) top
  · exact keepVal 16 (by decide) countAt

end PaperB.StaticLookup.RamOwnerLiveStage
