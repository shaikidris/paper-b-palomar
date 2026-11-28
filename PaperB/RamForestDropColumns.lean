module

public import PaperB.RamCanonicalDropPack
public import PaperB.RamPairLabels
public import PaperB.RamDecodeDropSetup
public import PaperB.RamOccurrenceInputs

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB

private theorem listRecordAt_eq (records : List JumpRecord) (i : Nat) (fit : i < records.length) :
    listRecordAt? records i = some records[i] := by
  induction records generalizing i with
  | nil => simp at fit
  | cons x tail ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ fit)

private theorem JumpForest.recordAt_get (F : JumpForest) (i : Nat) (fit : i < F.records.length) :
    F.recordAt i = F.records[i] := by
  unfold recordAt recordAt?
  rw [listRecordAt_eq F.records i fit]

/-- A common completed sweep state fixes the physical numbering and
all three fields of each jump record. -/
theorem JumpWordLayout.sameForest {R : JumpWordRegion} {F G : JumpForest} {mem : Array Nat}
    (first : JumpWordLayout R F mem) (second : JumpWordLayout R G mem) : F = G := by
  have length : F.records.length = G.records.length := first.size_word.symm.trans second.size_word
  have records : F.records = G.records := by
    apply List.ext_getElem length
    intro i fitF fitG
    rw [← F.recordAt_get i fitF, ← G.recordAt_get i fitG]
    have parent := (first.slot_parent i fitF).symm.trans (second.slot_parent i fitG)
    have depth := (first.slot_depth i fitF).symm.trans (second.slot_depth i fitG)
    have jump := (first.slot_jump i fitF).symm.trans (second.slot_jump i fitG)
    change (F.recordAt i).parent = (G.recordAt i).parent at parent
    change (F.recordAt i).depth = (G.recordAt i).depth at depth
    change (F.recordAt i).jump = (G.recordAt i).jump at jump
    generalize F.recordAt i = rf at parent depth jump ⊢
    generalize G.recordAt i = rg at parent depth jump ⊢
    cases rf
    cases rg
    exact JumpRecord.mk.injEq .. |>.mpr ⟨parent,depth,jump⟩
  cases F
  cases G
  exact JumpForest.mk.injEq .. |>.mpr records

end PaperB

namespace PaperB.StaticLookup.RamForestDropColumns

open LabelledQuotient
open ForestHead (Vertex)
open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.RawBuild
open RamForestProgram.Sweep (slNext mkPhase placed_of_phase_body step_imm_at step_loadInput_at)
open RamCanonicalDrops (Numbering PackedDrops NumberedColumns)
open RamCanonicalDropPack (PackedHeader)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => layout bits inputCap workCap hi hw

private def args (wide : 8 < 2^bits) (out : Word bits) : List (Instr bits 15) :=
  [.imm 0 ⟨0, Nat.one_le_two_pow⟩, .loadInput 0 0,
    .imm 4 ⟨1, Nat.lt_trans (by decide : 1 < 8) wide⟩, .loadInput 4 4, .imm 14 out]

private theorem args_nonhalt (wide : 8 < 2^bits) (out : Word bits) :
    (args wide out).all (@nonHalt bits M) = true := rfl

private def setup (wide : 8 < 2^bits) (out : Word bits) : Phase M :=
  mkPhase (args wide out) (args_nonhalt (hi := hi) (hw := hw) wide out)

private theorem run_setup (wide : 8 < 2^bits) (out : Word bits)
    (input : Input M) (s : State M) (H : LabelledQuotient) (raw : RawQuotientInput input H) :
    ∃ t, run (setup wide out).code input 6 (Phase.initial s) = some ⟨t,6⟩ ∧
      (reg t 0).val = H.vertexCount ∧ (reg t 4).val = H.arcCount ∧
      reg t 14 = out ∧ t.data = s.data := by
  let P : Phase M := setup wide out
  let a := Phase.initial s
  obtain ⟨n, nAt, nVal⟩ := RamForestProgram.Sweep.word_mem_eq_of_map_val raw.hdr_n
  obtain ⟨m, mAt, mVal⟩ := RamForestProgram.Sweep.word_mem_eq_of_map_val raw.hdr_m
  let zero : Word bits := ⟨0,Nat.one_le_two_pow⟩
  let one : Word bits := ⟨1,by omega⟩
  have place : Placed P.code 0 (args wide out) :=
    placed_of_phase_body _ (args_nonhalt wide out)
  have room : 5 < P.code.size := P.haltFits
  obtain ⟨b, ab, bp, b0, _, bm⟩ := RamForestProgram.Sweep.step_imm_at (input := input) (s := a)
    (place 0 (.imm 0 zero) rfl) (by change 1 < P.code.size; omega)
  have bp' : b.pc = 1 := bp
  obtain ⟨c, bc, cp, c0, _, cm⟩ := RamForestProgram.Sweep.step_loadInput_at (input := input)
    (by rw [bp']; exact place 1 (.loadInput 0 0) rfl)
    (by omega) (by rw [b0]; exact nAt)
  have cp' : c.pc = 2 := by omega
  obtain ⟨d, cd, dp, d4, keepD, dm⟩ := RamForestProgram.Sweep.step_imm_at (input := input)
    (by rw [cp']; exact place 2 (.imm 4 one) rfl) (by omega)
  have dp' : d.pc = 3 := by omega
  obtain ⟨e, de, ep, e4, keepE, em⟩ := RamForestProgram.Sweep.step_loadInput_at (input := input)
    (by rw [dp']; exact place 3 (.loadInput 4 4) rfl)
    (by omega) (by rw [d4]; exact mAt)
  have ep' : e.pc = 4 := by omega
  obtain ⟨t, et, tp, t14, keepT, tm⟩ := RamForestProgram.Sweep.step_imm_at (input := input)
    (by rw [ep']; exact place 4 (.imm 14 out) rfl) (by omega)
  have stop : P.code[t.pc]? = some .halt := by
    have final : t.pc = 5 := by omega
    rw [final]
    exact P.haltAt
  have steps : Steps P.code input 5 a t :=
    .cons ab (.cons bc (.cons cd (.cons de (.cons et (.zero t)))))
  exact ⟨t,steps.halts (step_halt_at stop),
    by rw [keepT 0 (show (0 : Fin 15) ≠ 14 by decide), keepE 0 (show (0 : Fin 15) ≠ 4 by decide), keepD 0 (show (0 : Fin 15) ≠ 4 by decide), c0, nVal],
    by rw [keepT 4 (show (4 : Fin 15) ≠ 14 by decide), e4, mVal], t14, by rw [tm,em,dm,cm,bm]; rfl⟩

theorem keepColumns {H : LabelledQuotient} {rank : Vertex H → Nat}
    {F : JumpForest} {x y : Array (Word bits)} (columns : ForestColumns H rank F x)
    (size : y.size = x.size)
    (frame : ∀ i < labelsBase H.vertexCount H.arcCount + H.vertexCount, y[i]? = x[i]?) :
    ForestColumns H rank F y := by
  have hl : 0 < H.vertexCount := Fin.pos H.root
  have back : jumpBase H.vertexCount H.arcCount + 3*(H.vertexCount+1) = backFstBase H.vertexCount H.arcCount := rfl
  have left : backFstBase H.vertexCount H.arcCount + (H.vertexCount+1) = backSndBase H.vertexCount H.arcCount := rfl
  have right : backSndBase H.vertexCount H.arcCount + (H.vertexCount+1) = labelsBase H.vertexCount H.arcCount := rfl
  have rnk : ranksBase H.vertexCount H.arcCount ≤ jumpBase H.vertexCount H.arcCount := by
    unfold jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase predBufBase
      rowEndBase rowStartBase
    omega
  have sl : slNext < jumpBase H.vertexCount H.arcCount := by
    change 2 < jumpBase H.vertexCount H.arcCount
    unfold jumpBase dictBase candSndBBase candFstBBase candSndABase candFstABase predBufBase
      rowEndBase rowStartBase ranksBase orderBase stampsBase indegBase csrArenaWords
    omega
  have bound := columns.occupied
  change F.size ≤ H.vertexCount+1 at bound
  refine ⟨bound,columns.rootExists,columns.rankFits,columns.rankArc,columns.rankDistinct,
    ?_,⟨columns.records.valid,size.symm ▸ columns.records.fit,?_,?_,?_⟩,?_,
    size.symm ▸ columns.bankFits,columns.bankSpan,?_⟩
  · intro v
    rw [frame _ (by have := v.isLt; omega)]
    exact columns.rankWords v
  · intro i fit
    rw [frame _ (by omega)]
    exact columns.records.parent i fit
  · intro i fit
    rw [frame _ (by omega)]
    exact columns.records.depth i fit
  · intro i fit
    rw [frame _ (by omega)]
    exact columns.records.jump i fit
  · rw [frame _ (by omega)]
    exact columns.count
  · obtain ⟨image,bij,root,pairs,labels⟩ := columns.represents
    refine ⟨image,bij,root,?_,?_⟩
    · intro i
      obtain ⟨parent,depth,kL,kR⟩ := pairs i
      have fit := i.isLt
      rw [frame _ (by omega),frame _ (by omega)]
      exact ⟨parent,depth,kL,kR⟩
    · intro v
      obtain ⟨i,word,label⟩ := labels v
      exact ⟨i,by rw [frame _ (by have := v.isLt; omega)]; exact word,label⟩

/-- Read the quotient dimensions from the original input and append
the birth/drop table without changing the existing forest columns. -/
def append (wide : 8 < 2^bits) (out : Word bits) : Phase M :=
  (setup wide out).link (RamCanonicalDropPack.buildPhase wide)

private theorem run_after_setup (wide : 8 < 2^bits) (out : Word bits)
    {H : LabelledQuotient} {rank : Vertex H → Nat} {F : JumpForest}
    (input : Input M) (s a : State M) (Q : Phase M) (setupWork : Nat)
    (setupRun : run Q.code input setupWork (Phase.initial s) = some ⟨a, setupWork⟩)
    (countN : (reg a 0).val = H.vertexCount) (countM : (reg a 4).val = H.arcCount)
    (address : (reg a 14).val = out.val) (memA : a.data = s.data)
    (forest : ForestColumns H rank F s.data)
    (above : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ out.val)
    (room : out.val + 4 + 5*F.size ≤ workCap) (word : workCap < 2^bits) :
    let B := RamCanonicalDropPack.banks H.vertexCount H.arcCount F.size out.val workCap
      forest.occupied above room
    ∃ t work states, ∃ D : Numbering H rank F forest.records.valid,
      work ≤ 113*F.size+61+setupWork ∧
      run (Q.link (RamCanonicalDropPack.buildPhase wide)).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (Q.link (RamCanonicalDropPack.buildPhase wide)).code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ PackedDrops D B t.data ∧
      NumberedColumns D t.data ∧ PackedHeader B t.data ∧
      (∀ i, i < out.val ∨ out.val+4+5*F.size ≤ i → t.data[i]? = s.data[i]?) := by
  intro B
  let R : Phase M := RamCanonicalDropPack.buildPhase wide
  have colsA : ForestColumns H rank F a.data := memA.symm ▸ forest
  obtain ⟨b,w,_,D,bound,runB,_,_,packed,numbered,header,frame⟩ :=
    RamCanonicalDropPack.run_fromForest wide input a colsA out.val above room
      (by omega) countN countM address
  obtain ⟨t,states,_,mem,ran,trace,peak⟩ := run_linked_pair Q R.code
    (Nat.zero_lt_of_lt R.haltFits) setupRun runB
  refine ⟨t,setupWork+w,states,D,by omega,ran,trace,peak,?_,?_,?_,?_⟩
  · change PackedDrops D B t.data
    rw [mem]
    exact packed
  · rw [mem]
    exact numbered
  · change PackedHeader B t.data
    rw [mem]
    exact header
  · intro i outside
    rw [mem,frame i outside,memA]

theorem run_append (wide : 8 < 2^bits) (out : Word bits)
    {H : LabelledQuotient} {rank : Vertex H → Nat} {F : JumpForest}
    (input : Input M) (raw : RawQuotientInput input H) (s : State M)
    (forest : ForestColumns H rank F s.data)
    (above : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ out.val)
    (room : out.val + 4 + 5*F.size ≤ workCap) (word : workCap < 2^bits) :
    let B := RamCanonicalDropPack.banks H.vertexCount H.arcCount F.size out.val workCap
      forest.occupied above room
    ∃ t work states, ∃ D : Numbering H rank F forest.records.valid,
      work ≤ 113*F.size+67 ∧
      run (append wide out).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (append wide out).code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ PackedDrops D B t.data ∧
      NumberedColumns D t.data ∧ PackedHeader B t.data ∧
      (∀ i, i < out.val ∨ out.val+4+5*F.size ≤ i → t.data[i]? = s.data[i]?) := by
  intro B
  obtain ⟨a, ran, n, m, address, mem⟩ := run_setup wide out input s H raw
  simpa only [append] using
    run_after_setup wide out input s a (setup wide out) 6 ran n m (congrArg Fin.val address)
      mem forest above room word

private def readDestination : Phase M :=
  Phase.ofLast (#[.loadData 14 14, .halt] : Program M) 1 rfl rfl rfl

private def setupFromCell (wide : 8 < 2^bits) (slot : Word bits) : Phase M :=
  (setup wide slot).link readDestination

private theorem run_setupFromCell (wide : 8 < 2^bits) (slot out : Word bits)
    (input : Input M) (s : State M) (H : LabelledQuotient) (raw : RawQuotientInput input H)
    (stored : s.data[slot.val]? = some out) :
    ∃ t, run (setupFromCell wide slot).code input 8 (Phase.initial s) = some ⟨t, 8⟩ ∧
      (reg t 0).val = H.vertexCount ∧ (reg t 4).val = H.arcCount ∧
      (reg t 14).val = out.val ∧ t.data = s.data := by
  obtain ⟨a, ranA, n, m, addr, data⟩ := run_setup wide slot input s H raw
  let reader : Phase M := readDestination
  obtain ⟨b, next, pc, read, keep, same⟩ :=
    RamProgram.step_loadData_at (input := input) (s := Phase.initial a)
      (code := reader.code) (dst := 14) (addr := 14) (w := out)
      (by rfl)
      (by change a.data[(reg a 14).val]? = some out; rw [addr, data]; exact stored)
      (by change 1 < 2; decide)
  have halt : reader.code[b.pc]? = some .halt := pc ▸ reader.haltAt
  have ranB := (Steps.cons next (Steps.zero b)).halts (step_halt_at halt)
  obtain ⟨t, _, regs, mem, ran, _, _⟩ := run_linked_pair (setup wide slot) reader.code
    (Nat.zero_lt_of_lt reader.haltFits) ranA ranB
  have map (r : Fin 15) : reg t r = reg b r := by
    unfold reg readReg
    simp only [regs]
  exact ⟨t, ran, by rw [map, keep 0 (show (0 : Fin 15) ≠ 14 by decide)]; exact n,
    by rw [map, keep 4 (show (4 : Fin 15) ≠ 14 by decide)]; exact m,
    by rw [map, read], mem.trans (same.trans data)⟩

/-- Use a fixed memory cell to supply the drop destination at runtime. -/
def appendFromCell (wide : 8 < 2^bits) (slot : Word bits) : Phase M :=
  (setupFromCell wide slot).link (RamCanonicalDropPack.buildPhase wide)

theorem run_appendFromCell (wide : 8 < 2^bits) (slot out : Word bits)
    {H : LabelledQuotient} {rank : Vertex H → Nat} {F : JumpForest}
    (input : Input M) (raw : RawQuotientInput input H) (s : State M)
    (stored : s.data[slot.val]? = some out)
    (forest : ForestColumns H rank F s.data)
    (above : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ out.val)
    (room : out.val + 4 + 5*F.size ≤ workCap) (word : workCap < 2^bits) :
    let B := RamCanonicalDropPack.banks H.vertexCount H.arcCount F.size out.val workCap
      forest.occupied above room
    ∃ t work states, ∃ D : Numbering H rank F forest.records.valid,
      work ≤ 113*F.size+69 ∧
      run (appendFromCell wide slot).code input work (Phase.initial s) = some ⟨t,work⟩ ∧
      SuccessfulTrace (appendFromCell wide slot).code input (Phase.initial s) states ⟨t,work⟩ ∧
      tracePeakWords input states = footprint M ∧ PackedDrops D B t.data ∧
      NumberedColumns D t.data ∧ PackedHeader B t.data ∧
      (∀ i, i < out.val ∨ out.val+4+5*F.size ≤ i → t.data[i]? = s.data[i]?) := by
  intro B
  obtain ⟨a, ran, n, m, address, mem⟩ := run_setupFromCell wide slot out input s H raw stored
  simpa only [appendFromCell] using
    run_after_setup wide out input s a (setupFromCell wide slot) 8 ran n m address
      mem forest above room word

/-- The large-quotient branch, followed by the first linear pass
of static lookup construction. -/
def build (wide : 30 ≤ 2^bits) (out : Word bits) : Phase M :=
  let width : 8 < 2^bits := by omega
  (cutoffColumnsPhase hi hw wide).link (append width out)

theorem run_build (wide : 30 ≤ 2^bits) (out : Word bits)
    (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (flat : H.IsFlat) (acyc : H.IsAcyclic) (large : 3 ≤ H.vertexCount)
    (input : Input M) (raw : RawQuotientInput input H) (start : State M)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (above : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ out.val)
    (room : out.val + 4 + 5*(H.vertexCount+1) ≤ workCap)
    (word : workCap < 2^bits) :
    ∃ rank : Vertex H → Nat, ∃ F t work states, ∃ columns : ForestColumns H rank F t.data,
      let B := RamCanonicalDropPack.banks H.vertexCount H.arcCount F.size out.val workCap
        columns.occupied above (by have := columns.occupied; omega)
      ∃ D : Numbering H rank F columns.records.valid,
        work ≤ 6200*((H.vertexCount+H.arcCount)*OracleContract.L H.vertexCount) ∧
        run (build wide out).code input work (Phase.initial start) = some ⟨t,work⟩ ∧
        SuccessfulTrace (build wide out).code input (Phase.initial start) states ⟨t,work⟩ ∧
        tracePeakWords input states = footprint M ∧ PackedDrops D B t.data ∧
        NumberedColumns D t.data ∧ PackedHeader B t.data ∧
        Nonempty (CompletedSweep H rank F t.data) := by
  let width : 8 < 2^bits := by omega
  let P : Phase M := cutoffColumnsPhase hi hw wide
  let Q : Phase M := append width out
  obtain ⟨rank,F,a,_,wA,boundA,runA,_,_,colsA,⟨complete⟩⟩ :=
    run_cutoffCompleted wide H flat acyc large input raw capacity start
  have o := colsA.occupied
  obtain ⟨b,wB,_,D,boundB,runB,_,_,packed,numbered,header,frame⟩ :=
    run_append width out input raw a colsA above (by omega) word
  obtain ⟨t,states,_,mem,ran,trace,peak⟩ := run_linked_pair P Q.code
    (Nat.zero_lt_of_lt Q.haltFits) runA runB
  have colsT : ForestColumns H rank F t.data := keepColumns colsA
    (by rw [a.data_size,t.data_size]) (fun i h => by rw [mem, frame _ (.inl (by omega))])
  have mass : H.vertexCount + H.arcCount ≤ (H.vertexCount+H.arcCount)*OracleContract.L H.vertexCount :=
    Nat.le_mul_of_pos_right _ (OracleContract.one_le_L _)
  let bank := RamCanonicalDropPack.banks H.vertexCount H.arcCount F.size out.val workCap
    colsA.occupied above (by omega)
  have rep : PackedDrops D bank t.data := by rw [mem]; exact packed
  have aligned : NumberedColumns D t.data := by rw [mem]; exact numbered
  have dirs : PackedHeader bank t.data := by rw [mem]; exact header
  have finish : CompletedSweep H rank F t.data := {
    complete with
    back := fun i => by
      have earlier : backFstBase H.vertexCount H.arcCount + i.val < out.val ∧
          backSndBase H.vertexCount H.arcCount + i.val < out.val := by
        unfold labelsBase backSndBase at above
        unfold backSndBase
        have fit := i.isLt
        omega
      rw [mem,frame _ (.inl earlier.1),frame _ (.inl earlier.2)]
      exact complete.back i }
  exact ⟨rank,F,t,wA+wB,states,colsT,D,by omega,ran,trace,peak,rep,aligned,dirs,⟨finish⟩⟩

/-- Recover the three reader contracts from the same retained words
that the forest and birth/drop sweep produced. -/
theorem reader_fields {H : LabelledQuotient} {rank : Vertex H → Nat} {F : JumpForest}
    {data : Array (Word bits)} (cols : ForestColumns H rank F data)
    {out : Nat} (above : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ out)
    (room : out + 4 + 5*F.size ≤ workCap)
    (D : Numbering H rank F cols.records.valid) (numbered : NumberedColumns D data)
    (header : PackedHeader (RamCanonicalDropPack.banks H.vertexCount H.arcCount F.size out workCap
      cols.occupied above room) data) :
    let B := RamCanonicalDropPack.banks H.vertexCount H.arcCount F.size out workCap cols.occupied above room
    RamPairLabels.Columns D (ranksBase H.vertexCount H.arcCount) (labelsBase H.vertexCount H.arcCount) data ∧
      RamDropSlots.KeyColumns D B data ∧ RamDecodeDrops.Directory B data := by
  intro B
  have later : ranksBase H.vertexCount H.arcCount ≤ labelsBase H.vertexCount H.arcCount := by
    unfold labelsBase backSndBase backFstBase jumpBase dictBase candSndBBase candFstBBase
      candSndABase candFstABase predBufBase rowEndBase rowStartBase
    omega
  exact ⟨⟨Nat.le_trans (Nat.add_le_add_right later _) cols.bankFits, cols.bankFits,
      cols.rankWords, fun y => ⟨D.packed ((buildProperLossForest H rank).label y), numbered.labels y, D.image_packed _⟩⟩,
    ⟨cols.records, numbered.left, numbered.right⟩,
    ⟨header.records,header.left,header.right,header.rows⟩⟩

open ExitActualContract
open RetainedProperLoss (encodeBackPair encodeBackPair_eq_iff)
open _root_.EX24 (Grounded)
open _root_.EX24.PreparedSweep (orderedConfig)

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {rank : Vertex H → Nat}
variable {F : JumpForest} {valid : ValidJumpForest F}

/-- The source of the exit-summary builder and the packed drop reader
have the same completed forest, including the physical ID of each pair. -/
theorem matchDenseRows {mem : Array (Machine.Word bits)}
    (completed : CompletedSweep H rank F mem)
    (B : ActualSweepBundle H completed.rows completed.order completed.orderSize rank completed.large completed.reader)
    (D : Numbering H rank F valid) (cols : NumberedColumns D mem) :
    ∃ eq : F = B.F, ∀ a : Fin F.size, D.image a = B.E.image (Fin.cast (congrArg JumpForest.size eq) a) := by
  let eq := completed.ground.layout.sameForest B.G.layout
  refine ⟨eq,?_⟩
  intro a
  let b : Fin B.F.size := Fin.cast (congrArg JumpForest.size eq) a
  have source : completed.reader.out.tables.back[a.val]? =
      some ((buildProperLossForest H rank).nodeKey? (B.E.image b)) := B.E.back_eq b
  have ref := completed.back a
  rw [source, Option.join] at ref
  have left := cols.left a
  have right := cols.right a
  unfold RamLadder.atCell Numbering.left at left
  unfold RamLadder.atCell Numbering.right at right
  rw [D.key_val] at left right
  have leftEq := Option.some.inj (left.symm.trans ref.1)
  have rightEq := Option.some.inj (right.symm.trans ref.2)
  apply buildProperLossForest_nodeKey?_inj H rank
  apply (encodeBackPair_eq_iff _ _).mp
  exact Prod.ext leftEq rightEq

end PaperB.StaticLookup.RamForestDropColumns
