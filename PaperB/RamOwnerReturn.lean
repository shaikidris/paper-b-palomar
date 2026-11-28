module

public import PaperB.RamOwnerBuildRetain
public import PaperB.RamQuotientEmitter

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

namespace PaperB.StaticLookup.RamOwnerReturn

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout sliceWords)
open RamDataSliceAdapter (SliceConfig SliceSim)
open RamOwnerRetention
open RamOwnerBuildRetain (program argsValue)
open LabelledQuotient
open RamForestProgram.RawBuild
open ExitActualContract
open ExitMap.Retention (Width RankBound)
open ExitMap.SealedPriorBase (BaseBound BaseView)
open ExitMap.JumpMapRoute.StoredExit (Region DecodedOccupied)
open ForestHead (Vertex)
open RamQuotientArena (fromFloor extraWords)
open RamQuotientResident (Prepared)

variable {bits : Nat} {L : Layout bits}

private def returningInstruction (base continuation : Nat) :
    Instr bits L.registerCount → Instr bits L.registerCount
  | .halt => .goto continuation
  | op => relocateInstr base op

/-- Relocate the owner block's jumps. Its local stops execute the
loop's return jump, including the unique stop reached by the worker. -/
def returningBlock (body : Program L) (base continuation : Nat) : Program L :=
  body.map (returningInstruction (L := L) base continuation)

/-- The owner block is already installed at `base` in the loop ROM. -/
def Installed (body loop : Program L) (base continuation : Nat) : Prop :=
  continuation < loop.size ∧
    ∀ i op, body[i]? = some op →
      loop[base+i]? = some (returningInstruction (L := L) base continuation op)

theorem installed_append (before body after : Program L) (continuation : Nat)
    (fits : continuation < before.size+body.size+after.size) :
    Installed body ((before ++ returningBlock body before.size continuation) ++ after)
      before.size continuation := by
  constructor
  · simpa only [Array.size_append, returningBlock, Array.size_map] using fits
  · intro i op fetched
    have inside := (Array.getElem?_eq_some_iff.mp fetched).1
    rw [Array.getElem?_append_left (by simp only [Array.size_append,returningBlock,Array.size_map]; omega),
      Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      returningBlock,Array.getElem?_map,fetched,Option.map_some]

theorem returningBlock_size (body : Program L) (base continuation : Nat) :
    (returningBlock body base continuation).size = body.size := by
  simp only [returningBlock, Array.size_map]

/-- Install a block at address zero. The caller supplies everything
that runs after it, so the concrete ROM never has to be simplified. -/
theorem installed_returning (body after : Program L)
    (fits : body.size < body.size + after.size) :
    Installed body (returningBlock body 0 body.size ++ after) 0 body.size := by
  have base : body.size < (#[] : Program L).size + body.size + after.size := by
    rw [Array.size_empty, Nat.zero_add]
    exact fits
  simpa only [Array.empty_append, Array.size_empty] using
    installed_append (#[] : Program L) body after body.size base

theorem counted_reassoc (a b c d : Program L) :
    ((a ++ b) ++ c) ++ d = a ++ ((b ++ c) ++ d) :=
  (Array.append_assoc :
      ((a ++ b) ++ c) ++ d = (a ++ b) ++ (c ++ d)).trans
    ((Array.append_assoc :
      (a ++ b) ++ (c ++ d) = a ++ (b ++ (c ++ d))).trans
      (congrArg (fun tail => a ++ tail)
        (Array.append_assoc : (b ++ c) ++ d = b ++ (c ++ d)).symm))

theorem fetch_after_returning (body after : Program L) (i : Nat) (_hi : i < after.size) :
    (returningBlock body 0 body.size ++ after)[body.size + i]? = after[i]? := by
  rw [Array.getElem?_append_right (by
    rw [returningBlock_size body 0 body.size]
    exact Nat.le_add_right _ i), returningBlock_size body 0 body.size, Nat.add_sub_cancel_left]

theorem fetch_halt_suffix (before : Program L) :
    (before ++ #[(.halt : Instr bits L.registerCount)])[before.size]? = some .halt := by
  rw [Array.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem returning_nonhalt {base continuation : Nat} {op : Instr bits L.registerCount}
    (h : op ≠ .halt) :
    returningInstruction (L := L) base continuation op = relocateInstr base op := by
  cases op <;> first | rfl | exact (h rfl).elim

/-- Run the compiled block in the loop, replacing the last halt with
a jump at the same cost and preserving the entire resulting arena. -/
theorem return_run {body loop : Program L} {base continuation work : Nat}
    (installed : Installed body loop base continuation)
    {input : Input L} {s t : State L} (pc : s.pc = base)
    (ran : run body input work (Phase.initial s) = some ⟨t,work⟩) :
    Steps loop input work s { t with pc := continuation } := by
  have entry : relocateStatePC base (Phase.initial s) = s := by
    simp only [Phase.initial,relocateStatePC,Nat.add_zero]
    rw [← pc]
  have moved := linked_return_of_run_multi (linked := loop) (base := base)
    (ret := fun _ => continuation) ran
    (fun i op fetch h => (installed.2 i op fetch).trans (congrArg some (returning_nonhalt h)))
    (fun i fetch => ⟨installed.2 i .halt fetch,installed.1⟩)
  simpa only [entry] using moved

variable {inputCap cap outerIn outerCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : cap ≤ 2^bits}
variable {oi : outerIn ≤ 2^bits} {ow : outerCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap cap hi hw
private abbrev ownerLayout (oi : outerIn ≤ 2^bits) (ow : outerCap ≤ 2^bits) : Layout bits :=
  ⟨17,outerIn,outerCap,oi,ow⟩
local notation "Outer" => ownerLayout oi ow

variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {p : PaperB.ForestDictionary.Rows H} {data : Array (Vertex H)}
variable {size_data : data.size = H.vertexCount} {rank : Vertex H → Nat}
variable {large : 3 ≤ H.vertexCount}
variable {r : PaperB.OrderedReaderResult p data size_data rank large}
variable {entryRank : Fin H.origVertexCount → Nat}
variable {rankArc : ∀ u v : Vertex H, H.HasQuotientArc u v → rank u < rank v}
variable {flat : H.IsFlat} {endpoints : Nat}
variable (B : ActualBuiltBank H p data size_data rank large r entryRank rankArc flat bits endpoints)

local notation "F" => B.bundle.F
local notation "D" => Occurrence.ActualBuiltBank.numbering B
local notation "O" => Occurrence.ActualBuiltBank.occurrenceForest B

/-- The owner constructor and serializer return directly to the loop. -/
theorem run_worker {floor bases table dst argBase : Nat}
    (input : Input M) (raw : RawQuotientInput (RamQuotientSources.smallInput input) H)
    (s : State M) (forest : ForestColumns H rank (F) s.data)
    (number : RamCanonicalDrops.NumberedColumns (D) s.data)
    (R : Region bits s.data.size) (decoded : DecodedOccupied s.data R (F) B.ref B.wFit.tags B.live)
    (top : Word bits) (bounds : ∀ v : Occurrence.Site (F).size, RankBound top.val ((O).entering v).2)
    (baseRows : ∃ (width : Width bits top.val) (bound : BaseBound top.val B.bases.data)
      (view : BaseView B.bases.data.size s.data.size),
      ExitMap.SealedPriorBase.Placed width B.bases.data bound s.data view ∧ view.start = bases)
    (columns : labelsBase H.vertexCount H.arcCount+H.vertexCount ≤ floor)
    (maps : R.base.val+18*(F).size ≤ floor) (baseLo : 22 ≤ bases)
    (baseHi : bases+6*H.vertexCount ≤ floor)
    (arena : floor+extraWords (F).size ≤ table) (tableBefore : table+16 ≤ dst)
    (destinationFit : dst+extraWords (F).size+8*H.vertexCount+5*(F).size+19 ≤ cap)
    (word : cap < 2^bits) (wide : 5950 < 2^bits) (tableBelow : 33 ≤ floor)
    (metadata : RamOwnerLookupPlacement.Registers s (F).size floor R.base.val bases top.val)
    (mapsAbove : 33 ≤ R.base.val) (basesAbove : 33 ≤ bases)
    (depthAbove : ∀ v, 33 ≤ (R.depthAddr v).val)
    (outerInput : Input Outer) (outerStart : State Outer)
    {inPin workPin : Word bits} {inBase workBase : Nat}
    (slice : SliceConfig M Outer inPin workPin inBase workBase input outerStart.data)
    {loop : Program Outer} {base continuation : Nat}
    (entryState : SliceSim (regs := 16) rfl rfl workBase base outerStart.data
      (Phase.initial s) outerStart)
    (argsFit : argBase+7 ≤ 2^bits)
    (argsOutside : argBase+7 ≤ workBase ∨ workBase+cap ≤ argBase)
    (stored : ∀ i : Fin 7, ∃ w : Word bits, outerStart.data[argBase+i.val]? = some w ∧
      w.val = argsValue table dst H.vertexCount H.arcCount (F).size floor bases i)
    (installed : Installed (L := Outer) (program (hi := hi) (hw := hw) (oi := oi) (ow := ow) inPin workPin wide argsFit)
      loop base continuation) :
    let X := fromFloor H (F) floor bases R.base.val large (D).positive forest.occupied
      columns maps baseLo baseHi (by omega) word
    let fitD : sliceWords (F).size < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits) word
    let fitO : sliceWords (4*(F).size+1) < 2^bits :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits) word
    let words := payloadWords (lookupSpans X)
    ∃ (t : State Outer) (built : State M) (work : Nat),
      words ≤ 43950*H.vertexCount ∧
      work ≤ 4*(59+44401821*(H.vertexCount*OracleContract.L H.vertexCount)) + 17 + 4*(6*words+178) ∧
      Steps loop outerInput work outerStart t ∧ t.pc = continuation ∧
      (∀ j, j < workBase ∨ workBase+cap ≤ j → t.data[j]? = outerStart.data[j]?) ∧
      Prepared B X.C X.A X.L X.K (Nat.lt_trans (by decide : 16 < 5950) wide) fitD fitO top.val bases built ∧
      Descriptors t.data (workBase+table) (lookupSpans X) ∧
      RetainedView built.data t.data (workBase+dst) (lookupSpans X) := by
  intro X fitD fitO words
  have pc : outerStart.pc = base := by simpa only [Phase.initial,Nat.mul_zero,Nat.add_zero] using entryState.pc_eq
  have atZero : SliceSim (regs := 16) rfl rfl workBase 0 outerStart.data
      (Phase.initial s) (Phase.initial outerStart) :=
    ⟨rfl,entryState.regs_eq,entryState.dataSlice_eq,entryState.frame_eq⟩
  obtain ⟨t,built,work,_,linear,bounded,ran,_,_,frame,ready,desc,view⟩ :=
    RamOwnerBuildRetain.run_program B input raw s forest number R decoded top bounds baseRows columns
      maps baseLo baseHi arena tableBefore destinationFit word wide tableBelow metadata mapsAbove
      basesAbove depthAbove outerInput outerStart slice atZero argsFit argsOutside stored
  exact ⟨{t with pc := continuation},built,work,linear,bounded,return_run installed pc ran,rfl,
    frame,ready,desc,view⟩


section Accounting

open RamQuotientEmitter (StaticTreeSlice)
open OracleContract (one_le_L)

/-- A retained owner uses one descriptor row of sixteen words and the
serialized payload. Two additional words locate those ranges in the
graph-wide directory. -/
def retainedWords (payload : Nat) : Nat := payload+16+2

private theorem owner_work_bound {n words work : Nat} (positive : 0 < n)
    (space : words ≤ 43950*n)
    (time : work ≤ 4*(59+44401821*(n*OracleContract.L n)) + 17 + 4*(6*words+178)+39) :
    work ≤ 180000000*(n*OracleContract.L n) := by
  have count : n ≤ n*OracleContract.L n :=
    Nat.le_mul_of_pos_right _ (one_le_L n)
  have unit : 1 ≤ n*OracleContract.L n := Nat.le_trans positive count
  omega

private theorem owner_space_bound {n words : Nat} (positive : 0 < n)
    (size : words ≤ 43950*n) : retainedWords words ≤ 43968*n := by
  unfold retainedWords
  omega

private theorem sum_ofFn_le {n : Nat} (a b : Fin n → Nat) (h : ∀ i, a i ≤ b i) :
    (List.ofFn a).sum ≤ (List.ofFn b).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.sum_cons]
    exact Nat.add_le_add (h 0) (ih (fun j => a j.succ) (fun j => b j.succ) (fun j => h j.succ))

private theorem sum_ofFn_scale {n : Nat} (k : Nat) (a : Fin n → Nat) :
    (List.ofFn (fun i => k*a i)).sum = k*(List.ofFn a).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.sum_cons,Nat.mul_add]
    rw [ih (fun j => a j.succ)]

private theorem logWidth_mono {a b : Nat} (ordered : a ≤ b) :
    OracleContract.L a ≤ OracleContract.L b := by
  have added := Nat.add_le_add_right ordered 1
  have comparison : Nat.log2 (a+1) ≤ Nat.log2 (b+1) :=
    (Nat.le_log2 (by omega : b+1 ≠ 0)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega)) added)
  exact Nat.add_le_add_right comparison 1

private theorem local_vertices_le {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length) :
    (S.ramQuotient d).vertexCount ≤ g.vertexCount := by
  have childLength : (S.childSlice d).length = S.childStart (d.val+1)-S.childStart d.val := by
    simp [StaticTreeSlice.childSlice]
  have below := S.childStart_mono (d.val+1) dense.length d.isLt (Nat.le_refl _)
  rw [S.childStart_end] at below
  have length := S.length_le
  have positive := S.qPos
  change 1+(S.childSlice d).length ≤ g.vertexCount
  omega

/-- Charges for actual returning owner calls sum over the dense
sibling quotient family. Each vertex contributes one owner root, and
each nonroot contributes one child copy. The two-word directory and
the sixteen-word descriptor row are included for every owner. The time
bound includes the allocator, directory writes, call setup and cursor reload. -/
theorem sum_worker_resources {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense)
    (words work : Fin dense.length → Nat)
    (space : ∀ d, words d ≤ 43950*(S.ramQuotient d).vertexCount)
    (time : ∀ d, work d ≤ 4*(59+44401821*((S.ramQuotient d).vertexCount*
      OracleContract.L (S.ramQuotient d).vertexCount)) + 17 + 4*(6*words d+178)+39) :
    (List.ofFn work).sum ≤ 360000000*(g.vertexCount*OracleContract.L g.vertexCount) ∧
    (List.ofFn (fun d => retainedWords (words d))).sum ≤ 87936*g.vertexCount := by
  let v := fun d : Fin dense.length => (S.ramQuotient d).vertexCount
  let n := g.vertexCount
  have positive (d : Fin dense.length) : 0 < v d := Fin.pos (S.ramQuotient d).root
  have mass : (List.ofFn v).sum ≤ 2*n := by
    change (List.ofFn (fun d : Fin dense.length => 1+(S.childSlice d).length)).sum ≤ 2*n
    rw [S.sum_ownerVertexCounts]
    have := S.length_le
    omega
  have workBound (d : Fin dense.length) : work d ≤ (180000000*OracleContract.L n)*v d := by
    calc
      _ ≤ 180000000*(v d*OracleContract.L (v d)) :=
        owner_work_bound (positive d) (space d) (time d)
      _ ≤ 180000000*(v d*OracleContract.L n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (logWidth_mono (local_vertices_le S d)))
      _ = _ := by
        rw [Nat.mul_comm (v d) (OracleContract.L n), ← Nat.mul_assoc]
  have workSum := sum_ofFn_le work _ workBound
  have wordSum := sum_ofFn_le (fun d => retainedWords (words d)) (fun d => 43968*v d)
    (fun d => owner_space_bound (positive d) (space d))
  have pair_mul (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(d*b) := by ac_rfl
  constructor
  · rw [sum_ofFn_scale] at workSum
    exact Nat.le_trans workSum
      (Nat.le_trans (Nat.mul_le_mul_left _ mass) (Nat.le_of_eq (pair_mul 180000000 _ 2 n)))
  · rw [sum_ofFn_scale] at wordSum
    calc
      _ ≤ 43968*(List.ofFn v).sum := wordSum
      _ ≤ 43968*(2*n) := Nat.mul_le_mul_left _ mass
      _ = _ := by rw [← Nat.mul_assoc]

end Accounting

/-- The active work slice has a constant capacity. Its right endpoint
is the current packing cursor, so earlier retained owners lie beyond
the slice. The new descriptor and payload are contiguous at its end. -/
theorem suffix_geometry {cursor capacity floor words : Nat}
    (fits : floor+words+16 ≤ capacity) (available : capacity ≤ cursor) :
    let start := cursor-capacity
    let dst := capacity-words
    let table := dst-16
    start+capacity = cursor ∧
    floor ≤ table ∧ table+16 = dst ∧ dst+words = capacity ∧
    start+table = cursor-words-16 := by
  dsimp
  omega

/-- Compute the active workspace base, the local payload and descriptor
offsets, and the next absolute packing cursor. Register 3 holds 16. -/
def suffixBlock : List (Instr bits 17) :=
  [.sub 4 0 1, .sub 5 1 2, .sub 6 5 3, .sub 7 0 2, .sub 7 7 3]

/-- The five address computations use the original word-RAM operations.
All subtractions are in range and the whole arena is preserved. -/
theorem run_suffixBlock {code : Program Outer} (input : Input Outer)
    {s : State Outer} {pc cursor capacity floor words : Nat}
    (placed : Placed code pc suffixBlock) (entry : s.pc = pc)
    (exit : pc+5 < code.size) (fits : floor+words+16 ≤ capacity) (available : capacity ≤ cursor)
    (cursorAt : (reg s 0).val = cursor) (capacityAt : (reg s 1).val = capacity)
    (wordsAt : (reg s 2).val = words) (widthAt : (reg s 3).val = 16) :
    ∃ t, Steps code input 5 s t ∧ t.pc = pc+5 ∧ t.data = s.data ∧
      (reg t 4).val = cursor-capacity ∧
      (reg t 5).val = capacity-words ∧
      (reg t 6).val = capacity-words-16 ∧
      (reg t 7).val = cursor-words-16 ∧
      (∀ r : Fin 17, r.val < 4 ∨ 8 ≤ r.val → reg t r = reg s r) := by
  have fetch₀ : code[s.pc]? = some (.sub 4 0 1) :=
    entry.symm ▸ placed 0 _ rfl
  obtain ⟨a,step₀,pc₀,base,keep₀,mem₀⟩ := step_sub_at (input := input) fetch₀ (by omega)
  have workBase : (reg a 4).val = cursor-capacity := by
    rw [base,RamDagReach.sub_exact,cursorAt,capacityAt]
    omega
  have fetch₁ : code[a.pc]? = some (.sub 5 1 2) := by
    rw [pc₀,entry]
    exact placed 1 _ rfl
  obtain ⟨b,step₁,pc₁,dst,keep₁,mem₁⟩ := step_sub_at (input := input) fetch₁ (by omega)
  have dstAt : (reg b 5).val = capacity-words := by
    rw [dst,keep₀ 1 (by change (1 : Fin 17) ≠ 4; decide),keep₀ 2 (by change (2 : Fin 17) ≠ 4; decide),RamDagReach.sub_exact,capacityAt,wordsAt]
    omega
  have fetch₂ : code[b.pc]? = some (.sub 6 5 3) := by
    rw [pc₁,pc₀,entry,Nat.add_assoc]
    exact placed 2 _ rfl
  obtain ⟨c,step₂,pc₂,table,keep₂,mem₂⟩ := step_sub_at (input := input) fetch₂ (by omega)
  have tableAt : (reg c 6).val = capacity-words-16 := by
    rw [table,keep₁ 3 (by change (3 : Fin 17) ≠ 5; decide),keep₀ 3 (by change (3 : Fin 17) ≠ 4; decide),RamDagReach.sub_exact,dstAt,widthAt]
    omega
  have fetch₃ : code[c.pc]? = some (.sub 7 0 2) := by
    rw [pc₂,pc₁,pc₀,entry]
    rw [show pc+1+1+1 = pc+3 by omega]
    exact placed 3 _ rfl
  obtain ⟨d,step₃,pc₃,destination,keep₃,mem₃⟩ := step_sub_at (input := input) fetch₃ (by omega)
  have destinationAt : (reg d 7).val = cursor-words := by
    rw [destination,keep₂ 0 (by change (0 : Fin 17) ≠ 6; decide),keep₁ 0 (by change (0 : Fin 17) ≠ 5; decide),keep₀ 0 (by change (0 : Fin 17) ≠ 4; decide),
      keep₂ 2 (by change (2 : Fin 17) ≠ 6; decide),keep₁ 2 (by change (2 : Fin 17) ≠ 5; decide),keep₀ 2 (by change (2 : Fin 17) ≠ 4; decide),RamDagReach.sub_exact,cursorAt,wordsAt]
    omega
  have fetch₄ : code[d.pc]? = some (.sub 7 7 3) := by
    rw [pc₃,pc₂,pc₁,pc₀,entry]
    rw [show pc+1+1+1+1 = pc+4 by omega]
    exact placed 4 _ rfl
  obtain ⟨t,step₄,pc₄,newCursor,keep₄,mem₄⟩ := step_sub_at (input := input) fetch₄ (by omega)
  have sealAt : (reg t 7).val = cursor-words-16 := by
    rw [newCursor,keep₃ 3 (by change (3 : Fin 17) ≠ 7; decide),keep₂ 3 (by change (3 : Fin 17) ≠ 6; decide),keep₁ 3 (by change (3 : Fin 17) ≠ 5; decide),keep₀ 3 (by change (3 : Fin 17) ≠ 4; decide),
      RamDagReach.sub_exact,destinationAt,widthAt]
    omega
  refine ⟨t, Steps.cons step₀ (Steps.cons step₁ (Steps.cons step₂ (Steps.cons step₃
    (Steps.cons step₄ (Steps.zero _))))), by omega, mem₄.trans (mem₃.trans (mem₂.trans (mem₁.trans mem₀))),
    ?_,?_,?_,sealAt,?_⟩
  · rw [keep₄ 4 (by change (4 : Fin 17) ≠ 7; decide),keep₃ 4 (by change (4 : Fin 17) ≠ 7; decide),keep₂ 4 (by change (4 : Fin 17) ≠ 6; decide),keep₁ 4 (by change (4 : Fin 17) ≠ 5; decide)]
    exact workBase
  · rw [keep₄ 5 (by change (5 : Fin 17) ≠ 7; decide),keep₃ 5 (by change (5 : Fin 17) ≠ 7; decide),keep₂ 5 (by change (5 : Fin 17) ≠ 6; decide)]
    exact dstAt
  · rw [keep₄ 6 (by change (6 : Fin 17) ≠ 7; decide),keep₃ 6 (by change (6 : Fin 17) ≠ 7; decide)]
    exact tableAt
  · intro r outside
    have ne4 : r ≠ 4 := fun h => by have := congrArg Fin.val h; omega
    have ne5 : r ≠ 5 := fun h => by have := congrArg Fin.val h; omega
    have ne6 : r ≠ 6 := fun h => by have := congrArg Fin.val h; omega
    have ne7 : r ≠ 7 := fun h => by have := congrArg Fin.val h; omega
    rw [keep₄ r ne7,keep₃ r ne7,keep₂ r ne6,keep₁ r ne5,keep₀ r ne4]

/-- A new owner writes below the previous cursor. Every descriptor
and every payload word of an earlier owner remains valid. -/
theorem retained_suffix_preserved {source old new : Array (Word bits)}
    {cursor table base : Nat} {rows : List Span}
    (tableAfter : cursor ≤ table) (payloadAfter : cursor ≤ base)
    (frame : ∀ j, cursor ≤ j → new[j]? = old[j]?)
    (oldTable : Descriptors old table rows) (oldView : RetainedView source old base rows) :
    Descriptors new table rows ∧ RetainedView source new base rows := by
  have descriptors (xs : List Span) (ptr : Nat) (after : cursor ≤ ptr)
      (stored : Descriptors old ptr xs) : Descriptors new ptr xs := by
    induction xs generalizing ptr with
    | nil => exact True.intro
    | cons x rest ih =>
      obtain ⟨start,len,tail⟩ := stored
      exact ⟨Occurrence.RamPairTape.cell_eq (frame ptr after) start,
        Occurrence.RamPairTape.cell_eq (frame (ptr+1) (by omega)) len,
        ih (ptr+2) (by omega) tail⟩
  refine ⟨descriptors rows table tableAfter oldTable,?_⟩
  intro addr physical found
  have below := (retainedAddress_bounds found).1
  exact (frame physical (Nat.le_trans payloadAfter below)).trans (oldView addr physical found)

/-- Write the two absolute bank pointers for the dense owner in register
9. Register 10 gives the directory base. Registers 4, 5 and 6 are the
workspace, payload and descriptor offsets from the allocator. -/
def directoryBlock (wide : 1 < 2^bits) : List (Instr bits 17) :=
  [.add 8 9 9, .add 8 8 10, .add 11 4 6, .storeData 8 11,
    .imm 12 ⟨1,wide⟩, .add 8 8 12, .add 11 4 5, .storeData 8 11]

open RamLadder (atCell)

theorem run_directoryBlock (wide : 1 < 2^bits) {code : Program Outer} (input : Input Outer)
    {s : State Outer} {pc owner directory workspace table payload : Nat}
    (placed : Placed code pc (directoryBlock wide)) (entry : s.pc = pc)
    (exit : pc+8 < code.size) (fits : directory+2*owner+2 ≤ outerCap)
    (tableFits : workspace+table < 2^bits) (payloadFits : workspace+payload < 2^bits)
    (baseAt : (reg s 4).val = workspace) (payloadAt : (reg s 5).val = payload)
    (tableAt : (reg s 6).val = table) (ownerAt : (reg s 9).val = owner)
    (directoryAt : (reg s 10).val = directory) :
    let row := directory+2*owner
    ∃ t, Steps code input 8 s t ∧ t.pc = pc+8 ∧
      atCell t.data row (workspace+table) ∧ atCell t.data (row+1) (workspace+payload) ∧
      (∀ j, j ≠ row → j ≠ row+1 → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 17, r ≠ 8 → r ≠ 11 → r ≠ 12 → reg t r = reg s r) := by
  intro row
  have addWord (s : State Outer) (r k : Fin 17) {x y : Nat}
      (hx : (reg s r).val = x) (hy : (reg s k).val = y) (room : x+y < 2^bits) :
      (PaperB.WordOps.add (reg s r) (reg s k)).val = x+y := by
    rw [PaperB.WordOps.add_no_wrap, hx, hy]
    rwa [hx,hy]
  have fetch₀ : code[s.pc]? = some (.add 8 9 9) := entry.symm ▸ placed 0 _ rfl
  obtain ⟨a,step₀,pc₀,v₀,keep₀,mem₀⟩ := step_add_at (input := input) fetch₀ (by omega)
  have double : (reg a 8).val = 2*owner := by
    rw [v₀,addWord s 9 9 ownerAt ownerAt (by omega),Nat.two_mul]
  have atDirA : (reg a 10).val = directory := by
    rw [keep₀ 10 (by change (10 : Fin 17) ≠ 8; decide),directoryAt]
  have fetch₁ : code[a.pc]? = some (.add 8 8 10) := by
    rw [pc₀,entry]
    exact placed 1 _ rfl
  obtain ⟨b,step₁,pc₁,v₁,keep₁,mem₁⟩ := step_add_at (input := input) fetch₁ (by omega)
  have rowAt : (reg b 8).val = row := by
    rw [v₁,addWord a 8 10 double atDirA (by omega)]
    unfold row
    omega
  have prefixRegs (r : Fin 17) (ne : r ≠ 8) : reg b r = reg s r := by
    rw [keep₁ r ne,keep₀ r ne]
  have tableAddress : (reg b 4).val+(reg b 6).val = workspace+table := by
    rw [prefixRegs 4 (by change (4 : Fin 17) ≠ 8; decide),prefixRegs 6 (by change (6 : Fin 17) ≠ 8; decide),baseAt,tableAt]
  have fetch₂ : code[b.pc]? = some (.add 11 4 6) := by
    rw [pc₁,pc₀,entry,Nat.add_assoc]
    exact placed 2 _ rfl
  obtain ⟨c,step₂,pc₂,v₂,keep₂,mem₂⟩ := step_add_at (input := input) fetch₂ (by omega)
  have writeTable : (reg c 11).val = workspace+table := by
    rw [v₂,PaperB.WordOps.add_no_wrap,tableAddress]
    rwa [tableAddress]
  have rowC : (reg c 8).val = row := by
    rw [keep₂ 8 (by change (8 : Fin 17) ≠ 11; decide),rowAt]
  have fetch₃ : code[c.pc]? = some (.storeData 8 11) := by
    rw [pc₂,pc₁,pc₀,entry,show pc+1+1+1 = pc+3 by omega]
    exact placed 3 _ rfl
  have cellC : (reg c 8).val < c.data.size := by
    have size : c.data.size = outerCap := c.data_size
    rw [rowC,size]
    dsimp only [row]
    omega
  obtain ⟨d,step₃,pc₃,regs₃,mem₃⟩ := RamDagReach.step_storeData_at (input := input) fetch₃
    (by omega) cellC
  have oldTable : atCell d.data row (workspace+table) := by
    unfold atCell
    rw [mem₃]
    simp [rowC,writeTable]
  have firstFrame (j : Nat) (ne : j ≠ row) : d.data[j]? = s.data[j]? := by
    rw [mem₃]
    simpa [Array.getElem?_set,rowC,Ne.symm ne] using (congrArg (fun x : Array (Word bits) => x[j]?)
      (mem₂.trans (mem₁.trans mem₀)))
  have fetch₄ : code[d.pc]? = some (.imm 12 ⟨1,wide⟩) := by
    rw [pc₃,pc₂,pc₁,pc₀,entry,show pc+1+1+1+1 = pc+4 by omega]
    exact placed 4 _ rfl
  obtain ⟨e,step₄,pc₄,one,keep₄,mem₄⟩ := RamDagReach.step_imm_at (input := input) fetch₄
    (by omega)
  have rowE : (reg e 8).val = row := by
    rw [keep₄ 8 (by change (8 : Fin 17) ≠ 12; decide),RamDagReach.reg_eq_of_regs_eq regs₃,rowC]
  have fetch₅ : code[e.pc]? = some (.add 8 8 12) := by
    rw [pc₄,pc₃,pc₂,pc₁,pc₀,entry,show pc+1+1+1+1+1 = pc+5 by omega]
    exact placed 5 _ rfl
  obtain ⟨f,step₅,pc₅,v₅,keep₅,mem₅⟩ := step_add_at (input := input) fetch₅ (by omega)
  have rowF : (reg f 8).val = row+1 := by
    rw [v₅,addWord e 8 12 rowE (congrArg Fin.val one) (by dsimp only [row]; omega)]
  have keptF (r : Fin 17) (h8 : r ≠ 8) (h11 : r ≠ 11) (h12 : r ≠ 12) : reg f r = reg s r := by
    rw [keep₅ r h8,keep₄ r h12,RamDagReach.reg_eq_of_regs_eq regs₃,keep₂ r h11,prefixRegs r h8]
  have fetch₆ : code[f.pc]? = some (.add 11 4 5) := by
    rw [pc₅,pc₄,pc₃,pc₂,pc₁,pc₀,entry,show pc+1+1+1+1+1+1 = pc+6 by omega]
    exact placed 6 _ rfl
  obtain ⟨g,step₆,pc₆,v₆,keep₆,mem₆⟩ := step_add_at (input := input) fetch₆ (by omega)
  have payloadAddress : (reg f 4).val+(reg f 5).val = workspace+payload := by
    rw [keptF 4 (by change (4 : Fin 17) ≠ 8; decide) (by change (4 : Fin 17) ≠ 11; decide)
        (by change (4 : Fin 17) ≠ 12; decide),
      keptF 5 (by change (5 : Fin 17) ≠ 8; decide) (by change (5 : Fin 17) ≠ 11; decide)
        (by change (5 : Fin 17) ≠ 12; decide),baseAt,payloadAt]
  have writePayload : (reg g 11).val = workspace+payload := by
    rw [v₆,PaperB.WordOps.add_no_wrap,payloadAddress]
    rwa [payloadAddress]
  have rowG : (reg g 8).val = row+1 := by
    rw [keep₆ 8 (by change (8 : Fin 17) ≠ 11; decide),rowF]
  have fetch₇ : code[g.pc]? = some (.storeData 8 11) := by
    rw [pc₆,pc₅,pc₄,pc₃,pc₂,pc₁,pc₀,entry,show pc+1+1+1+1+1+1+1 = pc+7 by omega]
    exact placed 7 _ rfl
  have cellG : (reg g 8).val < g.data.size := by
    have size : g.data.size = outerCap := g.data_size
    rw [rowG,size]
    dsimp only [row]
    omega
  obtain ⟨t,step₇,pc₇,regs₇,mem₇⟩ := RamDagReach.step_storeData_at (input := input) fetch₇
    (by omega) cellG
  have sameData : g.data = d.data := mem₆.trans (mem₅.trans mem₄)
  have other {j : Nat} (ne : j ≠ row+1) : t.data[j]? = d.data[j]? := by
    rw [mem₇]
    simpa [Array.getElem?_set,rowG,Ne.symm ne] using congrArg (fun x : Array (Word bits) => x[j]?) sameData
  refine ⟨t,Steps.cons step₀ (Steps.cons step₁ (Steps.cons step₂ (Steps.cons step₃
    (Steps.cons step₄ (Steps.cons step₅ (Steps.cons step₆ (Steps.cons step₇ (Steps.zero _)))))))),
    by omega,?_,?_,?_,?_⟩
  · unfold atCell at oldTable ⊢
    rw [other (by omega)]
    exact oldTable
  · unfold atCell
    rw [mem₇]
    simp [rowG,writePayload]
  · intro j first second
    exact (other second).trans (firstFrame j first)
  · intro r h8 h11 h12
    rw [RamDagReach.reg_eq_of_regs_eq regs₇,keep₆ r h11,keptF r h8 h11 h12]

end PaperB.StaticLookup.RamOwnerReturn
