module

public import PaperB.RamPrefixAndForestLoop
public import PaperB.RamQuotientCopyOps
public import PaperB.RamOwnerReturn

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

namespace PaperB.StaticLookup.RamOwnerPrefixSources

open Machine (Word)
open LabelledQuotient
open ForestHead (Vertex)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image image_reg_val opsPhase run_ops)
open RamLayoutStraight (Op Image Fits eval)
open RamLadder (atCell)
open RamQuotientEmitter
open RamFamilyForestLoop (ownerForestPtrsBase forestArenaBase ramQuotient_arcCount_eq)
open RamPrefixAndForestLoop (OwnerForestPackedRecord)
open RamForestProgram.Finish (packedPayload)
open RetainedProperLoss (WordColumns packWordColumns)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

private def lit (r : Fin 15) (n : Nat) (ok : n < 2^bits) : Op bits :=
  .constant r ⟨n,ok⟩

private def forestOps (wide : 4 < 2^bits) : List (Op bits) :=
  [.add 12 4 4,.add 13 12 12,.add 12 12 13,.add 12 0 12,.read 6 12,
   lit 14 4 wide,.add 13 12 14,.read 11 13,lit 14 1 (Nat.lt_trans (by decide) wide),
   .add 13 13 14,.read 10 13,.subtract 11 10 11]

private def arcOps (wide : 4 < 2^bits) : List (Op bits) :=
  [lit 14 1 (Nat.lt_trans (by decide) wide),
   .add 12 1 1,.add 12 12 3,.add 12 12 4,.read 13 12,.add 12 12 14,.read 10 12,
   .subtract 10 10 13,.add 7 1 1,.add 7 7 1,.add 7 7 3,.add 7 7 14,.add 7 7 13,
   .add 8 7 2,.add 9 8 2]

/-- Read a packed forest row and the owner's contiguous range in the
emitter's three global arc columns. -/
def program (wide : 4 < 2^bits) : Phase M :=
  opsPhase (forestOps wide ++ arcOps wide)

/-- Entry registers use the graph prefix's directory and emitter bases. -/
structure Entry (I : Image) (directory emit n m owner : Nat) : Prop where
  directoryAt : I.reg 0 = directory
  verticesAt : I.reg 1 = n
  arcsAt : I.reg 2 = m
  emitAt : I.reg 3 = emit
  ownerAt : I.reg 4 = owner

/-- Exit registers expose the actual pointers and the sizes needed
for staging. All addresses are absolute in the prefix's memory. -/
structure Sources (I : Image) (forest nodes src head tailRank arcs : Nat) : Prop where
  forestAt : I.reg 6 = forest
  nodesAt : I.reg 11 = nodes
  srcAt : I.reg 7 = src
  headAt : I.reg 8 = head
  tailAt : I.reg 9 = tailRank
  arcsAt : I.reg 10 = arcs

private theorem fits_append (x y : List (Op bits)) (I : Image)
    (front : Fits workCap x I) (back : Fits workCap y (eval x I)) : Fits workCap (x ++ y) I := by
  induction x generalizing I with
  | nil => exact back
  | cons a as ih => exact ⟨front.1,ih _ front.2 back⟩

private theorem forest_fits (wide : 4 < 2^bits) (I : Image)
    {forest entry nodes : Nat}
    (word : workCap < 2^bits) (room : I.reg 0+6*I.reg 4+6 ≤ workCap)
    (ptr : I.cell (I.reg 0+6*I.reg 4) = some forest)
    (first : I.cell (I.reg 0+6*I.reg 4+4) = some entry)
    (last : I.cell (I.reg 0+6*I.reg 4+5) = some (entry+nodes)) :
    Fits workCap (forestOps wide) I := by
  simp [forestOps,lit,Fits,Op.fits,Op.eval,Image.setReg,
    show I.reg 4+I.reg 4+(I.reg 4+I.reg 4+(I.reg 4+I.reg 4)) = 6*I.reg 4 by omega,
    ptr,first,last] <;> omega

private theorem forest_values (wide : 4 < 2^bits) (I : Image)
    {forest entry nodes : Nat}
    (ptr : I.cell (I.reg 0+6*I.reg 4) = some forest)
    (first : I.cell (I.reg 0+6*I.reg 4+4) = some entry)
    (last : I.cell (I.reg 0+6*I.reg 4+5) = some (entry+nodes)) :
    let J := eval (forestOps wide) I
    J.reg 6 = forest ∧ J.reg 11 = nodes ∧
      (∀ r : Fin 15, r.val ≤ 4 → J.reg r = I.reg r) ∧ J.cell = I.cell := by
  have updates : ∀ r : Fin 15, r.val ≤ 4 → some r ∉ (forestOps wide).map Op.destination := by
    intro r low
    have none (p : Fin 15) (high : 4 < p.val) : r ≠ p := fun same => by
      have eq := congrArg Fin.val same
      omega
    simp [forestOps,lit,Op.destination,none _ (by decide : 4 < (6 : Fin 15).val),
      none _ (by decide : 4 < (10 : Fin 15).val),none _ (by decide : 4 < (11 : Fin 15).val),
      none _ (by decide : 4 < (12 : Fin 15).val),none _ (by decide : 4 < (13 : Fin 15).val),
      none _ (by decide : 4 < (14 : Fin 15).val)]
  have address : I.reg 4+I.reg 4+(I.reg 4+I.reg 4+(I.reg 4+I.reg 4)) = 6*I.reg 4 := by omega
  refine ⟨?_,?_,fun r h => RamLayoutStraight.eval_reg_eq _ _ _ (updates r h),rfl⟩
  · simp [forestOps,lit,eval,Op.eval,Image.setReg,address,ptr]
  · simp [forestOps,lit,eval,Op.eval,Image.setReg,address,first,last]

private theorem arc_fits (wide : 4 < 2^bits) (I : Image) {start len : Nat}
    (word : workCap < 2^bits) (owner : I.reg 4 < I.reg 1)
    (room : I.reg 3+3*I.reg 1+3*I.reg 2+1 ≤ workCap) (range : start+len ≤ I.reg 2)
    (lo : I.cell (I.reg 3+2*I.reg 1+I.reg 4) = some start)
    (hi : I.cell (I.reg 3+2*I.reg 1+I.reg 4+1) = some (start+len)) :
    Fits workCap (arcOps wide) I := by
  have loAddr : I.reg 1+I.reg 1+I.reg 3+I.reg 4 = I.reg 3+2*I.reg 1+I.reg 4 := by omega
  simp [arcOps,lit,Fits,Op.fits,Op.eval,Image.setReg,loAddr,lo,hi] <;> omega

private theorem arc_values (wide : 4 < 2^bits) (I : Image) {start len : Nat}
    (lo : I.cell (I.reg 3+2*I.reg 1+I.reg 4) = some start)
    (hi : I.cell (I.reg 3+2*I.reg 1+I.reg 4+1) = some (start+len)) :
    let src := I.reg 3+3*I.reg 1+1+start
    Sources (eval (arcOps wide) I) (I.reg 6) (I.reg 11) src (src+I.reg 2) (src+2*I.reg 2) len := by
  have loAddr : I.reg 1+I.reg 1+I.reg 3+I.reg 4 = I.reg 3+2*I.reg 1+I.reg 4 := by omega
  constructor <;> simp [arcOps,lit,eval,Op.eval,Image.setReg,loAddr,lo,hi] <;> omega

/-- The packed-prefix arena budget covers the reader's directory row
and all three emitter columns, including an empty arc range. -/
theorem prefixRoom {n m cap owner : Nat} (budget : 512*(n+m+1) ≤ cap)
    (inGraph : owner < n) :
    ownerForestPtrsBase (RamPrefixAndForestLoop.loopBaseOf cap) n m+6*owner+6 ≤ cap ∧
      RamPrefixAndForestLoop.emitBaseOf cap+3*n+3*m+1 ≤ cap := by
  have loopFit : RamPrefixAndForestLoop.loopBaseOf cap+RamFamilyForestLoop.loopWorkWords n m ≤ cap := by
    unfold RamPrefixAndForestLoop.loopBaseOf RamFamilyForestLoop.loopWorkWords RamBuildPrefix.prefixQuarter
    omega
  have arenaFits := RamFamilyForestLoop.forestArenaEnd_eq (RamPrefixAndForestLoop.loopBaseOf cap) n m
  unfold RamFamilyForestLoop.forestArenaBase at arenaFits
  constructor
  · omega
  · unfold RamPrefixAndForestLoop.emitBaseOf RamBuildPrefix.prefixQuarter
    omega

/-- A packed forest retains the reader whose numbering produced its
physical columns. The source copier and exit builder use this witness. -/
def PackedFrom (H : LabelledQuotient) [DecidableEq (CutPair H)] (w : WordColumns bits) : Prop :=
  ∃ (p : ForestDictionary.Rows H) (order : Array (Vertex H)) (size : order.size = H.vertexCount)
    (rank : Vertex H → Nat) (large : 3 ≤ H.vertexCount)
    (reader : OrderedReaderResult p order size rank large) (width : 1+18*H.vertexCount < 2^bits),
    w = packWordColumns reader width

/-- Extract the source coordinates from the actual forest directory and
two adjacent emitter offsets, with all reads and address arithmetic
charged. The certificate refers to the same packed words in memory. -/
theorem run_from_prefix (wide : 4 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M)
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {mem : Array (Word bits)} {treeBase : Nat}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    {loopBase emit forestUsed : Nat}
    (regs : Entry (image s) (ownerForestPtrsBase loopBase g.vertexCount g.arcCount)
      emit g.vertexCount g.arcCount d.val)
    (forestRoom : ownerForestPtrsBase loopBase g.vertexCount g.arcCount+6*d.val+6 ≤ workCap)
    (arcRoom : emit+3*g.vertexCount+3*g.arcCount+1 ≤ workCap)
    (large : 3 ≤ 1+(S.childSlice d).length)
    (packed : OwnerForestPackedRecord S d loopBase g.vertexCount g.arcCount forestUsed s.data)
    (offsets : ∀ j ≤ dense.length, atCell s.data (emit+2*g.vertexCount+j) (qStartFn S j)) :
    let src := emit+3*g.vertexCount+1+qStartFn S d.val
    ∃ (t : State M) (forest : Nat) (w : WordColumns bits),
      run (program (hi := hi) (hw := hw) wide).code input 28 (Phase.initial s) = some ⟨t,28⟩ ∧
      Sources (image t) forest w.entry.size src (src+g.arcCount) (src+2*g.arcCount)
        (S.ramQuotient d).arcCount ∧ (image t).reg 1 = g.vertexCount ∧
      RamForestProgram.RawBuild.SerializedProperLossIndex (S.ramQuotient d) w ∧
      PackedFrom (S.ramQuotient d) w ∧
      forest+w.wordCount ≤ forestArenaBase loopBase g.vertexCount g.arcCount+forestUsed ∧
      (∀ k < w.wordCount, t.data[forest+k]? = (packedPayload w)[k]?) ∧
      ∀ j : Nat, t.data[j]? = s.data[j]? := by
  intro src
  simp only [OwnerForestPackedRecord,ite_eq_right (by omega : ¬1+(S.childSlice d).length < 3)] at packed
  obtain ⟨p,order,size,rank,large,_,_,_,reader,width,forest,serialized,_,_,within,ptr,_,_,_,first,last,words⟩ :=
    packed
  let w := packWordColumns reader width
  let I := image s
  let J := eval (forestOps wide) I
  have initPtr : I.cell (I.reg 0+6*I.reg 4) = some forest := by
    rw [regs.directoryAt,regs.ownerAt]
    exact ptr
  let entryPtr := forest+(1+3*((w.dictionary[0]?).map Fin.val).getD 0)+
    2*(1+(S.childSlice d).length+1)+(1+(S.childSlice d).length)
  have initFirst : I.cell (I.reg 0+6*I.reg 4+4) = some entryPtr := by
    rw [regs.directoryAt,regs.ownerAt]
    exact first
  have initLast : I.cell (I.reg 0+6*I.reg 4+5) = some (entryPtr+w.entry.size) := by
    rw [regs.directoryAt,regs.ownerAt]
    exact last
  have forestOk := forest_fits wide I word (by rwa [regs.directoryAt,regs.ownerAt])
    initPtr initFirst initLast
  obtain ⟨forestAt,nodesAt,keep,cell⟩ := forest_values wide I initPtr initFirst initLast
  have qnext := qStartFn_succ S d.isLt
  have arcs := ramQuotient_arcCount_eq S d
  have owner : d.val < g.vertexCount := Nat.lt_of_lt_of_le d.isLt S.length_le
  have storage (j : Fin 15) (low : j.val ≤ 4) : J.reg j = I.reg j := keep j low
  have verticesAt : J.reg 1 = g.vertexCount := (storage 1 (by decide)).trans regs.verticesAt
  have arcsAt : J.reg 2 = g.arcCount := (storage 2 (by decide)).trans regs.arcsAt
  have emitAt : J.reg 3 = emit := (storage 3 (by decide)).trans regs.emitAt
  have ownerAt : J.reg 4 = d.val := (storage 4 (by decide)).trans regs.ownerAt
  have lo : J.cell (J.reg 3+2*J.reg 1+J.reg 4) = some (qStartFn S d.val) := by
    rw [emitAt,verticesAt,ownerAt,cell]
    exact offsets _ (Nat.le_of_lt d.isLt)
  have hiOffset : J.cell (J.reg 3+2*J.reg 1+J.reg 4+1) =
      some (qStartFn S d.val+(S.ramQuotient d).arcCount) := by
    rw [emitAt,verticesAt,ownerAt,cell,Nat.add_assoc,arcs,← qnext]
    exact offsets _ d.isLt
  have ends := qStartFn_le_arcCount S (d.val+1)
  have arcOk := arc_fits wide J word (by rwa [ownerAt,verticesAt])
    (by rwa [emitAt,verticesAt,arcsAt]) (by rwa [arcsAt,arcs,← qnext]) lo hiOffset
  have safe := fits_append (forestOps wide) (arcOps wide) I forestOk arcOk
  obtain ⟨t,run,actual⟩ := run_ops input s (forestOps wide ++ arcOps wide) safe
  have final : image t = eval (arcOps wide) J := actual.trans List.foldl_append
  have result := arc_values wide J lo hiOffset
  rw [← final,forestAt,nodesAt,emitAt,verticesAt,arcsAt] at result
  have frame (j : Nat) : t.data[j]? = s.data[j]? := by
    have projected : (t.data[j]?).map Fin.val = (s.data[j]?).map Fin.val :=
      (congrArg (fun I : Image => I.cell j) final).trans (congrFun cell j)
    cases a : t.data[j]? <;> cases b : s.data[j]? <;> simp [a,b] at projected ⊢
    exact Fin.ext projected
  have global : (image t).reg 1 = g.vertexCount := by
    rw [final,RamLayoutStraight.eval_reg_eq (arcOps wide) J 1 (by simp [arcOps,lit,Op.destination])]
    exact verticesAt
  exact ⟨t,forest,w,run,result,global,serialized,⟨p,order,size,rank,large,reader,width,rfl⟩,within,fun k hk => (frame _).trans (words k hk),frame⟩

local notation "Graph" => (Layout.mk 17 inputCap workCap hi hw)

private def graphMap : ArenaMap M Graph := RamDataSliceAdapter.liftReg

def graphSnapshot (s : State Graph) : State M :=
  ⟨Array.ofFn fun r : Fin 16 => reg s (graphMap r),s.data,0,Array.size_ofFn,s.data_size⟩

theorem graphSnapshot_reg (s : State Graph) (r : Fin 16) :
    reg (graphSnapshot s) r = reg s (graphMap r) := by
  change (Array.ofFn (fun i : Fin 16 => reg s (graphMap i)))[r.val] = _
  simp

/-- The source reader uses the same memory in the graph machine. Its
logical register image describes the first sixteen physical registers. -/
def graphImage (s : State Graph) : Image := image (graphSnapshot s)

/-- The fifteen-register image reads the same-numbered graph register. -/
theorem graphImage_reg (s : State Graph) (r : Fin 15) :
    (graphImage s).reg r =
      (reg s ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self 15))⟩).val := by
  rw (config := { transparency := .default }) [graphImage, image_reg_val, graphSnapshot_reg]
  refine congrArg Fin.val ?_
  apply Fin.ext
  rfl

def graphCode (body : Program M) : Program Graph := embedProgram graphMap body

def graphProgram (wide : 4 < 2^bits) : Program Graph :=
  graphCode (program (hi := hi) (hw := hw) wide).code

/-- Install a native phase with all registers and memory at their graph
addresses. Its return jump replaces the native halt at the same cost. -/
theorem run_native_in_graph (input : Input Graph) (s : State Graph)
    {body : Program M} {native : State M} {work : Nat}
    {code : Program Graph} {entry continuation : Nat}
    (placed : RamOwnerReturn.Installed (graphCode body) code entry continuation)
    (pc : s.pc = entry)
    (ran : run body (⟨input.words,input.size_eq⟩ : Input M) work (Phase.initial (graphSnapshot s)) =
      some ⟨native,work⟩) :
    ∃ (t : State Graph), Steps code input work s t ∧ t.pc = continuation ∧
      graphImage t = image native ∧ t.data = native.data ∧ reg t 16 = reg s 16 := by
  have before : ArenaAgreement graphMap (Phase.initial s) (Phase.initial (graphSnapshot s)) (Phase.initial s) :=
    ⟨rfl,rfl,graphSnapshot_reg s,fun _ _ => rfl⟩
  obtain ⟨k,stopped,path,halted,count⟩ := run_has_steps_then_halt ran
  obtain ⟨u,t,traced,halt,agreement⟩ := path.embedRegisterFramesWithStore_thenHalt
    (j := input) halted (fun e => RamDataSliceAdapter.liftReg_inj e) rfl before
  have lifted : run (graphCode body) input work (Phase.initial s) = some ⟨t,work⟩ := by
    change work = k+1 at count
    rw [count]
    exact traced.halts halt
  let final := { t with pc := continuation }
  have ranPlaced : Steps code input work s final := RamOwnerReturn.return_run placed pc lifted
  have sameImage : graphImage final = image native := by
    change Image.mk _ _ = Image.mk _ _
    congr 1
    · funext r
      exact congrArg Fin.val ((graphSnapshot_reg final ⟨r.val,Nat.lt_trans r.isLt (by decide)⟩).trans
        (agreement.reg_eq _).symm)
    · funext j
      change (t.data[j]?).map Fin.val = (native.data[j]?).map Fin.val
      rw [agreement.data_eq]
  exact ⟨final,ranPlaced,rfl,sameImage,agreement.data_eq.symm,
    agreement.frame 16 RamDataSliceAdapter.liftReg_ne_scratch⟩

/-- Run the verified prefix reader as an installed graph-program block.
The final instruction returns to the caller at the same cost as the
standalone halt. The graph memory and the extra register are framed. -/
theorem run_in_graph (wide : 4 < 2^bits) (word : workCap < 2^bits)
    (input : Input Graph) (s : State Graph)
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    {mem : Array (Word bits)} {treeBase : Nat}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    {loopBase emit forestUsed : Nat} {code : Program Graph} {entry continuation : Nat}
    (placed : RamOwnerReturn.Installed (graphProgram (hi := hi) (hw := hw) wide) code entry continuation)
    (pc : s.pc = entry)
    (regs : Entry (graphImage s) (ownerForestPtrsBase loopBase g.vertexCount g.arcCount)
      emit g.vertexCount g.arcCount d.val)
    (forestRoom : ownerForestPtrsBase loopBase g.vertexCount g.arcCount+6*d.val+6 ≤ workCap)
    (arcRoom : emit+3*g.vertexCount+3*g.arcCount+1 ≤ workCap)
    (large : 3 ≤ 1+(S.childSlice d).length)
    (packed : OwnerForestPackedRecord S d loopBase g.vertexCount g.arcCount forestUsed s.data)
    (offsets : ∀ j ≤ dense.length, atCell s.data (emit+2*g.vertexCount+j) (qStartFn S j)) :
    let src := emit+3*g.vertexCount+1+qStartFn S d.val
    ∃ (t : State Graph) (forest : Nat) (w : WordColumns bits),
      Steps code input 28 s t ∧ t.pc = continuation ∧
      Sources (graphImage t) forest w.entry.size src (src+g.arcCount) (src+2*g.arcCount)
        (S.ramQuotient d).arcCount ∧ (graphImage t).reg 1 = g.vertexCount ∧
      RamForestProgram.RawBuild.SerializedProperLossIndex (S.ramQuotient d) w ∧
      PackedFrom (S.ramQuotient d) w ∧
      forest+w.wordCount ≤ forestArenaBase loopBase g.vertexCount g.arcCount+forestUsed ∧
      (∀ k < w.wordCount, t.data[forest+k]? = (packedPayload w)[k]?) ∧
      (∀ j : Nat, t.data[j]? = s.data[j]?) ∧ reg t 16 = reg s 16 := by
  intro src
  let initial := graphSnapshot s
  let localInput : Input M := ⟨input.words,input.size_eq⟩
  obtain ⟨native,forest,w,ran,live,global,serialized,packedForm,within,words,frame⟩ :=
    run_from_prefix wide word localInput initial S d regs forestRoom arcRoom large packed offsets
  obtain ⟨final,traced,next,sameImage,sameData,scratch⟩ :=
    run_native_in_graph input s placed pc ran
  exact ⟨final,forest,w,traced,next,sameImage.symm ▸ live,sameImage.symm ▸ global,serialized,packedForm,within,
    fun k hk => by rw [sameData]; exact words k hk,
    fun j => by rw [sameData]; exact frame j,scratch⟩

end PaperB.StaticLookup.RamOwnerPrefixSources
