module

public import PaperB.RamForestColumns
public import PaperB.RamForestFinishBanks

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace PaperB.StaticLookup.RamOwnerPackedForest

open LabelledQuotient
open ForestHead (Vertex)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.RawBuild
open RamForestProgram.DictSort (dictSortPhase run_dict_sort)
open RamForestProgram.Sweep (SearchMode modeSweepPhase sweepFactor run_stage2_finish_keeps_banks)
open RamForestProgram.Finish (packedPayload fullPackedFinishProgram)
open RetainedProperLoss (packWordColumns)

variable {bits inputCap workCap : Nat} {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => layout bits inputCap workCap hi hw

private theorem initial_eq {s t : State M} (registers : s.regs = t.regs)
    (memory : s.data = t.data) : Phase.initial s = Phase.initial t := by
  cases s
  cases t
  simp only [State.mk.injEq, Phase.initial]
  exact ⟨registers, memory, True.intro⟩

private theorem packed_work {n m a b c d : Nat} (large : 3 ≤ n)
    (setup : a ≤ stage1WorkFactor * (n+m+1))
    (sort : b ≤ 120*(n+1)*OracleContract.L n)
    (sweep : c ≤ 5200*((n+m+1)*OracleContract.L n))
    (pack : d ≤ 232*n+159) :
    (a+(b+c))+d ≤ 11654*((n+m)*OracleContract.L n) := by
  let log := OracleContract.L n
  let mass := (n+m+1)*log
  have one := OracleContract.one_le_L n
  have size : n+m+1 ≤ mass := Nat.le_mul_of_pos_right _ one
  have setup' : a ≤ 275*mass :=
    Nat.le_trans setup (Nat.mul_le_mul_left 275 size)
  have sort' : b ≤ 120*mass := by
    rw [Nat.mul_assoc] at sort
    exact Nat.le_trans sort (Nat.mul_le_mul_left 120 (Nat.mul_le_mul_right log (by omega)))
  have sweep' : c ≤ 5200*mass := sweep
  have pack' : d ≤ 232*mass :=
    Nat.le_trans (by omega : d ≤ 232*(n+m+1)) (Nat.mul_le_mul_left 232 size)
  have total : (a+(b+c))+d ≤ 5827*mass := by omega
  have double : n+m+1 ≤ 2*(n+m) := by omega
  calc
    _ ≤ 5827*mass := total
    _ ≤ 5827*((2*(n+m))*log) := Nat.mul_le_mul_left 5827 (Nat.mul_le_mul_right log double)
    _ = _ := by rw [Nat.mul_assoc 2 (n+m) log, ← Nat.mul_assoc]

/-- Run the existing cutoff and packed finish past the same ordered-reader
checkpoint. The packed output supplies the exit-input columns. The preserved
raw rank, jump and endpoint banks use the same physical numbering. -/
theorem run_packed (wide : 30 ≤ 2^bits) (H : LabelledQuotient) [DecidableEq (CutPair H)]
    (flat : H.IsFlat) (acyclic : H.IsAcyclic) (large : 3 ≤ H.vertexCount)
    (input : Input M) (raw : RawQuotientInput input H)
    (capacity : rawWorkCap H.vertexCount H.arcCount ≤ workCap)
    (width : 1+18*H.vertexCount < 2^bits) (start : State M) :
    let small : 8 ≤ 2^bits := Nat.le_trans (by decide : 8 ≤ 30) wide
    let code := modeLargeBuildProgram hi hw small (.cutoff wide)
    ∃ (rank : Vertex H → Nat) (F : JumpForest) (snapshot packed : State M)
      (trace : List (State M)) (work : Nat),
      ∃ completed : CompletedSweep H rank F snapshot.data,
        let words := packWordColumns completed.reader width
        ForestColumns H rank F snapshot.data ∧
        words.wordCount ≤ workCap ∧
        packed.data.extract 0 words.wordCount = packedPayload words ∧
        (∀ j, ranksBase H.vertexCount H.arcCount ≤ j → packed.data[j]? = snapshot.data[j]?) ∧
        work ≤ 11654*((H.vertexCount+H.arcCount)*OracleContract.L H.vertexCount) ∧
        run code input work (Phase.initial start) = some ⟨packed,work⟩ ∧
        SuccessfulTrace code input (Phase.initial start) trace ⟨packed,work⟩ ∧
        tracePeakWords input trace = inputCap+workCap+15 ∧
        ∃ (front finish : State M) (frontWork finishWork : Nat),
          front.data = snapshot.data ∧ finish.data = packed.data ∧
          work = frontWork + finishWork ∧
          run (modeLargeFrontPhase hi hw small (.cutoff wide)).code input frontWork
            (Phase.initial start) = some ⟨front,frontWork⟩ ∧
          run (fullPackedFinishProgram (hi := hi) (hw := hw)) input finishWork
            (Phase.initial front) = some ⟨finish,finishWork⟩ := by
  intro small code
  let p1 := stage1Phase (hi := hi) (hw := hw) (show 4 ≤ 2^bits by omega)
  let p2 := dictSortPhase hi hw small
  let p3 := modeSweepPhase hi hw small (.cutoff wide)
  obtain ⟨s1,_,a,order,orderSize,rank,rows,workA,runA,_,_,first⟩ :=
    run_stage1 input raw acyclic capacity start
  obtain ⟨s2,_,b,workB,runB,_,_,sorted⟩ := run_dict_sort small H input raw capacity s1 first
  let reader : OrderedReaderResult rows order orderSize rank large :=
    runOrderedReaderFast rows order orderSize rank large sorted.stage1.rank_increasing
      sorted.stage1.covers sorted.stage1.rank_arc flat
  obtain ⟨F,s3,_,c,workC,runC,_,_,_,columns,completed,_,⟨staged⟩⟩ :=
    run_cutoffStage2Columns wide H flat input raw capacity rows large sorted reader width
  obtain ⟨s4,_,d,fits,packed,workD,_,_,runD,_,_⟩ :=
    run_stage2_finish_of_stage2Output input completed.reader width s3 ⟨staged⟩
  have keeps := run_stage2_finish_keeps_banks input completed.reader width staged runD
  obtain ⟨s23,_,regs23,mem23,run23,_,_⟩ :=
    run_linked_pair p2 p3.code (Nat.zero_lt_of_lt p3.haltFits) runB runC
  let tail := p2.link p3
  obtain ⟨front,_,regsFront,memFront,runFront,_,_⟩ :=
    run_linked_pair p1 tail.code (Nat.zero_lt_of_lt tail.haltFits) runA run23
  have sameStart := initial_eq (regsFront.trans regs23) (memFront.trans mem23)
  have runLast := runD
  rw [← sameStart] at runLast
  obtain ⟨result,trace,_,memory,ran,success,peak⟩ :=
    run_linked_pair (p1.link tail) (fullPackedFinishProgram (hi := hi) (hw := hw))
      (fullPackedFinishProgram_nonempty (hi := hi) (hw := hw)) runFront runLast
  exact ⟨rank,F,s3,result,trace,(a+(b+c))+d,completed,columns,fits,
    memory.symm ▸ packed,fun j hj => (congrArg (fun data => data[j]?) memory).trans (keeps j hj),
    packed_work large workA workB workC workD,ran,success,peak,
    front,s4,a+(b+c),d,memFront.trans mem23,memory.symm,rfl,runFront,runLast⟩

end PaperB.StaticLookup.RamOwnerPackedForest
