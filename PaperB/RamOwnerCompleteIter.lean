module

public import PaperB.RamOwnerLiveForest
public import PaperB.RamOwnerLiveStage
public import PaperB.RamOwnerGraphROM
public import PaperB.RamOwnerExitGraphEntry
public import PaperB.RamOwnerExitSlice
public import PaperB.RamOwnerExitHandoff

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-!
# Complete Single Large-Owner Iteration (`PaperB.StaticLookup.RamOwnerCompleteIter`)

Wires one complete large-owner iteration in the 17-register graph arena, composing:
1. `RamOwnerLiveForest.run_counted_in_graph` (produces packed forest, live banks, and live node count `N` in `r15`),
2. `RamOwnerLiveStage.run_from_counted` (carries `N` into staging and parks `N` in `r16`),
3. Runtime metadata & control setup + `RamOwnerLiveStage.connect_node_metadata` (`r6 := r16`, before payload overwrites `r16`),
4. `RamOwnerGraphROM.run_entry` (`RamOwnerPayload.block ++ writeLookupArgs`),
5. `RamOwnerExitGraphEntry.run_in_graph`,
6. `RamOwnerExitSlice.run_in_owner_slice` (produces sealed exit banks with `endpoints = g.vertexCount`),
7. `RamOwnerExitHandoff.reload_after_exit` + `RamOwnerExitHandoff.run_from_banks`
   (writes `Prepared`, `Descriptors`, `RetainedView`, and directory entries `dirBase + 2 * owner` and `dirBase + 2 * owner + 1`).
-/

namespace PaperB.StaticLookup.RamOwnerCompleteIter

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram.RawBuild
open RamForestProgram.Finish (packedPayload)
open RamForestProgram.Sweep (slNext)
open RamOwnerCallEntry (Slots LookupResumeRow Metadata MetadataAt LookupMetadataRegisters
  lookupResumeReg writeLookupArgs lookupReload resumeBlock)
open RamOwnerExitEntry (Pins Control ControlsAt SavedAt tableAt)
open RamOwnerReturn (Installed returningBlock returningBlock_size installed_append)
open RamOwnerRetention (Descriptors RetainedView lookupSpans)
open RamQuotientResident (Prepared)
open RamDataSliceAdapter (BodyRelocated SliceConfig SliceSim liftReg)
open RamLadder (atCell)
open RetainedProperLoss (packWordColumns)
open WordOps (add ltb add_no_wrap ltb_eq_true)
open RamQuotientEmitter (StaticTreeSlice)
open RamFamilyForestLoop (countingSortedArcs countingSortedArcs_length ramQuotient_arcCount_eq)
open RamOwnerExitProducer (Banks)
open RamOwnerExitHandoff (payloadSize payloadSize_eq geometry)
open RamQuotientArena (fromFloor extraWords)
open ExitActualContract (ActualSealedContract)
open LabelledQuotient

section Helpers

private theorem placed_append_left {bits : Nat} {L : Layout bits}
    {pre post : Program L} {k : Nat} {xs : List (Instr bits L.registerCount)}
    (h : Placed pre k xs) (he : k + xs.length ≤ pre.size) : Placed (pre ++ post) k xs := by
  intro i op hi
  have hlt : i < xs.length := by
    rcases Nat.lt_or_ge i xs.length with hlt | hge
    · exact hlt
    · simp [List.getElem?_eq_none hge] at hi
  rw [Array.getElem?_append_left (by omega)]
  exact h i op hi

private theorem placed_append_right {bits : Nat} {L : Layout bits}
    {pre post : Program L} {k : Nat} {xs : List (Instr bits L.registerCount)}
    (h : Placed post k xs) : Placed (pre ++ post) (pre.size + k) xs := by
  intro i op hi
  rw [Nat.add_assoc, Array.getElem?_append_right (Nat.le_add_right _ _)]
  simpa [Nat.add_sub_cancel_left] using h i op hi

private theorem placed_self {bits : Nat} {L : Layout bits} (xs : List (Instr bits L.registerCount)) :
    Placed xs.toArray 0 xs := by
  intro i op hi
  simpa [Nat.zero_add] using hi

private theorem placed_cons_head {bits : Nat} {L : Layout bits}
    {code : Program L} {k : Nat} {x : Instr bits L.registerCount} {xs : List (Instr bits L.registerCount)}
    (h : Placed code k (x :: xs)) :
    code[k]? = some x ∧ Placed code (k + 1) xs := by
  refine ⟨?_, ?_⟩
  · simpa using h 0 x (by simp)
  · intro i op hi
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact h (i + 1) op (by simpa using hi)

private theorem placed_split {bits : Nat} {L : Layout bits}
    {code : Program L} {k : Nat} {xs ys : List (Instr bits L.registerCount)}
    (h : Placed code k (xs ++ ys)) :
    Placed code k xs ∧ Placed code (k + xs.length) ys := by
  refine ⟨?_, ?_⟩
  · intro i op hi
    have hlt : i < xs.length := by
      rcases Nat.lt_or_ge i xs.length with hlt | hge
      · exact hlt
      · simp [List.getElem?_eq_none hge] at hi
    exact h i op (by rw [List.getElem?_append_left hlt]; exact hi)
  · intro i op hi
    have h1 := h (xs.length + i) op (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi)
    simpa [Nat.add_assoc] using h1

private def stageRegList : List (Fin 17) := [6, 7, 8, 9, 10, 5, 0, 2]
private theorem stageRegList_nodup : stageRegList.Nodup := by decide
private theorem stageRegList_ne1 : (1 : Fin 17) ∉ stageRegList := by decide

private def metaRegList : List (Fin 17) := [4, 5, 2, 12, 13]
private theorem metaRegList_nodup : metaRegList.Nodup := by decide
private theorem metaRegList_ne1 : (1 : Fin 17) ∉ metaRegList := by decide

private def callerRegList : List (Fin 17) := [0, 1, 9, 10, 13]
private theorem callerRegList_nodup : callerRegList.Nodup := by decide
private theorem callerRegList_ne3 : (3 : Fin 17) ∉ callerRegList := by decide

private theorem fin17_ne {a b : Fin 17} (h : a.val ≠ b.val) : a ≠ b :=
  fun e => h (congrArg Fin.val e)

private theorem reg_add_val {bits : Nat} {L : Layout bits} {s t : State L}
    {d a b : Fin L.registerCount}
    (h : reg t d = add (reg s a) (reg s b)) (hno : (reg s a).val + (reg s b).val < 2 ^ bits) :
    (reg t d).val = (reg s a).val + (reg s b).val := by
  rw [h]; exact add_no_wrap (reg s a) (reg s b) hno

private theorem step_add_pc {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {s : State L} {pcVal : Nat} {dst lhs rhs : Fin L.registerCount}
    (hpc : s.pc = pcVal) (hf : code[pcVal]? = some (.add dst lhs rhs))
    (hroom : pcVal + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = pcVal + 1 ∧
      reg t dst = add (reg s lhs) (reg s rhs) ∧
      (∀ r, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, hs, hpc', hreg, hkeep, hdata⟩ :=
    step_add_at (input := input) (by rw [hpc]; exact hf) (by rw [hpc]; exact hroom)
  exact ⟨t, hs, by omega, hreg, hkeep, hdata⟩

private theorem step_imm_pc {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {s : State L} {pcVal : Nat} {dst : Fin L.registerCount} {w : Word bits}
    (hpc : s.pc = pcVal) (hf : code[pcVal]? = some (.imm dst w))
    (hroom : pcVal + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = pcVal + 1 ∧
      reg t dst = w ∧ (∀ r, r ≠ dst → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨t, hs, hpc', hreg, hkeep, hdata⟩ :=
    ExitSummaryBuild.step_imm_at (input := input) (by rw [hpc]; exact hf) (by rw [hpc]; exact hroom)
  exact ⟨t, hs, by omega, hreg, hkeep, hdata⟩

private theorem step_storeData_pc {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {s : State L} {pcVal : Nat} {addr src : Fin L.registerCount}
    (hpc : s.pc = pcVal) (hf : code[pcVal]? = some (.storeData addr src))
    (hidx : (reg s addr).val < s.data.size) (hroom : pcVal + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = pcVal + 1 ∧
      (∀ r, reg t r = reg s r) ∧ t.data[(reg s addr).val]? = some (reg s src) ∧
      (∀ j, j ≠ (reg s addr).val → t.data[j]? = s.data[j]?) ∧ t.data.size = s.data.size := by
  have hst := ExitSummaryBuild.step_storeData_at (input := input) (by rw [hpc]; exact hf) hidx (by rw [hpc]; exact hroom)
  let t : State L := {
    regs := s.regs, data := s.data.set (reg s addr).val (reg s src) hidx,
    pc := s.pc + 1, regs_size := s.regs_size, data_size := by simp [s.data_size] }
  refine ⟨t, hst.1, by dsimp [t]; omega, fun _ => rfl, ?_, ?_, by dsimp [t]; simp [s.data_size]⟩
  · dsimp [t]; rw [Array.getElem?_set]; simp
  · intro j hj; dsimp [t]; rw [Array.getElem?_set]; simp [Ne.symm hj]

private theorem step_branchLt_pc {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {s : State L} {pcVal : Nat} {lhs rhs : Fin L.registerCount} {yes no : Nat}
    (hpc : s.pc = pcVal) (hf : code[pcVal]? = some (.branchLt lhs rhs yes no))
    (hroom : (if (reg s lhs).val < (reg s rhs).val then yes else no) < code.size) :
    ∃ t, step code input s = some (.next t) ∧
      t.pc = (if (reg s lhs).val < (reg s rhs).val then yes else no) ∧
      (∀ r, reg t r = reg s r) ∧ t.data = s.data := by
  by_cases h : (reg s lhs).val < (reg s rhs).val
  · have hlt : ltb (reg s lhs) (reg s rhs) = true := (ltb_eq_true _ _).mpr h
    have hs := step_branchLt_at (input := input) (by rw [hpc]; exact hf) (by
      change (if ltb (readReg s lhs) (readReg s rhs) = true then yes else no) < code.size
      change ltb (reg s lhs) (reg s rhs) = true at hlt
      rw [show readReg s lhs = reg s lhs from rfl, show readReg s rhs = reg s rhs from rfl, hlt]
      simp only [↓reduceIte]; simpa [h] using hroom)
    change step code input s = some (.next { s with pc := if ltb (reg s lhs) (reg s rhs) = true then yes else no }) at hs
    rw [hlt] at hs; simp only [↓reduceIte] at hs
    exact ⟨_, hs, by simp [h], fun _ => rfl, rfl⟩
  · have hlt : ltb (reg s lhs) (reg s rhs) = false := by
      cases hb : ltb (reg s lhs) (reg s rhs)
      · rfl
      · exact absurd ((ltb_eq_true _ _).mp hb) h
    have hs := step_branchLt_at (input := input) (by rw [hpc]; exact hf) (by
      change (if ltb (readReg s lhs) (readReg s rhs) = true then yes else no) < code.size
      change ltb (reg s lhs) (reg s rhs) = false at hlt
      rw [show readReg s lhs = reg s lhs from rfl, show readReg s rhs = reg s rhs from rfl, hlt]
      simp only [Bool.false_eq_true, ↓reduceIte]; simpa [h] using hroom)
    change step code input s = some (.next { s with pc := if ltb (reg s lhs) (reg s rhs) = true then yes else no }) at hs
    rw [hlt] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
    exact ⟨_, hs, by simp [h], fun _ => rfl, rfl⟩

end Helpers

section GenericLoadAbs

private def loadAbs {bits : Nat} (tmp : Fin 17) :
    List (Fin 17 × Word bits) → List (Instr bits 17)
  | [] => []
  | (dst, addr) :: rest => .imm tmp addr :: .loadData dst tmp :: loadAbs tmp rest

private theorem loadAbs_length {bits : Nat} (tmp : Fin 17)
    (pairs : List (Fin 17 × Word bits)) :
    (loadAbs tmp pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons hd rest ih => simp [loadAbs, ih]; omega

private theorem run_loadAbs {bits outerIn outerCap : Nat}
    {oi : outerIn ≤ 2 ^ bits} {ow : outerCap ≤ 2 ^ bits}
    {code : Program (Layout.mk 17 outerIn outerCap oi ow)}
    (input : Input (Layout.mk 17 outerIn outerCap oi ow))
    (tmp : Fin 17) (pairs : List (Fin 17 × Word bits))
    (s : State (Layout.mk 17 outerIn outerCap oi ow)) (entry : Nat)
    (hpc : s.pc = entry)
    (hplaced : Placed code entry (loadAbs tmp pairs))
    (hroom : entry + 2 * pairs.length < code.size)
    (hnodup : (pairs.map Prod.fst).Nodup)
    (htmp : tmp ∉ pairs.map Prod.fst)
    (hvals : ∀ p ∈ pairs, ∃ w : Word bits, s.data[p.2.val]? = some w) :
    ∃ t, Steps code input (2 * pairs.length) s t ∧
      t.pc = entry + 2 * pairs.length ∧
      t.data = s.data ∧
      (∀ p ∈ pairs, s.data[p.2.val]? = some (reg t p.1)) ∧
      (∀ r, r ≠ tmp → r ∉ pairs.map Prod.fst → reg t r = reg s r) := by
  induction pairs generalizing s entry with
  | nil =>
    refine ⟨s, .zero _, by simpa using hpc, rfl, ?_, fun _ _ _ => rfl⟩
    intro p hp; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨dst, addr⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup htmp
    rcases hnodup with ⟨hdstRest, hrestNodup⟩
    rcases htmp with ⟨htmpDst, htmpRest⟩
    have hp0 := placed_cons_head hplaced
    have hf0 : code[s.pc]? = some (.imm tmp addr) := by rw [hpc]; exact hp0.1
    have hp1 := placed_cons_head hp0.2
    obtain ⟨s1, hs1, hpc1, hr1, hkeep1, hdata1⟩ :=
      ExitSummaryBuild.step_imm_at (input := input) hf0 (by rw [hpc]; simp at hroom; omega)
    have hf1 : code[s1.pc]? = some (.loadData dst tmp) := by
      rw [hpc1, hpc]; exact hp1.1
    obtain ⟨w, hw⟩ := hvals (dst, addr) (by simp)
    have hrAddr : s1.data[(reg s1 tmp).val]? = some w := by
      rw [hdata1, hr1]; exact hw
    obtain ⟨s2, hs2, hpc2, hr2, hkeep2, hdata2⟩ :=
      step_loadData_at (input := input) hf1 hrAddr (by rw [hpc1, hpc]; simp at hroom; omega)
    have hpc2' : s2.pc = entry + 2 := by omega
    have hvalsRest : ∀ p ∈ rest, ∃ w' : Word bits, s2.data[p.2.val]? = some w' := by
      intro p hp
      rw [hdata2, hdata1]
      exact hvals p (by simp [hp])
    obtain ⟨t, hrestSteps, htpc, htdata, htvals, htkeep⟩ :=
      ih s2 (entry + 2) hpc2' (by simpa [Nat.add_assoc] using hp1.2)
        (by simp at hroom; omega) hrestNodup htmpRest hvalsRest
    have htpc' : t.pc = entry + 2 * (rest.length + 1) := by
      have : rest.length + 1 = ((dst, addr) :: rest).length := rfl
      omega
    refine ⟨t, Steps.cons hs1 (Steps.cons hs2 hrestSteps), htpc', ?_, ?_, ?_⟩
    · rw [htdata, hdata2, hdata1]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpRest
      · have hdstKeep : reg t dst = reg s2 dst := htkeep dst (fun e => htmpDst e.symm) hdstRest
        rw [hdstKeep, hr2]
        exact hw
      · have hp2 := htvals p hpRest
        rwa [hdata2, hdata1] at hp2
    · intro r hrTmp hrMem
      rw [htkeep r hrTmp (fun h => hrMem (List.mem_cons_of_mem _ h)),
        hkeep2 r (fun h => hrMem (by simp [h])), hkeep1 r hrTmp]

end GenericLoadAbs

section SlotsAndPrelude

variable {bits outerCap : Nat}

/-- Fixed graph scratch descriptor block for launching a single large-owner iteration. -/
structure IterSlots (outerCap : Nat) where
  base : Nat
  fit : base + 13 ≤ outerCap

/-- Values stored in `IterSlots` before entering a large-owner iteration. -/
def IterSlotsAt (data : Array (Word bits)) (it : IterSlots outerCap)
    (workBase src head tail n m tableAddr dstAddr global owner dirBase forest exitCap : Nat) : Prop :=
  atCell data (it.base + 0) workBase ∧
  atCell data (it.base + 1) src ∧
  atCell data (it.base + 2) head ∧
  atCell data (it.base + 3) tail ∧
  atCell data (it.base + 4) n ∧
  atCell data (it.base + 5) m ∧
  atCell data (it.base + 6) tableAddr ∧
  atCell data (it.base + 7) dstAddr ∧
  atCell data (it.base + 8) global ∧
  atCell data (it.base + 9) owner ∧
  atCell data (it.base + 10) dirBase ∧
  atCell data (it.base + 11) forest ∧
  atCell data (it.base + 12) exitCap

private def stageRegPairs (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) :
    List (Fin 17 × Word bits) :=
  [ (⟨6, by decide⟩, ⟨it.base + 0, by have := it.fit; omega⟩),
    (⟨7, by decide⟩, ⟨it.base + 1, by have := it.fit; omega⟩),
    (⟨8, by decide⟩, ⟨it.base + 2, by have := it.fit; omega⟩),
    (⟨9, by decide⟩, ⟨it.base + 3, by have := it.fit; omega⟩),
    (⟨10, by decide⟩, ⟨it.base + 5, by have := it.fit; omega⟩),
    (⟨5, by decide⟩, ⟨it.base + 4, by have := it.fit; omega⟩),
    (⟨0, by decide⟩, ⟨it.base + 6, by have := it.fit; omega⟩),
    (⟨2, by decide⟩, ⟨it.base + 7, by have := it.fit; omega⟩) ]

private theorem stageRegPairs_fst (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) :
    (stageRegPairs it word).map Prod.fst = stageRegList := rfl

def stagePrelude (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) : List (Instr bits 17) :=
  loadAbs 1 (stageRegPairs it word)

theorem stagePrelude_length (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) :
    (stagePrelude it word).length = 16 := rfl

private def metaLoadPairs (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) :
    List (Fin 17 × Word bits) :=
  [ (⟨4, by decide⟩, ⟨it.base + 4, by have := it.fit; omega⟩),
    (⟨5, by decide⟩, ⟨it.base + 5, by have := it.fit; omega⟩),
    (⟨2, by decide⟩, ⟨it.base + 11, by have := it.fit; omega⟩),
    (⟨12, by decide⟩, ⟨it.base + 8, by have := it.fit; omega⟩),
    (⟨13, by decide⟩, ⟨it.base + 12, by have := it.fit; omega⟩) ]

private theorem metaLoadPairs_fst (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) :
    (metaLoadPairs it word).map Prod.fst = metaRegList := rfl

private def callerLoadPairs (it : IterSlots outerCap) (saved : LookupResumeRow outerCap)
    (word : outerCap < 2 ^ bits) : List (Fin 17 × Word bits) :=
  [ (⟨0, by decide⟩, ⟨saved.base + 0, by have := saved.fits; omega⟩),
    (⟨1, by decide⟩, ⟨saved.base + 1, by have := saved.fits; omega⟩),
    (⟨9, by decide⟩, ⟨it.base + 9, by have := it.fit; omega⟩),
    (⟨10, by decide⟩, ⟨it.base + 10, by have := it.fit; omega⟩),
    (⟨13, by decide⟩, ⟨saved.base + 5, by have := saved.fits; omega⟩) ]

private theorem callerLoadPairs_fst (it : IterSlots outerCap) (saved : LookupResumeRow outerCap)
    (word : outerCap < 2 ^ bits) :
    (callerLoadPairs it saved word).map Prod.fst = callerRegList := rfl

private def metaInitBlock (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) :
    List (Instr bits 17) :=
  [ .imm 1 ⟨it.base + 7, by have := it.fit; omega⟩,
    .loadData 1 1,
    .loadData 3 1 ] ++
  loadAbs 1 (metaLoadPairs it word)

private def metaWordsBlock {bits : Nat} (wide : 16 < 2 ^ bits) : List (Instr bits 17) :=
  [ .add 1 3 3, .add 1 1 3, .add 1 1 4, .add 1 1 4, .add 1 1 4,
    .add 1 1 16, .add 1 1 16, .imm 3 ⟨3, by omega⟩, .add 1 1 3 ]

private def metaCtrlBlock {bits outerCap : Nat} (ctrl : Control outerCap) (word : outerCap < 2 ^ bits) :
    List (Instr bits 17) :=
  [ .imm 3 ⟨ctrl.base + 0, by have := ctrl.fits; omega⟩, .storeData 3 2,
    .imm 3 ⟨ctrl.base + 1, by have := ctrl.fits; omega⟩, .storeData 3 1,
    .imm 3 ⟨ctrl.base + 2, by have := ctrl.fits; omega⟩, .storeData 3 12 ]

private def metaWordsCtrlBlock (ctrl : Control outerCap)
    (word : outerCap < 2 ^ bits) (wide : 16 < 2 ^ bits) : List (Instr bits 17) :=
  metaWordsBlock wide ++ metaCtrlBlock ctrl word

private def metaOffsetBlock (stageCap : Word bits) (wide : 16 < 2 ^ bits) :
    List (Instr bits 17) :=
  [ .add 2 2 1,
    .add 2 2 5,
    .add 2 2 5,
    .add 2 2 5,
    .imm 3 ⟨16, by omega⟩,
    .add 2 2 3,
    .imm 3 stageCap,
    .add 2 2 3,
    .add 11 2 16 ]

private def metaBasesFloorBlock : List (Instr bits 17) :=
  [ .add 7 16 16,
    .add 7 7 7,
    .add 7 7 7,
    .add 7 7 7,
    .add 7 7 16,
    .add 7 7 16,
    .add 7 7 16,
    .add 8 2 7,
    .add 7 4 4,
    .add 7 7 4,
    .add 7 7 7,
    .add 7 8 7 ]

private def metaMaxCallerBlock (entry49 : Nat) (it : IterSlots outerCap)
    (saved : LookupResumeRow outerCap) (word : outerCap < 2 ^ bits) : List (Instr bits 17) :=
  [ .branchLt 12 16 (entry49 + 1) (entry49 + 2),
    .mov 12 16 ] ++
  loadAbs 3 (callerLoadPairs it saved word)

/-- Uniform runtime arithmetic & register-loading block computing `words`, `ControlsAt`,
`table`, `offset`, `maps`, `bases`, `floor`, `top`, and caller save inputs while keeping `r16 = N`. -/
def metaAndControlsBlock (entry : Nat) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide : 16 < 2 ^ bits) : List (Instr bits 17) :=
  metaInitBlock it word ++
    metaWordsCtrlBlock ctrl word wide ++
    metaOffsetBlock stageCap wide ++
    metaBasesFloorBlock ++
    metaMaxCallerBlock (entry + 49) it saved word

theorem metaAndControlsBlock_length (entry : Nat) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide : 16 < 2 ^ bits) :
    (metaAndControlsBlock entry it ctrl saved stageCap word wide).length = 61 := by
  simp [metaAndControlsBlock, metaInitBlock, metaWordsCtrlBlock, metaWordsBlock, metaCtrlBlock,
    metaOffsetBlock, metaBasesFloorBlock, metaMaxCallerBlock, loadAbs_length, metaLoadPairs, callerLoadPairs]

end SlotsAndPrelude

section RunPreludes

variable {bits outerIn outerCap : Nat} {oi : outerIn ≤ 2 ^ bits} {ow : outerCap ≤ 2 ^ bits}
local notation "Graph" => (Layout.mk 17 outerIn outerCap oi ow)

private theorem run_stagePrelude (input : Input Graph) (s : State Graph) {loop : Program Graph}
    (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) {entry : Nat}
    {workBase src head tail n m tableAddr dstAddr global owner dirBase forest exitCap : Nat}
    (hits : IterSlotsAt s.data it workBase src head tail n m tableAddr dstAddr global owner dirBase forest exitCap)
    (hpc : s.pc = entry) (hplaced : Placed loop entry (stagePrelude it word))
    (hroom : entry + 16 < loop.size) :
    ∃ t, Steps loop input 16 s t ∧ t.pc = entry + 16 ∧ t.data = s.data ∧
      (reg t 6).val = workBase ∧ (reg t 7).val = src ∧ (reg t 8).val = head ∧
      (reg t 9).val = tail ∧ (reg t 10).val = m ∧ (reg t 5).val = n ∧
      (reg t 0).val = tableAddr ∧ (reg t 2).val = dstAddr ∧
      reg t 15 = reg s 15 := by
  rcases hits with ⟨hw, hsrc, hhead, htail, hn, hm, htbl, hdst, _⟩
  have hvals : ∀ p ∈ stageRegPairs it word, ∃ w : Word bits, s.data[p.2.val]? = some w := by
    intro p hp
    simp only [stageRegPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Option.map_eq_some_iff.mp hw |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hsrc |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hhead |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp htail |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hm |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hn |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp htbl |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hdst |>.imp fun _ h => h.1
  have hnodup : ((stageRegPairs it word).map Prod.fst).Nodup := by
    rw [stageRegPairs_fst]; exact stageRegList_nodup
  have htmp : (1 : Fin 17) ∉ (stageRegPairs it word).map Prod.fst := by
    rw [stageRegPairs_fst]; exact stageRegList_ne1
  obtain ⟨t, hsteps, htpc, htdata, htvals, htkeep⟩ :=
    run_loadAbs input 1 (stageRegPairs it word) s entry hpc hplaced hroom hnodup htmp hvals
  have getVal (dst : Fin 17) (addr : Word bits) (hmem : (dst, addr) ∈ stageRegPairs it word)
      (k : Nat) (hk : atCell s.data addr.val k) : (reg t dst).val = k := by
    have hread := htvals (dst, addr) hmem
    unfold atCell at hk
    rw [hread] at hk
    exact Option.some.inj hk
  refine ⟨t, hsteps, htpc, htdata, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact getVal 6 ⟨it.base + 0, by have := it.fit; omega⟩ (by simp [stageRegPairs]) workBase hw
  · exact getVal 7 ⟨it.base + 1, by have := it.fit; omega⟩ (by simp [stageRegPairs]) src hsrc
  · exact getVal 8 ⟨it.base + 2, by have := it.fit; omega⟩ (by simp [stageRegPairs]) head hhead
  · exact getVal 9 ⟨it.base + 3, by have := it.fit; omega⟩ (by simp [stageRegPairs]) tail htail
  · exact getVal 10 ⟨it.base + 5, by have := it.fit; omega⟩ (by simp [stageRegPairs]) m hm
  · exact getVal 5 ⟨it.base + 4, by have := it.fit; omega⟩ (by simp [stageRegPairs]) n hn
  · exact getVal 0 ⟨it.base + 6, by have := it.fit; omega⟩ (by simp [stageRegPairs]) tableAddr htbl
  · exact getVal 2 ⟨it.base + 7, by have := it.fit; omega⟩ (by simp [stageRegPairs]) dstAddr hdst
  · exact htkeep 15 (fin17_ne (by decide : (15 : Nat) ≠ 1)) (by rw [stageRegPairs_fst]; decide)

private theorem run_metaInit (input : Input Graph) (s : State Graph) {loop : Program Graph}
    (it : IterSlots outerCap) (word : outerCap < 2 ^ bits) {entry : Nat}
    {workBase src head tail n m tableAddr dstAddr global owner dirBase forest exitCap N D : Nat}
    (hits : IterSlotsAt s.data it workBase src head tail n m tableAddr dstAddr global owner dirBase forest exitCap)
    (hD : atCell s.data dstAddr D) (hN : (reg s 16).val = N)
    (hpc : s.pc = entry) (hplaced : Placed loop entry (metaInitBlock it word))
    (hroom : entry + 13 < loop.size) :
    ∃ t, Steps loop input 13 s t ∧ t.pc = entry + 13 ∧ t.data = s.data ∧
      (reg t 3).val = D ∧ (reg t 4).val = n ∧ (reg t 5).val = m ∧
      (reg t 2).val = forest ∧ (reg t 12).val = global ∧
      (reg t 13).val = exitCap ∧ (reg t 16).val = N := by
  rcases hits with ⟨_, _, _, _, hn, hm, _, hdst, hgl, _, _, hfor, hexc⟩
  have hsp : metaInitBlock it word =
      [ .imm 1 ⟨it.base + 7, by have := it.fit; omega⟩, .loadData 1 1, .loadData 3 1 ] ++
      loadAbs 1 (metaLoadPairs it word) := rfl
  rw [hsp] at hplaced
  obtain ⟨pPre, pLoad⟩ := placed_split hplaced
  have c0 := placed_cons_head pPre
  have c1 := placed_cons_head c0.2
  have c2 := placed_cons_head c1.2
  obtain ⟨s1, hs1, hpc1, hr1, hkeep1, hdata1⟩ := step_imm_pc hpc c0.1 (by omega)
  obtain ⟨wdst, hwdst, hdstVal⟩ := Option.map_eq_some_iff.mp hdst
  obtain ⟨s2, hs2, hpc2, hr2, hkeep2, hdata2⟩ :=
    step_loadData_at (input := input) (by rw [hpc1]; exact c1.1) (by rw [hdata1, hr1]; exact hwdst) (by rw [hpc1]; omega)
  have hpc2' : s2.pc = entry + 2 := by omega
  obtain ⟨wD, hwD, hDVal⟩ := Option.map_eq_some_iff.mp hD
  obtain ⟨s3, hs3, hpc3, hr3, hkeep3, hdata3⟩ :=
    step_loadData_at (input := input) (by rw [hpc2']; exact c2.1) (by rw [hdata2, hdata1, hr2, hdstVal]; exact hwD) (by rw [hpc2']; omega)
  have hpc3' : s3.pc = entry + 3 := by omega
  have hdata3_eq : s3.data = s.data := by rw [hdata3, hdata2, hdata1]
  have hmvals : ∀ p ∈ metaLoadPairs it word, ∃ w : Word bits, s3.data[p.2.val]? = some w := by
    intro p hp; rw [hdata3_eq]
    simp only [metaLoadPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Option.map_eq_some_iff.mp hn |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hm |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hfor |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hgl |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hexc |>.imp fun _ h => h.1
  obtain ⟨t, hload, htpc, htdata, htget, htkeep⟩ :=
    run_loadAbs input 1 (metaLoadPairs it word) s3 (entry + 3) hpc3' pLoad
      (by simp [metaLoadPairs]; omega)
      (by rw [metaLoadPairs_fst]; exact metaRegList_nodup)
      (by rw [metaLoadPairs_fst]; exact metaRegList_ne1) hmvals
  have getM (dst : Fin 17) (addr : Word bits) (hm : (dst, addr) ∈ metaLoadPairs it word)
      (k : Nat) (hk : atCell s.data addr.val k) : (reg t dst).val = k := by
    have hr := htget (dst, addr) hm
    rw [hdata3_eq] at hr
    unfold atCell at hk; rw [hr] at hk; exact Option.some.inj hk
  have h3Steps : Steps loop input 3 s s3 := .cons hs1 (.cons hs2 (.cons hs3 (.zero _)))
  refine ⟨t, by simpa [metaLoadPairs] using h3Steps.append hload, by simp [metaLoadPairs] at htpc; omega,
    htdata.trans hdata3_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htkeep 3 (fin17_ne (by decide : (3 : Nat) ≠ 1)) (by rw [metaLoadPairs_fst]; decide), hr3, hDVal]
  · exact getM 4 ⟨it.base + 4, by have := it.fit; omega⟩ (by simp [metaLoadPairs]) n hn
  · exact getM 5 ⟨it.base + 5, by have := it.fit; omega⟩ (by simp [metaLoadPairs]) m hm
  · exact getM 2 ⟨it.base + 11, by have := it.fit; omega⟩ (by simp [metaLoadPairs]) forest hfor
  · exact getM 12 ⟨it.base + 8, by have := it.fit; omega⟩ (by simp [metaLoadPairs]) global hgl
  · exact getM 13 ⟨it.base + 12, by have := it.fit; omega⟩ (by simp [metaLoadPairs]) exitCap hexc
  · rw [htkeep 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)) (by rw [metaLoadPairs_fst]; decide),
      hkeep3 16 (fin17_ne (by decide : (16 : Nat) ≠ 3)),
      hkeep2 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)),
      hkeep1 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)), hN]

private theorem run_metaWords9 (input : Input Graph) (s : State Graph) {loop : Program Graph}
    (wide : 16 < 2 ^ bits) {entry D n N : Nat}
    (hr3 : (reg s 3).val = D) (hr4 : (reg s 4).val = n) (hr16 : (reg s 16).val = N)
    (hwords : 3 * D + 3 * n + 2 * N + 3 < 2 ^ bits)
    (hpc : s.pc = entry) (hplaced : Placed loop entry (metaWordsBlock wide))
    (hroom : entry + 9 < loop.size) :
    ∃ t, Steps loop input 9 s t ∧ t.pc = entry + 9 ∧ t.data = s.data ∧
      (reg t 1).val = 3 * D + 3 * n + 2 * N + 3 ∧
      (∀ r : Fin 17, r ≠ 1 → r ≠ 3 → reg t r = reg s r) := by
  have h0 := placed_cons_head hplaced
  have h1 := placed_cons_head h0.2
  have h2 := placed_cons_head h1.2
  have h3 := placed_cons_head h2.2
  have h4 := placed_cons_head h3.2
  have h5 := placed_cons_head h4.2
  have h6 := placed_cons_head h5.2
  have h7 := placed_cons_head h6.2
  have h8 := placed_cons_head h7.2
  obtain ⟨s1, hs1, hpc1, hr_1, hk1, hd1⟩ := step_add_pc hpc h0.1 (by omega)
  obtain ⟨s2, hs2, hpc2, hr_2, hk2, hd2⟩ := step_add_pc hpc1 h1.1 (by omega)
  obtain ⟨s3, hs3, hpc3, hr_3, hk3, hd3⟩ := step_add_pc hpc2 h2.1 (by omega)
  obtain ⟨s4, hs4, hpc4, hr_4, hk4, hd4⟩ := step_add_pc hpc3 h3.1 (by omega)
  obtain ⟨s5, hs5, hpc5, hr_5, hk5, hd5⟩ := step_add_pc hpc4 h4.1 (by omega)
  obtain ⟨s6, hs6, hpc6, hr_6, hk6, hd6⟩ := step_add_pc hpc5 h5.1 (by omega)
  obtain ⟨s7, hs7, hpc7, hr_7, hk7, hd7⟩ := step_add_pc hpc6 h6.1 (by omega)
  obtain ⟨s8, hs8, hpc8, hr_8, hk8, hd8⟩ := step_imm_pc hpc7 h7.1 (by omega)
  obtain ⟨s9, hs9, hpc9, hr_9, hk9, hd9⟩ := step_add_pc hpc8 h8.1 (by omega)
  have hk9_ne {r : Fin 17} (hr1 : r ≠ 1) (hr3' : r ≠ 3) : reg s9 r = reg s r := by
    rw [hk9 r hr1, hk8 r hr3', hk7 r hr1, hk6 r hr1, hk5 r hr1, hk4 r hr1, hk3 r hr1, hk2 r hr1, hk1 r hr1]
  have hv9 : (reg s9 1).val = 3 * D + 3 * n + 2 * N + 3 := by
    have k1_3 : (reg s1 3).val = D := by rw [hk1 3 (fin17_ne (by decide : (3 : Nat) ≠ 1)), hr3]
    have k2_4 : (reg s2 4).val = n := by rw [hk2 4 (fin17_ne (by decide : (4 : Nat) ≠ 1)), hk1 4 (fin17_ne (by decide : (4 : Nat) ≠ 1)), hr4]
    have k3_4 : (reg s3 4).val = n := by rw [hk3 4 (fin17_ne (by decide : (4 : Nat) ≠ 1)), k2_4]
    have k4_4 : (reg s4 4).val = n := by rw [hk4 4 (fin17_ne (by decide : (4 : Nat) ≠ 1)), k3_4]
    have k5_16 : (reg s5 16).val = N := by
      rw [hk5 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)), hk4 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)),
        hk3 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)), hk2 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)),
        hk1 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)), hr16]
    have k6_16 : (reg s6 16).val = N := by rw [hk6 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)), k5_16]
    have v1 : (reg s1 1).val = 2 * D := by rw [reg_add_val hr_1 (by rw [hr3]; omega), hr3]; omega
    have v2 : (reg s2 1).val = 3 * D := by rw [reg_add_val hr_2 (by rw [v1, k1_3]; omega), v1, k1_3]; omega
    have v3 : (reg s3 1).val = 3 * D + n := by rw [reg_add_val hr_3 (by rw [v2, k2_4]; omega), v2, k2_4]
    have v4 : (reg s4 1).val = 3 * D + 2 * n := by rw [reg_add_val hr_4 (by rw [v3, k3_4]; omega), v3, k3_4]; omega
    have v5 : (reg s5 1).val = 3 * D + 3 * n := by rw [reg_add_val hr_5 (by rw [v4, k4_4]; omega), v4, k4_4]; omega
    have v6 : (reg s6 1).val = 3 * D + 3 * n + N := by rw [reg_add_val hr_6 (by rw [v5, k5_16]; omega), v5, k5_16]
    have v7 : (reg s7 1).val = 3 * D + 3 * n + 2 * N := by rw [reg_add_val hr_7 (by rw [v6, k6_16]; omega), v6, k6_16]; omega
    have v8_1 : (reg s8 1).val = 3 * D + 3 * n + 2 * N := by rw [hk8 1 (fin17_ne (by decide : (1 : Nat) ≠ 3)), v7]
    have v8_3 : (reg s8 3).val = 3 := by rw [hr_8]
    rw [reg_add_val hr_9 (by rw [v8_1, v8_3]; omega), v8_1, v8_3]
  refine ⟨s9, .cons hs1 (.cons hs2 (.cons hs3 (.cons hs4 (.cons hs5 (.cons hs6 (.cons hs7 (.cons hs8 (.cons hs9 (.zero _))))))))),
    hpc9, by rw [hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1], hv9, fun r a b => hk9_ne a b⟩

private theorem run_metaCtrl6 (input : Input Graph) (s : State Graph) {loop : Program Graph}
    (ctrl : Control outerCap) (word : outerCap < 2 ^ bits) {entry forest words global : Nat}
    (hr2 : (reg s 2).val = forest) (hr1 : (reg s 1).val = words) (hr12 : (reg s 12).val = global)
    (hpc : s.pc = entry) (hplaced : Placed loop entry (metaCtrlBlock ctrl word))
    (hroom : entry + 6 < loop.size) :
    ∃ t, Steps loop input 6 s t ∧ t.pc = entry + 6 ∧
      ControlsAt t.data ctrl forest words global ∧
      (∀ j, j < ctrl.base ∨ ctrl.base + 3 ≤ j → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 17, r ≠ 3 → reg t r = reg s r) := by
  have h0 := placed_cons_head hplaced
  have h1 := placed_cons_head h0.2
  have h2 := placed_cons_head h1.2
  have h3 := placed_cons_head h2.2
  have h4 := placed_cons_head h3.2
  have h5 := placed_cons_head h4.2
  obtain ⟨s1, hs1, hpc1, hr_1, hk1, hd1⟩ := step_imm_pc hpc h0.1 (by omega)
  have hidx1 : (reg s1 3).val < s1.data.size := by
    have hsz : s1.data.size = outerCap := s1.data_size
    rw [hr_1, hsz]; change ctrl.base + 0 < outerCap; have := ctrl.fits; omega
  obtain ⟨s2, hs2, hpc2, hk2_all, hset2, hframe2, _⟩ := step_storeData_pc hpc1 h1.1 hidx1 (by omega)
  obtain ⟨s3, hs3, hpc3, hr_3, hk3, hd3⟩ := step_imm_pc hpc2 h2.1 (by omega)
  have hidx3 : (reg s3 3).val < s3.data.size := by
    have hsz : s3.data.size = outerCap := s3.data_size
    rw [hr_3, hsz]; change ctrl.base + 1 < outerCap; have := ctrl.fits; omega
  obtain ⟨s4, hs4, hpc4, hk4_all, hset4, hframe4, _⟩ := step_storeData_pc hpc3 h3.1 hidx3 (by omega)
  obtain ⟨s5, hs5, hpc5, hr_5, hk5, hd5⟩ := step_imm_pc hpc4 h4.1 (by omega)
  have hidx5 : (reg s5 3).val < s5.data.size := by
    have hsz : s5.data.size = outerCap := s5.data_size
    rw [hr_5, hsz]; change ctrl.base + 2 < outerCap; have := ctrl.fits; omega
  obtain ⟨t, hs6, hpct, hk6_all, hset6, hframe6, _⟩ := step_storeData_pc hpc5 h5.1 hidx5 (by omega)
  have ha0 : (reg s1 3).val = ctrl.base := by rw [hr_1]; change ctrl.base + 0 = ctrl.base; omega
  have ha1 : (reg s3 3).val = ctrl.base + 1 := by rw [hr_3]
  have ha2 : (reg s5 3).val = ctrl.base + 2 := by rw [hr_5]
  refine ⟨t, .cons hs1 (.cons hs2 (.cons hs3 (.cons hs4 (.cons hs5 (.cons hs6 (.zero _)))))), hpct, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold atCell
    rw [hframe6 _ (by rw [ha2]; omega), hd5, hframe4 _ (by rw [ha1]; omega), hd3, ← ha0, hset2, Option.map_some]
    exact congrArg some (by rw [hk1 2 (fin17_ne (by decide : (2 : Nat) ≠ 3)), hr2])
  · unfold atCell
    rw [hframe6 _ (by rw [ha2]; omega), hd5, ← ha1, hset4, Option.map_some]
    exact congrArg some (by rw [hk3 1 (fin17_ne (by decide : (1 : Nat) ≠ 3)), hk2_all 1, hk1 1 (fin17_ne (by decide : (1 : Nat) ≠ 3)), hr1])
  · unfold atCell
    rw [← ha2, hset6, Option.map_some]
    exact congrArg some (by
      rw [hk5 12 (fin17_ne (by decide : (12 : Nat) ≠ 3)), hk4_all 12,
        hk3 12 (fin17_ne (by decide : (12 : Nat) ≠ 3)), hk2_all 12,
        hk1 12 (fin17_ne (by decide : (12 : Nat) ≠ 3)), hr12])
  · intro j hj
    rw [hframe6 j (by rw [ha2]; omega), hd5, hframe4 j (by rw [ha1]; omega), hd3, hframe2 j (by rw [ha0]; omega), hd1]
  · intro r hr; rw [hk6_all r, hk5 r hr, hk4_all r, hk3 r hr, hk2_all r, hk1 r hr]

private theorem run_metaWordsCtrl (input : Input Graph) (s : State Graph) {loop : Program Graph}
    (ctrl : Control outerCap) (word : outerCap < 2 ^ bits) (wide : 16 < 2 ^ bits) {entry : Nat}
    {D n m forest global exitCap N : Nat}
    (hr3 : (reg s 3).val = D) (hr4 : (reg s 4).val = n) (hr5 : (reg s 5).val = m)
    (hr2 : (reg s 2).val = forest) (hr12 : (reg s 12).val = global)
    (hr13 : (reg s 13).val = exitCap) (hr16 : (reg s 16).val = N)
    (hwords : 3 * D + 3 * n + 2 * N + 3 < 2 ^ bits)
    (hpc : s.pc = entry) (hplaced : Placed loop entry (metaWordsCtrlBlock ctrl word wide))
    (hroom : entry + 15 < loop.size) :
    let words := 3 * D + 3 * n + 2 * N + 3
    ∃ t, Steps loop input 15 s t ∧ t.pc = entry + 15 ∧
      ControlsAt t.data ctrl forest words global ∧
      (∀ j, j < ctrl.base ∨ ctrl.base + 3 ≤ j → t.data[j]? = s.data[j]?) ∧
      (reg t 1).val = words ∧ (reg t 2).val = forest ∧ (reg t 4).val = n ∧
      (reg t 5).val = m ∧ (reg t 12).val = global ∧ (reg t 13).val = exitCap ∧ (reg t 16).val = N := by
  intro words
  have hsp : metaWordsCtrlBlock ctrl word wide = metaWordsBlock wide ++ metaCtrlBlock ctrl word := rfl
  rw [hsp] at hplaced
  obtain ⟨pW, pC⟩ := placed_split hplaced
  have hlenW : (metaWordsBlock wide).length = 9 := rfl
  rw [hlenW] at pC
  obtain ⟨s9, hs9, hpc9, hd9, hr9_1, hk9_ne⟩ := run_metaWords9 input s wide hr3 hr4 hr16 hwords hpc pW (by omega)
  have hr9_2 : (reg s9 2).val = forest := by rw [hk9_ne 2 (fin17_ne (by decide : (2 : Nat) ≠ 1)) (fin17_ne (by decide : (2 : Nat) ≠ 3)), hr2]
  have hr9_12 : (reg s9 12).val = global := by rw [hk9_ne 12 (fin17_ne (by decide : (12 : Nat) ≠ 1)) (fin17_ne (by decide : (12 : Nat) ≠ 3)), hr12]
  obtain ⟨t, hs6, hpct, hctrl, hframe, hk6_ne⟩ := run_metaCtrl6 input s9 ctrl word hr9_2 hr9_1 hr9_12 hpc9 pC (by omega)
  refine ⟨t, hs9.append hs6, by omega, hctrl, fun j hj => (hframe j hj).trans (by rw [hd9]),
    by rw [hk6_ne 1 (fin17_ne (by decide : (1 : Nat) ≠ 3)), hr9_1],
    by rw [hk6_ne 2 (fin17_ne (by decide : (2 : Nat) ≠ 3)), hr9_2],
    by rw [hk6_ne 4 (fin17_ne (by decide : (4 : Nat) ≠ 3)), hk9_ne 4 (fin17_ne (by decide : (4 : Nat) ≠ 1)) (fin17_ne (by decide : (4 : Nat) ≠ 3)), hr4],
    by rw [hk6_ne 5 (fin17_ne (by decide : (5 : Nat) ≠ 3)), hk9_ne 5 (fin17_ne (by decide : (5 : Nat) ≠ 1)) (fin17_ne (by decide : (5 : Nat) ≠ 3)), hr5],
    by rw [hk6_ne 12 (fin17_ne (by decide : (12 : Nat) ≠ 3)), hr9_12],
    by rw [hk6_ne 13 (fin17_ne (by decide : (13 : Nat) ≠ 3)), hk9_ne 13 (fin17_ne (by decide : (13 : Nat) ≠ 1)) (fin17_ne (by decide : (13 : Nat) ≠ 3)), hr13],
    by rw [hk6_ne 16 (fin17_ne (by decide : (16 : Nat) ≠ 3)), hk9_ne 16 (fin17_ne (by decide : (16 : Nat) ≠ 1)) (fin17_ne (by decide : (16 : Nat) ≠ 3)), hr16]⟩

private theorem run_metaOffset (input : Input Graph) (s : State Graph) {loop : Program Graph}
    (stageCap : Word bits) (wide : 16 < 2 ^ bits) {entry : Nat}
    {words n m forest global N : Nat}
    (hr1 : (reg s 1).val = words) (hr2 : (reg s 2).val = forest) (hr4 : (reg s 4).val = n)
    (hr5 : (reg s 5).val = m) (hr12 : (reg s 12).val = global) (hr16 : (reg s 16).val = N)
    (hoffset : forest + words + 3 * m + 16 + stageCap.val + N < 2 ^ bits)
    (hpc : s.pc = entry) (hplaced : Placed loop entry (metaOffsetBlock stageCap wide))
    (hroom : entry + 9 < loop.size) :
    let table := tableAt forest words m
    let offset := table + 16 + stageCap.val
    let maps := offset + N
    ∃ t, Steps loop input 9 s t ∧ t.pc = entry + 9 ∧ t.data = s.data ∧
      (reg t 2).val = offset ∧ (reg t 11).val = maps ∧
      (reg t 4).val = n ∧ (reg t 5).val = m ∧ (reg t 12).val = global ∧ (reg t 16).val = N := by
  intro table offset maps
  have h0 := placed_cons_head hplaced
  have h1 := placed_cons_head h0.2
  have h2 := placed_cons_head h1.2
  have h3 := placed_cons_head h2.2
  have h4 := placed_cons_head h3.2
  have h5 := placed_cons_head h4.2
  have h6 := placed_cons_head h5.2
  have h7 := placed_cons_head h6.2
  have h8 := placed_cons_head h7.2
  obtain ⟨s1, hs1, hpc1, hr_1, hk1, hd1⟩ := step_add_pc hpc h0.1 (by omega)
  obtain ⟨s2, hs2, hpc2, hr_2, hk2, hd2⟩ := step_add_pc hpc1 h1.1 (by omega)
  obtain ⟨s3, hs3, hpc3, hr_3, hk3, hd3⟩ := step_add_pc hpc2 h2.1 (by omega)
  obtain ⟨s4, hs4, hpc4, hr_4, hk4, hd4⟩ := step_add_pc hpc3 h3.1 (by omega)
  obtain ⟨s5, hs5, hpc5, hr_5, hk5, hd5⟩ := step_imm_pc hpc4 h4.1 (by omega)
  obtain ⟨s6, hs6, hpc6, hr_6, hk6, hd6⟩ := step_add_pc hpc5 h5.1 (by omega)
  obtain ⟨s7, hs7, hpc7, hr_7, hk7, hd7⟩ := step_imm_pc hpc6 h6.1 (by omega)
  obtain ⟨s8, hs8, hpc8, hr_8, hk8, hd8⟩ := step_add_pc hpc7 h7.1 (by omega)
  obtain ⟨t, hs9, hpc9, hr_9, hk9, hd9⟩ := step_add_pc hpc8 h8.1 (by omega)
  have hk8_ne {r : Fin 17} (hr2' : r ≠ 2) (hr3' : r ≠ 3) : reg s8 r = reg s r := by
    rw [hk8 r hr2', hk7 r hr3', hk6 r hr2', hk5 r hr3',
      hk4 r hr2', hk3 r hr2', hk2 r hr2', hk1 r hr2']
  have vs8_2 : (reg s8 2).val = offset := by
    have hm1 : (reg s1 5).val = m := by rw [hk1 5 (fin17_ne (by decide : (5 : Nat) ≠ 2)), hr5]
    have hm2 : (reg s2 5).val = m := by rw [hk2 5 (fin17_ne (by decide : (5 : Nat) ≠ 2)), hm1]
    have hm3 : (reg s3 5).val = m := by rw [hk3 5 (fin17_ne (by decide : (5 : Nat) ≠ 2)), hm2]
    have v1 : (reg s1 2).val = forest + words := by rw [reg_add_val hr_1 (by rw [hr2, hr1]; omega), hr2, hr1]
    have v2 : (reg s2 2).val = forest + words + m := by rw [reg_add_val hr_2 (by rw [v1, hm1]; omega), v1, hm1]
    have v3 : (reg s3 2).val = forest + words + 2 * m := by rw [reg_add_val hr_3 (by rw [v2, hm2]; omega), v2, hm2]; omega
    have v4 : (reg s4 2).val = table := by
      rw [reg_add_val hr_4 (by rw [v3, hm3]; omega), v3, hm3]; dsimp [table, tableAt]; omega
    have v5_2 : (reg s5 2).val = table := by rw [hk5 2 (fin17_ne (by decide : (2 : Nat) ≠ 3)), v4]
    have v5_3 : (reg s5 3).val = 16 := by rw [hr_5]
    have v6 : (reg s6 2).val = table + 16 := by
      rw [reg_add_val hr_6 (by rw [v5_2, v5_3]; dsimp [table, tableAt]; omega), v5_2, v5_3]
    have v7_2 : (reg s7 2).val = table + 16 := by rw [hk7 2 (fin17_ne (by decide : (2 : Nat) ≠ 3)), v6]
    have v7_3 : (reg s7 3).val = stageCap.val := by rw [hr_7]
    rw [reg_add_val hr_8 (by rw [v7_2, v7_3]; dsimp [table, tableAt]; omega), v7_2, v7_3]
  have vs8_16 : (reg s8 16).val = N := by
    rw [hk8_ne (fin17_ne (by decide : (16 : Nat) ≠ 2)) (fin17_ne (by decide : (16 : Nat) ≠ 3)), hr16]
  have hsteps : Steps loop input 9 s t :=
    .cons hs1 (.cons hs2 (.cons hs3 (.cons hs4 (.cons hs5 (.cons hs6 (.cons hs7 (.cons hs8 (.cons hs9 (.zero _)))))))))
  refine ⟨t, hsteps, hpc9, by rw [hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk9 2 (fin17_ne (by decide : (2 : Nat) ≠ 11)), vs8_2]
  · rw [reg_add_val hr_9 (by rw [vs8_2, vs8_16]; dsimp [offset, table, tableAt]; omega), vs8_2, vs8_16]
  · rw [hk9 4 (fin17_ne (by decide : (4 : Nat) ≠ 11)),
      hk8_ne (fin17_ne (by decide : (4 : Nat) ≠ 2)) (fin17_ne (by decide : (4 : Nat) ≠ 3)), hr4]
  · rw [hk9 5 (fin17_ne (by decide : (5 : Nat) ≠ 11)),
      hk8_ne (fin17_ne (by decide : (5 : Nat) ≠ 2)) (fin17_ne (by decide : (5 : Nat) ≠ 3)), hr5]
  · rw [hk9 12 (fin17_ne (by decide : (12 : Nat) ≠ 11)),
      hk8_ne (fin17_ne (by decide : (12 : Nat) ≠ 2)) (fin17_ne (by decide : (12 : Nat) ≠ 3)), hr12]
  · rw [hk9 16 (fin17_ne (by decide : (16 : Nat) ≠ 11)), vs8_16]

private theorem run_metaBasesFloor (input : Input Graph) (s : State Graph) {loop : Program Graph}
    {entry offset n m global N : Nat}
    (hr2 : (reg s 2).val = offset) (hr4 : (reg s 4).val = n) (hr5 : (reg s 5).val = m)
    (hr11 : (reg s 11).val = offset + N) (hr12 : (reg s 12).val = global) (hr16 : (reg s 16).val = N)
    (hfloor : offset + 19 * N + 6 * n < 2 ^ bits)
    (hpc : s.pc = entry) (hplaced : Placed loop entry metaBasesFloorBlock)
    (hroom : entry + 12 < loop.size) :
    let bases := offset + 19 * N
    let floor := bases + 6 * n
    ∃ t, Steps loop input 12 s t ∧ t.pc = entry + 12 ∧ t.data = s.data ∧
      (reg t 4).val = n ∧ (reg t 5).val = m ∧ (reg t 7).val = floor ∧
      (reg t 8).val = bases ∧ (reg t 11).val = offset + N ∧
      (reg t 12).val = global ∧ (reg t 16).val = N := by
  intro bases floor
  have h0 := placed_cons_head hplaced
  have h1 := placed_cons_head h0.2
  have h2 := placed_cons_head h1.2
  have h3 := placed_cons_head h2.2
  have h4 := placed_cons_head h3.2
  have h5 := placed_cons_head h4.2
  have h6 := placed_cons_head h5.2
  have h7 := placed_cons_head h6.2
  have h8 := placed_cons_head h7.2
  have h9 := placed_cons_head h8.2
  have h10 := placed_cons_head h9.2
  have h11 := placed_cons_head h10.2
  obtain ⟨s1, hs1, hpc1, hr_1, hk1, hd1⟩ := step_add_pc hpc h0.1 (by omega)
  obtain ⟨s2, hs2, hpc2, hr_2, hk2, hd2⟩ := step_add_pc hpc1 h1.1 (by omega)
  obtain ⟨s3, hs3, hpc3, hr_3, hk3, hd3⟩ := step_add_pc hpc2 h2.1 (by omega)
  obtain ⟨s4, hs4, hpc4, hr_4, hk4, hd4⟩ := step_add_pc hpc3 h3.1 (by omega)
  obtain ⟨s5, hs5, hpc5, hr_5, hk5, hd5⟩ := step_add_pc hpc4 h4.1 (by omega)
  obtain ⟨s6, hs6, hpc6, hr_6, hk6, hd6⟩ := step_add_pc hpc5 h5.1 (by omega)
  obtain ⟨s7, hs7, hpc7, hr_7, hk7, hd7⟩ := step_add_pc hpc6 h6.1 (by omega)
  obtain ⟨s8, hs8, hpc8, hr_8, hk8, hd8⟩ := step_add_pc hpc7 h7.1 (by omega)
  obtain ⟨s9, hs9, hpc9, hr_9, hk9, hd9⟩ := step_add_pc hpc8 h8.1 (by omega)
  obtain ⟨s10, hs10, hpc10, hr_10, hk10, hd10⟩ := step_add_pc hpc9 h9.1 (by omega)
  obtain ⟨s11, hs11, hpc11, hr_11, hk11, hd11⟩ := step_add_pc hpc10 h10.1 (by omega)
  obtain ⟨t, hs12, hpc12, hr_12, hk12, hd12⟩ := step_add_pc hpc11 h11.1 (by omega)
  have hk7_ne {r : Fin 17} (hr7' : r ≠ 7) : reg s7 r = reg s r := by
    rw [hk7 r hr7', hk6 r hr7', hk5 r hr7', hk4 r hr7', hk3 r hr7', hk2 r hr7', hk1 r hr7']
  have hk12_78 {r : Fin 17} (hr7' : r ≠ 7) (hr8' : r ≠ 8) : reg t r = reg s7 r := by
    rw [hk12 r hr7', hk11 r hr7', hk10 r hr7', hk9 r hr7', hk8 r hr8']
  have vs7_7 : (reg s7 7).val = 19 * N := by
    have k4_16 : (reg s4 16).val = N := by
      rw [hk4 16 (fin17_ne (by decide : (16 : Nat) ≠ 7)), hk3 16 (fin17_ne (by decide : (16 : Nat) ≠ 7)),
        hk2 16 (fin17_ne (by decide : (16 : Nat) ≠ 7)), hk1 16 (fin17_ne (by decide : (16 : Nat) ≠ 7)), hr16]
    have k5_16 : (reg s5 16).val = N := by rw [hk5 16 (fin17_ne (by decide : (16 : Nat) ≠ 7)), k4_16]
    have k6_16 : (reg s6 16).val = N := by rw [hk6 16 (fin17_ne (by decide : (16 : Nat) ≠ 7)), k5_16]
    have v1 : (reg s1 7).val = 2 * N := by rw [reg_add_val hr_1 (by rw [hr16]; omega), hr16]; omega
    have v2 : (reg s2 7).val = 4 * N := by rw [reg_add_val hr_2 (by rw [v1]; omega), v1]; omega
    have v3 : (reg s3 7).val = 8 * N := by rw [reg_add_val hr_3 (by rw [v2]; omega), v2]; omega
    have v4 : (reg s4 7).val = 16 * N := by rw [reg_add_val hr_4 (by rw [v3]; omega), v3]; omega
    have v5 : (reg s5 7).val = 17 * N := by rw [reg_add_val hr_5 (by rw [v4, k4_16]; omega), v4, k4_16]; omega
    have v6 : (reg s6 7).val = 18 * N := by rw [reg_add_val hr_6 (by rw [v5, k5_16]; omega), v5, k5_16]; omega
    rw [reg_add_val hr_7 (by rw [v6, k6_16]; omega), v6, k6_16]; omega
  have vs7_2 : (reg s7 2).val = offset := by rw [hk7_ne (fin17_ne (by decide : (2 : Nat) ≠ 7)), hr2]
  have vs8_8 : (reg s8 8).val = bases := by rw [reg_add_val hr_8 (by rw [vs7_2, vs7_7]; omega), vs7_2, vs7_7]
  have vs11_8 : (reg s11 8).val = bases := by
    rw [hk11 8 (fin17_ne (by decide : (8 : Nat) ≠ 7)), hk10 8 (fin17_ne (by decide : (8 : Nat) ≠ 7)),
      hk9 8 (fin17_ne (by decide : (8 : Nat) ≠ 7)), vs8_8]
  have vs8_4 : (reg s8 4).val = n := by
    rw [hk8 4 (fin17_ne (by decide : (4 : Nat) ≠ 8)), hk7_ne (fin17_ne (by decide : (4 : Nat) ≠ 7)), hr4]
  have vs9_4 : (reg s9 4).val = n := by rw [hk9 4 (fin17_ne (by decide : (4 : Nat) ≠ 7)), vs8_4]
  have vt_7 : (reg t 7).val = floor := by
    have v9 : (reg s9 7).val = 2 * n := by rw [reg_add_val hr_9 (by rw [vs8_4]; omega), vs8_4]; omega
    have v10 : (reg s10 7).val = 3 * n := by rw [reg_add_val hr_10 (by rw [v9, vs9_4]; omega), v9, vs9_4]; omega
    have v11 : (reg s11 7).val = 6 * n := by rw [reg_add_val hr_11 (by rw [v10]; omega), v10]; omega
    rw [reg_add_val hr_12 (by rw [vs11_8, v11]; exact hfloor), vs11_8, v11]
  have hsteps : Steps loop input 12 s t :=
    .cons hs1 (.cons hs2 (.cons hs3 (.cons hs4 (.cons hs5 (.cons hs6 (.cons hs7 (.cons hs8 (.cons hs9 (.cons hs10 (.cons hs11 (.cons hs12 (.zero _))))))))))))
  refine ⟨t, hsteps, hpc12, by rw [hd12, hd11, hd10, hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1],
    ?_, ?_, vt_7, ?_, ?_, ?_, ?_⟩
  · rw [hk12_78 (fin17_ne (by decide : (4 : Nat) ≠ 7)) (fin17_ne (by decide : (4 : Nat) ≠ 8)),
      hk7_ne (fin17_ne (by decide : (4 : Nat) ≠ 7)), hr4]
  · rw [hk12_78 (fin17_ne (by decide : (5 : Nat) ≠ 7)) (fin17_ne (by decide : (5 : Nat) ≠ 8)),
      hk7_ne (fin17_ne (by decide : (5 : Nat) ≠ 7)), hr5]
  · rw [hk12 8 (fin17_ne (by decide : (8 : Nat) ≠ 7)), vs11_8]
  · rw [hk12_78 (fin17_ne (by decide : (11 : Nat) ≠ 7)) (fin17_ne (by decide : (11 : Nat) ≠ 8)),
      hk7_ne (fin17_ne (by decide : (11 : Nat) ≠ 7)), hr11]
  · rw [hk12_78 (fin17_ne (by decide : (12 : Nat) ≠ 7)) (fin17_ne (by decide : (12 : Nat) ≠ 8)),
      hk7_ne (fin17_ne (by decide : (12 : Nat) ≠ 7)), hr12]
  · rw [hk12_78 (fin17_ne (by decide : (16 : Nat) ≠ 7)) (fin17_ne (by decide : (16 : Nat) ≠ 8)),
      hk7_ne (fin17_ne (by decide : (16 : Nat) ≠ 7)), hr16]

private theorem run_metaMaxCaller (input : Input Graph) (s : State Graph) {loop : Program Graph}
    (it : IterSlots outerCap) (saved : LookupResumeRow outerCap) (word : outerCap < 2 ^ bits)
    {entry50 n m floor bases maps global N cursor ownerCap owner dirBase inBase : Nat}
    (hsaved : SavedAt s.data saved cursor ownerCap inBase)
    (how : atCell s.data (it.base + 9) owner) (hdir : atCell s.data (it.base + 10) dirBase)
    (hr4 : (reg s 4).val = n) (hr5 : (reg s 5).val = m) (hr7 : (reg s 7).val = floor)
    (hr8 : (reg s 8).val = bases) (hr11 : (reg s 11).val = maps)
    (hr12 : (reg s 12).val = global) (hr16 : (reg s 16).val = N)
    (hpc : s.pc = entry50) (hplaced : Placed loop entry50 (metaMaxCallerBlock entry50 it saved word))
    (hroom : entry50 + 12 < loop.size) :
    ∃ t steps, steps ≤ 12 ∧ Steps loop input steps s t ∧ t.pc = entry50 + 12 ∧
      t.data = s.data ∧ (reg t 16).val = N ∧
      (reg t 4).val = n ∧ (reg t 5).val = m ∧ (reg t 7).val = floor ∧
      (reg t 8).val = bases ∧ (reg t 11).val = maps ∧ (reg t 12).val = max N global ∧
      (reg t 0).val = cursor ∧ (reg t 1).val = ownerCap ∧ (reg t 9).val = owner ∧
      (reg t 10).val = dirBase ∧ (reg t 13).val = inBase := by
  have hsp : metaMaxCallerBlock entry50 it saved word =
      [ .branchLt 12 16 (entry50 + 1) (entry50 + 2), .mov 12 16 ] ++
      loadAbs 3 (callerLoadPairs it saved word) := rfl
  rw [hsp] at hplaced
  obtain ⟨pBr, pCall⟩ := placed_split hplaced
  have b0 := placed_cons_head pBr
  have b1 := placed_cons_head b0.2
  have hmax : ∃ s2 kMax, kMax ≤ 2 ∧ Steps loop input kMax s s2 ∧ s2.pc = entry50 + 2 ∧
      s2.data = s.data ∧ (reg s2 12).val = max N global ∧ (∀ r, r ≠ 12 → reg s2 r = reg s r) := by
    obtain ⟨s1, hs1, hpc1, hkeep1, hdata1⟩ :=
      step_branchLt_pc hpc b0.1 (by split <;> omega)
    by_cases hlt : global < N
    · have hcmp : (reg s 12).val < (reg s 16).val := by rw [hr12, hr16]; exact hlt
      have hpc1' : s1.pc = entry50 + 1 := by simp [hpc1, hcmp]
      obtain ⟨s2, hs2, hpc2, hr2, hkeep2, hdata2⟩ :=
        ExitSummaryBuild.step_mov_at (input := input) (by rw [hpc1']; exact b1.1) (by rw [hpc1']; omega)
      refine ⟨s2, 2, by decide, .cons hs1 (.cons hs2 (.zero _)), by omega, hdata2.trans hdata1, ?_, ?_⟩
      · rw [hr2, hkeep1 16, hr16]; omega
      · intro r hr; rw [hkeep2 r hr, hkeep1 r]
    · have hcmp : ¬ (reg s 12).val < (reg s 16).val := by rw [hr12, hr16]; exact hlt
      have hpc1' : s1.pc = entry50 + 2 := by simp [hpc1, hcmp]
      refine ⟨s1, 1, by decide, .cons hs1 (.zero _), hpc1', hdata1, ?_, fun r _ => hkeep1 r⟩
      · rw [hkeep1 12, hr12]; omega
  rcases hmax with ⟨s2, kMax, hkMax, hmaxSteps, hpc2, hdata2, hr2_12, hkeep2⟩
  have hcvals : ∀ p ∈ callerLoadPairs it saved word, ∃ w : Word bits, s2.data[p.2.val]? = some w := by
    intro p hp; rw [hdata2]
    simp only [callerLoadPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Option.map_eq_some_iff.mp hsaved.1 |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hsaved.2 |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp how |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hdir |>.imp fun _ h => h.1
    · exact Option.map_eq_some_iff.mp hsaved.3 |>.imp fun _ h => h.1
  obtain ⟨t, hcallSteps, htpc, htdata, htvals, htkeep⟩ :=
    run_loadAbs input 3 (callerLoadPairs it saved word) s2 (entry50 + 2) hpc2 pCall
      (by simp [callerLoadPairs]; omega)
      (by rw [callerLoadPairs_fst]; exact callerRegList_nodup)
      (by rw [callerLoadPairs_fst]; exact callerRegList_ne3) hcvals
  have hcallVal (dst : Fin 17) (addr : Word bits) (hmem : (dst, addr) ∈ callerLoadPairs it saved word)
      (k : Nat) (hk : atCell s.data addr.val k) : (reg t dst).val = k := by
    have hr := htvals (dst, addr) hmem
    rw [hdata2] at hr
    unfold atCell at hk; rw [hr] at hk; exact Option.some.inj hk
  refine ⟨t, kMax + 10, by omega, by simpa [callerLoadPairs] using hmaxSteps.append hcallSteps,
    by simp [callerLoadPairs] at htpc; omega, htdata.trans hdata2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htkeep 16 (fin17_ne (by decide : (16 : Nat) ≠ 3)) (by rw [callerLoadPairs_fst]; decide),
      hkeep2 16 (fin17_ne (by decide : (16 : Nat) ≠ 12)), hr16]
  · rw [htkeep 4 (fin17_ne (by decide : (4 : Nat) ≠ 3)) (by rw [callerLoadPairs_fst]; decide),
      hkeep2 4 (fin17_ne (by decide : (4 : Nat) ≠ 12)), hr4]
  · rw [htkeep 5 (fin17_ne (by decide : (5 : Nat) ≠ 3)) (by rw [callerLoadPairs_fst]; decide),
      hkeep2 5 (fin17_ne (by decide : (5 : Nat) ≠ 12)), hr5]
  · rw [htkeep 7 (fin17_ne (by decide : (7 : Nat) ≠ 3)) (by rw [callerLoadPairs_fst]; decide),
      hkeep2 7 (fin17_ne (by decide : (7 : Nat) ≠ 12)), hr7]
  · rw [htkeep 8 (fin17_ne (by decide : (8 : Nat) ≠ 3)) (by rw [callerLoadPairs_fst]; decide),
      hkeep2 8 (fin17_ne (by decide : (8 : Nat) ≠ 12)), hr8]
  · rw [htkeep 11 (fin17_ne (by decide : (11 : Nat) ≠ 3)) (by rw [callerLoadPairs_fst]; decide),
      hkeep2 11 (fin17_ne (by decide : (11 : Nat) ≠ 12)), hr11]
  · rw [htkeep 12 (fin17_ne (by decide : (12 : Nat) ≠ 3)) (by rw [callerLoadPairs_fst]; decide), hr2_12]
  · exact hcallVal 0 ⟨saved.base + 0, by have := saved.fits; omega⟩ (by simp [callerLoadPairs]) cursor hsaved.1
  · exact hcallVal 1 ⟨saved.base + 1, by have := saved.fits; omega⟩ (by simp [callerLoadPairs]) ownerCap hsaved.2
  · exact hcallVal 9 ⟨it.base + 9, by have := it.fit; omega⟩ (by simp [callerLoadPairs]) owner how
  · exact hcallVal 10 ⟨it.base + 10, by have := it.fit; omega⟩ (by simp [callerLoadPairs]) dirBase hdir
  · exact hcallVal 13 ⟨saved.base + 5, by have := saved.fits; omega⟩ (by simp [callerLoadPairs]) inBase hsaved.3

private theorem run_metaAndControls (input : Input Graph) (s : State Graph) {loop : Program Graph}
    (it : IterSlots outerCap) (ctrl : Control outerCap) (saved : LookupResumeRow outerCap)
    (stageCap : Word bits) (word : outerCap < 2 ^ bits) (wide : 16 < 2 ^ bits) {entry : Nat}
    {workBase src head tail n m tableAddr dstAddr global owner dirBase forest exitCap : Nat}
    {N D cursor ownerCap inBase : Nat}
    (hits : IterSlotsAt s.data it workBase src head tail n m tableAddr dstAddr global owner dirBase forest exitCap)
    (hsaved : SavedAt s.data saved cursor ownerCap inBase)
    (hD : atCell s.data dstAddr D)
    (hN : (reg s 16).val = N)
    (hdisjCtrl : (ctrl.base + 3 ≤ it.base ∨ it.base + 13 ≤ ctrl.base) ∧
      (ctrl.base + 3 ≤ saved.base ∨ saved.base + 6 ≤ ctrl.base))
    (hfloor : forest + (3 * D + 3 * n + 2 * N + 3) + 3 * m + 16 + stageCap.val + 19 * N + 6 * n < 2 ^ bits)
    (hpc : s.pc = entry)
    (hplaced : Placed loop entry (metaAndControlsBlock entry it ctrl saved stageCap word wide))
    (hroom : entry + 61 < loop.size) :
    let words := 3 * D + 3 * n + 2 * N + 3
    let table := tableAt forest words m
    let offset := table + 16 + stageCap.val
    let maps := offset + N
    let bases := offset + 19 * N
    let floor := bases + 6 * n
    let top := max N global
    ∃ t steps, steps ≤ 61 ∧ Steps loop input steps s t ∧ t.pc = entry + 61 ∧
      ControlsAt t.data ctrl forest words global ∧
      (∀ j, j < ctrl.base ∨ ctrl.base + 3 ≤ j → t.data[j]? = s.data[j]?) ∧
      (reg t 16).val = N ∧
      (reg t 4).val = n ∧ (reg t 5).val = m ∧ (reg t 7).val = floor ∧
      (reg t 8).val = bases ∧ (reg t 11).val = maps ∧ (reg t 12).val = top ∧
      (reg t 0).val = cursor ∧ (reg t 1).val = ownerCap ∧ (reg t 9).val = owner ∧
      (reg t 10).val = dirBase ∧ (reg t 13).val = inBase := by
  intro words table offset maps bases floor top
  simp only [metaAndControlsBlock, List.append_assoc] at hplaced
  obtain ⟨p0, pRest1⟩ := placed_split hplaced
  obtain ⟨p1, pRest2⟩ := placed_split pRest1
  obtain ⟨p2, pRest3⟩ := placed_split pRest2
  obtain ⟨p3, p4⟩ := placed_split pRest3
  have hlen0 : (metaInitBlock it word).length = 13 := by simp [metaInitBlock, loadAbs_length, metaLoadPairs]
  have hlen1 : (metaWordsCtrlBlock ctrl word wide).length = 15 := rfl
  have hlen2 : (metaOffsetBlock stageCap wide).length = 9 := rfl
  have hlen3 : (metaBasesFloorBlock (bits := bits)).length = 12 := rfl
  rw [hlen0] at p1
  rw [hlen0, hlen1, Nat.add_assoc] at p2
  rw [hlen0, hlen1, hlen2, Nat.add_assoc, Nat.add_assoc] at p3
  rw [hlen0, hlen1, hlen2, hlen3, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc] at p4
  obtain ⟨s13, hs13, hpc13, hd13, hr13_3, hr13_4, hr13_5, hr13_2, hr13_12, hr13_13, hr13_16⟩ :=
    run_metaInit input s it word hits hD hN hpc p0 (by omega)
  obtain ⟨s28, hs28, hpc28, hctrl28, hframe28, hr28_1, hr28_2, hr28_4, hr28_5, hr28_12, hr28_13, hr28_16⟩ :=
    run_metaWordsCtrl input s13 ctrl word wide hr13_3 hr13_4 hr13_5 hr13_2 hr13_12 hr13_13 hr13_16
      (by omega) hpc13 p1 (by omega)
  obtain ⟨s37, hs37, hpc37, hd37, hr37_2, hr37_11, hr37_4, hr37_5, hr37_12, hr37_16⟩ :=
    run_metaOffset input s28 stageCap wide hr28_1 hr28_2 hr28_4 hr28_5 hr28_12 hr28_16
      (by omega) hpc28 p2 (by omega)
  obtain ⟨s49, hs49, hpc49, hd49, hr49_4, hr49_5, hr49_7, hr49_8, hr49_11, hr49_12, hr49_16⟩ :=
    run_metaBasesFloor input s37 hr37_2 hr37_4 hr37_5 hr37_11 hr37_12 hr37_16
      (by dsimp [tableAt, words]; omega) hpc37 (by simpa [Nat.add_assoc] using p3) (by omega)
  have hsaved49 : SavedAt s49.data saved cursor ownerCap inBase := by
    have hdisj (j : Nat) (hj : saved.base ≤ j ∧ j < saved.base + 6) : s49.data[j]? = s.data[j]? := by
      rw [hd49, hd37, hframe28 j (by rcases hdisjCtrl.2 with h | h <;> omega), hd13]
    refine ⟨?_, ?_, ?_⟩ <;> unfold atCell
    · rw [hdisj saved.base (by omega)]; exact hsaved.1
    · rw [hdisj (saved.base + 1) (by omega)]; exact hsaved.2
    · rw [hdisj (saved.base + 5) (by omega)]; exact hsaved.3
  have how49 : atCell s49.data (it.base + 9) owner := by
    have hdisj : s49.data[it.base + 9]? = s.data[it.base + 9]? := by
      rw [hd49, hd37, hframe28 (it.base + 9) (by rcases hdisjCtrl.1 with h | h <;> omega), hd13]
    unfold atCell at *; rw [hdisj]; exact hits.2.2.2.2.2.2.2.2.2.1
  have hdir49 : atCell s49.data (it.base + 10) dirBase := by
    have hdisj : s49.data[it.base + 10]? = s.data[it.base + 10]? := by
      rw [hd49, hd37, hframe28 (it.base + 10) (by rcases hdisjCtrl.1 with h | h <;> omega), hd13]
    unfold atCell at *; rw [hdisj]; exact hits.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨t, kMax, hkMax, hmaxSteps, htpc, hdt, hr_16, hr_4, hr_5, hr_7, hr_8, hr_11, hr_12, hr_0, hr_1, hr_9, hr_10, hr_13⟩ :=
    run_metaMaxCaller input s49 it saved word hsaved49 how49 hdir49
      hr49_4 hr49_5 hr49_7 hr49_8 hr49_11 hr49_12 hr49_16 (by omega)
      (by simpa [Nat.add_assoc] using p4) (by omega)
  refine ⟨t, 13 + 15 + 9 + 12 + kMax, by omega,
    ((((hs13.append hs28).append hs37).append hs49).append hmaxSteps), by omega, ?_, ?_,
    hr_16, hr_4, hr_5, ?_, ?_, ?_, hr_12, hr_0, hr_1, hr_9, hr_10, hr_13⟩
  · rw [hdt, hd49, hd37]; exact hctrl28
  · intro j hj; rw [hdt, hd49, hd37, hframe28 j hj, hd13]
  · simpa [floor, bases, offset, table, tableAt, words, Nat.add_assoc] using hr_7
  · simpa [bases, offset, table, tableAt, words, Nat.add_assoc] using hr_8
  · simpa [maps, offset, table, tableAt, words, Nat.add_assoc] using hr_11

end RunPreludes

section CompleteProgram

attribute [local irreducible] RamOwnerBuildRetain.program RamOwnerReturn.Installed
  RamOwnerExitROM.program RamOwnerLiveForest.countedProgram

variable {bits outerIn outerCap : Nat} {oi : outerIn ≤ 2 ^ bits} {ow : outerCap ≤ 2 ^ bits}
local notation "Graph" => (Layout.mk 17 outerIn outerCap oi ow)

private def stageCopyProg (wide : 3 < 2 ^ bits) : Program Graph :=
  RamOwnerPrefixSources.graphCode (RamOwnerSourceCopy.program (hi := oi) (hw := ow) wide).code

private def preCounted {inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (before : Program Graph) (pins : Pins bits) (wide30 : 30 ≤ 2 ^ bits) : Program Graph :=
  RamOwnerGraphROM.appendCountedForest (localIn := inputCap) (localCap := workCap)
    (localHi := hi) (localHw := hw) before pins.graphInput pins.graphWork wide30

private def preStage {inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (pins : Pins bits)
    (word : outerCap < 2 ^ bits) (wide30 : 30 ≤ 2 ^ bits) : Program Graph :=
  let c := preCounted (hi := hi) (hw := hw) before pins wide30
  let mid := c ++ (stagePrelude it word).toArray ++ #[.mov 11 15, .mov 16 15]
  let copyProg := stageCopyProg (bits := bits) (outerIn := outerIn) (outerCap := outerCap) (oi := oi) (ow := ow)
    (Nat.lt_of_lt_of_le (by decide : 3 < 30) wide30)
  mid ++ returningBlock copyProg mid.size (mid.size + copyProg.size)

private def preMetadata {inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (pins : Pins bits) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits) : Program Graph :=
  let s := preStage (hi := hi) (hw := hw) before it pins word (Nat.le_of_lt (Nat.lt_trans (by decide : 30 < 5969) wide5969))
  s ++ (metaAndControlsBlock (outerCap := outerCap) s.size it ctrl saved stageCap word (Nat.lt_trans (by decide : 16 < 5969) wide5969)).toArray ++
    #[.mov 6 16]

/-- Complete graph-arena ROM for one large-owner iteration, starting at `before.size`
with `countedProgram` and running through live staging, metadata/payload, owner exit,
and retained lookup build/directory write, followed by `after`. -/
def program {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (pins : Pins bits) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits)
    (after : Program Graph) : Program Graph :=
  let pre := preMetadata (hi := hi) (hw := hw) before it ctrl saved pins stageCap word wide5969
  RamOwnerGraphROM.program_with_entry (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
    pre row slots ctrl pins stageCap wide5969 after

/-- Exit PC of `program`, immediately after `resumeBlock`. -/
def programEnd {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (pins : Pins bits) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits)
    (after : Program Graph) : Nat :=
  (program (hi := hi) (hw := hw) (hn := hn) before it ctrl saved row slots pins stageCap word wide5969 after).size - after.size

/-- Instruction count up through `lookupReload` (`t9.pc`), excluding the lookup/retain worker. -/
def preLookupCut {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (pins : Pins bits) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits) : Nat :=
  let pre := preMetadata (hi := hi) (hw := hw) before it ctrl saved pins stageCap word wide5969
  let prepBody := RamOwnerPrefixSources.graphCode
    (RamOwnerExitEntry.program (hi := oi) (hw := ow) ctrl row slots pins stageCap
      (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code
  let exit := RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
    (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) (Nat.lt_trans (by decide : 5950 < 5969) wide5969)))
    pins.localInput pins.localWork
  pre.size + 33 + 26 + prepBody.size + 4 * exit.size + 13

private theorem preLookupCut_eq {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (pins : Pins bits) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits) :
    preLookupCut (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      before it ctrl saved row slots pins stageCap word wide5969 =
      (preMetadata (hi := hi) (hw := hw) before it ctrl saved pins stageCap word wide5969).size + 33 + 26 +
        (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow) ctrl row slots pins stageCap
          (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code).size +
        4 * (RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
          (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) (Nat.lt_trans (by decide : 5950 < 5969) wide5969)))
          pins.localInput pins.localWork).size + 13 := rfl

/-- Pre-retain ROM slice through `lookupReload` (`t9`), omitting `RamOwnerBuildRetain.program`,
followed by `after` (typically `#[.halt]` when wrapped by a 16-register VM runner). -/
def preProgram {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (pins : Pins bits) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits)
    (after : Program Graph) : Program Graph :=
  let pre := preMetadata (hi := hi) (hw := hw) before it ctrl saved pins stageCap word wide5969
  RamOwnerGraphROM.preRetain_with_entry (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
    pre row slots ctrl pins stageCap wide5969 after

theorem preProgram_size {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (row : LookupResumeRow outerCap)
    (slots : Slots bits outerCap) (pins : Pins bits) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits)
    (after : Program Graph) (last : 0 < after.size) :
    (preProgram (hi := hi) (hw := hw) (hn := hn) before it ctrl saved row slots pins stageCap word wide5969 after).size =
      preLookupCut (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
        before it ctrl saved row slots pins stageCap word wide5969 + after.size :=
  (RamOwnerGraphROM.preRetain_with_entry_correct (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
    (preMetadata (hi := hi) (hw := hw) before it ctrl saved pins stageCap word wide5969)
    row slots ctrl pins stageCap wide5969 after last).2.2.2.2.2.2

private theorem packedPayload_zero {w : RetainedProperLoss.WordColumns bits}
    (h : 0 < w.dictionary.size) :
    (packedPayload w)[0]? = w.dictionary[0]? := by
  unfold packedPayload RamForestProgram.Finish.packedPrefix
  simp [Array.getElem?_append, h]

private theorem preCounted_size {inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (before : Program Graph) (pins : Pins bits) (wide30 : 30 ≤ 2 ^ bits) :
    (preCounted (hi := hi) (hw := hw) before pins wide30).size =
      before.size + 4 * (RamOwnerLiveForest.countedProgram (hi := hi) (hw := hw) wide30).size :=
  RamOwnerGraphROM.appendOwnerBody_size (oi := oi) (ow := ow) before pins.graphInput pins.graphWork
    (RamOwnerLiveForest.countedProgram (hi := hi) (hw := hw) wide30)

private theorem preStage_size {inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (pins : Pins bits)
    (word : outerCap < 2 ^ bits) (wide30 : 30 ≤ 2 ^ bits) :
    (preStage (hi := hi) (hw := hw) before it pins word wide30).size =
      (preCounted (hi := hi) (hw := hw) before pins wide30).size + 18 +
        (stageCopyProg (bits := bits) (outerIn := outerIn) (outerCap := outerCap) (oi := oi) (ow := ow)
          (Nat.lt_of_lt_of_le (by decide : 3 < 30) wide30)).size := by
  simp only [preStage, Array.size_append, List.size_toArray, stagePrelude_length,
    returningBlock, Array.size_map, List.length_cons, List.length_nil]

private theorem preMetadata_size {inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (saved : LookupResumeRow outerCap) (pins : Pins bits) (stageCap : Word bits)
    (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits) :
    (preMetadata (hi := hi) (hw := hw) before it ctrl saved pins stageCap word wide5969).size =
      (preStage (hi := hi) (hw := hw) before it pins word
        (Nat.le_of_lt (Nat.lt_trans (by decide : 30 < 5969) wide5969))).size + 62 := by
  simp only [preMetadata, Array.size_append, List.size_toArray, metaAndControlsBlock_length,
    List.length_cons, List.length_nil]

private theorem graphROM_tail_eq {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    (pre : Program Graph) (row : LookupResumeRow outerCap) (slots : Slots bits outerCap)
    (ctrl : Control outerCap) (pins : Pins bits) (stageCap : Word bits)
    (wide5969 : 5969 < 2 ^ bits) (after : Program Graph) (last : 0 < after.size) :
    ∃ suf : Program Graph, 0 < suf.size ∧
      RamOwnerGraphROM.program_with_entry (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
        pre row slots ctrl pins stageCap wide5969 after = pre ++ suf := by
  obtain ⟨suf, heq, hpos⟩ := RamOwnerGraphROM.assemble_prefix (oi := oi) (ow := ow) pre _
    pins.graphInput pins.graphWork _ _ _ _ _ after last
  exact ⟨suf, hpos, heq⟩

attribute [local irreducible] RamOwnerGraphROM.program_with_entry RamOwnerGraphROM.preRetain_with_entry
  preProgram preLookupCut

private def iterSavedVals (cursor ownerCap payload owner dirBase inBase : Nat) (i : Fin 6) : Nat :=
  match i with
  | 0 => cursor
  | 1 => ownerCap
  | 2 => payload
  | 3 => owner
  | 4 => dirBase
  | 5 => inBase

private theorem placed_append_middle {bits : Nat} {L : Layout bits}
    (a : Program L) (xs : List (Instr bits L.registerCount)) (rest : Program L) :
    Placed ((a ++ xs.toArray) ++ rest) a.size xs := by
  have h1 : Placed (a ++ xs.toArray) a.size xs := by
    have hp := placed_append_right (pre := a) (placed_self xs)
    rwa [Nat.add_zero] at hp
  exact placed_append_left h1 (by simp [Array.size_append])

private theorem ranksBase_le_labelsBase (n m : Nat) : ranksBase n m ≤ labelsBase n m := by
  unfold labelsBase backSndBase backFstBase jumpBase dictBase candSndBBase candFstBBase
    candSndABase candFstABase predBufBase rowEndBase rowStartBase
  omega

private theorem reload_after_exit_disjoint (row : RamOwnerCallEntry.LookupResumeRow outerCap)
    {loop : Program Graph} (input : Input Graph) {start exit : State Graph}
    {work entry : Nat} (width : Word bits)
    (trace : Steps loop input work start exit) (atExit : exit.pc = entry)
    (frameRow : ∀ i : Fin 6, exit.data[row.base + i.val]? = start.data[row.base + i.val]?)
    (placed : Placed loop entry (RamOwnerCallEntry.lookupReload (ow := ow) row width))
    (room : entry + 13 < loop.size)
    (saved : Fin 6 → Nat)
    (stored : ∀ i, atCell start.data (row.base + i.val) (saved i))
    {args : Nat} {m : RamOwnerCallEntry.Metadata}
    (frameArgs : ∀ k < 11, exit.data[args + k]? = start.data[args + k]?)
    (metadata : RamOwnerCallEntry.MetadataAt start.data args m) :
    ∃ t, Steps loop input (work + 13) start t ∧ t.pc = entry + 13 ∧ t.data = exit.data ∧
      RamOwnerCallEntry.MetadataAt t.data args m ∧ reg t (liftReg 3) = width ∧
      ∀ i, (reg t (liftReg (lookupResumeReg i))).val = saved i := by
  have intact (i : Fin 6) : atCell exit.data (row.base + i.val) (saved i) :=
    Occurrence.RamPairTape.cell_eq (frameRow i) (stored i)
  obtain ⟨t, reloaded, pc, data, widthAt, registers⟩ :=
    RamOwnerCallEntry.run_lookupReload row input width placed atExit room saved intact
  have keep (k : Nat) (small : k < 11) {v : Nat} (old : atCell start.data (args + k) v) :
      atCell t.data (args + k) v := by
    apply Occurrence.RamPairTape.cell_eq _ old
    rw [data]
    exact frameArgs k small
  exact ⟨t, trace.append reloaded, pc, data, ⟨keep 1 (by decide) metadata.vertices,
    keep 3 (by decide) metadata.arcs, keep 4 (by decide) metadata.nodes,
    keep 5 (by decide) metadata.floor, keep 6 (by decide) metadata.bases,
    keep 7 (by decide) metadata.maps, keep 8 (by decide) metadata.top⟩, widthAt, registers⟩

private theorem complete_pre_stages {ownerIn ownerCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    (flat : (S.ramQuotient d).IsFlat) (acyclic : (S.ramQuotient d).IsAcyclic)
    (large : 3 ≤ (S.ramQuotient d).vertexCount)
    (width : 1 + 18 * (S.ramQuotient d).vertexCount < 2 ^ bits)
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap) (pins : Pins bits)
    (stageCap : Word bits) (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits)
    (code suf : Program Graph) (hsufPos : 0 < suf.size)
    (hcodePre : code = preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969 ++ suf)
    (hPayPl : Placed code (preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size
      (RamOwnerPayload.block wide5969))
    (hArgsPl : Placed code ((preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size + 33)
      (writeLookupArgs (ow := ow) row slots))
    (hRoom59 : (preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size + 59 < code.size)
    (graphInput : Input Graph) (s : State Graph)
    (rawInput : Input (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw))
    (raw : RamForestProgram.RawBuild.RawQuotientInput (RamQuotientSources.smallInput rawInput) (S.ramQuotient d))
    {src head tail dirBase cursor inBase : Nat}
    (hits : IterSlotsAt s.data it (cursor - ownerCap) src head tail
      (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount
      (cursor - ownerCap + (labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (S.ramQuotient d).vertexCount))
      (cursor - ownerCap + rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount)
      g.vertexCount d.val dirBase (rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount) 0)
    (hsaved : SavedAt s.data row cursor ownerCap inBase)
    (hdisjCtrl : (ctrl.base + 3 ≤ it.base ∨ it.base + 13 ≤ ctrl.base) ∧
      (ctrl.base + 3 ≤ row.base ∨ row.base + 6 ≤ ctrl.base))
    (hctrlSlots : ctrl.base + 3 ≤ slots.args ∨ slots.args + 11 ≤ ctrl.base)
    (hctrlBelow : ctrl.base + 3 ≤ cursor - ownerCap)
    (hrowBelow : row.base + 6 ≤ slots.args) (hslotsBelow : slots.args + 11 ≤ cursor - ownerCap)
    (hitBelow : it.base + 13 ≤ cursor - ownerCap)
    (hsrcBelow : src + (S.ramQuotient d).arcCount ≤ cursor - ownerCap ∧
      head + (S.ramQuotient d).arcCount ≤ cursor - ownerCap ∧
      tail + (S.ramQuotient d).arcCount ≤ cursor - ownerCap)
    (hinApart : inBase + ownerIn ≤ cursor - ownerCap ∨ cursor ≤ inBase)
    (hinDisjCtrl : ctrl.base + 3 ≤ inBase ∨ inBase + ownerIn ≤ ctrl.base)
    (hinDisjRow : row.base + 6 ≤ inBase ∨ inBase + ownerIn ≤ row.base)
    (hinDisjSlots : slots.args + 11 ≤ inBase ∨ inBase + ownerIn ≤ slots.args)
    (hrawCap : rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
      (1 + 18 * (S.ramQuotient d).vertexCount) + 3 * (S.ramQuotient d).arcCount ≤ ownerCap)
    (hcursorFits : cursor ≤ outerCap) (havailable : ownerCap ≤ cursor)
    (hcfg : SliceConfig (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw) Graph
      pins.graphInput pins.graphWork inBase (cursor - ownerCap) rawInput s.data)
    (_hpinBelow : pins.graphInput.val < cursor - ownerCap ∧ pins.graphWork.val < cursor - ownerCap)
    (harcsAt : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell s.data (src + k) a.srcLocal ∧ atCell s.data (head + k) a.headLocal ∧
      atCell s.data (tail + k) a.tailEntry)
    (hfloorFit : ∀ N D : Nat, N ≤ (S.ramQuotient d).vertexCount + 1 → 2 * D ≤ (S.ramQuotient d).arcCount →
      rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (3 * D + 3 * (S.ramQuotient d).vertexCount + 2 * N + 3) +
        3 * (S.ramQuotient d).arcCount + 16 + stageCap.val +
        19 * N + 6 * (S.ramQuotient d).vertexCount < 2 ^ bits)
    (hpayFit : ∀ N : Nat, N ≤ (S.ramQuotient d).vertexCount + 1 →
      payloadSize (S.ramQuotient d) N < 2 ^ bits)
    (hcapFit : ∀ N D : Nat, N ≤ (S.ramQuotient d).vertexCount + 1 → 2 * D ≤ (S.ramQuotient d).arcCount →
      rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (3 * D + 3 * (S.ramQuotient d).vertexCount + 2 * N + 3) +
        3 * (S.ramQuotient d).arcCount ≤ ownerCap)
    (hpc : s.pc = before.size) :
    let H := S.ramQuotient d
    let pre := preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969
    ∃ (t : State Graph) (work : Nat) (rank : ForestHead.Vertex H → Nat) (F : JumpForest)
      (origin : Array (Word bits)) (sweep : CompletedSweep H rank F origin)
      (m : RamOwnerCallEntry.Metadata),
      let w := packWordColumns sweep.reader width
      let N := sweep.reader.out.tables.next
      let D := ((w.dictionary[0]?).map Fin.val).getD 0
      let words := 3 * D + 3 * H.vertexCount + 2 * N + 3
      let forest := rawWorkCap H.vertexCount H.arcCount
      let table := tableAt forest words H.arcCount
      let offset := table + 16 + stageCap.val
      work ≤ 4 * (11654 * ((H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount) + 3) +
        16 + (6 * (w.wordCount + 3 * H.arcCount) + 137) + 61 + 1 + 59 ∧
      2 * D ≤ H.arcCount ∧ N ≤ H.vertexCount + 1 ∧
      Steps code graphInput work s t ∧ t.pc = pre.size + 59 ∧
      w.wordCount = words ∧
      m = ⟨H.vertexCount, H.arcCount, N, offset + 19 * N + 6 * H.vertexCount, offset + 19 * N, offset + N, max N g.vertexCount⟩ ∧
      ControlsAt t.data ctrl forest words g.vertexCount ∧
      SavedAt t.data row cursor ownerCap inBase ∧
      (∀ i : Fin 6, atCell t.data (row.base + i.val)
        (iterSavedVals cursor ownerCap (payloadSize H N) d.val dirBase inBase i)) ∧
      RamOwnerCallEntry.MetadataAt t.data slots.args m ∧
      (∀ k < w.wordCount, (t.data.extract (cursor - ownerCap) cursor)[forest + k]? = (packedPayload w)[k]?) ∧
      (∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
        let a := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[k]'(by
          rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
        atCell (t.data.extract (cursor - ownerCap) cursor) (forest + words + k) a.srcLocal ∧
        atCell (t.data.extract (cursor - ownerCap) cursor) (forest + words + H.arcCount + k) a.headLocal ∧
        atCell (t.data.extract (cursor - ownerCap) cursor) (forest + words + 2 * H.arcCount + k) a.tailEntry) ∧
      (∀ j, ranksBase H.vertexCount H.arcCount ≤ j → j < labelsBase H.vertexCount H.arcCount + H.vertexCount →
        (t.data.extract (cursor - ownerCap) cursor)[j]? = origin[j]?) ∧
      origin.size = ownerCap ∧ ForestColumns H rank F origin ∧
      (∀ j, j < cursor - ownerCap ∨ cursor ≤ j →
        (j < ctrl.base ∨ ctrl.base + 3 ≤ j) →
        (j < row.base ∨ row.base + 6 ≤ j) →
        (j < slots.args ∨ slots.args + 11 ≤ j) →
        t.data[j]? = s.data[j]?) ∧
      (t.data.extract (cursor - ownerCap) cursor).size = ownerCap := by
  intro H pre
  have wide30 : 30 ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_trans (by decide : 30 < 5969) wide5969)
  have wide16 : 16 < 2 ^ bits := Nat.lt_trans (by decide : 16 < 5969) wide5969
  have wide3 : 3 < 2 ^ bits := Nat.lt_trans (by decide : 3 < 5969) wide5969
  let c := preCounted (hi := hi) (hw := hw) before pins wide30
  let mid := c ++ (stagePrelude it word).toArray ++ #[.mov 11 15, .mov 16 15]
  let copyProg := stageCopyProg (bits := bits) (outerIn := outerIn) (outerCap := outerCap) (oi := oi) (ow := ow) wide3
  let stg := preStage (hi := hi) (hw := hw) before it pins word wide30
  let afterC : Program Graph :=
    (stagePrelude it word).toArray ++ #[.mov 11 15, .mov 16 15] ++
      returningBlock copyProg mid.size (mid.size + copyProg.size) ++
      (metaAndControlsBlock stg.size it ctrl row stageCap word wide16).toArray ++ #[.mov 6 16] ++ suf
  have hcodeC : code = RamOwnerGraphROM.appendCountedForest (localIn := ownerIn) (localCap := ownerCap)
      (localHi := hi) (localHw := hw) before pins.graphInput pins.graphWork wide30 ++ afterC := by
    rw [hcodePre]; simp only [preMetadata, stg, preStage, c, preCounted, mid, copyProg, afterC, Array.append_assoc]
  have hafterC : 0 < afterC.size := by simp only [afterC, Array.size_append]; omega
  have hCPlaced := RamOwnerGraphROM.appendCountedForest_placed (localIn := ownerIn) (localCap := ownerCap)
    (localHi := hi) (localHw := hw) before afterC pins.graphInput pins.graphWork wide30 hafterC
  have hCPl : BodyRelocated rfl pins.graphInput pins.graphWork
      (RamOwnerLiveForest.countedProgram (hi := hi) (hw := hw) wide30) code before.size := by
    rw [hcodeC]; exact hCPlaced.1
  have hCRoom : before.size + 4 * (RamOwnerLiveForest.countedProgram (hi := hi) (hw := hw) wide30).size < code.size := by
    simpa only [← hcodeC] using hCPlaced.2
  have hrawCap0 : rawWorkCap H.vertexCount H.arcCount ≤ ownerCap :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hrawCap
  obtain ⟨t1, mem1, w1, hw1Le, hs1, ht1pc, ht1In, ht1Out, hmem1Sz, hcb⟩ :=
    RamOwnerLiveForest.run_counted_in_graph wide30 H flat acyclic large rawInput raw hrawCap0 width
      graphInput s hcfg hpc hCPl hCRoom
  rcases hcb with ⟨rank, F, origin, sweep, hN1, hfc, hOrigSz, hWordsLe, hPay, hRanks⟩
  let w := packWordColumns sweep.reader width
  let N := sweep.reader.out.tables.next
  let D := ((w.dictionary[0]?).map Fin.val).getD 0
  let words := 3 * D + 3 * H.vertexCount + 2 * N + 3
  let forest := rawWorkCap H.vertexCount H.arcCount
  let table := tableAt forest words H.arcCount
  let offset := table + 16 + stageCap.val
  have hwLen : w.wordCount = RamOwnerSourceCopy.forestWords D H.vertexCount N :=
    RamOwnerSourceCopy.packed_forestWords sweep.reader width
  have hwWords : w.wordCount = words := by rw [hwLen]; rfl
  have hFrame1 (j : Nat) (hj : j < cursor - ownerCap ∨ cursor ≤ j) : t1.data[j]? = s.data[j]? :=
    ht1Out j (hj.elim (fun h => .inl h) (fun h => .inr (by omega)))
  have hits1 : IterSlotsAt t1.data it (cursor - ownerCap) src head tail H.vertexCount H.arcCount
      (cursor - ownerCap + (labelsBase H.vertexCount H.arcCount + H.vertexCount))
      (cursor - ownerCap + forest) g.vertexCount d.val dirBase forest 0 := by
    have fh (j : Nat) (hj : it.base ≤ j ∧ j < it.base + 13) : t1.data[j]? = s.data[j]? := hFrame1 j (.inl (by omega))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold atCell
    · rw [fh _ (by omega)]; exact hits.1
    · rw [fh _ (by omega)]; exact hits.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.2.2.2.2
  have hcSz : c.size = before.size + 4 * (RamOwnerLiveForest.countedProgram (hi := hi) (hw := hw) wide30).size :=
    preCounted_size before pins wide30
  have hmidEq : mid = c ++ (stagePrelude it word).toArray ++ #[.mov 11 15, .mov 16 15] := rfl
  have hstgEq : stg = mid ++ returningBlock copyProg mid.size (mid.size + copyProg.size) := rfl
  have hpreMetaEq : pre = stg ++ (metaAndControlsBlock stg.size it ctrl row stageCap word wide16).toArray ++
      #[.mov 6 16] := rfl
  have hcodeMeta : code = stg ++ (metaAndControlsBlock stg.size it ctrl row stageCap word wide16).toArray ++
      (#[.mov 6 16] ++ suf) := by
    rw [hcodePre]
    change pre ++ suf = _
    rw [hpreMetaEq, Array.append_assoc]
  have hcodeStg : code = mid ++ returningBlock copyProg mid.size (mid.size + copyProg.size) ++
      ((metaAndControlsBlock stg.size it ctrl row stageCap word wide16).toArray ++ #[.mov 6 16] ++ suf) := by
    rw [hcodeMeta, hstgEq,
      @Array.append_assoc _ (mid ++ returningBlock copyProg mid.size (mid.size + copyProg.size))]
    exact congrArg ((mid ++ returningBlock copyProg mid.size (mid.size + copyProg.size)) ++ ·)
      (@Array.append_assoc _ (metaAndControlsBlock stg.size it ctrl row stageCap word wide16).toArray #[.mov 6 16] suf).symm
  have hPreludePl : Placed code c.size (stagePrelude it word) := by
    rw [hcodeStg, hmidEq, Array.append_assoc, Array.append_assoc]
    exact placed_append_middle c (stagePrelude it word) _
  have hcLt : c.size + 16 < code.size := by
    rw [hcodeStg, hmidEq]
    simp only [Array.size_append, List.size_toArray, stagePrelude_length, List.length_cons, List.length_nil]
    omega
  obtain ⟨t2, hs2, ht2pc, ht2data, hr2_6, hr2_7, hr2_8, hr2_9, hr2_10, hr2_5, hr2_0, hr2_2, hr2_15⟩ :=
    run_stagePrelude graphInput t1 it word hits1 (by rw [ht1pc, ← hcSz]) hPreludePl hcLt
  have ht2In : ∀ j < ownerCap, t2.data[cursor - ownerCap + j]? = mem1[j]? := by intro j hj; rw [ht2data]; exact ht1In j hj
  have hownerWord : ownerCap < 2 ^ bits := Nat.lt_of_le_of_lt (Nat.le_trans havailable hcursorFits) word
  have hmidSz : mid.size = c.size + 18 := by
    rw [hmidEq]; simp only [Array.size_append, List.size_toArray, stagePrelude_length, List.length_cons, List.length_nil]
  have ht2PcAdd : t2.pc + 2 = mid.size := by rw [ht2pc, hmidSz]
  have hfeed : code[t2.pc]? = some (.mov 11 15) := by
    rw [hcodeStg, hmidEq, ht2pc]
    rw [Array.getElem?_append_left (by
      simp only [Array.size_append, List.size_toArray, stagePrelude_length, List.length_cons, List.length_nil]; omega)]
    rw [Array.getElem?_append_left (by
      simp only [Array.size_append, List.size_toArray, stagePrelude_length, List.length_cons, List.length_nil]; omega)]
    rw [Array.getElem?_append_right (by
      simp only [Array.size_append, List.size_toArray, stagePrelude_length]; omega)]
    simp only [Array.size_append, List.size_toArray, stagePrelude_length]
    rw [Nat.sub_self]; rfl
  have hpark : code[t2.pc + 1]? = some (.mov 16 15) := by
    rw [hcodeStg, hmidEq, ht2pc]
    rw [Array.getElem?_append_left (by
      simp only [Array.size_append, List.size_toArray, stagePrelude_length, List.length_cons, List.length_nil]; omega)]
    rw [Array.getElem?_append_left (by
      simp only [Array.size_append, List.size_toArray, stagePrelude_length, List.length_cons, List.length_nil]; omega)]
    rw [Array.getElem?_append_right (by
      simp only [Array.size_append, List.size_toArray, stagePrelude_length]; omega)]
    simp only [Array.size_append, List.size_toArray, stagePrelude_length]
    rw [show c.size + 16 + 1 - (c.size + 16) = 1 by omega]
    rfl
  have hroomStg : t2.pc + 2 < code.size := by
    rw [ht2PcAdd, hcodeStg]
    simp only [Array.size_append, List.size_toArray, metaAndControlsBlock_length, List.length_cons, List.length_nil]
    omega
  have hcopyInst : RamOwnerReturn.Installed copyProg code (t2.pc + 2) (mid.size + copyProg.size) := by
    rw [ht2PcAdd, hcodeStg]
    exact RamOwnerReturn.installed_append mid copyProg _ (mid.size + copyProg.size) (by
      simp only [Array.size_append, List.size_toArray, metaAndControlsBlock_length, List.length_cons, List.length_nil]
      omega)
  have h2D_le : 2 * D ≤ H.arcCount := by
    obtain ⟨hdict, _, _, _, _, _, _⟩ := RamExitFamilyLoop.wordCols_sizes sweep.reader width
    let D' := (_root_.EX24.PreparedSweep.orderedConfig sweep.rows large).dict.size
    have budget : 2 * D' ≤ H.arcCount :=
      RamForestProgram.Sweep.twice_dictionary_size_le_arcs H sweep.rows large
    obtain ⟨_, _, ground, _, _⟩ := sweep.reader.index.ok.2.2
    have hdict' : w.dictionary.size = 1 + 3 * D' := by
      change (PaperB.ForestSlimIndex.FlatPairDictionary.serialize
        (RetainedProperLoss.ofOrderedReader sweep.reader) _).size = _
      rw [PaperB.ForestSlimIndex.FlatPairDictionary.retained_words]
      change 1 + D' + D' + sweep.reader.out.tables.slots.size = _
      rw [ground.slot_size]
      change 1 + D' + D' + D' = _
      omega
    have hdict0 : w.dictionary.size = 1 + 3 * D := hdict
    have hD_eq : D = D' := by omega
    rwa [hD_eq]
  have hCapN : forest + words + 3 * H.arcCount ≤ ownerCap := hcapFit N D sweep.reader.index.ok.2.1 h2D_le
  obtain ⟨t3, hs3, ht3pc, hcopyPay, hcopySrc, hcopyHead, hcopyTail, hcopyLive, hr3_16, hframe3⟩ :=
    RamOwnerLiveStage.run_from_counted graphInput t2 sweep width word
      wide3 (by rw [hr2_15]; exact hN1)
      (by rw [RamOwnerPrefixSources.graphImage_reg]; exact hr2_6)
      (by rw [RamOwnerPrefixSources.graphImage_reg]; exact hr2_7)
      (by rw [RamOwnerPrefixSources.graphImage_reg]; exact hr2_8)
      (by rw [RamOwnerPrefixSources.graphImage_reg]; exact hr2_9)
      (by rw [RamOwnerPrefixSources.graphImage_reg]; exact hr2_10)
      (by rw [RamOwnerPrefixSources.graphImage_reg]; exact hr2_5)
      (by rw [RamOwnerPrefixSources.graphImage_reg]; exact hr2_0)
      (by rw [RamOwnerPrefixSources.graphImage_reg]; exact hr2_2)
      hfeed hpark hroomStg hcopyInst hmem1Sz hPay hRanks ht2In (by omega)
      (by change forest + w.wordCount + 3 * H.arcCount ≤ ownerCap; rw [hwWords]; exact hCapN) hsrcBelow
  have hFrame3 (j : Nat) (hj : j < cursor - ownerCap ∨ cursor ≤ j) : t3.data[j]? = s.data[j]? := by
    have h1 : j < cursor - ownerCap + (labelsBase H.vertexCount H.arcCount + H.vertexCount) ∨
        cursor - ownerCap + (labelsBase H.vertexCount H.arcCount + H.vertexCount) + 16 ≤ j := by
      have htb := RamOwnerLiveStage.table_bounds (m := H.arcCount) large
      change 1 + 18 * H.vertexCount ≤ labelsBase H.vertexCount H.arcCount + H.vertexCount ∧
        labelsBase H.vertexCount H.arcCount + H.vertexCount + 16 ≤ rawWorkCap H.vertexCount H.arcCount at htb
      rcases hj with h | h
      · exact .inl (by omega)
      · exact .inr (by change rawWorkCap H.vertexCount H.arcCount ≤ ownerCap at hrawCap0; omega)
    have h2 : j < cursor - ownerCap + rawWorkCap H.vertexCount H.arcCount ∨
        cursor - ownerCap + rawWorkCap H.vertexCount H.arcCount + w.wordCount + 3 * H.arcCount ≤ j := by
      rcases hj with h | h
      · exact .inl (by omega)
      · exact .inr (by
          change (cursor - ownerCap + forest) + w.wordCount + 3 * H.arcCount ≤ j
          rw [hwWords]; omega)
    exact (hframe3 j h1 h2).trans (by rw [ht2data]; exact hFrame1 j hj)
  have hD3 : atCell t3.data (cursor - ownerCap + forest) D := by
    obtain ⟨hdict, _, _, _, _, _, _⟩ := RamExitFamilyLoop.wordCols_sizes sweep.reader width
    have hdPos : 0 < w.dictionary.size := by dsimp [w]; omega
    have hwPos : 0 < w.wordCount := by rw [hwWords]; exact Nat.zero_lt_succ _
    have hex : (t3.data.extract (cursor - ownerCap) (cursor - ownerCap + ownerCap))[forest + 0]? =
        (packedPayload w)[0]? := hcopyPay 0 hwPos
    rw [Array.getElem?_extract, t3.data_size, Nat.min_eq_left (by omega : cursor - ownerCap + ownerCap ≤ outerCap),
      Nat.add_sub_cancel_left, ite_eq_left (by change forest + 0 < ownerCap; omega)] at hex
    unfold atCell
    rw [show cursor - ownerCap + forest = cursor - ownerCap + (forest + 0) by omega, hex, packedPayload_zero hdPos]
    have hD_eq : D = w.dictionary[0].val := by
      dsimp [D]
      rw [Array.getElem?_eq_getElem hdPos]
      rfl
    rw [Array.getElem?_eq_getElem hdPos, hD_eq]; rfl
  have hits3 : IterSlotsAt t3.data it (cursor - ownerCap) src head tail H.vertexCount H.arcCount
      (cursor - ownerCap + (labelsBase H.vertexCount H.arcCount + H.vertexCount))
      (cursor - ownerCap + forest) g.vertexCount d.val dirBase forest 0 := by
    have fh (j : Nat) (hj : it.base ≤ j ∧ j < it.base + 13) : t3.data[j]? = s.data[j]? := hFrame3 j (.inl (by omega))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold atCell
    · rw [fh _ (by omega)]; exact hits.1
    · rw [fh _ (by omega)]; exact hits.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [fh _ (by omega)]; exact hits.2.2.2.2.2.2.2.2.2.2.2.2
  have hsaved3 : SavedAt t3.data row cursor ownerCap inBase := by
    have fh (j : Nat) (hj : row.base ≤ j ∧ j < row.base + 6) : t3.data[j]? = s.data[j]? := hFrame3 j (.inl (by omega))
    refine ⟨?_, ?_, ?_⟩ <;> unfold atCell
    · rw [fh row.base (by omega)]; exact hsaved.1
    · rw [fh (row.base + 1) (by omega)]; exact hsaved.2
    · rw [fh (row.base + 5) (by omega)]; exact hsaved.3
  have hcodeMeta : code = stg ++ (metaAndControlsBlock stg.size it ctrl row stageCap word wide16).toArray ++ (#[.mov 6 16] ++ suf) := by
    rw [hcodePre]; simp only [preMetadata, stg, Array.append_assoc]
  have hmetaPl : Placed code stg.size (metaAndControlsBlock stg.size it ctrl row stageCap word wide16) := by
    intro i op hi
    have hlt : i < (metaAndControlsBlock stg.size it ctrl row stageCap word wide16).length := by
      rcases Nat.lt_or_ge i (metaAndControlsBlock stg.size it ctrl row stageCap word wide16).length with hlt | hge
      · exact hlt
      · simp [List.getElem?_eq_none hge] at hi
    rw [hcodeMeta, Array.getElem?_append_left (by simp only [Array.size_append, List.size_toArray]; omega),
      Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simpa using hi
  have hmetaRoom : stg.size + 61 < code.size := by
    rw [hcodeMeta]; simp only [Array.size_append, List.size_toArray, metaAndControlsBlock_length, List.length_cons, List.length_nil]; omega
  have hstgSz : stg.size = mid.size + copyProg.size := by
    rw [hstgEq, Array.size_append, RamOwnerReturn.returningBlock_size]
  have hNLe : N ≤ H.vertexCount + 1 := sweep.reader.index.ok.2.1
  obtain ⟨t4, w4, hw4Le, hs4, ht4pc, hctrl4, hframe4, hr4_16, hr4_4, hr4_5, hr4_7, hr4_8, hr4_11, hr4_12,
      hr4_0, hr4_1, hr4_9, hr4_10, hr4_13⟩ :=
    run_metaAndControls graphInput t3 it ctrl row stageCap word wide16 hits3 hsaved3 hD3 hr3_16
      hdisjCtrl (hfloorFit N D hNLe h2D_le) ht3pc (by rw [← hstgSz]; exact hmetaPl) (by rw [← hstgSz]; exact hmetaRoom)
  rw [← hstgSz] at ht4pc
  have hconnectFetch : code[t4.pc]? = some (.mov 6 16) := by
    rw [ht4pc, hcodeMeta, Array.getElem?_append_right (by
      simp only [Array.size_append, List.size_toArray, metaAndControlsBlock_length]; omega)]
    have hsub : stg.size + 61 - (stg.size + (metaAndControlsBlock stg.size it ctrl row stageCap word wide16).length) = 0 := by
      rw [metaAndControlsBlock_length]; omega
    simp only [Array.size_append, List.size_toArray, hsub]
    rw [Array.getElem?_append_left (by simp)]
    rfl
  have hconnectRoom : stg.size + 61 + 1 < code.size := by
    rw [hcodeMeta]
    simp only [Array.size_append, List.size_toArray, metaAndControlsBlock_length, List.length_cons, List.length_nil]
    omega
  let m : RamOwnerCallEntry.Metadata :=
    ⟨H.vertexCount, H.arcCount, N, offset + 19 * N + 6 * H.vertexCount, offset + 19 * N, offset + N, max N g.vertexCount⟩
  obtain ⟨t5, hstep5, ht5pc, hr5_6, hkeep5, ht5data⟩ :=
    ExitSummaryBuild.step_mov_at (input := graphInput) hconnectFetch (by rw [ht4pc]; exact hconnectRoom)
  have hs5 : Steps code graphInput 1 t4 t5 := .cons hstep5 (.zero _)
  have hmeta5 : RamOwnerCallEntry.LookupMetadataRegisters t5 m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hkeep5 4 (fun h => by cases (congrArg Fin.val h : (4 : Nat) = 6))]; exact hr4_4
    · rw [hkeep5 5 (fun h => by cases (congrArg Fin.val h : (5 : Nat) = 6))]; exact hr4_5
    · rw [hr5_6]; exact hr4_16
    · rw [hkeep5 7 (fun h => by cases (congrArg Fin.val h : (7 : Nat) = 6))]; exact hr4_7
    · rw [hkeep5 8 (fun h => by cases (congrArg Fin.val h : (8 : Nat) = 6))]; exact hr4_8
    · rw [hkeep5 11 (fun h => by cases (congrArg Fin.val h : (11 : Nat) = 6))]; exact hr4_11
    · rw [hkeep5 12 (fun h => by cases (congrArg Fin.val h : (12 : Nat) = 6))]; exact hr4_12
  have hpreSz : pre.size = stg.size + 62 := preMetadata_size before it ctrl row pins stageCap word wide5969
  have ht5pcPre : t5.pc = pre.size := by rw [ht5pc, ht4pc, hpreSz]
  have hpayN : payloadSize H m.nodes < 2 ^ bits := hpayFit N hNLe
  obtain ⟨t6, hs6, ht6pc, hMeta6, hRow6, hFrame6⟩ :=
    RamOwnerGraphROM.run_entry graphInput row slots wide5969 H m hmeta5 rfl hpayN hrowBelow
      ht5pcPre hRoom59 hPayPl hArgsPl
  have hFrame6_s (j : Nat) (hj1 : j < cursor - ownerCap ∨ cursor ≤ j)
      (hj2 : j < ctrl.base ∨ ctrl.base + 3 ≤ j)
      (hj3 : j < row.base ∨ row.base + 6 ≤ j)
      (hj4 : j < slots.args ∨ slots.args + 11 ≤ j) :
      t6.data[j]? = s.data[j]? := by
    rw [hFrame6 j hj3 hj4, ht5data, hframe4 j hj2]
    exact hFrame3 j hj1
  have hcontrols6 : ControlsAt t6.data ctrl forest words g.vertexCount := by
    have hdisjC (j : Nat) (hj : ctrl.base ≤ j ∧ j < ctrl.base + 3) : t6.data[j]? = t4.data[j]? := by
      rw [hFrame6 j (by rcases hdisjCtrl.2 with h | h <;> omega) (by rcases hctrlSlots with h | h <;> omega), ht5data]
    refine ⟨?_, ?_, ?_⟩ <;> unfold atCell
    · rw [hdisjC ctrl.base (by omega)]; exact hctrl4.forestAt
    · rw [hdisjC (ctrl.base + 1) (by omega)]; exact hctrl4.wordsAt
    · rw [hdisjC (ctrl.base + 2) (by omega)]; exact hctrl4.globalAt
  have hsaved6 : SavedAt t6.data row cursor ownerCap inBase := by
    have h0 := hRow6 0
    have h1 := hRow6 1
    have h5 := hRow6 5
    have lr0 : RamOwnerCallEntry.lookupResumeReg 0 = 0 := rfl
    have lr1 : RamOwnerCallEntry.lookupResumeReg 1 = 1 := rfl
    have lr5 : RamOwnerCallEntry.lookupResumeReg 5 = 13 := rfl
    rw [lr0] at h0; rw [lr1] at h1; rw [lr5] at h5
    change atCell t6.data (row.base + 0) _ at h0
    change atCell t6.data (row.base + 1) _ at h1
    change atCell t6.data (row.base + 5) _ at h5
    have hk0 : (reg t5 (liftReg 0)).val = cursor := by
      rw [hkeep5 (liftReg 0) (fun h => by cases (congrArg Fin.val h : (0 : Nat) = 6))]; exact hr4_0
    have hk1 : (reg t5 (liftReg 1)).val = ownerCap := by
      rw [hkeep5 (liftReg 1) (fun h => by cases (congrArg Fin.val h : (1 : Nat) = 6))]; exact hr4_1
    have hk13 : (reg t5 (liftReg 13)).val = inBase := by
      rw [hkeep5 (liftReg 13) (fun h => by cases (congrArg Fin.val h : (13 : Nat) = 6))]; exact hr4_13
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] at h0 h1
    have hne13 : (13 : Fin 16) ≠ 2 := by decide
    simp only [hne13, ite_false] at h5
    rw [hk0] at h0; rw [hk1] at h1; rw [hk13] at h5
    exact ⟨by simpa using h0, h1, h5⟩
  have hSlice6 (j : Nat) (hj : j < ownerCap) :
      (t6.data.extract (cursor - ownerCap) cursor)[j]? =
        (t3.data.extract (cursor - ownerCap) cursor)[j]? := by
    have hin : cursor - ownerCap + j < outerCap := by omega
    rw [Array.getElem?_extract, Array.getElem?_extract, t6.data_size, t3.data_size,
      Nat.min_eq_left hcursorFits, ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [hFrame6 _ (.inr (by omega)) (.inr (by omega)), ht5data, hframe4 _ (.inr (by omega))]
  have hmEq : H.arcCount = (S.emittedArcs d).length := ramQuotient_arcCount_eq S d
  have hPay6 : ∀ k < w.wordCount, (t6.data.extract (cursor - ownerCap) cursor)[forest + k]? = (packedPayload w)[k]? := by
    intro k hk
    rw [hSlice6 (forest + k) (by rw [hwWords] at hk; omega)]
    have hex := hcopyPay k hk
    rwa [show cursor - ownerCap + ownerCap = cursor from Nat.sub_add_cancel havailable] at hex
  have hArc6 : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell (t6.data.extract (cursor - ownerCap) cursor) (forest + words + k) a.srcLocal ∧
      atCell (t6.data.extract (cursor - ownerCap) cursor) (forest + words + H.arcCount + k) a.headLocal ∧
      atCell (t6.data.extract (cursor - ownerCap) cursor) (forest + words + 2 * H.arcCount + k) a.tailEntry := by
    intro k hk a
    have hkm : k < H.arcCount := by rw [hmEq]; exact hk
    dsimp only [H] at hkm
    obtain ⟨asrc, ahead, atail⟩ := harcsAt k hk
    have fS : t2.data[src + k]? = s.data[src + k]? := by
      rw [ht2data]; exact hFrame1 _ (.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkm src) hsrcBelow.1))
    have fH : t2.data[head + k]? = s.data[head + k]? := by
      rw [ht2data]; exact hFrame1 _ (.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkm head) hsrcBelow.2.1))
    have fT : t2.data[tail + k]? = s.data[tail + k]? := by
      rw [ht2data]; exact hFrame1 _ (.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkm tail) hsrcBelow.2.2))
    have eSrc := hcopySrc k hkm
    have eHead := hcopyHead k hkm
    have eTail := hcopyTail k hkm
    have hcur : cursor - ownerCap + ownerCap = cursor := Nat.sub_add_cancel havailable
    rw [hcur] at eSrc eHead eTail
    refine ⟨?_, ?_, ?_⟩ <;> unfold atCell at *
    · rw [hSlice6 _ (by omega), ← hwWords, eSrc, fS]; exact asrc
    · rw [hSlice6 _ (by omega), ← hwWords, eHead, fH]; exact ahead
    · rw [hSlice6 _ (by omega), ← hwWords,
        show forest + w.wordCount + 2 * H.arcCount + k = forest + w.wordCount + H.arcCount + H.arcCount + k by omega,
        eTail, fT]
      exact atail
  have hLive6 : ∀ j, ranksBase H.vertexCount H.arcCount ≤ j → j < labelsBase H.vertexCount H.arcCount + H.vertexCount →
      (t6.data.extract (cursor - ownerCap) cursor)[j]? = origin[j]? := by
    intro j hj1 hj2
    dsimp only [H] at hj1 hj2 ⊢
    have hlt : j < ownerCap :=
      Nat.lt_of_lt_of_le hj2 (Nat.le_trans (Nat.le_add_right _ 16)
        (Nat.le_trans (RamOwnerLiveStage.table_bounds (m := (S.ramQuotient d).arcCount) large).2 hrawCap0))
    rw [hSlice6 j hlt]
    have hl := hcopyLive j hj1 hj2
    rwa [show cursor - ownerCap + ownerCap = cursor from Nat.sub_add_cancel havailable] at hl
  have hRow6All : ∀ i : Fin 6, atCell t6.data (row.base + i.val)
      (iterSavedVals cursor ownerCap (payloadSize H N) d.val dirBase inBase i) := by
    intro i
    have hi := hRow6 i
    have hke : ∀ (r : Fin 16), r ≠ 6 → (reg t5 (liftReg r)).val = (reg t4 (liftReg r)).val := fun r hr =>
      congrArg Fin.val (hkeep5 (liftReg r) (fun e => hr (RamDataSliceAdapter.liftReg_inj e)))
    match i with
    | ⟨0, _⟩ => simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg, hke 0 (by decide),
        show (reg t4 (liftReg 0)).val = cursor from hr4_0] using hi
    | ⟨1, _⟩ => simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg, hke 1 (by decide),
        show (reg t4 (liftReg 1)).val = ownerCap from hr4_1] using hi
    | ⟨2, _⟩ => simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg] using hi
    | ⟨3, _⟩ => simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg, hke 9 (by decide),
        show (reg t4 (liftReg 9)).val = d.val from hr4_9] using hi
    | ⟨4, _⟩ => simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg, hke 10 (by decide),
        show (reg t4 (liftReg 10)).val = dirBase from hr4_10] using hi
    | ⟨5, _⟩ => simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg, hke 13 (by decide),
        show (reg t4 (liftReg 13)).val = inBase from hr4_13] using hi
  have hStepsAll : Steps code graphInput (w1 + 16 + (6 * (w.wordCount + 3 * H.arcCount) + 137) + (w4 + 1 + 59)) s t6 := by
    simpa only [Nat.add_assoc] using hs1.append (hs2.append (hs3.append (hs4.append (hs5.append hs6))))
  have hSliceSz6 : (t6.data.extract (cursor - ownerCap) cursor).size = ownerCap := by
    rw [Array.size_extract, t6.data_size, Nat.min_eq_left hcursorFits]; omega
  refine ⟨t6, w1 + 16 + (6 * (w.wordCount + 3 * H.arcCount) + 137) + (w4 + 1 + 59),
    rank, F, origin, sweep, m, ?_, h2D_le, hNLe, hStepsAll, ht6pc, hwWords, rfl, hcontrols6, hsaved6, hRow6All, hMeta6,
    hPay6, hArc6, hLive6, hOrigSz.trans hmem1Sz, hfc, hFrame6_s, hSliceSz6⟩
  · simp only [Nat.add_assoc]
    exact Nat.add_le_add hw1Le (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_right hw4Le _) _) _) _)

private theorem run_pre_retain_aux {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    (flat : (S.ramQuotient d).IsFlat) (acyclic : (S.ramQuotient d).IsAcyclic)
    (large : 3 ≤ (S.ramQuotient d).vertexCount)
    (width : 1 + 18 * (S.ramQuotient d).vertexCount < 2 ^ bits)
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap) (pins : Pins bits)
    (stageCap : Word bits) (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits)
    (code suf : Program Graph) (hsufPos : 0 < suf.size)
    (hcodePre : code = preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969 ++ suf)
    (hPayPl : Placed code (preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size
      (RamOwnerPayload.block wide5969))
    (hArgsPl : Placed code ((preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size + 33)
      (writeLookupArgs (ow := ow) row slots))
    (hPrepInst : Installed
      (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow)
        ctrl row slots pins stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code)
      code
      ((preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size + 33 + 26)
      ((preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size + 33 + 26 +
        (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow)
          ctrl row slots pins stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code).size))
    (hExitRel : BodyRelocated rfl pins.graphInput pins.graphWork
      (RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
        (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) (Nat.lt_trans (by decide : 5950 < 5969) wide5969)))
        pins.localInput pins.localWork)
      code
      ((preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size + 33 + 26 +
        (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow)
          ctrl row slots pins stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code).size))
    (hReloadPl : Placed code
      ((preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969).size + 33 + 26 +
        (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow)
          ctrl row slots pins stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code).size +
        4 * (RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
          (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) (Nat.lt_trans (by decide : 5950 < 5969) wide5969)))
          pins.localInput pins.localWork).size)
      (lookupReload (ow := ow) row ⟨16, Nat.lt_trans (by decide : 16 < 5969) wide5969⟩))
    (hReloadRoom : preLookupCut (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      before it ctrl row row slots pins stageCap word wide5969 < code.size)
    (graphInput : Input Graph) (s : State Graph)
    (rawInput : Input (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw))
    (raw : RamForestProgram.RawBuild.RawQuotientInput (RamQuotientSources.smallInput rawInput) (S.ramQuotient d))
    {src head tail dirBase cursor inBase : Nat}
    (hits : IterSlotsAt s.data it (cursor - ownerCap) src head tail
      (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount
      (cursor - ownerCap + (labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (S.ramQuotient d).vertexCount))
      (cursor - ownerCap + rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount)
      g.vertexCount d.val dirBase (rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount) 0)
    (hsaved : SavedAt s.data row cursor ownerCap inBase)
    (hdisjCtrl : (ctrl.base + 3 ≤ it.base ∨ it.base + 13 ≤ ctrl.base) ∧
      (ctrl.base + 3 ≤ row.base ∨ row.base + 6 ≤ ctrl.base))
    (hctrlSlots : ctrl.base + 3 ≤ slots.args ∨ slots.args + 11 ≤ ctrl.base)
    (hctrlBelow : ctrl.base + 3 ≤ cursor - ownerCap)
    (hrowBelow : row.base + 6 ≤ slots.args)
    (hargsDir : slots.args + 11 ≤ dirBase + 2 * d.val)
    (hdirBelowIn : dirBase + 2 * d.val + 2 ≤ inBase)
    (hdirBelowWork : dirBase + 2 * d.val + 2 ≤ cursor - ownerCap)
    (hitBelow : it.base + 13 ≤ cursor - ownerCap)
    (hsrcBelow : src + (S.ramQuotient d).arcCount ≤ cursor - ownerCap ∧
      head + (S.ramQuotient d).arcCount ≤ cursor - ownerCap ∧
      tail + (S.ramQuotient d).arcCount ≤ cursor - ownerCap)
    (hinApart : inBase + ownerIn ≤ cursor - ownerCap ∨ cursor ≤ inBase)
    (hinDisjCtrl : ctrl.base + 3 ≤ inBase ∨ inBase + ownerIn ≤ ctrl.base)
    (hinDisjRow : row.base + 6 ≤ inBase ∨ inBase + ownerIn ≤ row.base)
    (hinDisjSlots : slots.args + 11 ≤ inBase ∨ inBase + ownerIn ≤ slots.args)
    (hrawCap : rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
      (1 + 18 * (S.ramQuotient d).vertexCount) + 3 * (S.ramQuotient d).arcCount ≤ ownerCap)
    (hcursorFits : cursor ≤ outerCap) (havailable : ownerCap ≤ cursor)
    (hcfg : SliceConfig (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw) Graph
      pins.graphInput pins.graphWork inBase (cursor - ownerCap) rawInput s.data)
    (hpinBelow : pins.graphInput.val < cursor - ownerCap ∧ pins.graphWork.val < cursor - ownerCap)
    (hpinBelowIn : pins.graphInput.val < inBase ∧ pins.graphWork.val < inBase)
    (hpinDisj : pins.graphInput.val ≠ pins.graphWork.val ∧
      (pins.graphInput.val < row.base ∨ row.base + 6 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < row.base ∨ row.base + 6 ≤ pins.graphWork.val) ∧
      (pins.graphInput.val < slots.args ∨ slots.args + 11 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < slots.args ∨ slots.args + 11 ≤ pins.graphWork.val) ∧
      (pins.graphInput.val < dirBase + 2 * d.val ∨ dirBase + 2 * d.val + 2 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < dirBase + 2 * d.val ∨ dirBase + 2 * d.val + 2 ≤ pins.graphWork.val))
    (hlocalPins : pins.localInput.val < ranksBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ∧
      pins.localWork.val < ranksBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ∧
      pins.localInput.val ≠ pins.localWork.val ∧ pins.localInput.val ≠ slNext ∧ pins.localWork.val ≠ slNext)
    (hstageCap : 4 + (S.ramQuotient d).vertexCount + 4 * ((S.ramQuotient d).vertexCount + 1) +
      3 * (S.ramQuotient d).arcCount ≤ stageCap.val)
    (hexitCap : RamProgram.ExitSummaryBuild.exitWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ≤ exitCap)
    (harcsAt : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell s.data (src + k) a.srcLocal ∧ atCell s.data (head + k) a.headLocal ∧
      atCell s.data (tail + k) a.tailEntry)
    (harenaFit : ∀ N D : Nat, N ≤ (S.ramQuotient d).vertexCount + 1 → 2 * D ≤ (S.ramQuotient d).arcCount →
      let table := rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (3 * D + 3 * (S.ramQuotient d).vertexCount + 2 * N + 3) + 3 * (S.ramQuotient d).arcCount
      let offset := table + 16 + stageCap.val
      let floor := offset + 19 * N + 6 * (S.ramQuotient d).vertexCount
      offset + exitCap ≤ ownerCap ∧
        floor + extraWords N + 16 + payloadSize (S.ramQuotient d) N ≤ ownerCap)
    (hpc : s.pc = before.size) :
    let H := S.ramQuotient d
    let lookupEntry := preLookupCut (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      before it ctrl row row slots pins stageCap word wide5969
    ∃ (t9 : State Graph) (work9 : Nat) (rank : ForestHead.Vertex H → Nat) (F : JumpForest)
      (origin data8 : Array (Word bits)) (sweep : CompletedSweep H rank F origin)
      (rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v)
      (C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank sweep.large
        sweep.reader (RamStaticReaderBridge.denseRank S) rankArc flat bits g.vertexCount)
      (banks : Banks sweep C data8 (tableAt (rawWorkCap H.vertexCount H.arcCount)
        (packWordColumns sweep.reader width).wordCount H.arcCount + 16 + stageCap.val)),
      let w := packWordColumns sweep.reader width
      let N := sweep.reader.out.tables.next
      let D := ((w.dictionary[0]?).map Fin.val).getD 0
      let forest := rawWorkCap H.vertexCount H.arcCount
      let table := tableAt forest w.wordCount H.arcCount
      let offset := table + 16 + stageCap.val
      let mFloor := offset + 19 * N + 6 * H.vertexCount
      work9 ≤ 100000 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) ∧
      N ≤ H.vertexCount + 1 ∧ 2 * D ≤ H.arcCount ∧
      Steps code graphInput work9 s t9 ∧
      t9.pc = lookupEntry ∧
      w.wordCount = 3 * D + 3 * H.vertexCount + 2 * N + 3 ∧
      data8.size = ownerCap ∧
      (∀ j < ownerCap, t9.data[cursor - ownerCap + j]? = data8[j]?) ∧
      (∀ j, (j < cursor - ownerCap ∨ cursor ≤ j) →
        (j < ctrl.base ∨ ctrl.base + 3 ≤ j) →
        (j < row.base ∨ row.base + 6 ≤ j) →
        (j < slots.args ∨ slots.args + 11 ≤ j) →
        j ≠ pins.graphInput.val → j ≠ pins.graphWork.val →
        t9.data[j]? = s.data[j]?) ∧
      (∀ j < ownerIn, t9.data[inBase + j]? = rawInput.words[j]?) ∧
      labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ offset ∧
      offset + 19 * N + 6 * H.vertexCount ≤ mFloor ∧
      mFloor + extraWords C.built.bundle.F.size + 16 + payloadSize H C.built.bundle.F.size ≤ ownerCap ∧
      RamOwnerCallEntry.MetadataAt t9.data slots.args
        ⟨H.vertexCount, H.arcCount, C.built.bundle.F.size, mFloor, banks.bases.start,
          banks.records.base.val, max N g.vertexCount⟩ ∧
      (∀ i : Fin 6, (reg t9 (liftReg (RamOwnerCallEntry.lookupResumeReg i))).val =
        iterSavedVals cursor ownerCap (payloadSize H N) d.val dirBase inBase i) ∧
      reg t9 (liftReg 3) = ⟨16, Nat.lt_trans (by decide : 16 < 5969) wide5969⟩ := by
  intro H lookupEntry
  let pre := preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969
  have hownerWord : ownerCap < 2 ^ bits := Nat.lt_of_le_of_lt (Nat.le_trans havailable hcursorFits) word
  have hfloorFit : ∀ N D : Nat, N ≤ H.vertexCount + 1 → 2 * D ≤ H.arcCount →
      rawWorkCap H.vertexCount H.arcCount + (3 * D + 3 * H.vertexCount + 2 * N + 3) +
        3 * H.arcCount + 16 + stageCap.val + 19 * N + 6 * H.vertexCount < 2 ^ bits := by
    intro N D hN hD
    dsimp only [H] at hN hD ⊢
    have h2 := (harenaFit N D hN hD).2
    have hle : rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (3 * D + 3 * (S.ramQuotient d).vertexCount + 2 * N + 3) +
        3 * (S.ramQuotient d).arcCount + 16 + stageCap.val +
        19 * N + 6 * (S.ramQuotient d).vertexCount ≤ ownerCap := by omega
    exact Nat.lt_of_le_of_lt hle hownerWord
  have hpayFit : ∀ N : Nat, N ≤ H.vertexCount + 1 → payloadSize H N < 2 ^ bits := by
    intro N hN
    dsimp only [H] at hN ⊢
    have h2 := (harenaFit N 0 hN (Nat.zero_le _)).2
    have hle : payloadSize (S.ramQuotient d) N ≤ ownerCap :=
      Nat.le_trans (Nat.le_add_left _ _) h2
    exact Nat.lt_of_le_of_lt hle hownerWord
  have hcapFit : ∀ N D : Nat, N ≤ H.vertexCount + 1 → 2 * D ≤ H.arcCount →
      rawWorkCap H.vertexCount H.arcCount + (3 * D + 3 * H.vertexCount + 2 * N + 3) + 3 * H.arcCount ≤ ownerCap := by
    intro N D hN hD
    dsimp only [H] at hN hD ⊢
    have h2 := (harenaFit N D hN hD).2
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) h2
  have hRoom59 : pre.size + 59 < code.size := by
    rw [preLookupCut_eq] at hReloadRoom
    dsimp only [pre] at hReloadRoom ⊢
    omega
  obtain ⟨t6, wPre, rank, F, origin, sweep, m, hwPre, h2D_le, hNLe, hsPre, ht6pc, hwWords, hmEq,
      hctrls6, hsaved6, hRow6All, hMeta6, hPay6, hArc6, hLive6, hOrigSz, hfc, hFrame6, hSliceSz6⟩ :=
    complete_pre_stages S d flat acyclic large width before it ctrl row slots pins stageCap
      word wide5969 code suf hsufPos hcodePre hPayPl hArgsPl hRoom59 graphInput s rawInput raw hits hsaved
      hdisjCtrl hctrlSlots hctrlBelow hrowBelow (by omega : slots.args + 11 ≤ cursor - ownerCap) hitBelow
      hsrcBelow hinApart hinDisjCtrl hinDisjRow hinDisjSlots hrawCap hcursorFits havailable hcfg hpinBelow
      harcsAt hfloorFit hpayFit hcapFit hpc
  let w := packWordColumns sweep.reader width
  let N := sweep.reader.out.tables.next
  let D := ((w.dictionary[0]?).map Fin.val).getD 0
  let words := 3 * D + 3 * H.vertexCount + 2 * N + 3
  let forest := rawWorkCap H.vertexCount H.arcCount
  let table := tableAt forest words H.arcCount
  let staged := table + 16
  let offset := staged + stageCap.val
  have hLayoutFits : table + 16 + stageCap.val ≤ ownerCap := by
    have h2 := (harenaFit N D hNLe h2D_le).1
    dsimp only [H, table, tableAt, forest, words] at h2 ⊢
    omega
  have hTblBounds := RamOwnerLiveStage.table_bounds (m := (S.ramQuotient d).arcCount) large
  have hRkLab : ranksBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ≤
      labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount :=
    ranksBase_le_labelsBase _ _
  have hRawLe : rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ≤ ownerCap :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hrawCap
  have hPinLtF : pins.localInput.val < labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount + (S.ramQuotient d).vertexCount ∧
      pins.localWork.val < labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount + (S.ramQuotient d).vertexCount ∧
      pins.localInput.val + 16 < forest ∧ pins.localWork.val + 16 < forest := by
    have htb := hTblBounds.2
    have h1 := Nat.lt_of_lt_of_le hlocalPins.1 hRkLab
    have h2 := Nat.lt_of_lt_of_le hlocalPins.2.1 hRkLab
    refine ⟨Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _), Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _), ?_, ?_⟩
    · change pins.localInput.val + 16 < rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount; omega
    · change pins.localWork.val + 16 < rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount; omega
  have hLocalInFits : pins.localInput.val < ownerCap := by
    have := hPinLtF.2.2.1; change pins.localInput.val + 16 < rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount at this; omega
  have hLocalWorkFits : pins.localWork.val < ownerCap := by
    have := hPinLtF.2.2.2; change pins.localWork.val + 16 < rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount at this; omega
  have hRawWords6 : ∀ j < ownerIn, t6.data[inBase + j]? = rawInput.words[j]? := by
    intro j hj
    rw [hFrame6 (inBase + j)
      (hinApart.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
      (hinDisjCtrl.elim (fun h => .inr (by omega)) (fun h => .inl (by omega)))
      (hinDisjRow.elim (fun h => .inr (by omega)) (fun h => .inl (by omega)))
      (hinDisjSlots.elim (fun h => .inr (by omega)) (fun h => .inl (by omega)))]
    exact hcfg.inSlice_eq j hj
  have hLocalBase : cursor - ownerCap + ownerCap = cursor := Nat.sub_add_cancel havailable
  obtain ⟨t7, hs7, ht7pc, hExitRegs, hSliceCfg7, hLocalIn7, hLocalWork7, hFrame7⟩ :=
    RamOwnerExitGraphEntry.run_in_graph (ownerInFit := hi) (ownerFit := hw) graphInput t6 ctrl row slots pins
      stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969) m rawInput
      hPrepInst ht6pc hctrls6 hsaved6 hMeta6 word hcursorFits havailable
      (by rw [hmEq]; exact hLayoutFits) hpinBelow.1 hpinBelow.2 hLocalInFits hLocalWorkFits
      hpinDisj.1 hlocalPins.2.2.1 hcfg.inFit hinApart hpinBelowIn hRawWords6
  let ownerSlice := RamOwnerExitSlice.entryView (hi := hi) (hw := hw) t7 (cursor - ownerCap) (by omega)
  have hOwnerEntry : ownerSlice.pc = 0 := rfl
  have hLocalPreserve (j : Nat) (hj1 : j ≠ pins.localInput.val) (hj2 : j ≠ pins.localWork.val)
      (hj3 : j < ownerCap) : ownerSlice.data[j]? = (t6.data.extract (cursor - ownerCap) cursor)[j]? := by
    change (t7.data.extract (cursor - ownerCap) (cursor - ownerCap + ownerCap))[j]? = _
    rw [Array.getElem?_extract, Array.getElem?_extract, t7.data_size, t6.data_size,
      Nat.min_eq_left (by omega : cursor - ownerCap + ownerCap ≤ outerCap),
      Nat.min_eq_left hcursorFits, Nat.add_sub_cancel_left, ite_eq_left (by omega), ite_eq_left (by omega)]
    have noG1 : cursor - ownerCap + j ≠ pins.graphInput.val := by have := hpinBelow.1; omega
    have noG2 : cursor - ownerCap + j ≠ pins.graphWork.val := by have := hpinBelow.2; omega
    have noL1 : cursor - ownerCap + j ≠ cursor - ownerCap + pins.localInput.val := by omega
    have noL2 : cursor - ownerCap + j ≠ cursor - ownerCap + pins.localWork.val := by omega
    exact hFrame7 _ noG1 noG2 noL1 noL2
  have wide100 : 100 ≤ 2 ^ bits := Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5969) wide5969)
  have wide5950 : 5950 < 2 ^ bits := Nat.lt_trans (by decide : 5950 < 5969) wide5969
  have hExitROM := RamOwnerExitROM.program_correct (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
    wide100 pins.localInput pins.localWork
  have hRankArc : ∀ u v : ForestHead.Vertex H, H.HasQuotientArc u v → rank u < rank v := hfc.rankArc
  have hForestWords7 : ∀ k < w.wordCount, ownerSlice.data[forest + k]? = (packedPayload w)[k]? := by
    intro k hk
    have hlt : forest + k < ownerCap := by
      dsimp [w] at hk; rw [hwWords] at hk
      dsimp only [table, tableAt, forest, words] at hLayoutFits ⊢; omega
    rw [hLocalPreserve _ (by have := hPinLtF.2.2.1; omega) (by have := hPinLtF.2.2.2; omega) hlt]
    exact hPay6 k hk
  have hArcWords7 : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell ownerSlice.data (forest + words + k) a.srcLocal ∧
      atCell ownerSlice.data (forest + words + H.arcCount + k) a.headLocal ∧
      atCell ownerSlice.data (forest + words + 2 * H.arcCount + k) a.tailEntry := by
    intro k hk a
    have hkm : k < H.arcCount := by rw [ramQuotient_arcCount_eq S d]; exact hk
    obtain ⟨as, ah, at_⟩ := hArc6 k hk
    dsimp only [table, tableAt, forest, words] at hLayoutFits ⊢
    refine ⟨?_, ?_, ?_⟩ <;> unfold atCell at *
    · rw [hLocalPreserve _ (by have := hPinLtF.2.2.1; omega) (by have := hPinLtF.2.2.2; omega) (by omega)]; exact as
    · rw [hLocalPreserve _ (by have := hPinLtF.2.2.1; omega) (by have := hPinLtF.2.2.2; omega) (by omega)]; exact ah
    · rw [hLocalPreserve _ (by have := hPinLtF.2.2.1; omega) (by have := hPinLtF.2.2.2; omega) (by omega)]; exact at_
  have hSource7 : ∀ j, ranksBase H.vertexCount H.arcCount ≤ j →
      j < labelsBase H.vertexCount H.arcCount + H.vertexCount → ownerSlice.data[j]? = origin[j]? := by
    intro j hj1 hj2
    dsimp only [H] at hj1 hj2 ⊢
    have hlt : j < ownerCap :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj2 (Nat.le_trans (Nat.le_add_right _ 16) hTblBounds.2)) hRawLe
    rw [hLocalPreserve j (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlocalPins.1 hj1))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlocalPins.2.1 hj1)) hlt]
    exact hLive6 j hj1 hj2
  have hExitRegs' : RamOwnerExitSetup.Registers ownerSlice table staged H.vertexCount H.arcCount N
      g.vertexCount forest (forest + words) (forest + words + H.arcCount) (forest + words + 2 * H.arcCount) := by
    rw [hmEq] at hExitRegs
    simpa only [ownerSlice, table, staged, forest, words, N, Nat.two_mul, Nat.add_assoc] using hExitRegs
  have hSim7 := RamOwnerExitSlice.entryView_sim (hi := hi) (hw := hw) t7 (by omega : cursor - ownerCap + ownerCap ≤ outerCap) ht7pc
  have hExitRoom : pre.size + 33 + 26 + (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow)
      ctrl row slots pins stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code).size +
      4 * (RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn wide100 pins.localInput pins.localWork).size < code.size := by
    rw [preLookupCut_eq] at hReloadRoom
    dsimp only [pre] at hReloadRoom ⊢
    omega
  let offset0 := tableAt forest w.wordCount H.arcCount + 16 + stageCap.val
  have hOffsetEq : offset = offset0 := by
    dsimp only [offset, offset0, staged, table, tableAt, words]
    rw [hwWords]
  have hMArcs : m.arcs = H.arcCount := by rw [hmEq]
  have hStagedEq : tableAt forest words m.arcs + 16 = staged := by rw [hMArcs]
  have hOffset0Eq : tableAt forest words m.arcs + 16 + stageCap.val = offset0 := by
    dsimp only [offset0, tableAt]
    rw [hMArcs, hwWords]
  have hLocalIn7' : atCell ownerSlice.data pins.localInput.val staged := by
    change atCell ownerSlice.data pins.localInput.val (tableAt forest words m.arcs + 16) at hLocalIn7
    rw [hStagedEq] at hLocalIn7; exact hLocalIn7
  have hLocalWork7' : atCell ownerSlice.data pins.localWork.val offset0 := by
    change atCell ownerSlice.data pins.localWork.val (tableAt forest words m.arcs + 16 + stageCap.val) at hLocalWork7
    rw [hOffset0Eq] at hLocalWork7; exact hLocalWork7
  obtain ⟨t8, data8, w8, hw8Le, hs8, ht8pc, ht8In, ht8Out, hdata8Sz, _, C, hbanks⟩ :=
    RamOwnerExitSlice.run_in_owner_slice (inFit := Nat.le_of_lt stageCap.isLt) (exitFit := hn)
      S d sweep hfc flat hRankArc width wide100 hownerWord
      { words := rawInput.words, size_eq := rawInput.size_eq } ownerSlice
      hExitRegs' rfl (by dsimp only [offset0, staged, table, tableAt]; rw [hwWords]; exact Nat.le_refl _)
      (by have h2 := (harenaFit N D hNLe h2D_le).1
          dsimp only [offset0, tableAt, forest]; rw [hwWords]; exact h2)
      (by dsimp only [H] at hNLe ⊢
          exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hNLe) _) _) hstageCap)
      hexitCap
      (by dsimp only [table, tableAt]; rw [hwWords]; exact Nat.le_add_right _ _) hForestWords7
      ⟨by dsimp only [H, table, tableAt]; omega,
       by dsimp only [H, table, tableAt]; omega,
       by dsimp only [H, table, tableAt]; omega⟩
      hArcWords7
      (by dsimp only [H, table, tableAt, forest]
          exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 16) hTblBounds.2)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      hSource7 (by rw [ownerSlice.data_size, hOrigSz])
      (by exact Nat.le_refl _)
      (by exact Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_le (by decide : RamForestProgram.Sweep.slNext < RamOwnerLookupPlacement.firstCell)
              (Nat.le_trans (Nat.le_add_right _ _) (RamOwnerLookupPlacement.table_before_ranks (m := (S.ramQuotient d).arcCount) large)))
            (Nat.le_trans (ranksBase_le_labelsBase _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hTblBounds.2
                (by dsimp only [H, staged, table, tableAt, forest]
                    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))))
      ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 16)) (Nat.le_of_lt hPinLtF.2.2.1))
         (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
       Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 16)) (Nat.le_of_lt hPinLtF.2.2.2))
         (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
      ⟨hlocalPins.2.2.2.1, hlocalPins.2.2.2.2⟩
      hLocalIn7' hLocalWork7' hExitROM.1 hExitROM.2.1 hExitROM.2.2.1 hExitROM.2.2.2.1 hExitROM.2.2.2.2
      graphInput t7 hSliceCfg7 hSim7 hExitRel hExitRoom
  obtain ⟨banks⟩ := hbanks
  have hPreRowFrame (i : Fin 6) : t8.data[row.base + i.val]? = t6.data[row.base + i.val]? := by
    rw [ht8Out (row.base + i.val) (.inl (by have := i.isLt; omega))]
    exact hFrame7 _ (by have := hpinDisj.2.1; have := i.isLt; omega)
      (by have := hpinDisj.2.2.1; have := i.isLt; omega)
      (by have := i.isLt; omega) (by have := i.isLt; omega)
  have hPreArgsFrame (k : Nat) (hk : k < 11) : t8.data[slots.args + k]? = t6.data[slots.args + k]? := by
    rw [ht8Out (slots.args + k) (.inl (by omega))]
    exact hFrame7 _ (by have := hpinDisj.2.2.2.1; omega)
      (by have := hpinDisj.2.2.2.2.1; omega) (by omega) (by omega)
  have hRow6_8 : ∀ i : Fin 6, atCell t6.data (row.base + i.val)
      (iterSavedVals cursor ownerCap (payloadSize H N) d.val dirBase inBase i) := hRow6All
  have hMeta6_8 : RamOwnerCallEntry.MetadataAt t6.data slots.args m := hMeta6
  have hRelRoom : pre.size + 33 + 26 +
      (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow)
        ctrl row slots pins stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code).size +
      4 * (RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
        wide100 pins.localInput pins.localWork).size + 13 < code.size := by
    rw [preLookupCut_eq] at hReloadRoom
    exact hReloadRoom
  obtain ⟨t9, hs9, ht9pc, ht9data, hMeta9, hWidth9, hReloadRegs⟩ :=
    reload_after_exit_disjoint row graphInput ⟨16, Nat.lt_trans (by decide : 16 < 5969) wide5969⟩
      (hs7.append hs8) ht8pc hPreRowFrame hReloadPl hRelRoom _ hRow6_8 hPreArgsFrame hMeta6_8
  have hAfterForest : labelsBase H.vertexCount H.arcCount + H.vertexCount ≤
      tableAt forest w.wordCount H.arcCount + 16 + stageCap.val := by
    have := hTblBounds.2
    dsimp only [H, tableAt, forest] at *; omega
  have hAfterExit : (tableAt forest w.wordCount H.arcCount + 16 + stageCap.val) + 19 * N + 6 * H.vertexCount ≤
      m.floor := by
    rw [hmEq]; dsimp only [H, offset, staged, table, words]; rw [hwWords]; exact Nat.le_refl _
  have hArena : m.floor + extraWords C.built.bundle.F.size + 16 + payloadSize H C.built.bundle.F.size ≤ ownerCap := by
    have hcnt : C.built.bundle.F.size = N := C.built.bundle.G.size_eq
    have h2 := (harenaFit N D hNLe h2D_le).2
    rw [hcnt, hmEq]; dsimp only [H, offset, staged, table, tableAt, forest, words] at h2 ⊢; exact h2
  have hWorkSlice9 (j : Nat) (hj : j < ownerCap) : t9.data[cursor - ownerCap + j]? = data8[j]? := by
    rw [ht9data]; exact ht8In j hj
  have hFrame9 (j : Nat) (hj1 : j < cursor - ownerCap ∨ cursor ≤ j)
      (hj2 : j < ctrl.base ∨ ctrl.base + 3 ≤ j)
      (hj3 : j < row.base ∨ row.base + 6 ≤ j)
      (hj4 : j < slots.args ∨ slots.args + 11 ≤ j)
      (hj5 : j ≠ pins.graphInput.val) (hj6 : j ≠ pins.graphWork.val) :
      t9.data[j]? = s.data[j]? := by
    rw [ht9data, ht8Out j (hj1.elim .inl (fun h => .inr (by omega))),
      hFrame7 j hj5 hj6 (by rcases hj1 with h | h <;> omega) (by rcases hj1 with h | h <;> omega)]
    exact hFrame6 j hj1 hj2 hj3 hj4
  have hRawWords9 (j : Nat) (hj : j < ownerIn) : t9.data[inBase + j]? = rawInput.words[j]? := by
    rw [ht9data, ht8Out (inBase + j)
      (hinApart.elim (fun h => .inl (by omega))
        (fun h => .inr (by
          have h2 := (harenaFit N D hNLe h2D_le).1
          dsimp only [H, offset0, tableAt, forest, words] at h2 ⊢; omega)))]
    have noG1 : inBase + j ≠ pins.graphInput.val := by have := hpinBelowIn.1; omega
    have noG2 : inBase + j ≠ pins.graphWork.val := by have := hpinBelowIn.2; omega
    have noL1 : inBase + j ≠ cursor - ownerCap + pins.localInput.val := by
      rcases hinApart with h | h <;> omega
    have noL2 : inBase + j ≠ cursor - ownerCap + pins.localWork.val := by
      rcases hinApart with h | h <;> omega
    rw [hFrame7 _ noG1 noG2 noL1 noL2]
    exact hRawWords6 j hj
  have hReloadVal (i : Fin 6) : (reg t9 (liftReg (RamOwnerCallEntry.lookupResumeReg i))).val =
      iterSavedVals cursor ownerCap (payloadSize H N) d.val dirBase inBase i := hReloadRegs i
  have hcntF : C.built.bundle.F.size = N := C.built.bundle.G.size_eq
  have hAfterForest' : labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
      (S.ramQuotient d).vertexCount ≤ offset0 := by
    exact hAfterForest
  let mFloor : Nat := offset0 + 19 * N + 6 * H.vertexCount
  have hMFloor : m.floor = mFloor := by
    rw [hmEq]; dsimp only [H, mFloor, offset0, tableAt, forest]; rw [hwWords]
  have hAfterExit' : offset0 + 19 * N + 6 * H.vertexCount ≤ mFloor := Nat.le_refl _
  have hArena' : mFloor + extraWords C.built.bundle.F.size + 16 + payloadSize H C.built.bundle.F.size ≤ ownerCap := by
    rw [← hMFloor]; exact hArena
  have hMeta9' : RamOwnerCallEntry.MetadataAt t9.data slots.args
      ⟨H.vertexCount, H.arcCount, C.built.bundle.F.size, mFloor, banks.bases.start,
        banks.records.base.val, max N g.vertexCount⟩ := by
    have hmEq' : m = ⟨H.vertexCount, H.arcCount, C.built.bundle.F.size, mFloor, banks.bases.start,
        banks.records.base.val, max N g.vertexCount⟩ := by
      have hB := banks.basesStart
      have hR := banks.recordsStart
      rw [hmEq, hcntF, hB, hR]; dsimp only [H, mFloor, offset0, tableAt, forest]; rw [hwWords]
    rw [← hmEq']; exact hMeta9
  have hw9Bound : wPre + (38 + w8 + 13) ≤
      100000 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) := by
    have hL1 : 1 ≤ OracleContract.L H.vertexCount := OracleContract.one_le_L H.vertexCount
    have hV3 : 3 ≤ H.vertexCount := large
    have hNLe' : N ≤ H.vertexCount + 1 := hNLe
    have h2D' : 2 * D ≤ H.arcCount := h2D_le
    have hww' : w.wordCount = 3 * D + 3 * H.vertexCount + 2 * N + 3 := hwWords
    have hw8' : w8 ≤ 4 * (12000 * (H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount +
        6 * (H.vertexCount + 4 * N + 3 * H.arcCount) + 150) := hw8Le
    have hVL : H.vertexCount + H.arcCount + 1 ≤
        (H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount :=
      Nat.le_mul_of_pos_right _ hL1
    have hpreSum : (H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount ≤
        (H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount :=
      Nat.mul_le_mul_right _ (by omega)
    have hRem : 4 * 3 + 16 + (6 * (w.wordCount + 3 * H.arcCount) + 137) + 61 + 1 + 59 +
        (38 + 4 * (6 * (H.vertexCount + 4 * N + 3 * H.arcCount) + 150) + 13) ≤
        5384 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) := by
      have hlin : 4 * 3 + 16 + (6 * (w.wordCount + 3 * H.arcCount) + 137) + 61 + 1 + 59 +
          (38 + 4 * (6 * (H.vertexCount + 4 * N + 3 * H.arcCount) + 150) + 13) ≤
          5384 * (H.vertexCount + H.arcCount + 1) := by
        omega
      exact Nat.le_trans hlin (Nat.mul_le_mul_left _ hVL)
    calc
      wPre + (38 + w8 + 13)
          ≤ (4 * (11654 * ((H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount) + 3) +
              16 + (6 * (w.wordCount + 3 * H.arcCount) + 137) + 61 + 1 + 59) +
            (38 + 4 * (12000 * (H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount +
              6 * (H.vertexCount + 4 * N + 3 * H.arcCount) + 150) + 13) := Nat.add_le_add hwPre (by omega)
      _ = 46616 * ((H.vertexCount + H.arcCount) * OracleContract.L H.vertexCount) +
            48000 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) +
            (4 * 3 + 16 + (6 * (w.wordCount + 3 * H.arcCount) + 137) + 61 + 1 + 59 +
              (38 + 4 * (6 * (H.vertexCount + 4 * N + 3 * H.arcCount) + 150) + 13)) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      _ ≤ 46616 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) +
            48000 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) +
            5384 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hpreSum) (Nat.le_refl _)) hRem
      _ = 100000 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) := by
          omega
  refine ⟨t9, wPre + (38 + w8 + 13), rank, F, origin, data8, sweep, hRankArc, C, banks,
    hw9Bound, hNLe, ?_, hsPre.append hs9, ?_, ?_, hdata8Sz, hWorkSlice9, hFrame9,
    hRawWords9, hAfterForest', hAfterExit', hArena', hMeta9', hReloadVal, hWidth9⟩
  · exact h2D_le
  · dsimp only [lookupEntry]
    rw [ht9pc, preLookupCut_eq]
  · exact hwWords

/-- Execute the pre-retain portion (`t0 -> t9`) of one large-owner iteration in `preProgram`:
builds the counted forest, stages banks/labels/arcs, computes runtime metadata, runs exit
summary construction in the owner slice, and stops at `preProgram.size - after.size` (`lookupReload` exit)
ready for a direct 16-register `buildFromRegisters` + `retainFromRegisters` handoff. -/
theorem run_pre_retain {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    (flat : (S.ramQuotient d).IsFlat) (acyclic : (S.ramQuotient d).IsAcyclic)
    (large : 3 ≤ (S.ramQuotient d).vertexCount)
    (width : 1 + 18 * (S.ramQuotient d).vertexCount < 2 ^ bits)
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap) (pins : Pins bits)
    (stageCap : Word bits) (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits)
    (after : Program Graph) (last : 0 < after.size)
    (graphInput : Input Graph) (s : State Graph)
    (rawInput : Input (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw))
    (raw : RamForestProgram.RawBuild.RawQuotientInput (RamQuotientSources.smallInput rawInput) (S.ramQuotient d))
    {src head tail dirBase cursor inBase : Nat}
    (hits : IterSlotsAt s.data it (cursor - ownerCap) src head tail
      (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount
      (cursor - ownerCap + (labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (S.ramQuotient d).vertexCount))
      (cursor - ownerCap + rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount)
      g.vertexCount d.val dirBase (rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount) 0)
    (hsaved : SavedAt s.data row cursor ownerCap inBase)
    (hdisjCtrl : (ctrl.base + 3 ≤ it.base ∨ it.base + 13 ≤ ctrl.base) ∧
      (ctrl.base + 3 ≤ row.base ∨ row.base + 6 ≤ ctrl.base))
    (hctrlSlots : ctrl.base + 3 ≤ slots.args ∨ slots.args + 11 ≤ ctrl.base)
    (hctrlBelow : ctrl.base + 3 ≤ cursor - ownerCap)
    (hrowBelow : row.base + 6 ≤ slots.args)
    (hargsDir : slots.args + 11 ≤ dirBase + 2 * d.val)
    (hdirBelowIn : dirBase + 2 * d.val + 2 ≤ inBase)
    (hdirBelowWork : dirBase + 2 * d.val + 2 ≤ cursor - ownerCap)
    (hitBelow : it.base + 13 ≤ cursor - ownerCap)
    (hsrcBelow : src + (S.ramQuotient d).arcCount ≤ cursor - ownerCap ∧
      head + (S.ramQuotient d).arcCount ≤ cursor - ownerCap ∧
      tail + (S.ramQuotient d).arcCount ≤ cursor - ownerCap)
    (hinApart : inBase + ownerIn ≤ cursor - ownerCap ∨ cursor ≤ inBase)
    (hinDisjCtrl : ctrl.base + 3 ≤ inBase ∨ inBase + ownerIn ≤ ctrl.base)
    (hinDisjRow : row.base + 6 ≤ inBase ∨ inBase + ownerIn ≤ row.base)
    (hinDisjSlots : slots.args + 11 ≤ inBase ∨ inBase + ownerIn ≤ slots.args)
    (hrawCap : rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
      (1 + 18 * (S.ramQuotient d).vertexCount) + 3 * (S.ramQuotient d).arcCount ≤ ownerCap)
    (hcursorFits : cursor ≤ outerCap) (havailable : ownerCap ≤ cursor)
    (hcfg : SliceConfig (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw) Graph
      pins.graphInput pins.graphWork inBase (cursor - ownerCap) rawInput s.data)
    (hpinBelow : pins.graphInput.val < cursor - ownerCap ∧ pins.graphWork.val < cursor - ownerCap)
    (hpinBelowIn : pins.graphInput.val < inBase ∧ pins.graphWork.val < inBase)
    (hpinDisj : pins.graphInput.val ≠ pins.graphWork.val ∧
      (pins.graphInput.val < row.base ∨ row.base + 6 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < row.base ∨ row.base + 6 ≤ pins.graphWork.val) ∧
      (pins.graphInput.val < slots.args ∨ slots.args + 11 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < slots.args ∨ slots.args + 11 ≤ pins.graphWork.val) ∧
      (pins.graphInput.val < dirBase + 2 * d.val ∨ dirBase + 2 * d.val + 2 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < dirBase + 2 * d.val ∨ dirBase + 2 * d.val + 2 ≤ pins.graphWork.val))
    (hlocalPins : pins.localInput.val < ranksBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ∧
      pins.localWork.val < ranksBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ∧
      pins.localInput.val ≠ pins.localWork.val ∧ pins.localInput.val ≠ slNext ∧ pins.localWork.val ≠ slNext)
    (hstageCap : 4 + (S.ramQuotient d).vertexCount + 4 * ((S.ramQuotient d).vertexCount + 1) +
      3 * (S.ramQuotient d).arcCount ≤ stageCap.val)
    (hexitCap : RamProgram.ExitSummaryBuild.exitWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ≤ exitCap)
    (harcsAt : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell s.data (src + k) a.srcLocal ∧ atCell s.data (head + k) a.headLocal ∧
      atCell s.data (tail + k) a.tailEntry)
    (harenaFit : ∀ N D : Nat, N ≤ (S.ramQuotient d).vertexCount + 1 → 2 * D ≤ (S.ramQuotient d).arcCount →
      let table := rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (3 * D + 3 * (S.ramQuotient d).vertexCount + 2 * N + 3) + 3 * (S.ramQuotient d).arcCount
      let offset := table + 16 + stageCap.val
      let floor := offset + 19 * N + 6 * (S.ramQuotient d).vertexCount
      offset + exitCap ≤ ownerCap ∧
        floor + extraWords N + 16 + payloadSize (S.ramQuotient d) N ≤ ownerCap)
    (hpc : s.pc = before.size) :
    let H := S.ramQuotient d
    let code := preProgram (hi := hi) (hw := hw) (hn := hn) before it ctrl row row slots pins stageCap word wide5969 after
    ∃ (t9 : State Graph) (work9 : Nat) (rank : ForestHead.Vertex H → Nat) (F : JumpForest)
      (origin data8 : Array (Word bits)) (sweep : CompletedSweep H rank F origin)
      (rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v)
      (C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank sweep.large
        sweep.reader (RamStaticReaderBridge.denseRank S) rankArc flat bits g.vertexCount)
      (banks : Banks sweep C data8 (tableAt (rawWorkCap H.vertexCount H.arcCount)
        (packWordColumns sweep.reader width).wordCount H.arcCount + 16 + stageCap.val)),
      let w := packWordColumns sweep.reader width
      let N := sweep.reader.out.tables.next
      let D := ((w.dictionary[0]?).map Fin.val).getD 0
      let forest := rawWorkCap H.vertexCount H.arcCount
      let table := tableAt forest w.wordCount H.arcCount
      let offset := table + 16 + stageCap.val
      let mFloor := offset + 19 * N + 6 * H.vertexCount
      work9 ≤ 100000 * ((H.vertexCount + H.arcCount + 1) * OracleContract.L H.vertexCount) ∧
      N ≤ H.vertexCount + 1 ∧ 2 * D ≤ H.arcCount ∧
      Steps code graphInput work9 s t9 ∧
      t9.pc = code.size - after.size ∧
      w.wordCount = 3 * D + 3 * H.vertexCount + 2 * N + 3 ∧
      data8.size = ownerCap ∧
      (∀ j < ownerCap, t9.data[cursor - ownerCap + j]? = data8[j]?) ∧
      (∀ j, (j < cursor - ownerCap ∨ cursor ≤ j) →
        (j < ctrl.base ∨ ctrl.base + 3 ≤ j) →
        (j < row.base ∨ row.base + 6 ≤ j) →
        (j < slots.args ∨ slots.args + 11 ≤ j) →
        j ≠ pins.graphInput.val → j ≠ pins.graphWork.val →
        t9.data[j]? = s.data[j]?) ∧
      (∀ j < ownerIn, t9.data[inBase + j]? = rawInput.words[j]?) ∧
      labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ offset ∧
      offset + 19 * N + 6 * H.vertexCount ≤ mFloor ∧
      mFloor + extraWords C.built.bundle.F.size + 16 + payloadSize H C.built.bundle.F.size ≤ ownerCap ∧
      RamOwnerCallEntry.MetadataAt t9.data slots.args
        ⟨H.vertexCount, H.arcCount, C.built.bundle.F.size, mFloor, banks.bases.start,
          banks.records.base.val, max N g.vertexCount⟩ := by
  intro H code
  let pre := preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969
  obtain ⟨hPayPl', hArgsPl', hPrepInst', hExitRel', hReloadPl', hCutLtCode, hCodeSz⟩ :=
    RamOwnerGraphROM.preRetain_with_entry_correct (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      pre row slots ctrl pins stageCap wide5969 after last
  obtain ⟨suf, hcodePre, hsufPos⟩ :=
    RamOwnerGraphROM.preRetain_with_entry_prefix (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      pre row slots ctrl pins stageCap wide5969 after last
  have hCodeEq : code = RamOwnerGraphROM.preRetain_with_entry (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      pre row slots ctrl pins stageCap wide5969 after := by
    simp only [code, preProgram, pre]
  have hCutLtCode' : preLookupCut (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      before it ctrl row row slots pins stageCap word wide5969 < code.size := by
    rw [hCodeEq, preLookupCut_eq]
    exact hCutLtCode
  obtain ⟨t9, work9, rank, F, origin, data8, sweep, hRankArc, C, banks, hw9, hNLe, h2D_le, hs9, ht9pc, hwWords,
      hdata8Sz, hWorkSlice9, hFrame9, hRawWords9, hAF, hAE, hAr, hMeta9, _, _⟩ :=
    run_pre_retain_aux S d flat acyclic large width before it ctrl row slots pins stageCap
      word wide5969 code suf hsufPos (hCodeEq ▸ hcodePre)
      (hCodeEq ▸ hPayPl') (hCodeEq ▸ hArgsPl') (hCodeEq ▸ hPrepInst') (hCodeEq ▸ hExitRel') (hCodeEq ▸ hReloadPl')
      hCutLtCode'
      graphInput s rawInput raw hits hsaved hdisjCtrl hctrlSlots hctrlBelow hrowBelow hargsDir hdirBelowIn hdirBelowWork
      hitBelow hsrcBelow hinApart hinDisjCtrl hinDisjRow hinDisjSlots hrawCap hcursorFits havailable hcfg
      hpinBelow hpinBelowIn hpinDisj hlocalPins hstageCap hexitCap harcsAt harenaFit hpc
  refine ⟨t9, work9, rank, F, origin, data8, sweep, hRankArc, C, banks,
    hw9, hNLe, h2D_le, hs9, ?_, hwWords, hdata8Sz, hWorkSlice9, hFrame9, hRawWords9, hAF, hAE, hAr, hMeta9⟩
  change t9.pc = _ at ht9pc
  rw [ht9pc, show preLookupCut (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      before it ctrl row row slots pins stageCap word wide5969 =
    code.size - after.size by
    rw [preLookupCut_eq, hCodeEq, hCodeSz]; dsimp only [pre]; omega]

/-- Execute one complete large-owner iteration in the graph-arena ROM (`program`):
builds the fresh counted proper-loss forest, stages it with source labels/arcs,
computes runtime metadata/controls/caller slots, runs exit summary construction in the
owner slice, constructs the resident lookup tables, and retains the descriptor/view pair
at `dirBase + 2 * d` and `dirBase + 2 * d + 1`. -/
theorem run_complete_iter {ownerIn ownerCap exitCap : Nat}
    {hi : ownerIn ≤ 2 ^ bits} {hw : ownerCap ≤ 2 ^ bits} {hn : exitCap ≤ 2 ^ bits}
    {mem : Array (Word bits)} {treeBase : Nat}
    {g : Digraph} {root : Fin g.vertexCount} {dense : List (Fin g.vertexCount)}
    (S : StaticTreeSlice mem treeBase g root dense) (d : Fin dense.length)
    (flat : (S.ramQuotient d).IsFlat) (acyclic : (S.ramQuotient d).IsAcyclic)
    (large : 3 ≤ (S.ramQuotient d).vertexCount)
    (width : 1 + 18 * (S.ramQuotient d).vertexCount < 2 ^ bits)
    (before : Program Graph) (it : IterSlots outerCap) (ctrl : Control outerCap)
    (row : LookupResumeRow outerCap) (slots : Slots bits outerCap) (pins : Pins bits)
    (stageCap : Word bits) (word : outerCap < 2 ^ bits) (wide5969 : 5969 < 2 ^ bits)
    (after : Program Graph) (last : 0 < after.size)
    (graphInput : Input Graph) (s : State Graph)
    (rawInput : Input (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw))
    (raw : RamForestProgram.RawBuild.RawQuotientInput (RamQuotientSources.smallInput rawInput) (S.ramQuotient d))
    {src head tail dirBase cursor inBase : Nat}
    (hits : IterSlotsAt s.data it (cursor - ownerCap) src head tail
      (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount
      (cursor - ownerCap + (labelsBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (S.ramQuotient d).vertexCount))
      (cursor - ownerCap + rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount)
      g.vertexCount d.val dirBase (rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount) 0)
    (hsaved : SavedAt s.data row cursor ownerCap inBase)
    (hdisjCtrl : (ctrl.base + 3 ≤ it.base ∨ it.base + 13 ≤ ctrl.base) ∧
      (ctrl.base + 3 ≤ row.base ∨ row.base + 6 ≤ ctrl.base))
    (hctrlSlots : ctrl.base + 3 ≤ slots.args ∨ slots.args + 11 ≤ ctrl.base)
    (hctrlBelow : ctrl.base + 3 ≤ cursor - ownerCap)
    (hrowBelow : row.base + 6 ≤ slots.args)
    (hargsDir : slots.args + 11 ≤ dirBase + 2 * d.val)
    (hdirBelowIn : dirBase + 2 * d.val + 2 ≤ inBase)
    (hdirBelowWork : dirBase + 2 * d.val + 2 ≤ cursor - ownerCap)
    (hitBelow : it.base + 13 ≤ cursor - ownerCap)
    (hsrcBelow : src + (S.ramQuotient d).arcCount ≤ cursor - ownerCap ∧
      head + (S.ramQuotient d).arcCount ≤ cursor - ownerCap ∧
      tail + (S.ramQuotient d).arcCount ≤ cursor - ownerCap)
    (hinApart : inBase + ownerIn ≤ cursor - ownerCap ∨ cursor ≤ inBase)
    (hinDisjCtrl : ctrl.base + 3 ≤ inBase ∨ inBase + ownerIn ≤ ctrl.base)
    (hinDisjRow : row.base + 6 ≤ inBase ∨ inBase + ownerIn ≤ row.base)
    (hinDisjSlots : slots.args + 11 ≤ inBase ∨ inBase + ownerIn ≤ slots.args)
    (hrawCap : rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
      (1 + 18 * (S.ramQuotient d).vertexCount) + 3 * (S.ramQuotient d).arcCount ≤ ownerCap)
    (hcursorFits : cursor ≤ outerCap) (havailable : ownerCap ≤ cursor)
    (hcfg : SliceConfig (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw) Graph
      pins.graphInput pins.graphWork inBase (cursor - ownerCap) rawInput s.data)
    (hpinBelow : pins.graphInput.val < cursor - ownerCap ∧ pins.graphWork.val < cursor - ownerCap)
    (hpinBelowIn : pins.graphInput.val < inBase ∧ pins.graphWork.val < inBase)
    (hpinDisj : pins.graphInput.val ≠ pins.graphWork.val ∧
      (pins.graphInput.val < row.base ∨ row.base + 6 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < row.base ∨ row.base + 6 ≤ pins.graphWork.val) ∧
      (pins.graphInput.val < slots.args ∨ slots.args + 11 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < slots.args ∨ slots.args + 11 ≤ pins.graphWork.val) ∧
      (pins.graphInput.val < dirBase + 2 * d.val ∨ dirBase + 2 * d.val + 2 ≤ pins.graphInput.val) ∧
      (pins.graphWork.val < dirBase + 2 * d.val ∨ dirBase + 2 * d.val + 2 ≤ pins.graphWork.val))
    (hlocalPins : pins.localInput.val < ranksBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ∧
      pins.localWork.val < ranksBase (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ∧
      pins.localInput.val ≠ pins.localWork.val ∧ pins.localInput.val ≠ slNext ∧ pins.localWork.val ≠ slNext)
    (hstageCap : 4 + (S.ramQuotient d).vertexCount + 4 * ((S.ramQuotient d).vertexCount + 1) +
      3 * (S.ramQuotient d).arcCount ≤ stageCap.val)
    (hexitCap : RamProgram.ExitSummaryBuild.exitWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount ≤ exitCap)
    (harcsAt : ∀ (k : Nat) (hk : k < (S.emittedArcs d).length),
      let a := (countingSortedArcs (1 + (S.childSlice d).length) (S.emittedArcs d))[k]'(by
        rw [countingSortedArcs_length _ (fun x hx => (S.emittedArc_bounds d hx).2.1)]; exact hk)
      atCell s.data (src + k) a.srcLocal ∧ atCell s.data (head + k) a.headLocal ∧
      atCell s.data (tail + k) a.tailEntry)
    (harenaFit : ∀ N D : Nat, N ≤ (S.ramQuotient d).vertexCount + 1 →
      let table := rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
        (3 * D + 3 * (S.ramQuotient d).vertexCount + 2 * N + 3) + 3 * (S.ramQuotient d).arcCount
      let offset := table + 16 + stageCap.val
      let floor := offset + 19 * N + 6 * (S.ramQuotient d).vertexCount
      offset + exitCap ≤ ownerCap ∧
        floor + extraWords N + 16 + payloadSize (S.ramQuotient d) N ≤ ownerCap)
    (hendWord : g.vertexCount < 2 ^ bits)
    (hpc : s.pc = before.size) :
    let H := S.ramQuotient d
    let code := program (hi := hi) (hw := hw) (hn := hn) before it ctrl row row slots pins stageCap word wide5969 after
    ∃ (t : State Graph) (work payload : Nat) (rank : ForestHead.Vertex H → Nat) (F : JumpForest)
      (origin dataOut : Array (Word bits)) (sweep : CompletedSweep H rank F origin)
      (rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v)
      (C : ActualSealedContract H sweep.rows sweep.order sweep.orderSize rank sweep.large
        sweep.reader (RamStaticReaderBridge.denseRank S) rankArc flat bits g.vertexCount)
      (banks : Banks sweep C dataOut (tableAt (rawWorkCap H.vertexCount H.arcCount)
        (packWordColumns sweep.reader width).wordCount H.arcCount + 16 + stageCap.val))
      (built : State (RamWeightedSlices.outerLayout bits ownerIn ownerCap hi hw)),
      let N := sweep.reader.out.tables.next
      let forest := rawWorkCap H.vertexCount H.arcCount
      let table := tableAt forest (packWordColumns sweep.reader width).wordCount H.arcCount
      let offset := table + 16 + stageCap.val
      let floor := offset + 19 * N + 6 * H.vertexCount
      let geo := geometry banks (by
        have hTb := (RamOwnerLiveStage.table_bounds (m := H.arcCount) large).2
        dsimp only [H, table, forest, tableAt] at hTb ⊢; omega) (by dsimp only [floor, offset]; exact Nat.le_refl _)
      let X := fromFloor H C.built.bundle.F floor banks.bases.start banks.records.base.val sweep.large
        (Occurrence.ActualBuiltBank.numbering C.built).positive banks.forestColumns.occupied
        geo.columns geo.maps (Nat.le_trans (by decide : 22 ≤ 33) geo.basesAbove) geo.baseEnd
        (by have h2 := (harenaFit N ((((packWordColumns sweep.reader width).dictionary[0]?).map Fin.val).getD 0)
              sweep.reader.index.ok.2.1).2
            have hwLen : (packWordColumns sweep.reader width).wordCount =
                RamOwnerSourceCopy.forestWords
                  ((((packWordColumns sweep.reader width).dictionary[0]?).map Fin.val).getD 0)
                  H.vertexCount N :=
              RamOwnerSourceCopy.packed_forestWords sweep.reader width
            unfold RamOwnerSourceCopy.forestWords at hwLen
            have hcnt : C.built.bundle.F.size = N := C.built.bundle.G.size_eq
            dsimp only [H, floor, offset, table, forest, tableAt] at hwLen h2 ⊢
            have h2a : rawWorkCap (S.ramQuotient d).vertexCount (S.ramQuotient d).arcCount +
                (3 * ((((packWordColumns sweep.reader width).dictionary[0]?).map Fin.val).getD 0) +
                  3 * (S.ramQuotient d).vertexCount + 2 * N + 3) +
                3 * (S.ramQuotient d).arcCount + 16 + stageCap.val +
                19 * N + 6 * (S.ramQuotient d).vertexCount + extraWords N ≤ ownerCap :=
              Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) h2)
            rw [hwLen, hcnt]
            simpa only [Nat.add_assoc] using h2a)
        (Nat.lt_of_le_of_lt (Nat.le_trans havailable hcursorFits) word)
      payload = payloadSize H N ∧
      payload ≤ 43950 * H.vertexCount ∧
      Steps code graphInput work s t ∧
      t.pc = (program (hi := hi) (hw := hw) (hn := hn) before it ctrl row row slots pins stageCap word wide5969 after).size - after.size ∧
      (reg t 7).val = cursor - payload - 16 ∧ (reg t 9).val = d.val ∧
      atCell t.data (dirBase + 2 * d.val) (cursor - payload - 16) ∧
      atCell t.data (dirBase + 2 * d.val + 1) (cursor - payload) ∧
      RamQuotientResident.Prepared C.built X.C X.A X.L X.K
        (Nat.lt_trans (by decide : 16 < 5950) (Nat.lt_trans (by decide : 5950 < 5969) wide5969))
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.drops.fits)
          (Nat.lt_of_le_of_lt (Nat.le_trans havailable hcursorFits) word))
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) X.C.weighted.lower.fits)
          (Nat.lt_of_le_of_lt (Nat.le_trans havailable hcursorFits) word))
        (max N g.vertexCount) banks.bases.start built ∧
      Descriptors t.data (cursor - payload - 16) (lookupSpans X) ∧
      RetainedView built.data t.data (cursor - payload) (lookupSpans X) := by
  intro H code
  let pre := preMetadata (hi := hi) (hw := hw) before it ctrl row pins stageCap word wide5969
  obtain ⟨hPayPl, hArgsPl, hPrepInst, hExitRel, hReloadPl, hLookupPl, hWorkInst, hResPl, hRoomRes, hCodeSz⟩ :=
    RamOwnerGraphROM.program_with_entry_correct (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      pre row slots ctrl pins stageCap wide5969 after last
  obtain ⟨suf, hsufPos, hcodePre⟩ :=
    graphROM_tail_eq (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      pre row slots ctrl pins stageCap wide5969 after last
  have hReloadRoom : preLookupCut (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      before it ctrl row row slots pins stageCap word wide5969 < code.size := by
    change preLookupCut (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
        before it ctrl row row slots pins stageCap word wide5969 <
      (RamOwnerGraphROM.program_with_entry (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
        pre row slots ctrl pins stageCap wide5969 after).size
    rw [hCodeSz, preLookupCut_eq]
    dsimp only [pre]
    omega
  obtain ⟨t9, w9, rank, F, origin, data8, sweep, hRankArc, C, banks, _, _, _,
      hs9, ht9pc, hwWords, hdata8Sz, hWorkSlice9, _, hRawWords9, hAfterForest', hAfterExit', hArena',
      hMeta9', hReloadVal, hWidth9⟩ :=
    run_pre_retain_aux S d flat acyclic large width before it ctrl row slots pins stageCap
      word wide5969 code suf hsufPos hcodePre hPayPl hArgsPl hPrepInst hExitRel hReloadPl hReloadRoom
      graphInput s rawInput raw hits hsaved hdisjCtrl hctrlSlots hctrlBelow hrowBelow hargsDir hdirBelowIn
      hdirBelowWork hitBelow hsrcBelow hinApart hinDisjCtrl hinDisjRow hinDisjSlots hrawCap hcursorFits
      havailable hcfg hpinBelow hpinBelowIn hpinDisj hlocalPins hstageCap hexitCap harcsAt
      (fun N D hN _ => harenaFit N D hN) hpc
  have hownerWord : ownerCap < 2 ^ bits := Nat.lt_of_le_of_lt (Nat.le_trans havailable hcursorFits) word
  have wide5950 : 5950 < 2 ^ bits := Nat.lt_trans (by decide : 5950 < 5969) wide5969
  have hCodeLen : code.size = pre.size + 33 + 26 +
      (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow)
        ctrl row slots pins stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code).size +
      4 * (RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
        (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) wide5950)) pins.localInput pins.localWork).size +
      13 + 35 +
      (RamOwnerBuildRetain.program (hi := hi) (hw := hw) (oi := oi) (ow := ow)
        slots.inputPin slots.workPin wide5950 (argBase := slots.args) (slots.argFits ow)).size +
      4 + after.size := by
    change (RamOwnerGraphROM.program_with_entry (oi := oi) (ow := ow) (hi := hi) (hw := hw) (hn := hn)
      pre row slots ctrl pins stageCap wide5969 after).size = _
    exact hCodeSz
  have hcntF : C.built.bundle.F.size = sweep.reader.out.tables.next := C.built.bundle.G.size_eq
  have hLR3 : liftReg (RamOwnerCallEntry.lookupResumeReg ⟨3, by decide⟩) = liftReg 9 := by decide
  have hLR4 : liftReg (RamOwnerCallEntry.lookupResumeReg ⟨4, by decide⟩) = liftReg 10 := by decide
  have hLR5 : liftReg (RamOwnerCallEntry.lookupResumeReg ⟨5, by decide⟩) = liftReg 13 := by decide
  have ht9pc' : t9.pc = pre.size + 33 + 26 +
      (RamOwnerPrefixSources.graphCode (RamOwnerExitEntry.program (hi := oi) (hw := ow)
        ctrl row slots pins stageCap (Nat.lt_trans (by decide : 16 < 5969) wide5969)).code).size +
      4 * (RamOwnerExitROM.program (hi := hi) (hw := hw) (Nat.le_of_lt stageCap.isLt) hn
        (Nat.le_of_lt (Nat.lt_trans (by decide : 100 < 5950) wide5950)) pins.localInput pins.localWork).size + 13 := by
    rw [ht9pc, preLookupCut_eq]
  obtain ⟨t10, built, w10, hpayBound, _, hs10, ht10pc, hr10_7, hr10_9, _, _, hdir0, hdir1, hprep, hdesc, hret⟩ :=
    RamOwnerExitHandoff.run_from_banks banks slots rawInput raw hdata8Sz hAfterForest' hAfterExit' hArena'
      hownerWord hendWord wide5950 graphInput t9 code ht9pc' (by rw [hCodeLen]; omega)
      hLookupPl hWorkInst hResPl (by rw [hCodeLen]; omega) havailable hcursorFits hcfg.inFit hinApart
      hargsDir hdirBelowIn hdirBelowWork hRawWords9 hWorkSlice9 hMeta9'
      (by simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg, liftReg] using hReloadVal 0)
      (by simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg, liftReg] using hReloadVal 1)
      (by simpa [iterSavedVals, RamOwnerCallEntry.lookupResumeReg, liftReg, hcntF] using hReloadVal 2)
      (congrArg Fin.val hWidth9)
      (by have h := hReloadVal ⟨3, by decide⟩; rw [hLR3] at h; exact h)
      (by have h := hReloadVal ⟨4, by decide⟩; rw [hLR4] at h; exact h)
      (by have h := hReloadVal ⟨5, by decide⟩; rw [hLR5] at h; exact h)
  have ht10End : t10.pc = (program (hi := hi) (hw := hw) (hn := hn) before it ctrl row row slots pins stageCap word wide5969 after).size - after.size := by
    change t10.pc = code.size - after.size
    rw [ht10pc, hCodeLen]
    omega
  refine ⟨t10, w9 + w10, payloadSize H C.built.bundle.F.size, rank, F, origin, data8,
    sweep, hRankArc, C, banks, built, congrArg (payloadSize H) hcntF, hpayBound,
    (hs9.append hs10), ht10End, hr10_7, hr10_9, hdir0, hdir1, hprep, hdesc, hret⟩

end CompleteProgram

end PaperB.StaticLookup.RamOwnerCompleteIter
