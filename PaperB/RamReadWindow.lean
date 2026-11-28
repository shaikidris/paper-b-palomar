module

public import PaperB.RamWeightedSlices

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamReadWindow

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamDataSliceAdapter (SliceSim SliceConfig liftProgram liftProgram_run liftProgram_size liftProgram_exit liftReg)
open RamForestProgram (layout)
open RamForestProgram.Sweep (word_mem_eq_of_map_val)
open RamWeightedSlices (outerLayout Slot)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- Persistent input and per-call scratch occupy disjoint physical ranges.
The two directory cells sit outside the writable range. -/
structure Placement (read scratch : Slot workCap) (pin ptr : Word bits) (s : State M) : Prop where
  readPtr : atCell s.data pin.val read.base
  scratchPtr : atCell s.data ptr.val scratch.base
  pinOutside : pin.val < scratch.base ∨ scratch.base+scratch.words ≤ pin.val
  ptrOutside : ptr.val < scratch.base ∨ scratch.base+scratch.words ≤ ptr.val
  separate : read.base+read.words ≤ scratch.base ∨ scratch.base+scratch.words ≤ read.base

def localLayout (read scratch : Slot workCap) (cap : workCap ≤ 2 ^ bits) : Layout bits :=
  layout bits read.words scratch.words (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) read.fits) cap)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) scratch.fits) cap)

def localInput (read scratch : Slot workCap) (s : State M) : Input (localLayout read scratch hw) :=
  ⟨read.view s.data, read.viewSize s.data_size⟩

def localState (read scratch : Slot workCap) (s : State M) : State (localLayout read scratch hw) where
  regs := s.regs.extract 0 15
  data := scratch.view s.data
  pc := 0
  regs_size := by
    have count : s.regs.size = 16 := s.regs_size
    rw [Array.size_extract, count]
    rfl
  data_size := scratch.viewSize s.data_size

theorem localState_reg (read scratch : Slot workCap) (s : State M) (i : Fin 15) :
    reg (localState read scratch s) i = reg s (liftReg i) := by
  have count : s.regs.size = 16 := s.regs_size
  have upper : i.val < s.regs.size := by rw [count]; exact Nat.lt_trans i.isLt (by decide)
  have lower : i.val < (s.regs.extract 0 15).size := by
    rw [Array.size_extract, count]
    exact i.isLt
  have same : (s.regs.extract 0 15)[i.val]? = s.regs[i.val]? := by
    rw [Array.getElem?_extract, count, Nat.min_eq_left (by decide : 15 ≤ 16), Nat.sub_zero,
      ite_eq_left i.isLt, Nat.zero_add]
  rw [Array.getElem?_eq_getElem lower, Array.getElem?_eq_getElem upper] at same
  exact Option.some.inj same

def code {read scratch : Slot workCap} (pin ptr : Word bits)
    (query : Program (localLayout read scratch hw)) : Program M :=
  liftProgram rfl rfl pin ptr query

theorem code_size {read scratch : Slot workCap} (pin ptr : Word bits)
    (query : Program (localLayout read scratch hw)) :
    (code (hi := hi) pin ptr query).size = 4*query.size+1 :=
  liftProgram_size rfl rfl pin ptr query

theorem code_exit {read scratch : Slot workCap} (pin ptr : Word bits)
    (query : Program (localLayout read scratch hw)) :
    (code (hi := hi) pin ptr query)[4*query.size]? = some .halt :=
  liftProgram_exit rfl rfl pin ptr query

/-- Reuse a local query in the physical arena with no index extraction or
copy in the RAM code. Every local instruction costs at most four outer
instructions, plus the outer halt. -/
theorem run_inWindow (word : workCap < 2^bits) (input : Input M)
    (s : State M) (read scratch : Slot workCap) (pin ptr : Word bits)
    (P : Placement read scratch pin ptr s) (query : Program (localLayout read scratch hw))
    {work : Nat} {answer : State (localLayout read scratch hw)}
    (ran : run query (localInput read scratch s) work (localState read scratch s) =
      some ⟨answer, work⟩) :
    ∃ t used states, used ≤ 4*work+1 ∧ t.pc = 4*query.size ∧
      run (code (hi := hi) pin ptr query) input used (Phase.initial s) = some ⟨t, used⟩ ∧
      SuccessfulTrace (code (hi := hi) pin ptr query) input (Phase.initial s) states ⟨t, used⟩ ∧
      tracePeakWords input states = footprint M ∧
      (∀ r : Fin 15, reg t (liftReg r) = reg answer r) ∧
      (∀ j, j < scratch.base ∨ scratch.base+scratch.words ≤ j → t.data[j]? = s.data[j]?) := by
  let x := localState read scratch s
  let i := localInput read scratch s
  have bound (S : Slot workCap) : S.base < 2^bits := by have := S.fits; omega
  obtain ⟨pi, hp, hv⟩ := word_mem_eq_of_map_val P.readPtr
  obtain ⟨pd, hd, dv⟩ := word_mem_eq_of_map_val P.scratchPtr
  have room (a : Word bits) (v : Word bits) (h : s.data[a.val]? = some v) : a.val < workCap := by
    by_cases fits : a.val < workCap
    · exact fits
    · have size : s.data.size = workCap := s.data_size
      rw [Array.getElem?_eq_none (by omega)] at h
      cases h
  have cfg : SliceConfig (localLayout read scratch hw) M pin ptr read.base scratch.base i (Phase.initial s).data := by
    refine ⟨bound _, bound _, room _ _ hp, room _ _ hd, read.fits, scratch.fits, ?_, ?_,
      P.pinOutside, P.ptrOutside, P.separate, ?_⟩
    · rw [Phase.initial_data, hp, show pi = ⟨read.base, bound _⟩ from Fin.ext hv]
    · rw [Phase.initial_data, hd, show pd = ⟨scratch.base, bound _⟩ from Fin.ext dv]
    · exact fun _ h => (read.viewRead s.data_size h).symm
  have sim : SliceSim (subL := localLayout read scratch hw) (bigL := M) rfl rfl scratch.base 0
      (Phase.initial s).data x (Phase.initial s) := by
    refine ⟨rfl, ?_, ?_, fun _ _ => rfl⟩
    · intro r
      change s.regs[r.val]? = (s.regs.extract 0 15)[r.val]?
      have count : s.regs.size = 16 := s.regs_size
      have saved : r.val < 15 := r.isLt
      rw [Array.getElem?_extract, count, Nat.min_eq_left (by decide : 15 ≤ 16), Nat.sub_zero,
        ite_eq_left saved, Nat.zero_add]
    · exact fun _ h => (scratch.viewRead s.data_size h).symm
  obtain ⟨used, t, states, cost, exec, trace, peak, stop, regs, _, frame⟩ :=
    liftProgram_run rfl rfl query i input pin ptr read.base scratch.base work x ⟨answer, work⟩
      (Phase.initial s) ran cfg sim
  refine ⟨t, used, states, cost, stop, exec, trace, peak, ?_, frame⟩
  intro r
  have tr : r.val < t.regs.size := by
    rw [t.regs_size]
    exact Nat.lt_trans r.isLt (by change 15 < 16; decide)
  have ar : r.val < answer.regs.size := by rw [answer.regs_size]; exact r.isLt
  have eq := regs r
  rw [Array.getElem?_eq_getElem tr, Array.getElem?_eq_getElem ar] at eq
  exact Option.some.inj eq

end PaperB.StaticLookup.RamReadWindow
