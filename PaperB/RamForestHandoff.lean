module

public import PaperB.RamForestColumns

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamForestHandoff

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram.RawBuild
open RamForestProgram.Sweep (slNext word_mem_eq_of_map_val)
open ForestHead (Vertex)
open LabelledQuotient

variable {bits : Nat} {M : Layout bits}

/-- Register-supplied source and destination. The loaded count must
leave the destination register available for the store. -/
def copyWord (src dst tmp : Fin M.registerCount) : Phase M :=
  Phase.ofLast #[.loadData tmp src, .storeData dst tmp, .halt] 2 rfl rfl rfl

/-- The same two instructions can be placed directly in the owner loop.
They write one word and preserve all registers except the temporary. -/
theorem copyWord_steps {code : Program M} {input : Input M}
    (src dst tmp : Fin M.registerCount) (distinct : dst ≠ tmp)
    {s : State M} {entry : Nat} {w : Word bits}
    (placed : Placed code entry [.loadData tmp src, .storeData dst tmp])
    (start : s.pc = entry) (room : entry + 2 < code.size)
    (read : s.data[(reg s src).val]? = some w)
    (write : (reg s dst).val < s.data.size) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry + 2 ∧
      t.data[(reg s dst).val]? = some w ∧
      (∀ j, j ≠ (reg s dst).val → t.data[j]? = s.data[j]?) ∧
      (∀ k, k ≠ tmp → reg t k = reg s k) := by
  have first : code[s.pc]? = some (.loadData tmp src) := by
    rw [start]
    exact placed 0 _ rfl
  obtain ⟨u, stepU, pcU, word, regs, mem⟩ := RamProgram.step_loadData_at
    (input := input) first read (by omega)
  have second : code[u.pc]? = some (.storeData dst tmp) := by
    rw [pcU, start]
    exact placed 1 _ rfl
  have addr : (reg u dst).val = (reg s dst).val := congrArg Fin.val (regs dst distinct)
  have fit : (reg u dst).val < u.data.size := by rw [addr, mem]; exact write
  let data := u.data.set (reg u dst).val (reg u tmp) fit
  let t : State M :=
    { u with
      data := data
      pc := u.pc + 1
      data_size := by rw [show data.size = u.data.size from Array.size_set fit, u.data_size] }
  have stepT : step code input u = some (.next t) := by
    have next : u.pc + 1 < code.size := by omega
    simp only [step, second, Option.bind_eq_bind, Option.bind, advance,
      dite_eq_left fit, ite_eq_left next, t, data]
  refine ⟨t, .cons stepU (.cons stepT (.zero t)), ?_, ?_, ?_, ?_⟩
  · change u.pc + 1 = entry + 2
    omega
  · rw [← addr]
    change (u.data.set (reg u dst).val (reg u tmp) fit)[(reg u dst).val]? = some w
    rw [Array.getElem?_set_self, word]
  · intro j different
    change (u.data.set (reg u dst).val (reg u tmp) fit)[j]? = s.data[j]?
    rw [Array.getElem?_set_ne fit (by rw [addr]; exact Ne.symm different), mem]
  · exact regs

theorem run_copyWord (src dst tmp : Fin M.registerCount) (distinct : dst ≠ tmp)
    (input : Input M) (s : State M) {w : Word bits}
    (read : s.data[(reg s src).val]? = some w)
    (write : (reg s dst).val < s.data.size) :
    ∃ t trace,
      run (copyWord src dst tmp).code input 3 (Phase.initial s) = some ⟨t, 3⟩ ∧
      SuccessfulTrace (copyWord src dst tmp).code input (Phase.initial s) trace ⟨t, 3⟩ ∧
      tracePeakWords input trace = footprint M ∧
      t.data[(reg s dst).val]? = some w ∧
      (∀ j, j ≠ (reg s dst).val → t.data[j]? = s.data[j]?) ∧
      (∀ k, k ≠ tmp → reg t k = reg s k) := by
  let phase := copyWord src dst tmp
  have placed : Placed phase.code 0 [.loadData tmp src, .storeData dst tmp] := by
    intro i op lookup
    have within := (List.getElem?_eq_some_iff.mp lookup).1
    change i < 2 at within
    have equal : phase.code[0 + i]? = ([.loadData tmp src, .storeData dst tmp] : List (Instr bits M.registerCount))[i]? := by
      cases i with
      | zero => rfl
      | succ j =>
        have e : j = 0 := by omega
        subst j
        rfl
    exact equal.trans lookup
  obtain ⟨t, steps, pc, cell, mem, regs⟩ :=
    copyWord_steps (input := input) src dst tmp distinct (s := Phase.initial s)
      placed rfl phase.haltFits read write
  have stop : phase.code[t.pc]? = some .halt := pc ▸ phase.haltAt
  have ran := steps.halts (step_halt_at stop)
  obtain ⟨trace, ok⟩ := run_has_successfulTrace ran
  exact ⟨t, trace, ran, ok, ok.peak_eq, cell, mem, regs⟩


variable {H : LabelledQuotient} [DecidableEq (CutPair H)]
variable {rank : Vertex H → Nat} {F : JumpForest} {before : Array (Word bits)}

/-- Restore the lookup count from the physical exit-input header. The
same two instructions can be placed inside the owner loop, where the
source pointer depends on the current owner. The original completed
sweep fixes both the count and the numbering in the result. -/
theorem restoreCount_steps {code : Program M} {input : Input M}
    (completed : CompletedSweep H rank F before) (forest : ForestColumns H rank F before)
    (src dst tmp : Fin M.registerCount) (distinct : dst ≠ tmp)
    {s : State M} {entry header : Nat}
    (placed : Placed code entry [.loadData tmp src, .storeData dst tmp])
    (start : s.pc = entry) (room : entry + 2 < code.size)
    (srcAt : (reg s src).val = header + 2) (dstAt : (reg s dst).val = slNext)
    (headerCount : (s.data[header + 2]?).map Fin.val = some completed.reader.out.tables.next)
    (sameSize : s.data.size = before.size)
    (source : ∀ j, ranksBase H.vertexCount H.arcCount ≤ j →
      j < labelsBase H.vertexCount H.arcCount + H.vertexCount →
      s.data[j]? = before[j]?) :
    ∃ t, Steps code input 2 s t ∧ t.pc = entry + 2 ∧
      (∀ j, j ≠ slNext → t.data[j]? = s.data[j]?) ∧
      (∀ k, k ≠ tmp → reg t k = reg s k) ∧
      t.data[slNext]? = before[slNext]? ∧
      ForestColumns H rank F t.data := by
  obtain ⟨w, read, value⟩ := word_mem_eq_of_map_val headerCount
  have dstFit : (reg s dst).val < s.data.size := by
    rw [dstAt, sameSize]
    obtain ⟨v, word, _⟩ := word_mem_eq_of_map_val forest.count
    exact (Array.getElem?_eq_some_iff.mp word).1
  obtain ⟨t, ran, pc, written, frame, regs⟩ :=
    copyWord_steps (input := input) src dst tmp distinct placed start room
      (by rw [srcAt]; exact read) dstFit
  rw [dstAt] at written frame
  have countEq : t.data[slNext]? = before[slNext]? := by
    obtain ⟨old, cell, oldValue⟩ := word_mem_eq_of_map_val forest.count
    have same : w = old := Fin.ext (value.trans (completed.ground.size_eq.symm.trans oldValue.symm))
    rw [written, cell, same]
  have low : slNext < ranksBase H.vertexCount H.arcCount := by
    unfold slNext ranksBase orderBase stampsBase indegBase csrArenaWords
    omega
  have size : t.data.size = before.size :=
    (t.data_size.trans s.data_size.symm).trans sameSize
  have kept := forest.keep size countEq (fun j lo hi =>
    (frame j (by omega)).trans (source j lo hi))
  exact ⟨t, ran, pc, frame, regs, countEq, kept⟩

end PaperB.RamForestHandoff
