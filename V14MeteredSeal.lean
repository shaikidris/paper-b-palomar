module

public import V14UniformBuild
public import PaperB.SealedBuild

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14MeteredSeal

open Machine (Word)
open RamProgram
open OracleContract (BuildObservation)
open OracleSealedIndexLayout (hdrTotalWords)
open RamV14UniformBuild (reportCore)

structure CopyResult (bits : Nat) where
  words : Array (Word bits)
  work : Nat

/-- Write the caller-provided output block in place. At each iteration
the source and only the current version of the output block are live. -/
def copyFill {bits : Nat} (source : Array (Word bits)) :
    Nat → Nat → Array (Word bits) → Nat → CopyResult bits
  | 0, _, out, work => ⟨out, work + 2⟩
  | n + 1, i, out, work =>
    Option.casesOn source[i]? ⟨out, work + 3⟩ fun cell =>
      copyFill source n (i + 1) (out.setIfInBounds i cell) (work + 7)

private theorem copyFill_sound {bits : Nat} (source : Array (Word bits)) (n i : Nat)
    (out : Array (Word bits)) (work : Nat) (fitsSource : i + n ≤ source.size)
    (fitsOut : i + n ≤ out.size) :
    let filled := copyFill source n i out work
    filled.words.size = out.size ∧ filled.work = work + 7 * n + 2 ∧
    ∀ j, filled.words[j]? = if i ≤ j ∧ j < i + n then source[j]? else out[j]? := by
  induction n generalizing i out work with
  | zero =>
    simp only [copyFill, Nat.mul_zero, Nat.add_zero, true_and]
    intro j
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro filled
    have iSource : i < source.size := by omega
    have iOut : i < out.size := by omega
    let a := out.setIfInBounds i source[i]
    have aSize : a.size = out.size := by simp [a]
    have exactCell : source[i]? = some source[i] := Array.getElem?_eq_getElem iSource
    have follows := ih (i + 1) a (work + 7) (by omega) (by rw [aSize]; omega)
    dsimp only at follows
    have equals : filled = copyFill source n (i + 1) a (work + 7) := by
      dsimp only [filled]
      rw [copyFill]
      rw [exactCell]
    rw [equals]
    refine ⟨follows.1.trans aSize, by rw [follows.2.1]; omega, ?_⟩
    intro j
    rw [follows.2.2]
    by_cases eq : j = i
    · subst j
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      dsimp only [a]
      rw [Array.getElem?_setIfInBounds]
      simp [iOut, exactCell]
    · have sameRange : (i + 1 ≤ j ∧ j < i + 1 + n) ↔ (i ≤ j ∧ j < i + (n + 1)) := by omega
      simp only [sameRange]
      dsimp only [a]
      rw [Array.getElem?_setIfInBounds]
      simp [Ne.symm eq]

theorem positiveWordCapacity (bits : Nat) : 0 < 2 ^ bits := Nat.pow_pos (Nat.succ_pos 1)

def sealCopy {bits : Nat} (source : Array (Word bits)) (k : Nat) : CopyResult bits :=
  copyFill source k 0 (Array.replicate k ⟨0, positiveWordCapacity bits⟩) (k + 1)

theorem sealCopy_refines {bits : Nat} {L : Layout bits} (cfg : SealedBuild.SealLayout L) (s : State L) :
    (sealCopy s.data cfg.k).words = SealedBuild.copyPrefix cfg s ∧
    (sealCopy s.data cfg.k).work = 8 * cfg.k + 3 := by
  have source : cfg.k ≤ s.data.size := s.data_size ▸ cfg.k_le_workCap
  unfold sealCopy
  obtain ⟨size, cost, contents⟩ := copyFill_sound s.data cfg.k 0
    (Array.replicate cfg.k ⟨0, positiveWordCapacity bits⟩) (cfg.k + 1)
    (by simpa using source) (by simp)
  simp only [Array.size_replicate] at size
  refine ⟨?_, by rw [cost]; omega⟩
  apply Array.ext
  · rw [size, SealedBuild.copyPrefix_size]
  · intro i left right
    have iFit : i < cfg.k := by omega
    have read := contents i
    rw [ite_eq_left (by omega)] at read
    have get := SealedBuild.copyPrefix_getElem cfg s ⟨i, iFit⟩
    rw [Array.getElem?_eq_getElem left, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le iFit source)] at read
    exact (Option.some.inj read).trans get.symm


/-- Includes workspace initialization, sealing allocation and writes,
header validation, and release of the temporary arena. -/
def reportMetered {bits : Nat} {L : Layout bits} (input : Input L)
    (_hRegs : L.registerCount ≤ 2 ^ bits) (out : Result L)
    (execution preparation romWords : Nat) : Option (BuildObservation bits) :=
  let k := ((out.finalState.data[hdrTotalWords]?).map Fin.val).getD 0
  if _h : k ≤ L.workCap then
    let retained := sealCopy out.finalState.data k
    some ⟨retained.words, preparation + execution + L.registerCount + L.workCap + retained.work + 12,
      input.words.size + L.registerCount + L.workCap + retained.words.size + romWords + 64,
      retained.words.size + romWords⟩
  else none

theorem reportMetered_refines {bits : Nat} {L : Layout bits} (input : Input L)
    (hRegs : L.registerCount ≤ 2 ^ bits) (out : Result L)
    (execution preparation romWords : Nat) {baseline : BuildObservation bits}
    (returned : reportCore input hRegs out = some baseline)
    (executionBound : execution ≤ 58 * out.executed)
    (preparationBound : preparation ≤ 64 * 64) :
    ∃ actual, reportMetered input hRegs out execution preparation romWords = some actual ∧
      actual.words = baseline.words ∧
      actual.operations ≤ (RamV14UniformBuild.charge 64 romWords baseline).operations ∧
      actual.peakLiveWords = (RamV14UniformBuild.charge 64 romWords baseline).peakLiveWords ∧
      actual.retainedWords = (RamV14UniformBuild.charge 64 romWords baseline).retainedWords := by
  unfold reportCore at returned
  unfold reportMetered
  let k := ((out.finalState.data[hdrTotalWords]?).map Fin.val).getD 0
  change (if h : k ≤ L.workCap then _ else _) = some baseline at returned
  by_cases fit : k ≤ L.workCap
  · rw [dite_eq_left fit] at returned
    cases returned
    have copy := sealCopy_refines (⟨hRegs, k, fit⟩ : SealedBuild.SealLayout L) out.finalState
    dsimp only
    rw [dite_eq_left fit]
    refine ⟨_, rfl, copy.1, ?_, ?_, ?_⟩
    · simp only [RamV14UniformBuild.charge]
      rw [copy.2, SealedBuild.copyPrefix_size]
      change preparation + execution + L.registerCount + L.workCap + (8 * k + 3) + 12 ≤
        64 * (out.executed + L.registerCount + L.workCap + k + 44 + 64)
      omega
    · rw [copy.1]
      rfl
    · rw [copy.1]
      rfl
  · rw [dite_eq_right fit] at returned
    contradiction

end PaperB.RamV14MeteredSeal

#print axioms PaperB.RamV14MeteredSeal.sealCopy_refines

#print axioms PaperB.RamV14MeteredSeal.reportMetered_refines
