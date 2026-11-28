module

public import PaperB.RamOccurrenceInputs
public import PaperB.RamEndpointSelect

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.Occurrence

open PaperB.ExitMap
open PaperB.ExitMap.Retention (fin2_cases)
open PaperB.Machine (Word)
open PaperB.RamProgram PaperB.RamProgram.FixedROM
open PaperB.RamForestProgram (layout)
open RamEndpointSelect (Pick)

inductive Cell where
  | endpoint (slot : Fin 2)
  | drop (slot : Fin 2)

def Cell.site {n : Nat} (c : Fin n) : Cell → Site n
  | .endpoint k => .endpoint c k
  | .drop k => .drop c k

def slotTag : Option (Fin 2) → Nat
  | none => 0
  | some k => k.val + 1

theorem slotTag_injective {a b : Option (Fin 2)} (eq : slotTag a = slotTag b) : a = b := by
  cases a <;> cases b <;> simp only [slotTag] at eq
  all_goals first | rfl | omega | (congr; exact Fin.ext (by omega))

/-- The source is zero for a neutral root edge and one or two for a
coordinate in the parent map stored at this child row. -/
def selectSource (p left right : Nat) (cell : Cell) : Nat :=
  if p = 0 then 0 else
    match cell with
    | .endpoint k => if left = k.val + 1 then 1 else if right = k.val + 1 then 2 else 0
    | .drop k =>
      if k = 0 then (if left = 0 then 1 else 0)
      else (if right = 0 then 2 else 0)

def fromSource {n : Nat} (p : Fin n) (m : Map) : Nat → Site n × Interval
  | 1 => (.endpoint p 0, m.x0.base)
  | 2 => (.endpoint p 1, m.x1.base)
  | _ => (.root, .empty)

/-- The three natural words are those of one parent-map record. Their
selection implements the abstract occurrence parent and weight. -/
theorem selectSource_exact {n : Nat} (F : Forest n) {c : Fin n}
    (p : Nat) (read : realParent p = F.parent c) (fit : p < n) (cell : Cell) :
    let m := F.maps c
    let source := selectSource p (slotTag m.x0.slot) (slotTag m.x1.slot) cell
    fromSource (⟨p, fit⟩ : Fin n) m source = F.entering (cell.site c) := by
  dsimp only
  by_cases root : p = 0
  · have no : F.parent c = none := by simpa [realParent, root] using read.symm
    cases cell <;> simp [selectSource, root, fromSource, Cell.site, Forest.entering, no]
  · have yes : F.parent c = some (⟨p, fit⟩ : Fin n) := by
      simpa [realParent, Nat.pos_of_ne_zero root, fit] using read.symm
    have same (x y : Option (Fin 2)) : (slotTag x = slotTag y) = (x = y) :=
      propext ⟨slotTag_injective, congrArg slotTag⟩
    cases cell with
    | endpoint k =>
      rw [selectSource, ite_eq_right root]
      simp only [Cell.site, Forest.entering, yes, Forest.sourceSlot, Two.get_zero, Two.get_one]
      change fromSource ⟨p, fit⟩ (F.maps c)
          (if slotTag (F.maps c).x0.slot = slotTag (some k) then 1
           else if slotTag (F.maps c).x1.slot = slotTag (some k) then 2 else 0) = _
      simp only [same]
      split <;> try rfl
      split <;> rfl
    | drop k =>
      rcases fin2_cases k with rfl | rfl
      · have test : (slotTag (F.maps c).x0.slot = 0) = ((F.maps c).x0.slot = none) :=
          same _ none
        simp only [selectSource, root, ↓reduceIte, Cell.site, Forest.entering,
          yes, Two.get_zero, test]
        cases (F.maps c).x0.slot <;> rfl
      · have test : (slotTag (F.maps c).x1.slot = 0) = ((F.maps c).x1.slot = none) :=
          same _ none
        have one : (1 : Fin 2) ≠ 0 := by decide
        simp only [selectSource, root, ite_false, one, Cell.site, Forest.entering, yes,
          Two.get_one, test]
        cases (F.maps c).x1.slot <;> rfl

/-- Slot tags on noncanonical words have the same default as the existing
record decoder. Canonical slots are unchanged by this normalization. -/
def readSlotTag (raw : Nat) : Nat :=
  if raw = 1 then 1 else if raw = 2 then 2 else 0

private theorem decodeSlot_tag {bits : Nat} (r : PaperB.ExitMap.Retention.Block bits 1) :
    slotTag (PaperB.ExitMap.Retention.decodeSlot r) = readSlotTag (r 0).val := by
  unfold PaperB.ExitMap.Retention.decodeSlot readSlotTag
  split
  · rename_i one
    rw [one]
    rfl
  · rename_i two
    rw [two]
    rfl
  · rename_i notOne notTwo
    rw [ite_eq_right notOne, ite_eq_right notTwo]
    rfl

/-- The raw reader needs only offsets zero, five and nine to select the
entering coordinate. It does not read the stored jump map. -/
theorem slot_words {bits : Nat} (tags : PaperB.ExitMap.Retention.TagsFit bits)
    (r : PaperB.ExitMap.Retention.Block bits 18) :
    let record := (PaperB.StoredPacking.storedCodec tags).decode r
    record.parent = (r 0).val ∧
      slotTag record.parentMap.x0.slot = readSlotTag (r 5).val ∧
      slotTag record.parentMap.x1.slot = readSlotTag (r 9).val := by
  exact ⟨rfl, decodeSlot_tag (fun _ => r 5), decodeSlot_tag (fun _ => r 9)⟩

private def readSource {bits : Nat} (r : PaperB.ExitMap.Retention.Block bits 18) :
    Nat → Nat × Interval
  | 1 => (4 * (r 0).val + 1, PaperB.ExitMap.Retention.decodeInterval fun i =>
      r ⟨2 + i.val, by have h := i.isLt; omega⟩)
  | 2 => (4 * (r 0).val + 2, PaperB.ExitMap.Retention.decodeInterval fun i =>
      r ⟨6 + i.val, by have h := i.isLt; omega⟩)
  | _ => (0, .empty)

/-- The flat output of one occurrence column entry. With a nonzero
source the input offset selects the three interval words. -/
def enteringWords {bits : Nat} (r : PaperB.ExitMap.Retention.Block bits 18) (cell : Cell) :
    Nat × Interval :=
  readSource r (selectSource (r 0).val (readSlotTag (r 5).val) (readSlotTag (r 9).val) cell)

/-- The column writer can read just the parent, both slot words, and
the selected interval. The result is the parent ID and weight from
the semantic occurrence tree. -/
theorem enteringWords_exact {n bits : Nat} (F : Forest n) {c : Fin n}
    (tags : PaperB.ExitMap.Retention.TagsFit bits)
    (r : PaperB.ExitMap.Retention.Block bits 18)
    (read : realParent (r 0).val = F.parent c) (fit : (r 0).val < n)
    (maps : ((PaperB.StoredPacking.storedCodec tags).decode r).parentMap = F.maps c)
    (cell : Cell) :
    enteringWords r cell =
      let entry := F.entering (cell.site c)
      (entry.1.id.val, entry.2) := by
  let source := selectSource (r 0).val (readSlotTag (r 5).val) (readSlotTag (r 9).val) cell
  have raw := slot_words tags r
  dsimp only at raw
  rw [maps] at raw
  have enter := selectSource_exact F (r 0).val read fit cell
  dsimp only at enter
  rw [raw.2.1, raw.2.2] at enter
  rw [← enter]
  change readSource r source =
    ((fromSource ⟨(r 0).val, fit⟩ (F.maps c) source).1.id.val,
      (fromSource ⟨(r 0).val, fit⟩ (F.maps c) source).2)
  rcases source with _ | (_ | (_ | extra))
  · rfl
  · rw [← maps]
    rfl
  · rw [← maps]
    rfl
  · rfl

/-- Register 2 holds the parent ID, registers 5 and 6 hold the raw
slot words, and registers 8, 9 and 12 hold one, two and zero.
Only register 7 is written by the selector. -/
def selectorPicks : Cell → List Pick
  | .endpoint k =>
    let target : Fin 15 := if k = 0 then 8 else 9
    [⟨true, 6, target, 7, 9, 12⟩, ⟨true, 5, target, 7, 8, 7⟩,
      ⟨true, 2, 12, 7, 12, 7⟩]
  | .drop k =>
    let src : Fin 15 := if k = 0 then 5 else 6
    let tag : Fin 15 := if k = 0 then 8 else 9
    [⟨true, src, 9, 7, 12, tag⟩, ⟨true, src, 8, 7, 12, 7⟩,
      ⟨true, 2, 12, 7, 12, 7⟩]

private theorem readSlotTag_one (raw : Nat) : readSlotTag raw = 1 ↔ raw = 1 := by
  by_cases one : raw = 1 <;> by_cases two : raw = 2 <;> simp [readSlotTag, *]

private theorem readSlotTag_two (raw : Nat) : readSlotTag raw = 2 ↔ raw = 2 := by
  by_cases one : raw = 1 <;> by_cases two : raw = 2 <;> simp [readSlotTag, *]

private theorem picks_value (cell : Cell) (regs : Fin 15 → Nat)
    (one : regs 8 = 1) (two : regs 9 = 2) (zero : regs 12 = 0) :
    (selectorPicks cell).foldl Pick.eval regs 7 =
      selectSource (regs 2) (readSlotTag (regs 5)) (readSlotTag (regs 6)) cell := by
  cases cell with
  | endpoint k =>
    rcases fin2_cases k with rfl | rfl
    · by_cases root : regs 2 = 0 <;> by_cases l : regs 5 = 1 <;> by_cases r : regs 6 = 1 <;>
        simp [selectorPicks, Pick.eval, selectSource, readSlotTag_one, *]
    · by_cases root : regs 2 = 0 <;> by_cases l : regs 5 = 2 <;> by_cases r : regs 6 = 2 <;>
        simp [selectorPicks, Pick.eval, selectSource, readSlotTag_two, *]
  | drop k =>
    rcases fin2_cases k with rfl | rfl
    · by_cases root : regs 2 = 0 <;> by_cases l : regs 5 = 1 <;> by_cases r : regs 5 = 2 <;>
        simp [selectorPicks, Pick.eval, selectSource, readSlotTag, *]
    · by_cases root : regs 2 = 0 <;> by_cases l : regs 6 = 1 <;> by_cases r : regs 6 = 2 <;>
        simp [selectorPicks, Pick.eval, selectSource, readSlotTag, *]

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

theorem run_selector (input : Input M) (s : State M) (cell : Cell)
    (one : (reg s 8).val = 1) (two : (reg s 9).val = 2) (zero : (reg s 12).val = 0) :
    ∃ t work, work ≤ 16 ∧
      PhasesRun input ((selectorPicks cell).map (Pick.phase (hi := hi) (hw := hw))) s t work ∧
      (reg t 7).val = selectSource (reg s 2).val
        (readSlotTag (reg s 5).val) (readSlotTag (reg s 6).val) cell ∧
      (∀ j, j ≠ 7 → reg t j = reg s j) ∧ t.data = s.data := by
  obtain ⟨t, work, count, run, regs, data⟩ := RamEndpointSelect.run_picks input s (selectorPicks cell)
  have bound : (selectorPicks cell).length ≤ 3 := by cases cell <;> simp [selectorPicks]
  refine ⟨t, work, by omega, run, (regs 7).trans (picks_value cell _ one two zero), ?_, data⟩
  intro j rest
  apply Fin.ext
  rw [regs]
  cases cell <;> simp [selectorPicks, Pick.eval, rest]

end PaperB.StaticLookup.Occurrence
