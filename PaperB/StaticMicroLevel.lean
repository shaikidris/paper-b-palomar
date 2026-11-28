module

public import PaperB.StaticEulerLevel

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.MicroLevel

/-- Encode a hit at offset j by j+1 and a miss by zero. -/
def Latest (values : Nat → Nat) (target limit answer : Nat) : Prop :=
  (answer = 0 ∧ ∀ j, j < limit → values j ≠ target) ∨
    ∃ j, answer = j + 1 ∧ j < limit ∧ values j = target ∧
      ∀ i, j < i → i < limit → values i ≠ target

def update (values : Nat → Nat) (target i previous : Nat) : Nat :=
  if values i = target then i + 1 else previous

theorem Latest.zero (values : Nat → Nat) (target : Nat) : Latest values target 0 0 :=
  Or.inl ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Latest.advance {values : Nat → Nat} {target i previous : Nat}
    (last : Latest values target i previous) :
    Latest values target (i + 1) (update values target i previous) := by
  by_cases hit : values i = target
  · exact Or.inr ⟨i, by simp [update, hit], Nat.lt_succ_self _, hit, fun _ lower upper =>
      False.elim (by omega)⟩
  · rw [update, ite_eq_right hit]
    obtain ⟨zero, missing⟩ | ⟨j, enc, jFit, atJ, noLater⟩ := last
    · exact Or.inl ⟨zero, fun k fit => by
        by_cases same : k = i
        · simpa only [same] using hit
        · exact missing _ (by omega)⟩
    · exact Or.inr ⟨j, enc, by omega, atJ, fun k after fit => by
        by_cases same : k = i
        · simpa only [same] using hit
        · exact noLater k after (by omega)⟩

theorem Latest.le {values : Nat → Nat} {target limit answer : Nat}
    (last : Latest values target limit answer) : answer ≤ limit := by
  obtain ⟨rfl, _⟩ | ⟨_, rfl, _, _, _⟩ := last <;> omega

private theorem Latest.unique {values : Nat → Nat} {target limit a b : Nat}
    (left : Latest values target limit a) (right : Latest values target limit b) : a = b := by
  obtain ⟨rfl, none⟩ | ⟨j, rfl, bound, hit, later⟩ := left
  · obtain ⟨rfl, _⟩ | ⟨j, _, bound, hit, _⟩ := right
    · rfl
    · exact False.elim (none j bound hit)
  · obtain ⟨_, none⟩ | ⟨k, rfl, kFit, kHit, kLater⟩ := right
    · exact False.elim (none j bound hit)
    · rcases Nat.lt_trichotomy j k with after | same | before
      · exact False.elim (later _ after kFit kHit)
      · rw [same]
      · exact False.elim (kLater _ before bound hit)

/-- A single forward pass writes the most recent answer for every prefix. -/
def prefixRow (values : Nat → Nat) (target : Nat) : Nat → Array Nat × Nat
  | 0 => (#[], 0)
  | i + 1 =>
    let (row, previous) := prefixRow values target i
    let answer := update values target i previous
    (row.push answer, answer)

theorem prefixRow_size (values : Nat → Nat) (target : Nat) (width : Nat) :
    (prefixRow values target width).1.size = width := by
  induction width with
  | zero => rfl
  | succ i ih => simp [prefixRow, ih]

theorem prefixRow_carry (values : Nat → Nat) (target width : Nat) :
    Latest values target width (prefixRow values target width).2 := by
  induction width with
  | zero => exact Latest.zero _ _
  | succ i ih => exact ih.advance

theorem prefixRow_read (values : Nat → Nat) (target width i : Nat) (fit : i < width) :
    Latest values target (i + 1)
      ((prefixRow values target width).1[i]'((prefixRow_size values target width).symm ▸ fit)) := by
  induction width with
  | zero => omega
  | succ k ih =>
    by_cases last : i = k
    · subst i
      simp only [prefixRow, Array.getElem_push, prefixRow_size, Nat.lt_irrefl, dite_false]
      exact (prefixRow_carry values target k).advance
    · have earlier : i < k := by omega
      simp only [prefixRow]
      rw [Array.getElem_push_lt ((prefixRow_size values target k).symm ▸ earlier)]
      exact ih earlier

/-- Decode a shape once, then scan its heights for each possible target. -/
def shapeRows (width code : Nat) : Array (Array Nat) :=
  let heights := shapeDepthColumn width code
  Array.ofFn fun target : Fin (2 * width + 1) =>
    (prefixRow (fun i => heights[i]?.getD 0) target.val width).1

def table (width : Nat) : Array (Array (Array Nat)) :=
  Array.ofFn fun code : Fin (2 ^ width) => shapeRows width code.val

def answer {width : Nat} (code : Fin (2 ^ width)) (target : Fin (2 * width + 1))
    (i : Fin width) : Nat :=
  ((table width)[code.val]'(by simp [table]))[target.val]'(by simp [table, shapeRows])
    |>.getD i.val 0

theorem answer_exact {width : Nat} (code : Fin (2 ^ width)) (target : Fin (2 * width + 1))
    (i : Fin width) :
    Latest (shapeHeight width code.val) target.val (i.val + 1) (answer code target i) := by
  let values (j : Nat) := (shapeDepthColumn width code.val)[j]?.getD 0
  have heightAt (j : Nat) (fit : j < width) : values j = shapeHeight width code.val j := by
    have room : j < (shapeDepthColumn width code.val).size := by
      simpa only [shapeDepthColumn, Array.size_ofFn] using fit
    change (shapeDepthColumn width code.val)[j]?.getD 0 = _
    rw [Array.getElem?_eq_getElem room]
    simp [shapeDepthColumn]
  have within : i.val < (prefixRow values target.val width).1.size := by
    rw [prefixRow_size]
    exact i.isLt
  have cell : answer code target i = (prefixRow values target.val width).1[i.val]'within := by
    unfold answer
    simp only [table, shapeRows, Array.getElem_ofFn]
    change (prefixRow values target.val width).1.getD i.val 0 = _
    simp [Array.getD, within]
  rw [cell]
  obtain ⟨zero, none⟩ | ⟨j, enc, bound, hit, later⟩ := prefixRow_read values target.val width i.val i.isLt
  · exact Or.inl ⟨zero, fun j short => (heightAt j (by have := i.isLt; omega)) ▸ none j short⟩
  · refine Or.inr ⟨j, enc, bound, ?_, fun j' lower upper => ?_⟩
    · rwa [← heightAt j (by have := i.isLt; omega)]
    · rw [← heightAt j' (by have := i.isLt; omega)]
      exact later j' lower upper

/-- A writer's running answer can be checked against the table without
    requiring equality between its intermediate arrays and the pure bank. -/
theorem Latest.eq_answer {width : Nat} {code : Fin (2 ^ width)} {target : Fin (2 * width + 1)}
    {i : Fin width} {word : Nat}
    (last : Latest (shapeHeight width code.val) target.val (i.val + 1) word) :
    word = answer code target i := last.unique (answer_exact code target i)

theorem height_upper (width code i : Nat) : shapeHeight width code i ≤ width + i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [shapeHeight]; split <;> omega

/-- Normalize a target by the first true depth. This rejects levels
    outside the universal table before performing a lookup. -/
def normalized (width first target : Nat) : Option (Fin (2 * width + 1)) :=
  if target + width < first then none else
  if fits : target + width - first < 2 * width + 1 then some ⟨_, fits⟩ else none

def blockAnswer {width : Nat} (code : Fin (2 ^ width)) (first target : Nat) (i : Fin width) : Nat :=
  match normalized width first target with
  | none => 0
  | some level => answer code level i

/-- Read a clipped prefix of any actual block, including a partial
    terminal block. Indices after the requested position cannot affect it. -/
theorem blockAnswer_exact {n width length start : Nat} (values : Fin n → Nat)
    (startFit : start < n) (fit : start + length ≤ n) (small : length ≤ width)
    (code : Fin (2 ^ width))
    (steps : ∀ i (_ : i + 1 < length),
      let v := values ⟨start + i, by omega⟩
      let w := values ⟨start + i + 1, by omega⟩
      if code.val.testBit i then w = v + 1 else v = w + 1)
    (target : Nat) (i : Fin width) (inside : i.val < length) :
    Latest (fun j => if room : start + j < n then values ⟨start + j, room⟩ else 0)
      target (i.val + 1) (blockAnswer code (values ⟨start, startFit⟩) target i) := by
  let first := values ⟨start, startFit⟩
  let atOffset (j : Nat) := if room : start + j < n then values ⟨start + j, room⟩ else 0
  change Latest atOffset target (i.val + 1) (blockAnswer code first target i)
  have shifts (j : Nat) (room : j < i.val + 1) :
      atOffset j + width = first + shapeHeight width code.val j := by
    have real : j < length := by omega
    have inRange : start + j < n := by omega
    simpa only [atOffset, inRange, dite_true] using
      shapeHeight_shift values start startFit length fit small steps j real
  unfold blockAnswer normalized
  by_cases tooLow : target + width < first
  · simp only [tooLow, ite_true]
    exact Or.inl ⟨rfl, fun j room eq => by have s := shifts j room; omega⟩
  · rw [ite_eq_right tooLow]
    by_cases targetFits : target + width - first < 2 * width + 1
    · simp only [targetFits, dite_true]
      obtain ⟨miss, none⟩ | ⟨j, enc, bound, hit, later⟩ :=
        answer_exact code ⟨target + width - first, targetFits⟩ i
      · exact Or.inl ⟨miss, fun j room eq => by
          have s := shifts j room
          exact none j room (by change _ = target + width - first; omega)⟩
      · refine Or.inr ⟨j, enc, bound, ?_, fun p after room eq => ?_⟩
        · have s := shifts j bound
          change shapeHeight width code.val j = target + width - first at hit
          omega
        · have s := shifts p room
          exact later p after room (by change _ = target + width - first; omega)
    · simp only [targetFits, dite_false]
      exact Or.inl ⟨rfl, fun j room eq => by
        have s := shifts j room
        have height := height_upper width code.val j
        have := i.isLt
        omega⟩

end PaperB.StaticLookup.MicroLevel
