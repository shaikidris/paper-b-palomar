module

public import PaperB.RamOwnerRetainedAddress

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerRetention

open Machine (Word)

theorem retainedAddress_bounds {address base physical : Nat} {rows : List Span}
    (found : retainedAddress address rows base = some physical) :
    base ≤ physical ∧ physical < base+payloadWords rows := by
  induction rows generalizing base with
  | nil => simp [retainedAddress] at found
  | cons row rest ih =>
    by_cases inside : row.start ≤ address ∧ address < row.start+row.words
    · simp [retainedAddress,inside] at found
      subst physical
      simp only [payloadWords]
      omega
    · have next : retainedAddress address rest (base+row.words) = some physical := by
        simpa [retainedAddress,inside] using found
      obtain ⟨lo,hi⟩ := ih next
      simp only [payloadWords]
      omega

theorem retainedAddress_injective {left right physical base : Nat} {rows : List Span}
    (readLeft : retainedAddress left rows base = some physical)
    (readRight : retainedAddress right rows base = some physical) :
    left = right := by
  induction rows generalizing base with
  | nil => simp [retainedAddress] at readLeft
  | cons row rest ih =>
    by_cases firstLeft : row.start ≤ left ∧ left < row.start+row.words <;>
      by_cases firstRight : row.start ≤ right ∧ right < row.start+row.words
    · simp [retainedAddress,firstLeft] at readLeft
      simp [retainedAddress,firstRight] at readRight
      omega
    · simp [retainedAddress,firstLeft] at readLeft
      have later : retainedAddress right rest (base+row.words) = some physical := by
        simpa [retainedAddress,firstRight] using readRight
      have lo := (retainedAddress_bounds later).1
      omega
    · simp [retainedAddress,firstRight] at readRight
      have later : retainedAddress left rest (base+row.words) = some physical := by
        simpa [retainedAddress,firstLeft] using readLeft
      have lo := (retainedAddress_bounds later).1
      omega
    · exact ih (by simpa [retainedAddress,firstLeft] using readLeft)
        (by simpa [retainedAddress,firstRight] using readRight)

/-- The original address space as seen by the packed query. If source ranges
overlap, the reader and writer both use the first occurrence of each cell. -/
def RetainedView {bits : Nat} (source target : Array (Word bits))
    (base : Nat) (rows : List Span) : Prop :=
  ∀ a physical, retainedAddress a rows base = some physical → target[physical]? = source[a]?

theorem PackedAt.toRetainedView {bits : Nat} {source target : Array (Word bits)}
    {base : Nat} {rows : List Span} (packed : PackedAt source target base rows) :
    RetainedView source target base rows :=
  fun _ _ found => (retainedAddress_read packed found).2.2

/-- A single physical write implements the logical write for every subsequent
lookup, even when source ranges intersect. -/
theorem RetainedView.set {bits : Nat} {source target : Array (Word bits)}
    {base address physical : Nat} {rows : List Span} (view : RetainedView source target base rows)
    (found : retainedAddress address rows base = some physical)
    (value : Word bits) (sourceFit : address < source.size) (targetFit : physical < target.size) :
    RetainedView (source.set address value sourceFit) (target.set physical value targetFit) base rows := by
  intro a j other
  by_cases same : a = address
  · subst a
    rw [found] at other
    obtain rfl := Option.some.inj other
    simp
  · have different : j ≠ physical := by
      rintro rfl
      exact same (retainedAddress_injective other found)
    simpa only [Array.getElem?_set, Ne.symm different, Ne.symm same, ite_false] using view a j other


theorem retainedAddress_offset (rows : List Span) (address base offset : Nat) :
    retainedAddress address rows (offset+base) =
      (retainedAddress address rows base).map (offset+·) := by
  induction rows generalizing base with
  | nil => rfl
  | cons row rest ih =>
    by_cases inFirst : row.start ≤ address ∧ address < row.start+row.words
    · simp [retainedAddress,inFirst,Nat.add_assoc]
    · simp only [retainedAddress,inFirst,ite_false,Nat.add_assoc]
      exact ih (base+row.words)

/-- Translate the packed base from a local construction slice to the shared
arena. The logical addresses stored in the descriptors are unchanged. -/
theorem RetainedView.relocate {bits : Nat} {source localData outer : Array (Word bits)}
    {base offset cap : Nat} {rows : List Span}
    (view : RetainedView source localData base rows)
    (room : base+payloadWords rows ≤ cap)
    (cells : ∀ j < cap, outer[offset+j]? = localData[j]?) :
    RetainedView source outer (offset+base) rows := by
  intro address physical mapped
  rw [retainedAddress_offset] at mapped
  cases found : retainedAddress address rows base with
  | none => simp [found] at mapped
  | some j =>
    simp only [found, Option.map_some, Option.some.injEq] at mapped
    have inside := (retainedAddress_bounds found).2
    rw [← mapped, cells j (Nat.lt_of_lt_of_le inside room)]
    exact view address j found

theorem Descriptors.relocate {bits : Nat} {localData outer : Array (Word bits)}
    {table offset cap : Nat} {rows : List Span}
    (descriptors : Descriptors localData table rows)
    (room : table+2*rows.length ≤ cap)
    (cells : ∀ j < cap, outer[offset+j]? = localData[j]?) :
    Descriptors outer (offset+table) rows := by
  induction rows generalizing table with
  | nil => exact True.intro
  | cons row rest ih =>
    obtain ⟨start,length,tail⟩ := descriptors
    simp only [List.length_cons] at room
    refine ⟨?_,?_,?_⟩
    · unfold RamLadder.atCell at start ⊢
      rwa [cells table (by omega)]
    · unfold RamLadder.atCell at length ⊢
      rw [Nat.add_assoc,cells (table+1) (by omega)]
      exact length
    · rw [Nat.add_assoc]
      exact ih tail (by omega)

end PaperB.StaticLookup.RamOwnerRetention
