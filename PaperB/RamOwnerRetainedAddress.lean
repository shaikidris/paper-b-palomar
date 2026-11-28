module

public import PaperB.RamOwnerRetention

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerRetention

open Machine (Word)

/-- A retained span maps its original addresses to successive physical words. -/
def retainedAddress (address : Nat) : List Span → Nat → Option Nat
  | [], _ => none
  | span :: rest, base =>
    if span.start ≤ address ∧ address < span.start+span.words
    then some (base+(address-span.start))
    else retainedAddress address rest (base+span.words)

theorem retainedAddress_of_covered {address base : Nat} {spans : List Span}
    (covered : ∃ span ∈ spans, span.start ≤ address ∧ address < span.start+span.words) :
    ∃ physical, retainedAddress address spans base = some physical := by
  induction spans generalizing base with
  | nil => simp at covered
  | cons span rest ih =>
    by_cases first : span.start ≤ address ∧ address < span.start+span.words
    · exact ⟨base+(address-span.start), by simp [retainedAddress, first]⟩
    · obtain ⟨s, h, inside⟩ := covered
      have later : s ∈ rest := by
        rcases List.mem_cons.mp h with rfl | h
        · exact (first inside).elim
        · exact h
      obtain ⟨physical, found⟩ := ih (base := base+span.words) ⟨s, later, inside⟩
      exact ⟨physical, by simpa [retainedAddress, first] using found⟩

theorem retainedAddress_read {bits : Nat} {source data : Array (Word bits)}
    {address base physical : Nat} {spans : List Span}
    (packed : PackedAt source data base spans)
    (found : retainedAddress address spans base = some physical) :
    base ≤ physical ∧ physical < base+payloadWords spans ∧ data[physical]? = source[address]? := by
  induction spans generalizing base with
  | nil => simp [retainedAddress] at found
  | cons span rest ih =>
    by_cases first : span.start ≤ address ∧ address < span.start+span.words
    · simp [retainedAddress, first] at found
      subst physical
      refine ⟨by omega, by simp only [payloadWords]; omega, ?_⟩
      have cell := packed.1 (address-span.start) (by omega)
      rwa [show span.start+(address-span.start) = address by omega] at cell
    · have next : retainedAddress address rest (base+span.words) = some physical := by
        simpa [retainedAddress, first] using found
      obtain ⟨lo, hi, value⟩ := ih packed.2 next
      exact ⟨by omega, by simp only [payloadWords]; omega, value⟩

end PaperB.StaticLookup.RamOwnerRetention
