module

public import PaperB.RamExitSummarySealBridge
public import PaperB.ExitPartialOccupancy
public import PaperB.ExitSealedBase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.RamExitBankView

open Machine (Word)
open ExitMap
open ExitMap.Retention
open ExitMap.JumpMapRoute.StoredExit
open ExitMap.SealedPriorBase
open RamProgram.ExitSummaryBuild (ramBankRegion)
open StoredPacking (readStoredAt readStoredBlockAt stored_offset_no_wrap storedCodec)

variable {bits : Nat}

/-- View native exit-summary output at its offset in the owner workspace.
Depths occupy the first column and eighteen words follow per node. -/
def region {data : Array (Word bits)} (offset N : Nat)
    (positive : 0 < N) (fit : offset + 19 * N ≤ data.size)
    (word : data.size ≤ 2 ^ bits) : Region bits data.size where
  slots := N
  depthAddr v := ⟨offset + v.val, by have := v.isLt; omega⟩
  depthMem v := by have := v.isLt; dsimp only; omega
  base := ⟨offset + N, by omega⟩
  recordAddr v := by have := v.isLt; dsimp only; omega
  recordMem v := by have := v.isLt; dsimp only; omega

/-- A disjoint slice run supplies the word agreement. Interpreting its
output in the surrounding arena uses the same decoders and no RAM copy. -/
theorem decoded_at_offset {native data : Array (Word bits)} {offset N : Nat}
    {F : JumpForest} {ref : Nat → CheckedFold.Stored}
    {tags : TagsFit bits} {live : Nat → Prop}
    (nativeFit : 19 * N ≤ native.size) (nativeWord : 19 * N ≤ 2 ^ bits)
    (positive : 0 < N) (fit : offset + 19 * N ≤ data.size)
    (word : data.size ≤ 2 ^ bits)
    (decoded : DecodedOccupied native (ramBankRegion native N nativeFit nativeWord) F ref tags live)
    (slice : ∀ j < 19 * N, data[offset + j]? = native[j]?) :
    DecodedOccupied data (region offset N positive fit word) F ref tags live := by
  let oldRegion := ramBankRegion native N nativeFit nativeWord
  let into := region offset N positive fit word
  have depth (j : Nat) (inRange : j < N) : depthAt data into j = depthAt native oldRegion j := by
    have target := slice j (by omega)
    dsimp only [oldRegion, into, depthAt, ramBankRegion, region]
    simp only [dite_eq_left inRange]
    exact congrArg Fin.val (Option.some.inj (by
      rw [← Array.getElem?_eq_getElem, ← Array.getElem?_eq_getElem]
      exact target))
  have record (j : Nat) (inRange : j < N) : recordAt data into tags j = recordAt native oldRegion tags j := by
    dsimp only [oldRegion, into, recordAt, ramBankRegion, region]
    simp only [dite_eq_left inRange]
    unfold readStoredAt
    apply congrArg (storedCodec tags).decode
    funext i
    unfold readStoredBlockAt
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem, ← Array.getElem?_eq_getElem,
      stored_offset_no_wrap, stored_offset_no_wrap]
    change data[offset + N + 18 * j + i.val]? = native[N + 18 * j + i.val]?
    rw [show offset + N + 18 * j + i.val = offset + (N + 18 * j + i.val) by omega]
    exact slice _ (by have := i.isLt; omega)
  have size : F.size ≤ N := decoded.size_le
  refine ⟨size, decoded.valid, decoded.live_lt_size, ?_, ?_, decoded.parent_eq,
    decoded.jump_eq, decoded.parent_live, decoded.jump_live⟩
  · intro j active
    exact (depth j (Nat.lt_of_lt_of_le (decoded.live_lt_size j active) size)).trans
      (decoded.depth_exact j active)
  · intro j active
    exact (record j (Nat.lt_of_lt_of_le (decoded.live_lt_size j active) size)).trans
      (decoded.record_exact j active)

/-- The adjacent sealed bases are read in place from the same translated
slice as the depth and map banks. -/
theorem bases_at_offset {native data : Array (Word bits)} {offset N top : Nat}
    {prior : Array (Option Values)} {bound : BaseBound top prior}
    (width : Width bits top) (nativeBase : BaseView prior.size native.size)
    (nativeAt : nativeBase.start = 19 * N)
    (placed : Placed width prior bound native nativeBase)
    (fit : offset + 19 * N + 6 * prior.size ≤ data.size)
    (slice : ∀ j < 19 * N + 6 * prior.size, data[offset + j]? = native[j]?) :
    Placed width prior bound data ⟨offset + 19 * N, fit⟩ := by
  intro j
  have hi := j.isLt
  have equal :
      data[offset + 19 * N + j.val]'(by omega) =
        native[nativeBase.start + j.val]'(by have := nativeBase.fits; omega) := by
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem, ← Array.getElem?_eq_getElem, nativeAt]
    rw [show offset + 19 * N + j.val = offset + (19 * N + j.val) by omega]
    exact slice _ (by omega)
  exact equal.trans (placed j)

/-- Keep the same word addresses in an arena of the same size. -/
def keepRegion {before after : Array (Word bits)} (same : after.size = before.size)
    (R : Region bits before.size) : Region bits after.size :=
  ⟨R.slots, R.depthAddr, fun v => by rw [same]; exact R.depthMem v,
    R.base, R.recordAddr, fun v => by rw [same]; exact R.recordMem v⟩

private theorem readBlock_eq {before after : Array (Word bits)} (base : Word bits) (u : Nat)
    (address : base.val+18*u+18 ≤ 2^bits)
    (old : base.val+18*u+18 ≤ before.size) (new : base.val+18*u+18 ≤ after.size)
    (j : Fin 18) (frame : after[base.val+18*u+j.val]? = before[base.val+18*u+j.val]?) :
    readStoredBlockAt after base u address new j = readStoredBlockAt before base u address old j := by
  unfold readStoredBlockAt
  apply Option.some.inj
  rw [← Array.getElem?_eq_getElem, ← Array.getElem?_eq_getElem, stored_offset_no_wrap]
  exact frame

/-- A frame on the exit-map words preserves the decoded contents, including
the live-slot interpretation, across the placement-table writes. -/
theorem decoded_keep {before after : Array (Word bits)} (same : after.size = before.size)
    (R : Region bits before.size) {F : JumpForest} {ref : Nat → CheckedFold.Stored}
    {tags : TagsFit bits} {live : Nat → Prop}
    (decoded : DecodedOccupied before R F ref tags live)
    (depthFrame : ∀ v : Fin R.slots,
      after[(R.depthAddr v).val]? = before[(R.depthAddr v).val]?)
    (recordFrame : ∀ v : Fin R.slots, ∀ j : Fin 18,
      after[R.base.val + 18*v.val+j.val]? = before[R.base.val + 18*v.val+j.val]?) :
    DecodedOccupied after (keepRegion same R) F ref tags live := by
  refine ⟨decoded.size_le, decoded.valid, decoded.live_lt_size, ?_, ?_,
    decoded.parent_eq, decoded.jump_eq, decoded.parent_live, decoded.jump_live⟩
  · intro u liveU
    have hit := Nat.lt_of_lt_of_le (decoded.live_lt_size u liveU) decoded.size_le
    have old := decoded.depth_exact u liveU
    have eq := depthFrame ⟨u,hit⟩
    have hitAfter : u < (keepRegion same R).slots := hit
    unfold depthAt
    rw [dite_eq_left hitAfter]
    simp only [keepRegion]
    simp only [depthAt, dite_eq_left hit] at old
    rw [Array.getElem?_eq_getElem (by rw [same]; exact R.depthMem ⟨u,hit⟩),
      Array.getElem?_eq_getElem (R.depthMem ⟨u,hit⟩)] at eq
    exact (congrArg Fin.val (Option.some.inj eq)).trans old
  · intro u liveU
    have hit := Nat.lt_of_lt_of_le (decoded.live_lt_size u liveU) decoded.size_le
    have old := decoded.record_exact u liveU
    rw [← old]
    have hitAfter : u < (keepRegion same R).slots := hit
    unfold recordAt
    rw [dite_eq_left hitAfter, dite_eq_left hit]
    simp only [keepRegion, readStoredAt]
    apply congrArg (storedCodec tags).decode
    funext j
    exact readBlock_eq R.base u (R.recordAddr ⟨u,hit⟩) (R.recordMem ⟨u,hit⟩)
      (by rw [same]; exact R.recordMem ⟨u,hit⟩) j (recordFrame ⟨u,hit⟩ j)

end PaperB.RamExitBankView
