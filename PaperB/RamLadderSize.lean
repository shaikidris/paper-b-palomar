module

public import PaperB.RamLadderHead

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace PaperB.StaticLookup.RamLadder

open LabelledQuotient LadderHeights ExtendedLadder
open RamProgram
open RamForestProgram (layout)
open RamForestProgram.Sweep (step_branchLt_true step_branchLt_false sub_val_exact)
open WordOps (add_no_wrap)

variable {bits inputCap workCap N : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

theorem addValAt (input : Input M) {code : Program M} {s : State M} {entry x y : Nat}
    {dst lhs rhs : Fin 15} (pc : s.pc = entry)
    (fetch : code[entry]? = some (.add dst lhs rhs)) (next : entry + 1 < code.size)
    (l : (reg s lhs).val = x) (r : (reg s rhs).val = y) (fits : x + y < 2 ^ bits) :
    ∃ t, Steps code input 1 s t ∧ t.pc = entry + 1 ∧ (reg t dst).val = x + y ∧
      (∀ regId : Fin 15, regId ≠ dst → reg t regId = reg s regId) ∧ t.data = s.data := by
  obtain ⟨t, h, loc, value, keep, data⟩ := step_add_at (input := input) (pc.symm ▸ fetch) (pc.symm ▸ next)
  refine ⟨t, .cons h (.zero t), pc ▸ loc, ?_, keep, data⟩
  rw [value, add_no_wrap _ _ (by rw [l, r]; exact fits), l, r]

private theorem subValAt (input : Input M) {code : Program M} {s : State M} {entry x y : Nat}
    {dst lhs rhs : Fin 15} (pc : s.pc = entry)
    (fetch : code[entry]? = some (.sub dst lhs rhs)) (next : entry + 1 < code.size)
    (l : (reg s lhs).val = x) (r : (reg s rhs).val = y) (below : y ≤ x) :
    ∃ t, Steps code input 1 s t ∧ t.pc = entry + 1 ∧ (reg t dst).val = x - y ∧
      (∀ regId : Fin 15, regId ≠ dst → reg t regId = reg s regId) ∧ t.data = s.data := by
  obtain ⟨t, h, loc, value, keep, data⟩ := step_sub_at (input := input) (pc.symm ▸ fetch) (pc.symm ▸ next)
  refine ⟨t, .cons h (.zero t), pc ▸ loc, ?_, keep, data⟩
  rw [value, sub_val_exact (by rw [l, r]; exact below), l, r]

/-- Let `up` count the unextended row. The extended width is either
    `bottomDepth + 1` if the root is reached, or twice `up`. -/
def sizeBody (entry : Nat) : List (Instr bits 15) :=
  indexedDataRead 10 3 8 ++ indexedDataRead 11 2 8 ++ indexedDataRead 12 2 10 ++
    [.sub 13 12 11, .add 13 13 7, .branchLt 11 13 (entry + 9) (entry + 11),
      .add 11 12 7, .goto (entry + 12), .add 11 13 13]

private theorem rowWidth_formula (rows : Rows N) (depth : Fin N → Nat) (v : Fin N)
    (le : depth v ≤ depth (rows[v.val]'v.isLt).bottom) :
    let b := depth (rows[v.val]'v.isLt).bottom
    let up := b - depth v + 1
    cells rows depth v = if depth v < up then b + 1 else up + up := by
  intro b up
  have eq := cells_of_depths (depth := depth) rows v
  change cells rows depth v = (if depth v < up then b + 1 else b - (depth v - up) + 1) at eq
  change depth v ≤ b at le
  by_cases short : depth v < up
  · simpa only [ite_eq_left short] using eq
  · rw [ite_eq_right short, eq, ite_eq_right short]
    dsimp only [up]
    omega

/-- Read the depth words and compute the exact non-wrapping row length.
    All registers shared with the outer scan are preserved. -/
theorem prepare_row (input : Input M) {code : Program M} {s : State M}
    {entry : Nat} {B : Banks N workCap} {O : RowBanks N workCap} {root v : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat} {order : Order root parent}
    (valid : ValidDepthTree root parent depth)
    (place : Placed code entry (sizeBody entry)) (pc : s.pc = entry)
    (next : entry + 12 < code.size)
    (regs : ScanRegisters B O root s) (vReg : (reg s 8).val = v.val)
    (tree : TreeAt B root parent depth order s.data)
    (table : RowsAt B root (build order depth) s.data)
    (head : IsHead root parent (build order depth) v) (wordFit : 2 * N < 2 ^ bits) :
    ∃ t ticks, ticks ≤ 12 ∧ Steps code input ticks s t ∧ t.pc = entry + 12 ∧
      (reg t 10).val = (build order depth)[v.val].bottom.val ∧
      (reg t 11).val = cells (build order depth) depth v ∧
      (∀ r : Fin 15, ScanLive r → reg t r = reg s r) ∧ t.data = s.data := by
  let rows := build order depth
  let bottom := rows[v.val].bottom
  let dv := depth v
  let db := depth bottom
  let up := db - dv + 1
  have le : dv ≤ db := valid.depth_le_of_isForestAncestor ((build_ok order depth).descends v)
  have bottomDepth : db < N := Nat.lt_of_le_of_lt (depth_le_rank valid order bottom) (order.rank bottom).isLt
  have width := head_end_before (depth := depth) rows head v.isLt
  have budget := packedOffset_max valid order (Nat.le_refl N)
  change packedOffset root parent rows depth N ≤ 2 * N at budget
  have widthWord : cells rows depth v < 2 ^ bits := by omega
  have widthEq : cells rows depth v = if dv < up then db + 1 else up + up :=
    rowWidth_formula rows depth v le
  have scanBounds (p : Fin N) : B.depthBase + p.val < workCap := by
    have := B.depthBefore
    have := B.bottomBefore
    have := B.childFits
    have := p.isLt
    omega
  have bottomBounds : B.bottomBase + v.val < workCap := by
    have := B.bottomBefore
    have := B.childFits
    have := v.isLt
    omega
  have p0 : Placed code entry (indexedDataRead 10 3 8) :=
    placedTwo (by rw [← Nat.add_zero entry]; exact place 0 _ rfl) (place 1 _ rfl)
  obtain ⟨a, readBottom, apc, aBottom, keepA, dataA⟩ :=
    readOfCells input p0 pc (by omega) regs.bottomBase vReg bottomBounds (table.bottom v)
  change (reg a 10).val = bottom.val at aBottom
  have p2 : Placed code (entry + 2) (indexedDataRead 11 2 8) :=
    placedTwo (place 2 _ rfl) (by rw [Nat.add_assoc]; exact place 3 _ rfl)
  obtain ⟨b, readD, bpc, bDepth, keepB, dataB⟩ :=
    readOfCells input p2 apc (by omega)
      (by rw [keepA 2 (by decide : (2 : Fin 15) ≠ 10), regs.depthBase])
      (by rw [keepA 8 (by decide : (8 : Fin 15) ≠ 10), vReg]) (scanBounds v)
      (by rw [dataA]; exact tree.depth v)
  change (reg b 11).val = dv at bDepth
  have bBottom : (reg b 10).val = bottom.val := by rw [keepB 10 (by decide : (10 : Fin 15) ≠ 11), aBottom]
  have p4 : Placed code (entry + 4) (indexedDataRead 12 2 10) :=
    placedTwo (place 4 _ rfl) (by rw [Nat.add_assoc]; exact place 5 _ rfl)
  obtain ⟨c, readB, cpc, cDepth, keepC, dataC⟩ :=
    readOfCells input p4 (by omega) (by omega)
      (by rw [keepB 2 (by decide : (2 : Fin 15) ≠ 11), keepA 2 (by decide : (2 : Fin 15) ≠ 10), regs.depthBase])
      bBottom (scanBounds bottom) (by rw [dataB, dataA]; exact tree.depth bottom)
  change (reg c 12).val = db at cDepth
  have cHead : (reg c 11).val = dv := by rw [keepC 11 (by decide : (11 : Fin 15) ≠ 12), bDepth]
  obtain ⟨d, subtract, dpc, delta, keepD, dataD⟩ :=
    subValAt input (by omega) (place 6 _ rfl) (by omega) cDepth cHead le
  have cFrame (r : Fin 15) (live : ScanLive r) : reg c r = reg s r := by
    rw [keepC r (scanLive_ne r 12 live (by decide) (by decide)),
      keepB r (scanLive_ne r 11 live (by decide) (by decide)),
      keepA r (scanLive_ne r 10 live (by decide) (by decide))]
  have dOne : (reg d 7).val = 1 := by
    rw [keepD 7 (by decide), cFrame 7 (by decide), regs.one]
  have upWord : up < 2 ^ bits := by dsimp only [up]; omega
  obtain ⟨e, plusOne, epc, upValue, keepE, dataE⟩ :=
    addValAt input (by omega) (place 7 _ rfl) (by omega) delta dOne upWord
  have eFrame (r : Fin 15) (live : ScanLive r) : reg e r = reg s r := by
    rw [keepE r (scanLive_ne r 13 live (by decide) (by decide)),
      keepD r (scanLive_ne r 13 live (by decide) (by decide)), cFrame r live]
  have eHead : (reg e 11).val = dv := by rw [keepE 11 (by decide), keepD 11 (by decide), cHead]
  have eDep : (reg e 12).val = db := by rw [keepE 12 (by decide), keepD 12 (by decide), cDepth]
  have eOne : (reg e 7).val = 1 := by rw [eFrame 7 (by decide), regs.one]
  have eBottom : (reg e 10).val = bottom.val := by
    rw [keepE 10 (by decide), keepD 10 (by decide), keepC 10 (by decide : (10 : Fin 15) ≠ 12), bBottom]
  have start : Steps code input 8 s e :=
    ((readBottom.append readD).append readB).append subtract |>.append plusOne
  have eData := dataE.trans (dataD.trans (dataC.trans (dataB.trans dataA)))
  have fetch : code[e.pc]? = some (.branchLt 11 13 (entry + 9) (entry + 11)) := by
    rw [show e.pc = entry + 8 by omega]
    exact place 8 _ rfl
  by_cases short : dv < up
  · have lengthEq : cells rows depth v = db + 1 := widthEq.trans (ite_eq_left short)
    obtain ⟨f, branch, fpc, keepF, dataF⟩ :=
      step_branchLt_true (input := input) fetch (by rw [eHead, upValue]; exact short) (by omega)
    obtain ⟨g, write, gpc, lengthG, keepG, dataG⟩ :=
      addValAt input fpc (place 9 _ rfl) (by omega) (by rw [keepF 12, eDep])
        (by rw [keepF 7, eOne]) (by rwa [← lengthEq])
    let t : State M := {g with pc := entry + 12}
    have go : step code input g = some (.next t) :=
      step_goto_at (by rw [gpc, Nat.add_assoc]; exact place 10 _ rfl) next
    have path : Steps code input 11 s t :=
      (start.append (.cons branch (.zero f))).append write |>.append (.cons go (.zero t))
    refine ⟨t, 11, by decide, path, rfl, ?_, ?_, ?_, ?_⟩
    · change (reg g 10).val = bottom.val
      rw [keepG 10 (by decide), keepF 10, eBottom]
    · change (reg g 11).val = cells rows depth v
      rw [lengthG, lengthEq]
    · intro r live
      change reg g r = reg s r
      rw [keepG r (scanLive_ne r 11 live (by decide) (by decide)), keepF r, eFrame r live]
    · exact dataG.trans (dataF.trans eData)
  · have lengthEq : cells rows depth v = up + up := widthEq.trans (ite_eq_right short)
    obtain ⟨f, branch, fpc, keepF, dataF⟩ := step_branchLt_false (input := input) fetch
      (by rw [eHead, upValue]; omega) (by omega)
    have stored : (reg f 13).val = up := by rw [keepF 13, upValue]
    obtain ⟨t, write, pcT, lengthT, keepT, dataT⟩ :=
      addValAt input fpc (place 11 _ rfl) (by omega) stored stored (by rwa [← lengthEq])
    have path : Steps code input 10 s t := (start.append (.cons branch (.zero f))).append write
    refine ⟨t, 10, by decide, path, by omega, ?_, ?_, ?_, dataT.trans (dataF.trans eData)⟩
    · rw [keepT 10 (by decide), keepF 10, eBottom]
    · rw [lengthT, lengthEq]
    · intro r live
      rw [keepT r (scanLive_ne r 11 live (by decide) (by decide)), keepF r, eFrame r live]

end PaperB.StaticLookup.RamLadder
