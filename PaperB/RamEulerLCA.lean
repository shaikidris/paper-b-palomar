module

public import PaperB.RamEulerRangeQuery
public import PaperB.StaticEulerOffsets
public import PaperB.RamDomAndStaticTree

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamEulerLCA

open LabelledQuotient
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
open RamDomAndStaticTree (PhasesExec linkNonEmpty run_linkNonEmpty)

variable {bits inputCap workCap extra : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- The two Euler columns consumed by the wrapper. The depths and range
    tables are governed by the range kernel's separate payload contract. -/
structure Columns {N length : Nat} {root : Fin N} {parent : Fin N → Fin N}
    (tour : EulerColumns root parent length) (firstBase visitBase : Nat)
    (data : Array (Machine.Word bits)) : Prop where
  first : ∀ x, (data[firstBase + x.val]?).map Fin.val = some (tour.first x).val
  visit : ∀ p, (data[visitBase + p.val]?).map Fin.val = some (tour.vertex p).val

theorem Columns.of_scatter {N : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    {firstBase visitBase : Nat} {data : Array (Machine.Word bits)}
    (first : ∀ x : Fin N, (data[firstBase + x.val]?).map Fin.val =
      some (enterOffset root parent depth x))
    (visits : ∀ (i : Nat) (fit : i < (eulerVisits root parent depth).length),
      (data[visitBase + i]?).map Fin.val = some ((eulerVisits root parent depth)[i]'fit).val) :
    Columns (buildEulerColumns tree) firstBase visitBase data := by
  constructor
  · intro x
    rw [buildEulerColumns_first tree x]
    exact first x
  · intro p
    rw [buildEulerColumns_vertex tree p]
    exact visits p.val _

theorem Columns.retained {N length : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {tour : EulerColumns root parent length} {firstBase visitBase : Nat}
    {data retained : Array (Machine.Word bits)}
    (columns : Columns tour firstBase visitBase data) (limit : Nat)
    (firstFit : firstBase + N ≤ limit) (visitFit : visitBase + length ≤ limit)
    (same : ∀ a < limit, retained[a]? = data[a]?) :
    Columns tour firstBase visitBase retained := by
  exact ⟨fun x => by rw [same _ (by have := x.isLt; omega)]; exact columns.first x,
    fun p => by rw [same _ (by have := p.isLt; omega)]; exact columns.visit p⟩

/-- Seal the scatter outputs and range tables in a single address-
    preserving input prefix. Query scratch capacity is independent. -/
theorem prefix_payload {N width arenaCap : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (B : RamStaticEulerTables.Banks (2 * N - 1) width (extra + 1) arenaCap)
    {firstBase visitBase : Nat} {data : Array (Machine.Word bits)} (positive : 0 < width)
    (tables : RamStaticEulerTables.Filled B (fun i => depth ((buildEulerColumns tree).vertex i))
      positive (Fin.pos ((buildEulerColumns tree).first root)) data)
    (first : ∀ x : Fin N, (data[firstBase + x.val]?).map Fin.val =
      some (enterOffset root parent depth x))
    (visits : ∀ (i : Nat) (fit : i < (eulerVisits root parent depth).length),
      (data[visitBase + i]?).map Fin.val = some ((eulerVisits root parent depth)[i]'fit).val)
    (fits : inputCap ≤ data.size)
    (retains : B.micro.base + RamMicroMinimum.payloadWords width ≤ inputCap)
    (firstFit : firstBase + N ≤ inputCap) (visitFit : visitBase + (2 * N - 1) ≤ inputCap)
    (levelsFit : ∀ j, 0 < j → j ≤ blockCount (2 * N - 1) width → j.log2 < extra + 1) :
    let input := RamStaticEulerSeal.prefixInput (hi := hi) (hw := hw) data fits
    RamStaticEulerTables.QueryPayload B input (fun i => depth ((buildEulerColumns tree).vertex i))
      positive (Fin.pos ((buildEulerColumns tree).first root)) ∧
      Columns (buildEulerColumns tree) firstBase visitBase input.words := by
  intro input
  exact ⟨RamStaticEulerSeal.prefix_query_payload tables fits retains levelsFit,
    (Columns.of_scatter tree first visits).retained inputCap firstFit visitFit
      (fun _ below => RamStaticEulerSeal.prefix_read data fits below)⟩

private theorem readColumn (input : Input M) {code : Program M} {s : State M}
    {d base : Fin 15} {pc addr i value : Nat}
    (loc : s.pc = pc) (inst : code[pc]? = some (.add d base d))
    (load : code[pc + 1]? = some (.loadInput d d)) (next : pc + 2 < code.size)
    (hasBase : (reg s base).val = addr) (hasIndex : (reg s d).val = i)
    (read : (input.words[addr + i]?).map Fin.val = some value) :
    ∃ t, Steps code input 2 s t ∧ t.pc = pc + 2 ∧ (reg t d).val = value ∧
      (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  obtain ⟨word, cell, wordValue⟩ := word_mem_eq_of_map_val read
  have addrFits : addr + i < inputCap := by
    by_cases inside : addr + i < inputCap
    · exact inside
    · have size : input.words.size = inputCap := input.size_eq
      rw [Array.getElem?_eq_none (by omega)] at cell
      cases cell
  obtain ⟨a, add, apc, dest, keepA, dataA⟩ := step_add15_at (input := input)
    (loc.symm ▸ inst) (by rw [loc]; omega)
  have here : a.pc = pc + 1 := apc.trans (congrArg (· + 1) loc)
  have bound : (reg s base).val + (reg s d).val < 2 ^ bits := by rw [hasBase, hasIndex]; omega
  have address : (reg a d).val = addr + i := by
    rw [dest, WordOps.add_no_wrap _ _ bound, hasBase, hasIndex]
  obtain ⟨t, get, tpc, found, keepT, dataT⟩ := step_loadInput_at (input := input)
    (here.symm ▸ load) (by rw [here]; omega) (by rw [address]; exact cell)
  exact ⟨t, .cons add (.cons get (.zero t)), by rw [tpc, here],
    by rw [found, wordValue], fun r h => (keepT r h).trans (keepA r h), dataT.trans dataA⟩

private def loadCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 4 ⟨1, wide⟩, .storeData 4 3, .add 10 2 10, .loadInput 10 10,
    .add 11 2 11, .loadInput 11 11, .halt]

private def loadPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (loadCode (hi := hi) (hw := hw) wide) 6 rfl rfl rfl

private theorem run_load (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (firstBase visitBase x y fx fy : Nat) (scratch : 1 < workCap)
    (first : (reg s 2).val = firstBase) (visit : (reg s 3).val = visitBase)
    (left : (reg s 10).val = x) (right : (reg s 11).val = y)
    (rowX : (input.words[firstBase + x]?).map Fin.val = some fx)
    (rowY : (input.words[firstBase + y]?).map Fin.val = some fy) :
    ∃ t, run (loadPhase (hi := hi) (hw := hw) wide).code input 7 (Phase.initial s) = some ⟨t, 7⟩ ∧
      (reg t 10).val = fx ∧ (reg t 11).val = fy ∧
      (t.data[1]?).map Fin.val = some visitBase ∧
      (∀ r : Fin 15, r ≠ 4 → r ≠ 10 → r ≠ 11 → reg t r = reg s r) ∧
      (∀ j, j ≠ 1 → t.data[j]? = s.data[j]?) := by
  let code := loadCode (hi := hi) (hw := hw) wide
  obtain ⟨a, init, apc, one, keepA, dataA⟩ := step_imm_at (input := input)
    (code := code) (s := Phase.initial s) (d := 4) (w := ⟨1, wide⟩) rfl (by change 1 < 7; decide)
  have addr : (reg a 4).val = 1 := by rw [one]
  obtain ⟨b, store, bpc, saved, frame, keepB⟩ := step_storeData_val (input := input)
    (code := code) (s := a) (addrReg := 4) (src := 3)
    (by rw [apc]; rfl) (by rw [apc]; change 2 < 7; decide) (by rw [addr]; exact scratch)
  change ∀ (r : Fin 15), r ≠ 4 → reg a r = reg s r at keepA
  have atB : b.pc = 2 := by rw [bpc, apc]; rfl
  obtain ⟨c, readX, cpc, resultX, keepC, dataC⟩ := readColumn input (code := code) (s := b)
    (d := 10) (base := 2) atB rfl rfl (by change 4 < 7; decide)
    (by rw [keepB 2, keepA 2 (by decide), first])
    (by rw [keepB 10, keepA 10 (by decide), left]) rowX
  obtain ⟨t, readY, tpc, resultY, keepT, dataT⟩ := readColumn input (code := code) (s := c)
    (d := 11) (base := 2) (pc := 4) cpc rfl rfl (by change 6 < 7; decide)
    (by rw [keepC 2 (by decide), keepB 2, keepA 2 (by decide), first])
    (by rw [keepC 11 (by decide), keepB 11, keepA 11 (by decide), right]) rowY
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have path : Steps code input 6 (Phase.initial s) t := .cons init (.cons store (readX.append readY))
  have data := dataT.trans dataC
  refine ⟨t, path.halts halt, by rw [keepT 10 (by decide), resultX], resultY, ?_, ?_, ?_⟩
  · rw [data, ← addr, saved, keepA 3 (by decide), visit]
  · intro r h₄ h₁₀ h₁₁
    exact (keepT r h₁₁).trans ((keepC r h₁₀).trans ((keepB r).trans (keepA r h₄)))
  · intro j n
    rw [data, frame j (by rwa [addr]), dataA]
    rfl

private def orderCode : Program M :=
  #[.branchLt 11 10 1 4, .mov 4 10, .mov 10 11, .mov 11 4, .halt]

private def orderPhase : Phase M :=
  Phase.ofLast (orderCode (hi := hi) (hw := hw)) 4 rfl rfl rfl

private theorem run_order (input : Input M) (s : State M) {length : Nat}
    (x y : Fin length) (left : (reg s 10).val = x.val) (right : (reg s 11).val = y.val) :
    ∃ t work, ∃ lo last : Fin length, work ≤ 5 ∧ lo.val ≤ last.val ∧
      ((lo = x ∧ last = y) ∨ (lo = y ∧ last = x)) ∧
      run (orderPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 10).val = lo.val ∧ (reg t 11).val = last.val ∧
      (∀ r : Fin 15, r ≠ 4 → r ≠ 10 → r ≠ 11 → reg t r = reg s r) ∧ t.data = s.data := by
  let code := orderCode (hi := hi) (hw := hw)
  have test : code[(Phase.initial s).pc]? = some (.branchLt 11 10 1 4) := rfl
  by_cases reverse : y.val < x.val
  · obtain ⟨a, branch, apc, keepA, dataA⟩ := step_branchLt_true (input := input)
      test (by change (reg s 11).val < (reg s 10).val; rw [right, left]; exact reverse)
      (by change 1 < 5; decide)
    change ∀ r : Fin 15, reg a r = reg s r at keepA
    obtain ⟨b, save, bpc, held, keepB, dataB⟩ := step_mov_at (input := input)
      (code := code) (s := a) (d := 4) (src := 10)
      (by rw [apc]; rfl) (by rw [apc]; change 2 < 5; decide)
    obtain ⟨c, move, cpc, result, keepC, dataC⟩ := step_mov_at (input := input)
      (code := code) (s := b) (d := 10) (src := 11)
      (by rw [bpc, apc]; rfl) (by rw [bpc, apc]; change 3 < 5; decide)
    obtain ⟨t, restore, tpc, back, keepT, dataT⟩ := step_mov_at (input := input)
      (code := code) (s := c) (d := 11) (src := 4)
      (by rw [cpc, bpc, apc]; rfl) (by rw [cpc, bpc, apc]; change 4 < 5; decide)
    have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc, cpc, bpc, apc]; rfl)
    have path : Steps code input 4 (Phase.initial s) t :=
      .cons branch (.cons save (.cons move (.cons restore (.zero t))))
    exact ⟨t, 5, y, x, by decide, Nat.le_of_lt reverse, Or.inr ⟨rfl, rfl⟩, path.halts halt,
      by rw [keepT 10 (by decide), result, keepB 11 (by decide), keepA 11, right],
      by rw [back, keepC 4 (by decide), held, keepA 10, left],
      fun r a₄ a₁₀ a₁₁ => (keepT r a₁₁).trans ((keepC r a₁₀).trans ((keepB r a₄).trans (keepA r))),
      dataT.trans (dataC.trans (dataB.trans dataA))⟩
  · have ordered := Nat.le_of_not_gt reverse
    obtain ⟨t, branch, pc, keep, data⟩ := step_branchLt_false (input := input)
      test (by change (reg s 10).val ≤ (reg s 11).val; rw [left, right]; exact ordered)
      (by change 4 < 5; decide)
    change ∀ r : Fin 15, reg t r = reg s r at keep
    have halt : step code input t = some (.halted t) := step_halt_at (by rw [pc]; rfl)
    exact ⟨t, 2, x, y, by decide, ordered, Or.inl ⟨rfl, rfl⟩, (Steps.cons branch (.zero t)).halts halt,
      by rw [keep 10, left], by rw [keep 11, right], fun r _ _ _ => keep r, data⟩

private def resultCode (wide : 1 < 2 ^ bits) : Program M :=
  #[.imm 1 ⟨1, wide⟩, .loadData 1 1, .add 0 1 0, .loadInput 0 0, .halt]

private def resultPhase (wide : 1 < 2 ^ bits) : Phase M :=
  Phase.ofLast (resultCode (hi := hi) (hw := hw) wide) 4 rfl rfl rfl

private theorem run_result (wide : 1 < 2 ^ bits) (input : Input M) (s : State M)
    (visitBase pos value : Nat) (point : (reg s 0).val = pos)
    (saved : (s.data[1]?).map Fin.val = some visitBase) (scratch : 1 < workCap)
    (read : (input.words[visitBase + pos]?).map Fin.val = some value) :
    ∃ t, run (resultPhase (hi := hi) (hw := hw) wide).code input 5 (Phase.initial s) = some ⟨t, 5⟩ ∧
      (reg t 0).val = value ∧ t.data = s.data := by
  let code := resultCode (hi := hi) (hw := hw) wide
  obtain ⟨a, init, apc, one, keepA, dataA⟩ := step_imm_at (input := input)
    (code := code) (s := Phase.initial s) (d := 1) (w := ⟨1, wide⟩) rfl (by change 1 < 5; decide)
  change ∀ (r : Fin 15), r ≠ 1 → reg a r = reg s r at keepA
  have addr : (reg a 1).val = 1 := by rw [one]
  obtain ⟨b, recover, bpc, got, keepB, dataB⟩ := step_loadData_reg (input := input)
    (code := code) (s := a) (dst := 1) (addrReg := 1)
    (by rw [apc]; rfl) (by rw [apc]; change 2 < 5; decide)
    (by rw [addr]; exact scratch) (by rw [addr, dataA]; exact saved)
  have here : b.pc = 2 := by rw [bpc, apc]; rfl
  obtain ⟨t, result, tpc, out, _, dataT⟩ := readColumn input (code := code) (s := b)
    (d := 0) (base := 1) here rfl rfl (by change 4 < 5; decide) got
    (by rw [keepB 0 (by decide), keepA 0 (by decide), point]) read
  have halt : step code input t = some (.halted t) := step_halt_at (by rw [tpc]; rfl)
  have path : Steps code input 4 (Phase.initial s) t := .cons init (.cons recover result)
  exact ⟨t, path.halts halt, out, dataT.trans (dataB.trans dataA)⟩

/-- Load and order the first positions, resolve the depth minimum, and
    return the vertex ID at that Euler position. -/
def queryPhase (wide : 1 < 2 ^ bits) : Phase M :=
  linkNonEmpty (loadPhase (hi := hi) (hw := hw) wide)
    [orderPhase, RamEulerRangeQuery.queryPhase wide, resultPhase wide]

/-- The lookup runs on the sealed tables with two writable scratch cells.
    Cell 1 keeps the vertex-column base across the range kernel. -/
theorem run_queryPhase (wide : 1 < 2 ^ bits) (input : Input M)
    {N length width arenaCap : Nat} {root : Fin N} {parent : Fin N → Fin N}
    {depth : Fin N → Nat} (tree : ValidDepthTree root parent depth)
    (tour : EulerColumns root parent length)
    (B : RamStaticEulerTables.Banks length width (extra + 1) arenaCap)
    (positive : 0 < width) (fitsWord : length ≤ 2 ^ bits)
    (sealed : RamStaticEulerTables.QueryPayload B input (fun i => depth (tour.vertex i))
      positive (Fin.pos (tour.first root)))
    (firstBase visitBase : Nat) (columns : Columns tour firstBase visitBase input.words)
    (x y : Fin N) (s : State M) (scratch : 1 < workCap)
    (first : (reg s 2).val = firstBase) (visit : (reg s 3).val = visitBase)
    (left : (reg s 10).val = x.val) (right : (reg s 11).val = y.val)
    (owner : (reg s 0).val = B.euler.metadata.source + length)
    (micro : (reg s 12).val = B.micro.base) (control : (reg s 13).val = B.euler.control)
    (depthBase : (reg s 14).val = B.euler.metadata.source) :
    ∃ t states work, ∃ a : Fin N, work ≤ 149 ∧
      run (queryPhase (hi := hi) (hw := hw) wide).code input work (Phase.initial s) =
        some ⟨t, work⟩ ∧
      SuccessfulTrace (queryPhase (hi := hi) (hw := hw) wide).code input
        (Phase.initial s) states ⟨t, work⟩ ∧ tracePeakWords input states = footprint M ∧
      (reg t 0).val = a.val ∧ IsForestAncestor parent a x ∧ IsForestAncestor parent a y ∧
      (∀ z, IsForestAncestor parent z x → IsForestAncestor parent z y → IsForestAncestor parent z a) ∧
      (∀ j, j ≠ 0 → j ≠ 1 → t.data[j]? = s.data[j]?) := by
  obtain ⟨u, load, leftPos, rightPos, saved, keepU, frameU⟩ :=
    run_load wide input s firstBase visitBase x.val y.val (tour.first x).val (tour.first y).val
      scratch first visit left right (columns.first x) (columns.first y)
  obtain ⟨v, orderWork, lo, last, orderBound, ordered, perm, order, leftV, rightV, keepV, frameV⟩ :=
    run_order input u (tour.first x) (tour.first y) leftPos rightPos
  have kept (r : Fin 15) (h₄ : r ≠ 4) (h₁₀ : r ≠ 10) (h₁₁ : r ≠ 11) :
      reg v r = reg s r := (keepV r h₄ h₁₀ h₁₁).trans (keepU r h₄ h₁₀ h₁₁)
  obtain ⟨w, _, rangeWork, pos, rangeBound, range, _, _, out, minimum, frameW⟩ :=
    RamEulerRangeQuery.run_queryPhase wide input B _ positive (Fin.pos (tour.first root))
      (tour.unit_steps tree) fitsWord sealed lo last ordered v (by omega)
      (by rw [kept 0 (by decide) (by decide) (by decide), owner]) leftV rightV
      (by rw [kept 12 (by decide) (by decide) (by decide), micro])
      (by rw [kept 13 (by decide) (by decide) (by decide), control])
      (by rw [kept 14 (by decide) (by decide) (by decide), depthBase])
  have savedW : (w.data[1]?).map Fin.val = some visitBase := by
    rw [frameW 1 (by decide), frameV, saved]
  obtain ⟨z, get, result, frameZ⟩ := run_result wide input w visitBase pos.val (tour.vertex pos).val
    out savedW scratch (columns.visit pos)
  let p := loadPhase (hi := hi) (hw := hw) wide
  let q := orderPhase (hi := hi) (hw := hw)
  let k := RamEulerRangeQuery.queryPhase (hi := hi) (hw := hw) wide
  let r := resultPhase (hi := hi) (hw := hw) wide
  have phases : PhasesExec input [p, q, k, r] s z (7 + (orderWork + (rangeWork + 5))) :=
    .cons load (.cons order (.cons range (PhasesExec.single r get)))
  obtain ⟨t, states, regs, data, ran, trace, peak⟩ := run_linkNonEmpty [q, k, r] p phases
  have output : reg t 0 = reg z 0 := by
    change t.regs[0]'(by rw [t.regs_size]; change 0 < 15; decide) = z.regs[0]'(by rw [z.regs_size]; change 0 < 15; decide)
    simp only [regs]
  have exactLCA := tour.minimum_lca tree ordered minimum
  have correct : IsForestAncestor parent (tour.vertex pos) x ∧ IsForestAncestor parent (tour.vertex pos) y ∧
      ∀ j, IsForestAncestor parent j x → IsForestAncestor parent j y →
        IsForestAncestor parent j (tour.vertex pos) := by
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := perm
    · simpa only [h₁, h₂, tour.first_at] using exactLCA
    · have ⟨hy, hx, greatest⟩ := exactLCA
      simp only [h₁, h₂, tour.first_at] at hy hx greatest
      exact ⟨hx, hy, fun j atX atY => greatest j atY atX⟩
  refine ⟨t, states, _, tour.vertex pos, by omega, ran, trace, peak, by rw [output, result],
    correct.1, correct.2.1, correct.2.2, ?_⟩
  intro j h₀ h₁
  rw [data, frameZ, frameW j h₀, frameV, frameU j h₁]

end PaperB.StaticLookup.RamEulerLCA
