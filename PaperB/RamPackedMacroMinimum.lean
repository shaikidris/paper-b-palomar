module

public import PaperB.StaticBlockMinimum
public import PaperB.RamForestSweepBase
public import PaperB.RamForestPhaseLink
public import PaperB.RamDepthSeekFrame

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

namespace PaperB.StaticLookup.RamMacroMinimum

open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamForestProgram.Sweep
  (step_branchLt_true step_branchLt_false step_loadInput_at sub_val_exact word_mem_eq_of_map_val)
open WordOps (add_no_wrap)

variable {bits inputCap workCap n blocks levels : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

/-- Floor logs, widths, row pointers, block depths, Euler positions and
rectangular sparse rows, in that order. -/
def payloadWords (blocks levels : Nat) : Nat :=
  blocks + 1 + levels + levels + blocks + blocks + levels * blocks

structure Banks (blocks levels cap : Nat) where
  base : Nat
  fits : base + payloadWords blocks levels ≤ cap

namespace Banks

def powerBase (B : Banks blocks levels inputCap) : Nat := B.base + (blocks + 1)
def directoryBase (B : Banks blocks levels inputCap) : Nat := B.powerBase + levels
def depthBase (B : Banks blocks levels inputCap) : Nat := B.directoryBase + levels
def positionBase (B : Banks blocks levels inputCap) : Nat := B.depthBase + blocks
def rowsBase (B : Banks blocks levels inputCap) : Nat := B.positionBase + blocks
def rowBase (B : Banks blocks levels inputCap) (level : Fin levels) : Nat :=
  B.rowsBase + level.val * blocks

private theorem cap_eq (B : Banks blocks levels inputCap) :
    B.base + payloadWords blocks levels = B.rowsBase + levels * blocks := by
  unfold payloadWords rowsBase positionBase depthBase directoryBase powerBase
  omega

theorem log_fits (B : Banks blocks levels inputCap) {span : Nat} (fit : span ≤ blocks) :
    B.base + span < inputCap := by
  have cap := B.fits
  unfold payloadWords at cap
  omega

theorem power_fits (B : Banks blocks levels inputCap) (level : Fin levels) :
    B.powerBase + level.val < inputCap := by
  have cap := B.fits
  have fits := level.isLt
  unfold powerBase
  unfold payloadWords at cap
  omega

theorem directory_fits (B : Banks blocks levels inputCap) (level : Fin levels) :
    B.directoryBase + level.val < inputCap := by
  have cap := B.fits
  have fits := level.isLt
  unfold directoryBase powerBase
  unfold payloadWords at cap
  omega

theorem depth_fits (B : Banks blocks levels inputCap) (block : Fin blocks) :
    B.depthBase + block.val < inputCap := by
  have cap := B.fits
  have fits := block.isLt
  unfold depthBase directoryBase powerBase
  unfold payloadWords at cap
  omega

theorem positions_fit (B : Banks blocks levels inputCap) (block : Fin blocks) :
    B.positionBase + block.val < inputCap := by
  have cap := B.fits
  have fits := block.isLt
  unfold positionBase depthBase directoryBase powerBase
  unfold payloadWords at cap
  omega

theorem cell_fits (B : Banks blocks levels inputCap) (level : Fin levels) (start : Fin blocks) :
    B.rowBase level + start.val < inputCap := by
  have cap := B.fits
  rw [B.cap_eq] at cap
  have rowStop := Nat.mul_le_mul_right blocks (Nat.succ_le_of_lt level.isLt)
  rw [Nat.succ_mul] at rowStop
  have inside := start.isLt
  unfold rowBase
  omega

end Banks

theorem payloadWords_le (length : Nat) {f : Fin blocks → Nat}
    (table : SparseMinimumTable f levels)
    (countFit : blocks ≤ length / blockWidth length + 1)
    (eulerFit : blocks ≤ length) (levelsFit : levels ≤ OracleContract.L length) :
    payloadWords blocks levels ≤ 22 * (length + 1) := by
  have logBound : OracleContract.L length ≤ length + 1 := by
    unfold OracleContract.L
    have smaller : Nat.log2 (length + 1) < 2 ^ Nat.log2 (length + 1) := Nat.lt_two_pow_self
    exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le smaller (Nat.log2_self_le (by omega)))
  have cells := table.macro_payload_bound length countFit levelsFit
  rw [table.size_eq, Nat.mul_add, Nat.mul_one] at cells
  unfold payloadWords
  omega

/-- Every word is the corresponding entry of the verified sparse table
or its block-minimum metadata. Construction can fill the rows directly
from their two predecessor cells. -/
structure Payload (input : Input M) (B : Banks blocks levels inputCap)
    (values : Fin n → Nat) (minAt : Fin blocks → Fin n)
    (T : SparseMinimumTable (fun u => values (minAt u)) levels) : Prop where
  log : ∀ span ≤ blocks, (input.words[B.base + span]?).map Fin.val = some span.log2
  levelsFit : ∀ span, 0 < span → span ≤ blocks → span.log2 < levels
  power : ∀ l : Fin levels, (input.words[B.powerBase + l.val]?).map Fin.val = some (T.atLevel l).1
  directory : ∀ l : Fin levels, (input.words[B.directoryBase + l.val]?).map Fin.val = some (B.rowBase l)
  entries : ∀ (l : Fin levels) (j : Fin blocks), (input.words[B.rowBase l + j.val]?).map Fin.val =
    some ((T.atLevel l).2.atStart j).val
  depths : ∀ j : Fin blocks, (input.words[B.depthBase + j.val]?).map Fin.val = some (values (minAt j))
  positions : ∀ j : Fin blocks, (input.words[B.positionBase + j.val]?).map Fin.val = some (minAt j).val

/-- Two overlapping sparse intervals give the answer. Registers 1 and
2 hold the half-open block interval. Registers 0 and 3–6 hold the five
bank bases. Only the result register and scratch 7–10 are written. -/
def queryCode : Program M :=
  #[.sub 7 2 1, .add 10 0 7, .loadInput 10 10, .add 8 3 10, .loadInput 8 8,
    .add 9 4 10, .loadInput 9 9, .sub 8 2 8, .add 7 9 1, .loadInput 7 7,
    .add 8 9 8, .loadInput 8 8, .add 10 5 7, .loadInput 10 10, .add 9 5 8,
    .loadInput 9 9, .branchLt 9 10 17 19, .add 0 6 8, .goto 20, .add 0 6 7,
    .loadInput 0 0, .halt]

def queryPhase : Phase M :=
  Phase.ofLast (queryCode (hi := hi) (hw := hw)) 21 rfl rfl rfl

private theorem readPair (input : Input M) {s : State M}
    {j value : Nat} {d base index : Fin 15}
    (pc : s.pc = j) (fetch₀ : (queryCode (hi := hi) (hw := hw))[j]? = some (.add d base index))
    (fetch₁ : (queryCode (hi := hi) (hw := hw))[j + 1]? = some (.loadInput d d))
    (next : j + 2 < 22) (fits : (reg s base).val + (reg s index).val < inputCap)
    (cell : (input.words[(reg s base).val + (reg s index).val]?).map Fin.val = some value) :
    ∃ t, Steps (queryCode (hi := hi) (hw := hw)) input 2 s t ∧ t.pc = j + 2 ∧
      (reg t d).val = value ∧ (∀ r : Fin 15, r ≠ d → reg t r = reg s r) ∧ t.data = s.data := by
  let code := queryCode (hi := hi) (hw := hw)
  have size : code.size = 22 := rfl
  have placed : Placed code j (indexedInputRead d base index) := by
    intro k op word
    have inside : k < 2 := (List.getElem?_eq_some_iff.mp word).1
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero, fetch₀, Option.some.inj word]
    · rw [fetch₁, Option.some.inj word]
  obtain ⟨t, path, loc, done, keep, data⟩ := indexedInputRead_steps
    (input := input) (code := code) placed pc (by rwa [size]) fits
  have loaded := congrArg (Option.map Fin.val) done
  rw [cell] at loaded
  exact ⟨t, path, loc, Option.some.inj loaded, keep, data⟩

private theorem selectAnswer {B : Banks blocks levels inputCap} {values : Fin n → Nat}
    {minAt : Fin blocks → Fin n} {T : SparseMinimumTable (fun u => values (minAt u)) levels}
    (input : Input M) (P : Payload input B values minAt T) (left right : Fin blocks)
    {s : State M} (pc : s.pc = 16)
    (lPos : (reg s 7).val = left.val) (rPos : (reg s 8).val = right.val)
    (lDepth : (reg s 10).val = values (minAt left))
    (rDepth : (reg s 9).val = values (minAt right))
    (base : (reg s 6).val = B.positionBase) :
    ∃ t work, work ≤ 4 ∧ Steps (queryCode (hi := hi) (hw := hw)) input work s t ∧ t.pc = 21 ∧
      (reg t 0).val = (minAt (smallerIndex (fun u => values (minAt u)) left right)).val ∧
      t.data = s.data := by
  let code := queryCode (hi := hi) (hw := hw)
  have size : code.size = 22 := rfl
  let best := smallerIndex (fun u => values (minAt u)) left right
  have pick : ∃ u work, work ≤ 3 ∧ Steps code input work s u ∧ u.pc = 20 ∧
      (reg u 0).val = B.positionBase + best.val ∧ u.data = s.data := by
    by_cases better : values (minAt right) < values (minAt left)
    · have bestEq : best = right := by
        unfold best smallerIndex
        exact ite_eq_right (Nat.not_le_of_gt better)
      obtain ⟨a, test, apc, ak, ad⟩ := step_branchLt_true (input := input) (code := code)
        (s := s) (x := 9) (y := 10) (yesPC := 17) (noPC := 19)
        (by rw [pc]; rfl) (by rwa [rDepth, lDepth]) (by rw [size]; decide)
      obtain ⟨v, add, vpc, address, _, vd⟩ := step_add_at (input := input) (code := code)
        (s := a) (dst := 0) (lhs := 6) (rhs := 8)
        (by rw [apc]; rfl) (by rw [apc, size]; exact (by decide : 18 < 22))
      have unsigned : (reg a 6).val + (reg a 8).val < 2 ^ bits := by
        rw [ak 6, ak 8, base, rPos]
        exact Nat.lt_of_lt_of_le (B.positions_fit right) hi
      let u : State M := {v with pc := 20}
      have go : step code input v = some (.next u) :=
        step_goto_at (by rw [vpc, apc]; rfl) (by rw [size]; decide)
      refine ⟨u, 3, by decide, .cons test (.cons add (.cons go (.zero u))), rfl, ?_, vd.trans ad⟩
      change (reg v 0).val = _
      rw [address, add_no_wrap _ _ unsigned, ak 6, ak 8, base, rPos, bestEq]
    · have bestEq : best = left := by
        unfold best smallerIndex
        exact ite_eq_left (Nat.le_of_not_lt better)
      obtain ⟨a, test, apc, ak, ad⟩ := step_branchLt_false (input := input) (code := code)
        (s := s) (x := 9) (y := 10) (yesPC := 17) (noPC := 19)
        (by rw [pc]; rfl) (by rw [rDepth, lDepth]; omega) (by rw [size]; decide)
      obtain ⟨v, add, vpc, address, _, vd⟩ := step_add_at (input := input) (code := code)
        (s := a) (dst := 0) (lhs := 6) (rhs := 7)
        (by rw [apc]; rfl) (by rw [apc, size]; exact (by decide : 20 < 22))
      have unsigned : (reg a 6).val + (reg a 7).val < 2 ^ bits := by
        rw [ak 6, ak 7, base, lPos]
        exact Nat.lt_of_lt_of_le (B.positions_fit left) hi
      refine ⟨v, 2, by decide, .cons test (.cons add (.zero v)), by rw [vpc, apc], ?_, vd.trans ad⟩
      rw [address, add_no_wrap _ _ unsigned, ak 6, ak 7, base, lPos, bestEq]
  obtain ⟨u, work, bound, path, upc, atCell, ud⟩ := pick
  obtain ⟨w, word, val⟩ := word_mem_eq_of_map_val (P.positions best)
  obtain ⟨t, get, tpc, result, _, td⟩ := step_loadInput_at (input := input) (code := code)
    (s := u) (d := 0) (addr := 0) (by rw [upc]; rfl) (by rw [upc, size]; decide)
    (by rw [atCell]; exact word)
  exact ⟨t, work + 1, by omega, path.append (.cons get (.zero t)), by rw [tpc, upc],
    by rw [result, val], td.trans ud⟩

/-- Read a nonempty half-open block range. The returned Euler position
minimizes the original depth values on the union of those blocks. -/
theorem query_block_range {B : Banks blocks levels inputCap}
    (input : Input M) (partition : BlockPartition n blocks) (values : Fin n → Nat)
    (minAt : Fin blocks → Fin n)
    (minima : ∀ j, IsMinimum values (partition.start j) (partition.stop j) (minAt j))
    (T : SparseMinimumTable (fun u => values (minAt u)) levels)
    (P : Payload input B values minAt T) (a z : Fin blocks) (ordered : a.val ≤ z.val)
    {s : State M} (pc : s.pc = 0)
    (r0 : (reg s 0).val = B.base) (r1 : (reg s 1).val = a.val) (r2 : (reg s 2).val = z.val + 1)
    (r3 : (reg s 3).val = B.powerBase) (r4 : (reg s 4).val = B.directoryBase)
    (r5 : (reg s 5).val = B.depthBase) (r6 : (reg s 6).val = B.positionBase) :
    ∃ (t : State M) (result : Fin n) (work : Nat), work ≤ 20 ∧
      Steps (queryCode (hi := hi) (hw := hw)) input work s t ∧ t.pc = 21 ∧
      (reg t 0).val = result.val ∧ IsMinimum values (partition.start a) (partition.stop z) result ∧
      t.data = s.data := by
  let code := queryCode (hi := hi) (hw := hw)
  have codeSize : code.size = 22 := rfl
  let span := z.val + 1 - a.val
  have zFit := z.isLt
  have spanPos : 0 < span := by dsimp [span]; omega
  have spanFit : span ≤ blocks := by dsimp [span]; omega
  let ell : Fin levels := ⟨span.log2, P.levelsFit span spanPos spanFit⟩
  let row := T.atLevel ell
  have pow : row.1 = 2 ^ span.log2 := T.width_eq ell
  have rowPos : 0 < row.1 := by rw [pow]; exact Nat.two_pow_pos _
  have lowerFit : a.val + row.1 ≤ z.val + 1 := by
    rw [pow]
    have lower := Nat.log2_self_le (show span ≠ 0 by omega)
    change 2 ^ span.log2 ≤ z.val + 1 - a.val at lower
    omega
  have within : z.val + 1 ≤ a.val + row.1 + row.1 := by
    rw [pow]
    have upper := Nat.lt_log2_self (n := span)
    rw [Nat.pow_succ, Nat.mul_two] at upper
    change z.val + 1 - a.val < 2 ^ span.log2 + 2 ^ span.log2 at upper
    omega
  let endStart : Fin blocks := ⟨z.val + 1 - row.1, by omega⟩
  let left := row.2.atStart a
  let right := row.2.atStart endStart
  obtain ⟨u, spanCalc, upc, subtraction, uk, ud⟩ := step_sub_at (input := input) (code := code)
    (s := s) (dst := 7) (lhs := 2) (rhs := 1)
    (by rw [pc]; rfl) (by rw [pc, codeSize]; decide)
  have safe : (reg s 1).val ≤ (reg s 2).val := by rw [r1, r2]; omega
  have spanU : (reg u 7).val = span := by rw [subtraction, sub_val_exact safe, r1, r2]
  have logAddr : (reg u 0).val + (reg u 7).val = B.base + span := by
    rw [uk 0 (by decide : (0 : Fin 15) ≠ 7), r0, spanU]
  obtain ⟨v, log, vpc, levelV, vk, vd⟩ := readPair input (j := 1) (base := 0) (index := 7) (d := 10)
    (by rw [upc, pc]) rfl rfl (by decide) (by rw [logAddr]; exact B.log_fits spanFit)
    (by rw [logAddr]; exact P.log span spanFit)
  have powerAddr : (reg v 3).val + (reg v 10).val = B.powerBase + ell.val := by
    rw [vk 3 (by decide), uk 3 (by decide : (3 : Fin 15) ≠ 7), r3, levelV]
  obtain ⟨w, width, wpc, widthW, wk, wd⟩ := readPair input (j := 3) (base := 3) (index := 10) (d := 8)
    vpc rfl rfl (by decide) (by rw [powerAddr]; exact B.power_fits ell)
    (by rw [powerAddr]; exact P.power ell)
  have directoryAddr : (reg w 4).val + (reg w 10).val = B.directoryBase + ell.val := by
    rw [wk 4 (by decide), vk 4 (by decide), uk 4 (by decide : (4 : Fin 15) ≠ 7), r4,
      wk 10 (by decide), levelV]
  obtain ⟨p, directory, ppc, rowP, pk, pd⟩ := readPair input (j := 5) (base := 4) (index := 10) (d := 9)
    wpc rfl rfl (by decide) (by rw [directoryAddr]; exact B.directory_fits ell)
    (by rw [directoryAddr]; exact P.directory ell)
  have original (r : Fin 15) (safeReg : 1 ≤ r.val ∧ r.val ≤ 6) : reg p r = reg s r := by
    have away (d : Fin 15) (larger : 7 ≤ d.val) : r ≠ d := fun eq => by subst r; omega
    rw [pk r (away 9 (by decide)), wk r (away 8 (by decide)),
      vk r (away 10 (by decide)), uk r (away 7 (by decide))]
  have widthP : (reg p 8).val = row.1 := by rw [pk 8 (by decide), widthW]
  obtain ⟨q, shift, qpc, rightStart, qk, qd⟩ := step_sub_at (input := input) (code := code)
    (s := p) (dst := 8) (lhs := 2) (rhs := 8)
    (by rw [ppc]; rfl) (by rw [ppc, codeSize]; decide)
  have shiftSafe : (reg p 8).val ≤ (reg p 2).val := by
    rw [widthP, original 2 ⟨by decide, by decide⟩, r2]
    omega
  have startQ : (reg q 8).val = endStart.val := by
    rw [rightStart, sub_val_exact shiftSafe, original 2 ⟨by decide, by decide⟩, r2, widthP]
  have firstAddr : (reg q 9).val + (reg q 1).val = B.rowBase ell + a.val := by
    rw [qk 9 (by decide : (9 : Fin 15) ≠ 8), rowP,
      qk 1 (by decide : (1 : Fin 15) ≠ 8), original 1 ⟨by decide, by decide⟩, r1]
  obtain ⟨r, first, rpc, leftR, rk, rdata⟩ := readPair input (j := 8) (base := 9) (index := 1) (d := 7)
    (by rw [qpc, ppc]) rfl rfl (by decide) (by rw [firstAddr]; exact B.cell_fits ell a)
    (by rw [firstAddr]; exact P.entries ell a)
  have lastAddr : (reg r 9).val + (reg r 8).val = B.rowBase ell + endStart.val := by
    rw [rk 9 (by decide), qk 9 (by decide : (9 : Fin 15) ≠ 8), rowP, rk 8 (by decide), startQ]
  obtain ⟨x, last, xpc, rightX, xk, xd⟩ := readPair input (j := 10) (base := 9) (index := 8) (d := 8)
    rpc rfl rfl (by decide) (by rw [lastAddr]; exact B.cell_fits ell endStart)
    (by rw [lastAddr]; exact P.entries ell endStart)
  have stable (j : Fin 15) (safe : 1 ≤ j.val ∧ j.val ≤ 6) : reg x j = reg s j := by
    have away (d : Fin 15) (larger : 7 ≤ d.val) : j ≠ d := fun eq => by subst j; omega
    rw [xk j (away 8 (by decide)), rk j (away 7 (by decide)), qk j (away 8 (by decide)), original j safe]
  have ldAddr : (reg x 5).val + (reg x 7).val = B.depthBase + left.val := by
    rw [stable 5 ⟨by decide, by decide⟩, r5, xk 7 (by decide), leftR]
  obtain ⟨y, ld, ypc, depthY, yk, yd⟩ := readPair input (j := 12) (base := 5) (index := 7) (d := 10)
    xpc rfl rfl (by decide) (by rw [ldAddr]; exact B.depth_fits left)
    (by rw [ldAddr]; exact P.depths left)
  have rdAddr : (reg y 5).val + (reg y 8).val = B.depthBase + right.val := by
    rw [yk 5 (by decide), stable 5 ⟨by decide, by decide⟩, r5, yk 8 (by decide), rightX]
  obtain ⟨f, rd, fpc, depthF, fk, fd⟩ := readPair input (j := 14) (base := 5) (index := 8) (d := 9)
    ypc rfl rfl (by decide) (by rw [rdAddr]; exact B.depth_fits right)
    (by rw [rdAddr]; exact P.depths right)
  obtain ⟨t, cost, bound, chosen, tpc, result, td⟩ := selectAnswer input P left right fpc
    (by rw [fk 7 (by decide), yk 7 (by decide), xk 7 (by decide), leftR])
    (by rw [fk 8 (by decide), yk 8 (by decide), rightX])
    (by rw [fk 10 (by decide), depthY]) depthF
    (by rw [fk 6 (by decide), yk 6 (by decide), stable 6 ⟨by decide, by decide⟩, r6])
  have begin : Steps code input 7 s p :=
    ((Steps.cons spanCalc (Steps.zero u)).append log |>.append width |>.append directory)
  have loaded : Steps code input 16 s f :=
    (((begin.append (.cons shift (.zero q))).append first).append last |>.append ld |>.append rd)
  have info : IsMinimum (fun u => values (minAt u)) a.val (z.val + 1)
      (smallerIndex (fun u => values (minAt u)) left right) :=
    row.2.queryOverlap_exact a.val (z.val + 1) z.isLt rowPos lowerFit within
  have output := partition.lift_blocks values minAt minima (a := a) (b := z) info
  exact ⟨t, _, 16 + cost, by omega, loaded.append chosen, tpc, result, output,
    td.trans (fd.trans (yd.trans (xd.trans (rdata.trans (qd.trans (pd.trans (wd.trans (vd.trans ud))))))))⟩

/-- A complete-block lookup halts within 21 instructions from its sealed
input and changes no working-memory word. -/
theorem run_block_range {B : Banks blocks levels inputCap}
    (input : Input M) (partition : BlockPartition n blocks) (values : Fin n → Nat)
    (minAt : Fin blocks → Fin n)
    (minima : ∀ j, IsMinimum values (partition.start j) (partition.stop j) (minAt j))
    (T : SparseMinimumTable (fun u => values (minAt u)) levels)
    (P : Payload input B values minAt T) (a z : Fin blocks) (ordered : a.val ≤ z.val)
    (s : State M)
    (r0 : (reg s 0).val = B.base) (r1 : (reg s 1).val = a.val) (r2 : (reg s 2).val = z.val + 1)
    (r3 : (reg s 3).val = B.powerBase) (r4 : (reg s 4).val = B.directoryBase)
    (r5 : (reg s 5).val = B.depthBase) (r6 : (reg s 6).val = B.positionBase) :
    ∃ (t : State M) (result : Fin n) (work : Nat), work ≤ 21 ∧
      run (queryPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩ ∧
      (reg t 0).val = result.val ∧ IsMinimum values (partition.start a) (partition.stop z) result ∧
      t.data = s.data := by
  obtain ⟨t, result, work, bound, steps, loc, output, exactMin, frame⟩ :=
    query_block_range input partition values minAt minima T P a z ordered
      (s := Phase.initial s) rfl r0 r1 r2 r3 r4 r5 r6
  have halted : step (queryCode (hi := hi) (hw := hw)) input t = some (.halted t) :=
    step_halt_at (by rw [loc]; rfl)
  exact ⟨t, result, work + 1, by omega, steps.halts halted, output, exactMin, frame⟩

/-- The caller can keep its input bases and high registers across the
fixed lookup. Only register 0 and scratch registers 7–10 can change. -/
theorem query_register_frame (input : Input M) {s t : State M} {work : Nat}
    (exec : run (queryPhase (hi := hi) (hw := hw)).code input work (Phase.initial s) = some ⟨t, work⟩)
    (r : Fin 15) (stable : (1 ≤ r.val ∧ r.val ≤ 6) ∨ 11 ≤ r.val) :
    reg t r = reg s r := by
  apply run_register_frame exec r
  have noWrite (d : Fin 15) (writes : d.val = 0 ∨ (7 ≤ d.val ∧ d.val ≤ 10)) : d ≠ r := by
    intro eq
    subst d
    omega
  have zero := noWrite 0 (Or.inl rfl)
  have seven := noWrite 7 (Or.inr ⟨by decide, by decide⟩)
  have eight := noWrite 8 (Or.inr ⟨by decide, by decide⟩)
  have nine := noWrite 9 (Or.inr ⟨by decide, by decide⟩)
  have ten := noWrite 10 (Or.inr ⟨by decide, by decide⟩)
  change ((queryCode (hi := hi) (hw := hw)).toList.all
    fun op => registerDestination (L := M) op != some r) = true
  simp [queryCode, registerDestination, zero, seven, eight, nine, ten]


end PaperB.StaticLookup.RamMacroMinimum
