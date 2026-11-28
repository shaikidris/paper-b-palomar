module

public import Lean
public import PaperB.RamOwnerUniformQuery
public import PaperB.RamOwnerRetainedCertificate
public import PaperB.RamV14QueryDispatch

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

/-!
# M1 Uniform 16-Register Owner-Directory VM & `OwnerCodeFactory`

Compiles the owner-independent symbolic lookup program `symLookupPhase` from
`PaperB.StaticLookup.RamOwnerUniformQuery` into a single fixed-length,
fixed-step-bound `RamV14QueryDispatch.OwnerCodeFactory` (`uniformOwnerLookup`)
operating purely inside the `queryWorkCapV14 = 64` writable scratch array
(`s.data[16..40)` for the 24-word board, `s.data[40..56)` for the 16 virtual
registers, `s.data[56..62)` for VM metadata) plus read-only packed spans in
`I.words`.
-/

namespace PaperB.StaticLookup.RamOwnerUniformVM

open PaperB.Machine (Word)
open PaperB.WordOps (add sub band ltb add_no_wrap sub_val ltb_eq_true)
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamDagReach (layout16 putReg reg_putReg)
open PaperB.StaticLookup.RamWeightedSlices (outerLayout)
open PaperB.StaticLookup.RamOwnerUniformQuery
open PaperB.StaticLookup.RamOwnerRetention
open PaperB.RamV14QueryDispatch (OwnerCodeFactory hdrEntryBase hdrStopBase scA scB queryWorkCapV14)

/-! ### 1. Arithmetic & Literal Width Helpers -/

theorem pow2_ge_32_of_gt_24 {bits : Nat} (h24 : 24 < 2 ^ bits) : 32 ≤ 2 ^ bits := by
  rcases bits with _ | _ | _ | _ | _ | k
  · simp at h24
  · simp at h24
  · simp at h24
  · simp at h24
  · simp at h24
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k + 5)

theorem wide28_of_gt_24 {bits : Nat} (h24 : 24 < 2 ^ bits) : 28 < 2 ^ bits :=
  Nat.lt_of_lt_of_le (by decide : 28 < 32) (pow2_ge_32_of_gt_24 h24)

def wLit {bits : Nat} (h24 : 24 < 2 ^ bits) (k : Nat) (hk : k < 32 := by decide) : Word bits :=
  ⟨k, Nat.lt_of_lt_of_le hk (pow2_ge_32_of_gt_24 h24)⟩

/-! ### 2. Fixed-Layout `64`-Word VM Compilation -/

private abbrev r0 : Fin 16 := ⟨0, by decide⟩
private abbrev r1 : Fin 16 := ⟨1, by decide⟩
private abbrev r2 : Fin 16 := ⟨2, by decide⟩
private abbrev r3 : Fin 16 := ⟨3, by decide⟩
private abbrev r4 : Fin 16 := ⟨4, by decide⟩
private abbrev r5 : Fin 16 := ⟨5, by decide⟩
private abbrev r6 : Fin 16 := ⟨6, by decide⟩
private abbrev r7 : Fin 16 := ⟨7, by decide⟩
private abbrev r8 : Fin 16 := ⟨8, by decide⟩
private abbrev r9 : Fin 16 := ⟨9, by decide⟩
private abbrev r10 : Fin 16 := ⟨10, by decide⟩
private abbrev r11 : Fin 16 := ⟨11, by decide⟩
private abbrev r13 : Fin 16 := ⟨13, by decide⟩
private abbrev r14 : Fin 16 := ⟨14, by decide⟩

def symStride : Nat := 50

/-- Emit `a + b` into `r14` using `r13` as scratch (`a < 32`, `b < 32`). -/
def setSlotAddr {bits : Nat} (h24 : 24 < 2 ^ bits) (a b : Nat)
    (ha : a < 32 := by decide) (hb : b < 32 := by decide) : List (Instr bits 16) :=
  [.imm r14 (wLit h24 a ha), .imm r13 (wLit h24 b hb), .add r14 r14 r13]

def loadSlot {bits : Nat} (h24 : 24 < 2 ^ bits) (dst : Fin 16) (a b : Nat)
    (ha : a < 32 := by decide) (hb : b < 32 := by decide) : List (Instr bits 16) :=
  setSlotAddr h24 a b ha hb ++ [.loadData dst r14]

def storeSlot {bits : Nat} (h24 : 24 < 2 ^ bits) (src : Fin 16) (a b : Nat)
    (ha : a < 32 := by decide) (hb : b < 32 := by decide) : List (Instr bits 16) :=
  setSlotAddr h24 a b ha hb ++ [.storeData r14 src]

def loadSymReg {bits : Nat} (h24 : 24 < 2 ^ bits) (dst : Fin 16) (r : Fin 16) :
    List (Instr bits 16) :=
  loadSlot h24 dst 24 (16 + r.val) (by decide) (by have := r.isLt; omega)

def storeSymReg {bits : Nat} (h24 : 24 < 2 ^ bits) (src : Fin 16) (r : Fin 16) :
    List (Instr bits 16) :=
  storeSlot h24 src 24 (16 + r.val) (by decide) (by have := r.isLt; omega)

def loadRegList {bits : Nat} (h24 : 24 < 2 ^ bits) (bodyStart nextPC _postPC : Nat) :
    Fin 16 → Fin 16 → List (Instr bits 16)
  | d, a =>
    loadSymReg h24 r1 a ++
    loadSlot h24 r2 28 28 ++
    [.branchLt r1 r2 (bodyStart + 17) (bodyStart + 9),
     .imm r3 (wLit h24 24),
     .add r3 r2 r3,
     .branchLt r1 r3 (bodyStart + 12) (bodyStart + 17),
     .sub r1 r1 r2,
     .imm r3 (wLit h24 16),
     .add r1 r1 r3,
     .loadData r1 r1,
     .goto (bodyStart + 45)] ++
    loadSlot h24 r2 29 29 ++
    loadSlot h24 r3 29 30 ++
    [.imm r4 (wLit h24 0),
     .imm r5 (wLit h24 8),
     .imm r6 (wLit h24 1),
     .imm r7 (wLit h24 2),
     .branchLt r4 r5 (bodyStart + 30) (bodyStart + 44),
     .loadInput r8 r2,
     .add r9 r2 r6,
     .loadInput r9 r9,
     .branchLt r1 r8 (bodyStart + 40) (bodyStart + 34),
     .add r10 r8 r9,
     .branchLt r1 r10 (bodyStart + 36) (bodyStart + 40),
     .sub r1 r1 r8,
     .add r1 r3 r1,
     .loadInput r1 r1,
     .goto (bodyStart + 45),
     .add r2 r2 r7,
     .add r3 r3 r9,
     .add r4 r4 r6,
     .goto (bodyStart + 29),
     .imm r1 (wLit h24 0)] ++
    storeSymReg h24 r1 d ++
    [.goto nextPC]

def compileSymInstrList {bits : Nat} (h24 : 24 < 2 ^ bits)
    (bodyBase postPC pc : Nat) : SymInstr bits → List (Instr bits 16)
  | .immBoard d k hk =>
      loadSlot h24 r1 28 28 ++
      [.imm r2 (wLit h24 k (by omega)), .add r1 r1 r2] ++
      storeSymReg h24 r1 d ++
      [.goto (bodyBase + symStride * (pc + 1))]
  | .immDropKeys d =>
      loadSlot h24 r1 28 29 ++
      storeSymReg h24 r1 d ++
      [.goto (bodyBase + symStride * (pc + 1))]
  | .fixed op =>
      let here := bodyBase + symStride * pc
      let next := bodyBase + symStride * (pc + 1)
      match op with
      | .imm d w => [.imm r1 w] ++ storeSymReg h24 r1 d ++ [.goto next]
      | .mov d x => loadSymReg h24 r1 x ++ storeSymReg h24 r1 d ++ [.goto next]
      | .add d x y =>
          loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ [.add r1 r1 r2] ++
          storeSymReg h24 r1 d ++ [.goto next]
      | .sub d x y =>
          loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ [.sub r1 r1 r2] ++
          storeSymReg h24 r1 d ++ [.goto next]
      | .band d x y =>
          loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ [.band r1 r1 r2] ++
          storeSymReg h24 r1 d ++ [.goto next]
      | .shr1 d x =>
          loadSymReg h24 r1 x ++ [.shr1 r1 r1] ++ storeSymReg h24 r1 d ++ [.goto next]
      | .loadData d a => loadRegList h24 here next postPC d a
      | .storeData a v =>
          loadSymReg h24 r1 a ++ loadSymReg h24 r2 v ++ loadSlot h24 r3 28 28 ++
          [.sub r1 r1 r3, .imm r3 (wLit h24 16), .add r1 r1 r3, .storeData r1 r2, .goto next]
      | .branchLt x y t f =>
          loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++
          [.branchLt r1 r2 (bodyBase + symStride * t) (bodyBase + symStride * f)]
      | .goto dest => [.goto (bodyBase + symStride * dest)]
      | .halt => [.goto postPC]
      | .loadInput _ _ => [.goto postPC]

theorem compileSymInstrList_length {bits : Nat} (h24 : 24 < 2 ^ bits)
    (bodyBase postPC pc : Nat) (s : SymInstr bits) :
    (compileSymInstrList h24 bodyBase postPC pc s).length ≤ symStride := by
  cases s with
  | immBoard d k hk =>
      unfold compileSymInstrList storeSymReg storeSlot loadSlot setSlotAddr symStride
      simp only [List.length_append, List.length_cons, List.length_nil]
      decide
  | immDropKeys d =>
      unfold compileSymInstrList storeSymReg storeSlot loadSlot setSlotAddr symStride
      simp only [List.length_append, List.length_cons, List.length_nil]
      decide
  | fixed op =>
      cases op <;> (
        unfold compileSymInstrList loadRegList loadSymReg storeSymReg loadSlot storeSlot setSlotAddr symStride
        simp only [List.length_append, List.length_cons, List.length_nil]
        decide)

def symBodyArray {bits : Nat} (h24 : 24 < 2 ^ bits) (bodyBase postPC : Nat)
    (src : Array (SymInstr bits)) : Array (Instr bits 16) :=
  Array.ofFn fun p : Fin (symStride * src.size) =>
    let pc := p.val / symStride
    have hpc : pc < src.size := Nat.div_lt_of_lt_mul (by simp)
    ((compileSymInstrList h24 bodyBase postPC pc src[pc])[p.val % symStride]?).getD .halt

theorem symBodyArray_size {bits : Nat} (h24 : 24 < 2 ^ bits) (bodyBase postPC : Nat)
    (src : Array (SymInstr bits)) :
    (symBodyArray h24 bodyBase postPC src).size = symStride * src.size := by
  simp [symBodyArray]

def preludeList {bits : Nat} (h24 : 24 < 2 ^ bits) (base bodyBase retTruePC : Nat) :
    List (Instr bits 16) :=
  [ .add r6 r0 r0,
    .add r6 r4 r6,
    .loadInput r7 r6,
    .imm r8 (wLit h24 1),
    .add r6 r6 r8,
    .loadInput r8 r6,
    .imm r9 (wLit h24 1),
    .branchLt r7 r9 retTruePC (base + 8),
    -- 8..11: storeSlot r7 29 29
    .imm r14 (wLit h24 29), .imm r13 (wLit h24 29), .add r14 r14 r13, .storeData r14 r7,
    -- 12..15: storeSlot r8 29 30
    .imm r14 (wLit h24 29), .imm r13 (wLit h24 30), .add r14 r14 r13, .storeData r14 r8,
    -- 16..18: read dropKeys
    .imm r9 (wLit h24 14), .add r9 r7 r9, .loadInput r9 r9,
    -- 19..22: storeSlot r9 28 29
    .imm r14 (wLit h24 28), .imm r13 (wLit h24 29), .add r14 r14 r13, .storeData r14 r9,
    -- 23..28: boardBase
    .imm r10 (wLit h24 15), .add r10 r7 r10, .loadInput r10 r10,
    .add r9 r9 r10, .imm r10 (wLit h24 24), .sub r9 r9 r10,
    -- 29..32: storeSlot r9 28 28
    .imm r14 (wLit h24 28), .imm r13 (wLit h24 28), .add r14 r14 r13, .storeData r14 r9,
    -- 33..39: ranks -> 44
    .imm r9 (wLit h24 2), .add r9 r7 r9, .loadInput r9 r9,
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 20), .add r14 r14 r13, .storeData r14 r9,
    -- 40..46: labels -> 45
    .imm r9 (wLit h24 4), .add r9 r7 r9, .loadInput r9 r9,
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 21), .add r14 r14 r13, .storeData r14 r9,
    -- 47..53: records -> 48
    .imm r9 (wLit h24 6), .add r9 r7 r9, .loadInput r9 r9,
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 24), .add r14 r14 r13, .storeData r14 r9,
    -- 54..57: storeSlot r3 24 27
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 27), .add r14 r14 r13, .storeData r14 r3,
    -- 58..62: r9 := scA, r10 := scB, branch u < v
    .imm r9 (wLit h24 scA), .loadData r9 r9, .imm r10 (wLit h24 scB), .loadData r10 r10,
    .branchLt r1 r2 (base + 63) (base + 80),
    -- 63..79: u < v
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 22), .add r14 r14 r13, .storeData r14 r1,
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 23), .add r14 r14 r13, .storeData r14 r2,
    .imm r14 (wLit h24 30), .imm r13 (wLit h24 30), .add r14 r14 r13, .storeData r14 r9,
    .imm r14 (wLit h24 30), .imm r13 (wLit h24 31), .add r14 r14 r13, .storeData r14 r10,
    .goto bodyBase,
    -- 80..96: v ≤ u
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 22), .add r14 r14 r13, .storeData r14 r2,
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 23), .add r14 r14 r13, .storeData r14 r1,
    .imm r14 (wLit h24 30), .imm r13 (wLit h24 30), .add r14 r14 r13, .storeData r14 r10,
    .imm r14 (wLit h24 30), .imm r13 (wLit h24 31), .add r14 r14 r13, .storeData r14 r9,
    .goto bodyBase ]

def preludeLen : Nat := 97

theorem preludeList_length {bits : Nat} (h24 : 24 < 2 ^ bits) (base bodyBase retTruePC : Nat) :
    (preludeList h24 base bodyBase retTruePC).length = preludeLen := rfl

def postludeList {bits : Nat} (h24 : 24 < 2 ^ bits) (postBase retPC : Nat) :
    List (Instr bits 16) :=
  [ -- 0..3: loadSlot r0 24 20
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 20), .add r14 r14 r13, .loadData r0 r14,
    -- 4..5
    .imm r1 (wLit h24 1),
    .branchLt r0 r1 (postBase + 46) (postBase + 6),
    -- 6..9: loadSlot r0 24 16
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 16), .add r14 r14 r13, .loadData r0 r14,
    -- 10..13: loadSlot r1 24 17
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 17), .add r14 r14 r13, .loadData r1 r14,
    -- 14..17: loadSlot r2 24 18
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 18), .add r14 r14 r13, .loadData r2 r14,
    -- 18..21: loadSlot r3 24 19
    .imm r14 (wLit h24 24), .imm r13 (wLit h24 19), .add r14 r14 r13, .loadData r3 r14,
    -- 22..25
    .imm r10 (wLit h24 hdrEntryBase), .loadInput r10 r10,
    .imm r11 (wLit h24 hdrStopBase), .loadInput r11 r11,
    -- 26..29: loadSlot r4 30 30
    .imm r14 (wLit h24 30), .imm r13 (wLit h24 30), .add r14 r14 r13, .loadData r4 r14,
    -- 30..33: loadSlot r5 30 31
    .imm r14 (wLit h24 30), .imm r13 (wLit h24 31), .add r14 r14 r13, .loadData r5 r14,
    -- 34..49
    .add r6 r10 r4, .loadInput r6 r6, .add r7 r11 r4, .loadInput r7 r7,
    .branchLt r0 r6 (postBase + 46) (postBase + 39),
    .branchLt r1 r7 (postBase + 40) (postBase + 46),
    .add r6 r10 r5, .loadInput r6 r6, .add r7 r11 r5, .loadInput r7 r7,
    .branchLt r2 r6 (postBase + 46) (postBase + 45),
    .branchLt r3 r7 (postBase + 48) (postBase + 46),
    .imm r0 (wLit h24 1), .goto retPC,
    .imm r0 (wLit h24 0), .goto retPC ]

def postludeLen : Nat := 50

theorem postludeList_length {bits : Nat} (h24 : 24 < 2 ^ bits) (postBase retPC : Nat) :
    (postludeList h24 postBase retPC).length = postludeLen := rfl

def symLookupLen : Nat := 6769

section PhaseSizeTactic
open Lean Meta

private theorem add_eq_add_eval {a b aVal bVal sumVal : Nat}
    (ha : a = aVal) (hb : b = bVal) (hs : aVal + bVal = sumVal) :
    a + b = sumVal := ha ▸ hb ▸ hs

private theorem mul_eq_mul_eval {a b aVal bVal prodVal : Nat}
    (ha : a = aVal) (hb : b = bVal) (hs : aVal * bVal = prodVal) :
    a * b = prodVal := ha ▸ hb ▸ hs

private theorem sub_eq_sub_eval {a b aVal bVal diffVal : Nat}
    (ha : a = aVal) (hb : b = bVal) (hs : aVal - bVal = diffVal) :
    a - b = diffVal := ha ▸ hb ▸ hs

private theorem succ_eq_succ_eval {a aVal sumVal : Nat}
    (ha : a = aVal) (hs : aVal + 1 = sumVal) :
    a + 1 = sumVal := ha ▸ hs

private theorem lt_of_val_lt {a b aVal bVal : Nat}
    (ha : a = aVal) (hb : b = bVal) (h : aVal < bVal) : a < b := ha ▸ hb ▸ h

private theorem not_lt_of_val_ge {a b aVal bVal : Nat}
    (ha : a = aVal) (hb : b = bVal) (h : bVal ≤ aVal) : ¬(a < b) := by
  rw [ha, hb]; omega

private theorem eq_of_eq_both {a b c : Nat} (h1 : a = c) (h2 : b = c) : a = b :=
  h1.trans h2.symm

private meta def getNatLit? (e : Expr) : Option Nat :=
  e.rawNatLit? <|> e.nat?

private meta partial def unfoldDeep (e : Expr) : MetaM (Option Expr) := do
  match e with
  | .proj structName idx inner =>
      if let some inner' ← unfoldDeep inner then
        let e' := .proj structName idx inner'
        return some (← whnfCore e')
      else return none
  | _ =>
      if let some e' ← unfoldDefinition? e then
        return some (← whnfCore e')
      else return none

private meta def foldAdd (aN bN aEq bEq : Expr) : MetaM (Expr × Expr) := do
  let some x := getNatLit? aN | throwError "foldAdd expected nat literal, got {aN}"
  let some y := getNatLit? bN | throwError "foldAdd expected nat literal, got {bN}"
  let sumE := mkNatLit (x + y)
  let hSum ← mkExpectedTypeHint (← mkEqRefl sumE) (← mkEq (← mkAppM ``Nat.add #[aN, bN]) sumE)
  return (sumE, ← mkAppM ``add_eq_add_eval #[aEq, bEq, hSum])

private meta def foldMul (aN bN aEq bEq : Expr) : MetaM (Expr × Expr) := do
  let some x := getNatLit? aN | throwError "foldMul expected nat literal, got {aN}"
  let some y := getNatLit? bN | throwError "foldMul expected nat literal, got {bN}"
  let prodE := mkNatLit (x * y)
  let hProd ← mkExpectedTypeHint (← mkEqRefl prodE) (← mkEq (← mkAppM ``Nat.mul #[aN, bN]) prodE)
  return (prodE, ← mkAppM ``mul_eq_mul_eval #[aEq, bEq, hProd])

private meta def foldSub (aN bN aEq bEq : Expr) : MetaM (Expr × Expr) := do
  let some x := getNatLit? aN | throwError "foldSub expected nat literal, got {aN}"
  let some y := getNatLit? bN | throwError "foldSub expected nat literal, got {bN}"
  let diffE := mkNatLit (x - y)
  let hDiff ← mkExpectedTypeHint (← mkEqRefl diffE) (← mkEq (← mkAppM ``Nat.sub #[aN, bN]) diffE)
  return (diffE, ← mkAppM ``sub_eq_sub_eval #[aEq, bEq, hDiff])

private meta def foldSucc (aN aEq : Expr) : MetaM (Expr × Expr) := do
  let some x := getNatLit? aN | throwError "foldSucc expected nat literal, got {aN}"
  let sumE := mkNatLit (x + 1)
  let hSum ← mkExpectedTypeHint (← mkEqRefl sumE) (← mkEq (← mkAppM ``Nat.add #[aN, mkNatLit 1]) sumE)
  return (sumE, ← mkAppM ``succ_eq_succ_eval #[aEq, hSum])

mutual
private meta partial def normNat (n : Expr) (cache : IO.Ref (Std.HashMap Expr (Expr × Expr))) : MetaM (Expr × Expr) := do
  if let some res := (← cache.get).get? n then return res
  let res ← do
    if let some v := getNatLit? n then
      let lit := mkNatLit v
      pure (lit, ← mkExpectedTypeHint (← mkEqRefl lit) (← mkEq n lit))
    else
      let n' ← whnfCore n
      if let some v := getNatLit? n' then
        let lit := mkNatLit v
        pure (lit, ← mkExpectedTypeHint (← mkEqRefl lit) (← mkEq n lit))
      else
        let fn := n'.getAppFn
        let args := n'.getAppArgs
        if fn.isConstOf ``OfNat.ofNat && args.size == 3 then
          let (v, p) ← normNat args[1]! cache
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else if fn.isConstOf ``Array.size && args.size == 2 then
          let (v, p) ← normArraySize args[1]! cache
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else if fn.isConstOf ``List.length && args.size == 2 then
          let (v, p) ← normListLen args[1]! cache
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else if fn.isConstOf ``Nat.zero then
          let z := mkNatLit 0
          pure (z, ← mkExpectedTypeHint (← mkEqRefl z) (← mkEq n z))
        else if fn.isConstOf ``Nat.succ && args.size == 1 then
          let (aN, aEq) ← normNat args[0]! cache
          let (v, p) ← foldSucc aN aEq
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else if fn.isConstOf ``Nat.add && args.size == 2 then
          let (aN, aEq) ← normNat args[0]! cache
          let (bN, bEq) ← normNat args[1]! cache
          let (v, p) ← foldAdd aN bN aEq bEq
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else if fn.isConstOf ``Nat.mul && args.size == 2 then
          let (aN, aEq) ← normNat args[0]! cache
          let (bN, bEq) ← normNat args[1]! cache
          let (v, p) ← foldMul aN bN aEq bEq
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else if fn.isConstOf ``Nat.sub && args.size == 2 then
          let (aN, aEq) ← normNat args[0]! cache
          let (bN, bEq) ← normNat args[1]! cache
          let (v, p) ← foldSub aN bN aEq bEq
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else if (fn.isConstOf ``HAdd.hAdd || fn.isConstOf ``HMul.hMul || fn.isConstOf ``HSub.hSub) && args.size == 6 then
          let (v, p) ← normNat (← whnf n') cache
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else if let some n'' ← unfoldDeep n' then
          let (v, p) ← normNat n'' cache
          pure (v, ← mkExpectedTypeHint p (← mkEq n v))
        else
          let n'' ← whnf n'
          if n'' != n' then
            let (v, p) ← normNat n'' cache
            pure (v, ← mkExpectedTypeHint p (← mkEq n v))
          else throwError "normNat stuck on: {n}"
  cache.modify (·.insert n res)
  return res

private meta partial def normListLen (l : Expr) (cache : IO.Ref (Std.HashMap Expr (Expr × Expr))) : MetaM (Expr × Expr) := do
  let key ← mkAppM ``List.length #[l]
  if let some res := (← cache.get).get? key then return res
  let res ← do
    let l ← whnfCore l
    let fn := l.getAppFn
    let args := l.getAppArgs
    if let .proj ``Array 0 arr := l then
      let (n, p) ← normArraySize arr cache
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else if fn.isConstOf ``List.nil then
      let z := mkNatLit 0
      pure (z, ← mkExpectedTypeHint (← mkEqRefl z) (← mkEq key z))
    else if fn.isConstOf ``List.cons && args.size == 3 then
      let (tlN, tlEq) ← normListLen args[2]! cache
      let (sumE, p) ← foldSucc tlN tlEq
      pure (sumE, ← mkExpectedTypeHint p (← mkEq key sumE))
    else if fn.isConstOf ``List.append && args.size == 3 then
      let (aN, aEq) ← normListLen args[1]! cache
      let (bN, bEq) ← normListLen args[2]! cache
      let hApp ← mkAppOptM ``List.length_append #[none, some args[1]!, some args[2]!]
      let (sumLit, pCong) ← foldAdd aN bN aEq bEq
      let p ← mkEqTrans hApp pCong
      pure (sumLit, ← mkExpectedTypeHint p (← mkEq key sumLit))
    else if fn.isConstOf ``List.map && args.size == 4 then
      let (aN, aEq) ← normListLen args[3]! cache
      let hMap ← mkAppOptM ``List.length_map #[none, none, some args[3]!, some args[2]!]
      let p ← mkEqTrans hMap aEq
      pure (aN, ← mkExpectedTypeHint p (← mkEq key aN))
    else if fn.isConstOf ``List.replicate && args.size == 3 then
      let (n, nEq) ← normNat args[1]! cache
      let hRep ← mkAppOptM ``List.length_replicate #[none, some args[1]!, some args[2]!]
      let p ← mkEqTrans hRep nEq
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else if fn.isConstOf ``List.range && args.size == 1 then
      let (n, nEq) ← normNat args[0]! cache
      let hRng ← mkAppM ``List.length_range #[args[0]!]
      let p ← mkEqTrans hRng nEq
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else if fn.isConstOf ``HAppend.hAppend && args.size == 6 then
      let (n, p) ← normListLen (← whnf l) cache
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else if let some l' ← unfoldDeep l then
      let (n, p) ← normListLen l' cache
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else
      let l' ← whnf l
      if l' != l then
        let (n, p) ← normListLen l' cache
        pure (n, ← mkExpectedTypeHint p (← mkEq key n))
      else throwError "normListLen stuck on: {l}"
  cache.modify (·.insert key res)
  return res

private meta partial def normArraySize (a : Expr) (cache : IO.Ref (Std.HashMap Expr (Expr × Expr))) : MetaM (Expr × Expr) := do
  let key ← mkAppM ``Array.size #[a]
  if let some res := (← cache.get).get? key then return res
  let res ← do
    let a ← whnfCore a
    let fn := a.getAppFn
    let args := a.getAppArgs
    if fn.isConstOf ``Array.mk && args.size == 2 then
      let (n, p) ← normListLen args[1]! cache
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else if fn.isConstOf ``List.toArray && args.size == 2 then
      let (n, lEq) ← normListLen args[1]! cache
      let hToArr ← mkAppOptM ``List.size_toArray #[none, some args[1]!]
      let p ← mkEqTrans hToArr lEq
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else if fn.isConstOf ``Array.append && args.size == 3 then
      let (aN, aEq) ← normArraySize args[1]! cache
      let (bN, bEq) ← normArraySize args[2]! cache
      let hApp ← mkAppOptM ``Array.size_append #[none, some args[1]!, some args[2]!]
      let (sumLit, pCong) ← foldAdd aN bN aEq bEq
      let p ← mkEqTrans hApp pCong
      pure (sumLit, ← mkExpectedTypeHint p (← mkEq key sumLit))
    else if fn.isConstOf ``HAppend.hAppend && args.size == 6 then
      let a' ← mkAppM ``Array.append #[args[4]!, args[5]!]
      let (n, p) ← normArraySize a' cache
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else if fn.isConstOf ``Array.map && args.size == 4 then
      let (aN, aEq) ← normArraySize args[3]! cache
      let hMap ← mkAppOptM ``Array.size_map #[none, none, some args[2]!, some args[3]!]
      let p ← mkEqTrans hMap aEq
      pure (aN, ← mkExpectedTypeHint p (← mkEq key aN))
    else if fn.isConstOf ``Array.set && args.size == 5 then
      let (aN, aEq) ← normArraySize args[1]! cache
      let hSet ← mkAppOptM ``Array.size_set #[none, some args[1]!, some args[2]!, some args[3]!, some args[4]!]
      let p ← mkEqTrans hSet aEq
      pure (aN, ← mkExpectedTypeHint p (← mkEq key aN))
    else if fn.isConstOf ``Array.push && args.size == 3 then
      let (aN, aEq) ← normArraySize args[1]! cache
      let hPush ← mkAppOptM ``Array.size_push #[none, some args[1]!, some args[2]!]
      let (sumLit, pCong) ← foldSucc aN aEq
      let p ← mkEqTrans hPush pCong
      pure (sumLit, ← mkExpectedTypeHint p (← mkEq key sumLit))
    else if fn.isConstOf ``Array.ofFn && args.size == 3 then
      let (n, nEq) ← normNat args[1]! cache
      let hOfFn ← mkAppOptM ``Array.size_ofFn #[none, some args[1]!, some args[2]!]
      let p ← mkEqTrans hOfFn nEq
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else if fn.isConstOf ``Array.emptyWithCapacity && args.size == 2 then
      let z := mkNatLit 0
      pure (z, ← mkExpectedTypeHint (← mkEqRefl z) (← mkEq key z))
    else if fn.isConstOf ``Array.empty && args.size == 1 then
      let z := mkNatLit 0
      pure (z, ← mkExpectedTypeHint (← mkEqRefl z) (← mkEq key z))
    else if fn.isConstOf ``dite && args.size == 5 then
      let c ← whnf args[1]!
      let cfn := c.getAppFn
      let cargs := c.getAppArgs
      if (cfn.isConstOf ``LT.lt && cargs.size == 4) || (cfn.isConstOf ``Nat.lt && cargs.size == 2) then
        let (xE, yE) := if cfn.isConstOf ``Nat.lt then (cargs[0]!, cargs[1]!) else (cargs[2]!, cargs[3]!)
        let (xN, xEq) ← normNat xE cache
        let (yN, yEq) ← normNat yE cache
        let xv := (getNatLit? xN).get!
        let yv := (getNatLit? yN).get!
        if xv < yv then
          let hLt ← mkDecideProof (← mkAppM ``Nat.lt #[xN, yN])
          let hc ← mkAppM ``lt_of_val_lt #[xEq, yEq, hLt]
          let hc ← mkExpectedTypeHint hc c
          let hThen ← mkAppOptM ``dif_pos #[none, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some hc]
          let hThenSize ← mkCongrArg (← mkAppOptM ``Array.size #[none]) hThen
          let body := args[3]!.beta #[hc]
          let (n, pBody) ← normArraySize body cache
          pure (n, ← mkExpectedTypeHint (← mkEqTrans hThenSize pBody) (← mkEq key n))
        else
          let hLe ← mkDecideProof (← mkAppM ``Nat.le #[yN, xN])
          let hnc ← mkAppM ``not_lt_of_val_ge #[xEq, yEq, hLe]
          let hnc ← mkExpectedTypeHint hnc (mkNot c)
          let hElse ← mkAppOptM ``dif_neg #[none, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some hnc]
          let hElseSize ← mkCongrArg (← mkAppOptM ``Array.size #[none]) hElse
          let body := args[4]!.beta #[hnc]
          let (n, pBody) ← normArraySize body cache
          pure (n, ← mkExpectedTypeHint (← mkEqTrans hElseSize pBody) (← mkEq key n))
      else
        throwError "dite stuck on cond: {c}"
    else if let some a' ← unfoldDeep a then
      let (n, p) ← normArraySize a' cache
      pure (n, ← mkExpectedTypeHint p (← mkEq key n))
    else
      let a' ← whnf a
      if a' != a then
        let (n, p) ← normArraySize a' cache
        pure (n, ← mkExpectedTypeHint p (← mkEq key n))
      else throwError "normArraySize stuck on: {a}"
  cache.modify (·.insert key res)
  return res
end

local elab "prove_phase_size" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let tgt ← whnfR (← goal.getType)
  let some (_, lhs, rhs) := tgt.eq? | throwError "expected equality goal, got {tgt}"
  let lhs ← whnfR lhs
  let rhs ← whnfR rhs
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Expr × Expr))
  let (nL, pL) ← normNat lhs cache
  let (nR, pR) ← normNat rhs cache
  if nL != nR then throwError "sizes differ: {nL} vs {nR}"
  let pf ← mkAppM ``eq_of_eq_both #[pL, pR]
  goal.assign pf

theorem symLookupPhase_size {bits : Nat} (wide : 28 < 2 ^ bits) :
    (symLookupPhase (bits := bits) wide).code.size = symLookupLen := by
  prove_phase_size

end PhaseSizeTactic

def uniformOwnerCode (bits : Nat) (h24 : 24 < 2 ^ bits) (base retPC : Nat) :
    Array (Instr bits 16) :=
  let bodyBase := base + preludeLen
  let postBase := bodyBase + symStride * symLookupLen
  let retTruePC := postBase + 46
  (preludeList h24 base bodyBase retTruePC).toArray ++
    symBodyArray h24 bodyBase postBase (symLookupPhase (wide28_of_gt_24 h24)).code ++
    (postludeList h24 postBase retPC).toArray

def uniformOwnerCodeLen : Nat :=
  preludeLen + symStride * symLookupLen + postludeLen

def uniformOwnerStepBound : Nat := 80 + 6489 * 120 + 60

theorem uniformOwnerCode_size (bits : Nat) (h24 : 24 < 2 ^ bits) (base retPC : Nat) :
    (uniformOwnerCode bits h24 base retPC).size = uniformOwnerCodeLen := by
  simp only [uniformOwnerCode, Array.size_append, List.size_toArray,
    preludeList_length, symBodyArray_size, symLookupPhase_size,
    postludeList_length, uniformOwnerCodeLen, Nat.add_assoc]

/-- Concrete uniform `OwnerCodeFactory` (`M1` / Lemma 5.2).
Code length `338597`, worst-case step bound `778820`. -/
def uniformOwnerLookup : OwnerCodeFactory where
  codeLen := uniformOwnerCodeLen
  stepBound := uniformOwnerStepBound
  code := uniformOwnerCode
  size_eq := uniformOwnerCode_size

section Simulation

open PaperB.RamV14QueryDispatch (v14QueryArray v14SegList concatSegs computeLayoutPCs
  LayoutPCs v14QueryArray_size segHaltSize hdrEntryBase hdrStopBase scA scB)

private abbrev r12 : Fin 16 := ⟨12, by decide⟩
private abbrev r15 : Fin 16 := ⟨15, by decide⟩

/-- A ROM slice `seg` lives contiguously at `[base, base + seg.size)` inside `code`. -/
def CodeAt {bits : Nat} (code seg : Array (Instr bits 16)) (base : Nat) : Prop :=
  base + seg.size ≤ code.size ∧ ∀ i, i < seg.size → code[base + i]? = seg[i]?

private theorem codeAt_append_left {bits : Nat} {code a b : Array (Instr bits 16)} {base : Nat}
    (h : CodeAt code (a ++ b) base) :
    CodeAt code a base := by
  refine ⟨by have := h.1; rw [Array.size_append] at this; omega, fun i hi => ?_⟩
  have h1 := h.2 i (by rw [Array.size_append]; omega)
  rwa [Array.getElem?_append_left hi] at h1

private theorem codeAt_append_right {bits : Nat} {code a b : Array (Instr bits 16)} {base : Nat}
    (h : CodeAt code (a ++ b) base) :
    CodeAt code b (base + a.size) := by
  refine ⟨by have := h.1; rw [Array.size_append] at this; omega, fun i hi => ?_⟩
  have h1 := h.2 (a.size + i) (by rw [Array.size_append]; omega)
  rw [← Nat.add_assoc] at h1
  rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
  exact h1

private theorem codeAt_list_at {bits : Nat} {code : Array (Instr bits 16)}
    {xs : List (Instr bits 16)} {base i : Nat} (h : CodeAt code xs.toArray base)
    (hiLt : i < xs.length) :
    code[base + i]? = some xs[i] := by
  have hc := h.2 i (by simpa using hiLt)
  rw [hc, Array.getElem?_eq_getElem (by simpa using hiLt), List.getElem_toArray]

private theorem concatSegs_cons {α : Type _} (a : Array α) (xs : List (Array α)) :
    concatSegs (a :: xs) = a ++ concatSegs xs := rfl

private theorem getElem?_concatSegs_prefix {α : Type _} :
    ∀ (pfx : List (Array α)) (seg : Array α) (sfx : List (Array α)) (i : Nat),
      i < seg.size →
      (concatSegs (pfx ++ seg :: sfx))[(concatSegs pfx).size + i]? = seg[i]?
  | [], seg, sfx, i, hi => by
      change (concatSegs (seg :: sfx))[0 + i]? = seg[i]?
      rw [Nat.zero_add, concatSegs_cons, Array.getElem?_append_left hi]
  | p :: pfx, seg, sfx, i, hi => by
      change (concatSegs (p :: (pfx ++ seg :: sfx)))[(p ++ concatSegs pfx).size + i]? = seg[i]?
      rw [concatSegs_cons, Array.size_append, Nat.add_assoc,
        Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact getElem?_concatSegs_prefix pfx seg sfx i hi

theorem codeAt_v14QueryArray_owner {bits : Nat} (h24 : 24 < 2 ^ bits) :
    let P := computeLayoutPCs bits h24 uniformOwnerLookup.codeLen
    CodeAt (v14QueryArray bits h24 uniformOwnerLookup)
      (uniformOwnerCode bits h24 P.offOwner P.offHalt) P.offOwner := by
  intro P
  let s0 := PaperB.RamV14QueryDispatch.segT bits h24 P.offT P.offFalse P.offTrue
  let s1 := PaperB.RamV14QueryDispatch.segFail0 bits h24 P.offFail0 P.offSingle P.offFalse P.offTrue
  let s2 := PaperB.RamV14QueryDispatch.segFail1 bits h24 P.offFail1 P.offSingle P.offFalse P.offTrue
  let s3 := PaperB.RamV14QueryDispatch.segComp bits h24 P.offComp P.offSingle
  let s4 := PaperB.RamV14QueryDispatch.segLCAPrep bits h24
  let s5 := PaperB.RamV14QueryDispatch.translateProgram P.offLCA P.offCheckD
    (PaperB.RamV14QueryDispatch.lcaRawCode bits h24)
  let s6 := PaperB.RamV14QueryDispatch.segCheckD bits h24 P.offCheckD P.offTrue
  let s7 := PaperB.RamV14QueryDispatch.translateProgram P.offLAu P.offPrepV
    (PaperB.RamV14QueryDispatch.laRawCode bits h24)
  let s8 := PaperB.RamV14QueryDispatch.segPrepV bits h24
  let s9 := PaperB.RamV14QueryDispatch.translateProgram P.offLAv P.offPrepY
    (PaperB.RamV14QueryDispatch.laRawCode bits h24)
  let s10 := PaperB.RamV14QueryDispatch.segPrepY bits h24
  let s11 := PaperB.RamV14QueryDispatch.translateProgram P.offLAy P.offUVY
    (PaperB.RamV14QueryDispatch.laRawCode bits h24)
  let s12 := PaperB.RamV14QueryDispatch.segUVY bits h24 P.offUVY P.offSingle P.offTrue
  let pfx : List (Array (Instr bits 16)) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  let sfx : List (Array (Instr bits 16)) :=
    [PaperB.RamV14QueryDispatch.segSingle bits h24 P.offSingle P.offFalse P.offTrue,
     PaperB.RamV14QueryDispatch.segFalse bits, PaperB.RamV14QueryDispatch.segTrue bits h24,
     PaperB.RamV14QueryDispatch.segHalt bits]
  have hs0 : s0.size = PaperB.RamV14QueryDispatch.segTSize := rfl
  have hs1 : s1.size = PaperB.RamV14QueryDispatch.segFail0Size := rfl
  have hs2 : s2.size = PaperB.RamV14QueryDispatch.segFail1Size := rfl
  have hs3 : s3.size = PaperB.RamV14QueryDispatch.segCompSize := rfl
  have hs4 : s4.size = PaperB.RamV14QueryDispatch.segLCAPrepSize := rfl
  have hs5 : s5.size = PaperB.RamV14QueryDispatch.lcaSegSize bits h24 :=
    PaperB.RamV14QueryDispatch.translateProgram_size _ _ _
  have hs6 : s6.size = PaperB.RamV14QueryDispatch.segCheckDSize := rfl
  have hs7 : s7.size = PaperB.RamV14QueryDispatch.laSegSize bits h24 :=
    PaperB.RamV14QueryDispatch.translateProgram_size _ _ _
  have hs8 : s8.size = PaperB.RamV14QueryDispatch.segPrepVSize := rfl
  have hs9 : s9.size = PaperB.RamV14QueryDispatch.laSegSize bits h24 :=
    PaperB.RamV14QueryDispatch.translateProgram_size _ _ _
  have hs10 : s10.size = PaperB.RamV14QueryDispatch.segPrepYSize := rfl
  have hs11 : s11.size = PaperB.RamV14QueryDispatch.laSegSize bits h24 :=
    PaperB.RamV14QueryDispatch.translateProgram_size _ _ _
  have hs12 : s12.size = PaperB.RamV14QueryDispatch.segUVYSize := rfl
  have hPfxSz : (concatSegs pfx).size = P.offOwner := by
    dsimp only [pfx]
    change (s0 ++ (s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7 ++ (s8 ++ (s9 ++ (s10 ++ (s11 ++ (s12 ++ #[]))))))))))))).size = P.offOwner
    simp only [Array.size_append, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
    change _ = P.offOwner
    dsimp [P, computeLayoutPCs, PaperB.RamV14QueryDispatch.lcaSegSize,
      PaperB.RamV14QueryDispatch.laSegSize, PaperB.RamV14QueryDispatch.segTSize,
      PaperB.RamV14QueryDispatch.segFail0Size, PaperB.RamV14QueryDispatch.segFail1Size,
      PaperB.RamV14QueryDispatch.segCompSize, PaperB.RamV14QueryDispatch.segLCAPrepSize,
      PaperB.RamV14QueryDispatch.segCheckDSize, PaperB.RamV14QueryDispatch.segPrepVSize,
      PaperB.RamV14QueryDispatch.segPrepYSize, PaperB.RamV14QueryDispatch.segUVYSize]
    simp only [Array.size_empty]
    omega
  have hBound : P.offOwner + (uniformOwnerCode bits h24 P.offOwner P.offHalt).size ≤
      (v14QueryArray bits h24 uniformOwnerLookup).size := by
    rw [v14QueryArray_size h24 uniformOwnerLookup, uniformOwnerCode_size]
    dsimp [P, computeLayoutPCs, uniformOwnerLookup, PaperB.RamV14QueryDispatch.segSingleSize,
      PaperB.RamV14QueryDispatch.segFalseSize, PaperB.RamV14QueryDispatch.segTrueSize, segHaltSize]
    omega
  refine ⟨hBound, fun i hi => ?_⟩
  have hEq := getElem?_concatSegs_prefix pfx (uniformOwnerCode bits h24 P.offOwner P.offHalt) sfx i hi
  rw [hPfxSz] at hEq
  exact hEq

private theorem symBodyArray_at {bits : Nat} (h24 : 24 < 2 ^ bits) (bodyBase postPC : Nat)
    (src : Array (SymInstr bits)) {pc j : Nat}
    (hpc : pc < src.size) (hj : j < (compileSymInstrList h24 bodyBase postPC pc src[pc]).length)
    (hFit : (compileSymInstrList h24 bodyBase postPC pc src[pc]).length ≤ symStride) :
    (symBodyArray h24 bodyBase postPC src)[symStride * pc + j]? =
      some (compileSymInstrList h24 bodyBase postPC pc src[pc])[j] := by
  have hIn : symStride * pc + j < symStride * src.size := by
    have h1 : symStride * pc + j < symStride * (pc + 1) := by
      rw [Nat.mul_succ]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hpc)
  have hBound : symStride * pc + j < (symBodyArray h24 bodyBase postPC src).size := by
    simpa [symBodyArray_size] using hIn
  rw [Array.getElem?_eq_getElem hBound]
  simp only [symBodyArray, Array.getElem_ofFn]
  have hjLt : j < symStride := Nat.lt_of_lt_of_le hj hFit
  have hDiv : (symStride * pc + j) / symStride = pc := by
    rw [Nat.mul_add_div (by decide : 0 < symStride), Nat.div_eq_of_lt hjLt, Nat.add_zero]
  have hMod : (symStride * pc + j) % symStride = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjLt]
  simp only [hDiv, hMod, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem compileSymInstrList_length_le_symStride {bits : Nat} (h24 : 24 < 2 ^ bits)
    (bodyBase postPC pc : Nat) (x : SymInstr bits) :
    (compileSymInstrList h24 bodyBase postPC pc x).length ≤ symStride := by
  cases x with
  | immBoard d k hk => simp [compileSymInstrList, loadSlot, setSlotAddr, storeSymReg, storeSlot, symStride]
  | immDropKeys d => simp [compileSymInstrList, loadSlot, setSlotAddr, storeSymReg, storeSlot, symStride]
  | fixed op =>
      cases op <;> simp [compileSymInstrList, loadSymReg, storeSymReg, loadRegList,
        loadSlot, storeSlot, setSlotAddr, symStride]

private theorem codeAt_uniform_prelude {bits : Nat}
    (h24 : 24 < 2 ^ bits) {code : Array (Instr bits 16)} {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base) :
    let bodyBase := base + preludeLen
    let postBase := bodyBase + symStride * symLookupLen
    let retTruePC := postBase + 46
    CodeAt code (preludeList h24 base bodyBase retTruePC).toArray base := by
  intro bodyBase postBase retTruePC
  unfold uniformOwnerCode at hCode
  exact codeAt_append_left (codeAt_append_left hCode)

private theorem codeAt_uniform_body {bits : Nat}
    (h24 : 24 < 2 ^ bits) {code : Array (Instr bits 16)} {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base) :
    let bodyBase := base + preludeLen
    let postBase := bodyBase + symStride * symLookupLen
    CodeAt code (symBodyArray h24 bodyBase postBase (symLookupPhase (wide28_of_gt_24 h24)).code)
      bodyBase := by
  intro bodyBase postBase
  unfold uniformOwnerCode at hCode
  have hMid := codeAt_append_right (codeAt_append_left hCode)
  rw [List.size_toArray, preludeList_length] at hMid
  exact hMid

private theorem codeAt_eq_of_pos_eq {bits : Nat} {code seg : Array (Instr bits 16)} {p q : Nat}
    (h : p = q) (hp : CodeAt code seg p) : CodeAt code seg q :=
  h ▸ hp

private theorem codeAt_uniform_postlude {bits : Nat}
    (h24 : 24 < 2 ^ bits) {code : Array (Instr bits 16)} {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base) :
    let bodyBase := base + preludeLen
    let postBase := bodyBase + symStride * symLookupLen
    CodeAt code (postludeList h24 postBase retPC).toArray postBase := by
  intro bodyBase postBase
  unfold uniformOwnerCode at hCode
  have hRight := codeAt_append_right hCode
  have hPos : base + ((preludeList h24 base bodyBase (postBase + 46)).toArray ++
      symBodyArray h24 bodyBase postBase (symLookupPhase (wide28_of_gt_24 h24)).code).size =
      postBase := by
    rw [Array.size_append, List.size_toArray, preludeList_length, symBodyArray_size,
      symLookupPhase_size]
    dsimp [postBase, bodyBase]
    omega
  dsimp only [bodyBase, postBase] at hPos ⊢
  exact codeAt_eq_of_pos_eq hPos hRight

/-! ### Micro-step helpers for `(layout16 ...)` -/

private theorem step16_writeReg_at {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    (dst : Fin 16) (val : Word bits)
    (hStep : step code input s = advance code (writeReg s dst val) (s.pc + 1))
    (hNext : s.pc + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = val ∧ ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r := by
  have hAdv : advance code (writeReg s dst val) (s.pc + 1) =
      some (.next { writeReg s dst val with pc := s.pc + 1 }) := by
    simp [advance, hNext]
  refine ⟨_, hStep.trans hAdv, rfl, rfl, ?_, ?_⟩
  · simp [readReg, writeReg]
  · intro r hne; simp only [readReg, writeReg]
    exact Array.getElem_set_ne _ _ (fun h => hne (Fin.ext h.symm))

private theorem step16_imm {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst : Fin 16} {w : Word bits}
    (hFetch : code[s.pc]? = some (.imm dst w)) (hNext : s.pc + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = w ∧ ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_writeReg_at input dst w (by simp [step, Bind.bind, Option.bind, hFetch]) hNext

private theorem step16_mov {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst src : Fin 16}
    (hFetch : code[s.pc]? = some (.mov dst src)) (hNext : s.pc + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = readReg s src ∧ ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_writeReg_at input dst (readReg s src) (by simp [step, Bind.bind, Option.bind, hFetch]) hNext

private theorem step16_add {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst x y : Fin 16}
    (hFetch : code[s.pc]? = some (.add dst x y)) (hNext : s.pc + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = add (readReg s x) (readReg s y) ∧
      ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_writeReg_at input dst (add (readReg s x) (readReg s y))
    (by simp [step, Bind.bind, Option.bind, hFetch]) hNext

private theorem step16_sub {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst x y : Fin 16}
    (hFetch : code[s.pc]? = some (.sub dst x y)) (hNext : s.pc + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = sub (readReg s x) (readReg s y) ∧
      ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_writeReg_at input dst (sub (readReg s x) (readReg s y))
    (by simp [step, Bind.bind, Option.bind, hFetch]) hNext

private theorem step16_band {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst x y : Fin 16}
    (hFetch : code[s.pc]? = some (.band dst x y)) (hNext : s.pc + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = band (readReg s x) (readReg s y) ∧
      ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_writeReg_at input dst (band (readReg s x) (readReg s y))
    (by simp [step, Bind.bind, Option.bind, hFetch]) hNext

private theorem step16_shr1 {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst x : Fin 16}
    (hFetch : code[s.pc]? = some (.shr1 dst x)) (hNext : s.pc + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = shr1Word (readReg s x) ∧
      ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_writeReg_at input dst (shr1Word (readReg s x))
    (by simp [step, Bind.bind, Option.bind, hFetch]) hNext

private theorem step16_loadInput {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst addr : Fin 16} {w : Word bits}
    (hFetch : code[s.pc]? = some (.loadInput dst addr)) (hNext : s.pc + 1 < code.size)
    (hRead : input.words[(readReg s addr).val]? = some w) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = w ∧ ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_writeReg_at input dst w (by simp [step, Bind.bind, Option.bind, hFetch, hRead]) hNext

private theorem step16_loadData {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst addr : Fin 16} {w : Word bits}
    (hFetch : code[s.pc]? = some (.loadData dst addr)) (hNext : s.pc + 1 < code.size)
    (hRead : s.data[(readReg s addr).val]? = some w) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = w ∧ ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_writeReg_at input dst w (by simp [step, Bind.bind, Option.bind, hFetch, hRead]) hNext

private theorem step16_storeData {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {addr src : Fin 16}
    (hFetch : code[s.pc]? = some (.storeData addr src)) (hNext : s.pc + 1 < code.size)
    (hIn : (readReg s addr).val < s.data.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.regs = s.regs ∧
      t.data.size = s.data.size ∧
      t.data[(readReg s addr).val]? = some (readReg s src) ∧
      ∀ j, j ≠ (readReg s addr).val → t.data[j]? = s.data[j]? := by
  have hStep : step code input s = some (.next
      { regs := s.regs, data := s.data.set (readReg s addr).val (readReg s src) hIn,
        pc := s.pc + 1, regs_size := s.regs_size, data_size := by simp [s.data_size] }) := by
    simp [step, Bind.bind, Option.bind, hFetch, hIn, advance, hNext]
  refine ⟨_, hStep, rfl, rfl, by simp, ?_, ?_⟩
  · simp [hIn]
  · intro j hj; exact Array.getElem?_set_ne hIn hj.symm

private theorem steps_append {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {k1 k2 : Nat} {s m t : State L}
    (h1 : Steps code input k1 s m) (h2 : Steps code input k2 m t) :
    Steps code input (k1 + k2) s t := by
  induction h1 with
  | zero _ => simpa using h2
  | cons hs _ ih =>
      rw [Nat.succ_add]
      exact Steps.cons hs (ih h2)

private theorem run_setSlotAddr {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (h24 : 24 < 2 ^ bits) (h64 : 64 ≤ 2 ^ bits)
    {s : State (layout16 bits inputCap workCap hi hw)}
    {a b : Nat} (ha : a < 32) (hb : b < 32)
    (hFetch : ∀ i < 3, code[s.pc + i]? = (setSlotAddr h24 a b ha hb)[i]?)
    (hBound : s.pc + 3 < code.size) :
    ∃ t, Steps code input 3 s t ∧ t.pc = s.pc + 3 ∧ t.data = s.data ∧
      (readReg t r14).val = a + b ∧
      ∀ r : Fin 16, r.val < 13 → readReg t r = readReg s r := by
  obtain ⟨s1, hs1, hpc1, hd1, hr1_14, hr1_keep⟩ :=
    step16_imm code input (hFetch 0 (by decide)) (by omega)
  obtain ⟨s2, hs2, hpc2, hd2, hr2_13, hr2_keep⟩ :=
    step16_imm code input (by rw [hpc1]; exact hFetch 1 (by decide)) (by omega)
  obtain ⟨s3, hs3, hpc3, hd3, hr3_14, hr3_keep⟩ :=
    step16_add code input (by rw [hpc2, hpc1]; exact hFetch 2 (by decide)) (by omega)
  refine ⟨s3, Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.zero _))),
    by omega, hd3.trans (hd2.trans hd1), ?_, ?_⟩
  · have h14_2 : readReg s2 r14 = wLit h24 a ha := (hr2_keep r14 (by decide)).trans hr1_14
    rw [hr3_14, h14_2, hr2_13]
    exact add_no_wrap _ _ (by simp [wLit]; omega)
  · intro r hr
    have hne14 : r ≠ r14 := fun h => by subst h; simp at hr
    have hne13 : r ≠ r13 := fun h => by subst h; simp at hr
    rw [hr3_keep r hne14, hr2_keep r hne13, hr1_keep r hne14]

private theorem run_loadSlot {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (h24 : 24 < 2 ^ bits) (h64 : 64 ≤ 2 ^ bits)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (dst : Fin 16) (a b : Nat) (ha : a < 32) (hb : b < 32) {w : Word bits}
    (hFetch : ∀ i < 4, code[s.pc + i]? = (loadSlot h24 dst a b ha hb)[i]?)
    (hBound : s.pc + 4 < code.size) (hRead : s.data[a + b]? = some w) :
    ∃ t, Steps code input 4 s t ∧ t.pc = s.pc + 4 ∧ t.data = s.data ∧
      readReg t dst = w ∧
      ∀ r : Fin 16, r ≠ dst → r.val < 13 → readReg t r = readReg s r := by
  have hFetchA : ∀ i < 3, code[s.pc + i]? = (setSlotAddr h24 a b ha hb)[i]? := by
    intro i hi
    have hF := hFetch i (by omega)
    have hL : i < (setSlotAddr h24 a b ha hb).length := by simp [setSlotAddr]; exact hi
    dsimp [loadSlot] at hF
    rw [List.getElem?_append_left hL] at hF
    exact hF
  obtain ⟨s1, hs1, hpc1, hd1, hr1_14, hr1_keep⟩ :=
    run_setSlotAddr input h24 h64 ha hb hFetchA (by omega)
  have hF3 : code[s1.pc]? = some (.loadData dst r14) := by
    rw [hpc1]
    simpa [loadSlot, setSlotAddr] using hFetch 3 (by decide)
  obtain ⟨t, ht, hpcT, hdT, hrT_dst, hrT_keep⟩ :=
    step16_loadData code input hF3 (by omega) (by rw [hr1_14, hd1]; exact hRead)
  refine ⟨t, steps_append hs1 (Steps.cons ht (Steps.zero _)), by omega, hdT.trans hd1, hrT_dst, ?_⟩
  intro r hrd hr13
  rw [hrT_keep r hrd, hr1_keep r hr13]

private theorem run_storeSlot {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (h24 : 24 < 2 ^ bits) (h64 : 64 ≤ 2 ^ bits)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (src : Fin 16) (hSrc : src.val < 13) (a b : Nat) (ha : a < 32) (hb : b < 32)
    (hFetch : ∀ i < 4, code[s.pc + i]? = (storeSlot h24 src a b ha hb)[i]?)
    (hBound : s.pc + 4 < code.size) (hSz : s.data.size = 64) :
    ∃ t, Steps code input 4 s t ∧ t.pc = s.pc + 4 ∧ t.data.size = 64 ∧
      t.data[a + b]? = some (readReg s src) ∧
      (∀ j, j ≠ a + b → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 16, r.val < 13 → readReg t r = readReg s r) := by
  have hFetchA : ∀ i < 3, code[s.pc + i]? = (setSlotAddr h24 a b ha hb)[i]? := by
    intro i hi
    have hF := hFetch i (by omega)
    have hL : i < (setSlotAddr h24 a b ha hb).length := by simp [setSlotAddr]; exact hi
    dsimp [storeSlot] at hF
    rw [List.getElem?_append_left hL] at hF
    exact hF
  obtain ⟨s1, hs1, hpc1, hd1, hr1_14, hr1_keep⟩ :=
    run_setSlotAddr input h24 h64 ha hb hFetchA (by omega)
  have hF3 : code[s1.pc]? = some (.storeData r14 src) := by
    rw [hpc1]; simpa [storeSlot, setSlotAddr] using hFetch 3 (by decide)
  obtain ⟨t, ht, hpcT, hregsT, hszT, hwriteT, hkeepDataT⟩ :=
    step16_storeData code input hF3 (by omega) (by rw [hr1_14, hd1, hSz]; omega)
  refine ⟨t, steps_append hs1 (Steps.cons ht (Steps.zero _)), by omega,
    by rw [hszT, hd1, hSz], ?_, ?_, ?_⟩
  · rw [hr1_14] at hwriteT
    rwa [hr1_keep src hSrc] at hwriteT
  · intro j hj; rw [hr1_14] at hkeepDataT; rw [hkeepDataT j hj, hd1]
  · intro r hr; change readReg { regs := t.regs, data := t.data, pc := t.pc, regs_size := t.regs_size, data_size := t.data_size } r = _
    have : readReg t r = readReg s1 r := by simp [readReg, hregsT]
    rw [this, hr1_keep r hr]

private theorem run_loadSymReg {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (h24 : 24 < 2 ^ bits) (h64 : 64 ≤ 2 ^ bits)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (dst sym : Fin 16) {w : Word bits}
    (hFetch : ∀ i < 4, code[s.pc + i]? = (loadSymReg h24 dst sym)[i]?)
    (hBound : s.pc + 4 < code.size) (hRead : s.data[40 + sym.val]? = some w) :
    ∃ t, Steps code input 4 s t ∧ t.pc = s.pc + 4 ∧ t.data = s.data ∧
      readReg t dst = w ∧
      ∀ r : Fin 16, r ≠ dst → r.val < 13 → readReg t r = readReg s r := by
  have hRead' : s.data[24 + (16 + sym.val)]? = some w := by
    rwa [show 24 + (16 + sym.val) = 40 + sym.val by omega]
  exact run_loadSlot input h24 h64 dst 24 (16 + sym.val) (by decide) (by omega) hFetch hBound hRead'

private theorem run_storeSymReg {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    (input : Input (layout16 bits inputCap workCap hi hw))
    (h24 : 24 < 2 ^ bits) (h64 : 64 ≤ 2 ^ bits)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (src : Fin 16) (hSrc : src.val < 13) (sym : Fin 16)
    (hFetch : ∀ i < 4, code[s.pc + i]? = (storeSymReg h24 src sym)[i]?)
    (hBound : s.pc + 4 < code.size) (hSz : s.data.size = 64) :
    ∃ t, Steps code input 4 s t ∧ t.pc = s.pc + 4 ∧ t.data.size = 64 ∧
      t.data[40 + sym.val]? = some (readReg s src) ∧
      (∀ j, j ≠ 40 + sym.val → t.data[j]? = s.data[j]?) ∧
      (∀ r : Fin 16, r.val < 13 → readReg t r = readReg s r) := by
  obtain ⟨t, ht, hpc, hsz, hw, hkeep, hregs⟩ :=
    run_storeSlot input h24 h64 src hSrc 24 (16 + sym.val) (by decide) (by omega) hFetch hBound hSz
  rw [show 24 + (16 + sym.val) = 40 + sym.val by omega] at hw hkeep
  exact ⟨t, ht, hpc, hsz, hw, hkeep, hregs⟩

private theorem codeAt_list_getElem? {bits : Nat} {code : Array (Instr bits 16)}
    {xs : List (Instr bits 16)} {base i : Nat}
    (hCode : CodeAt code xs.toArray base) (hi : i < xs.length) :
    code[base + i]? = xs[i]? :=
  (hCode.2 i (by simpa using hi)).trans (by simp)

private theorem codeAt_instr_of {bits : Nat} {code : Array (Instr bits 16)}
    {xs : List (Instr bits 16)} {base len : Nat}
    (hPre : CodeAt code xs.toArray base) (hLenEq : xs.length = len)
    (pc0 : Nat) (hLt : pc0 < len) {instr : Instr bits 16} (hEq : xs[pc0]? = some instr) :
    code[base + pc0]? = some instr :=
  (codeAt_list_getElem? hPre (by rw [hLenEq]; exact hLt)).trans hEq

private theorem codeAt_storeSlot_of {bits : Nat} {code : Array (Instr bits 16)}
    {xs : List (Instr bits 16)} {base len : Nat}
    (hPre : CodeAt code xs.toArray base) (hLenEq : xs.length = len)
    (pc0 : Nat) (hLt : pc0 + 3 < len) (h24 : 24 < 2 ^ bits)
    (src : Fin 16) (a b : Nat) (ha : a < 32) (hb : b < 32)
    (h0 : xs[pc0]? = some (.imm r14 (wLit h24 a ha)))
    (h1 : xs[pc0 + 1]? = some (.imm r13 (wLit h24 b hb)))
    (h2 : xs[pc0 + 2]? = some (.add r14 r14 r13))
    (h3 : xs[pc0 + 3]? = some (.storeData r14 src)) :
    ∀ i < 4, code[base + pc0 + i]? = (storeSlot h24 src a b ha hb)[i]? := by
  intro i hi
  rw [Nat.add_assoc]
  match i with
  | 0 => exact codeAt_instr_of hPre hLenEq pc0 (by omega) h0
  | 1 => exact codeAt_instr_of hPre hLenEq (pc0 + 1) (by omega) h1
  | 2 => exact codeAt_instr_of hPre hLenEq (pc0 + 2) (by omega) h2
  | 3 => exact codeAt_instr_of hPre hLenEq (pc0 + 3) (by omega) h3
  | _ + 4 => omega

private theorem codeAt_loadSlot_of {bits : Nat} {code : Array (Instr bits 16)}
    {xs : List (Instr bits 16)} {base len : Nat}
    (hPre : CodeAt code xs.toArray base) (hLenEq : xs.length = len)
    (pc0 : Nat) (hLt : pc0 + 3 < len) (h24 : 24 < 2 ^ bits)
    (dst : Fin 16) (a b : Nat) (ha : a < 32) (hb : b < 32)
    (h0 : xs[pc0]? = some (.imm r14 (wLit h24 a ha)))
    (h1 : xs[pc0 + 1]? = some (.imm r13 (wLit h24 b hb)))
    (h2 : xs[pc0 + 2]? = some (.add r14 r14 r13))
    (h3 : xs[pc0 + 3]? = some (.loadData dst r14)) :
    ∀ i < 4, code[base + pc0 + i]? = (loadSlot h24 dst a b ha hb)[i]? := by
  intro i hi
  rw [Nat.add_assoc]
  match i with
  | 0 => exact codeAt_instr_of hPre hLenEq pc0 (by omega) h0
  | 1 => exact codeAt_instr_of hPre hLenEq (pc0 + 1) (by omega) h1
  | 2 => exact codeAt_instr_of hPre hLenEq (pc0 + 2) (by omega) h2
  | 3 => exact codeAt_instr_of hPre hLenEq (pc0 + 3) (by omega) h3
  | _ + 4 => omega

private theorem step16_goto {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {target : Nat}
    (hFetch : code[s.pc]? = some (.goto target)) (hTarget : target < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = target ∧ t.data = s.data ∧
      ∀ r : Fin 16, readReg t r = readReg s r := by
  refine ⟨{ s with pc := target }, ?_, rfl, rfl, fun _ => rfl⟩
  simp [step, Bind.bind, Option.bind, hFetch, advance, hTarget]

private theorem step16_branchLt_true {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {x y : Fin 16} {ltPC gePC : Nat}
    (hFetch : code[s.pc]? = some (.branchLt x y ltPC gePC))
    (hCond : (readReg s x).val < (readReg s y).val)
    (hTarget : ltPC < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = ltPC ∧
      t.data = s.data ∧ ∀ r : Fin 16, readReg t r = readReg s r := by
  have hCmp : ltb (readReg s x) (readReg s y) = true := by rw [ltb_eq_true]; exact hCond
  refine ⟨{ s with pc := ltPC }, ?_, rfl, rfl, fun _ => rfl⟩
  simp [step, Bind.bind, Option.bind, hFetch, hCmp, advance, hTarget]

private theorem step16_branchLt_false {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {x y : Fin 16} {ltPC gePC : Nat}
    (hFetch : code[s.pc]? = some (.branchLt x y ltPC gePC))
    (hCond : ¬ (readReg s x).val < (readReg s y).val)
    (hTarget : gePC < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = gePC ∧
      t.data = s.data ∧ ∀ r : Fin 16, readReg t r = readReg s r := by
  have hCmp : ltb (readReg s x) (readReg s y) = false := by
    cases h : ltb (readReg s x) (readReg s y) with
    | false => rfl
    | true => rw [ltb_eq_true] at h; exact absurd h hCond
  refine ⟨{ s with pc := gePC }, ?_, rfl, rfl, fun _ => rfl⟩
  simp [step, Bind.bind, Option.bind, hFetch, hCmp, advance, hTarget]

set_option maxHeartbeats 250000 in
private theorem run_prelude_p1 {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    {base bodyBase retTruePC : Nat}
    (hPre : CodeAt code (preludeList h24 base bodyBase retTruePC).toArray base)
    {s : State (layout16 bits inputCap 64 hi h64)}
    {d dirBase : Nat} {uSlotW vSlotW ySlotW countW packedVW : Word bits}
    (hpc : s.pc = base) (hsz : s.data.size = 64)
    (hd : (readReg s r0).val = d) (hd2 : d + d < 2 ^ bits)
    (hu : readReg s r1 = uSlotW) (hv : readReg s r2 = vSlotW) (hy : readReg s r3 = ySlotW)
    (hdir : (readReg s r4).val = dirBase) (hdirFit : dirBase + 2 * d + 1 < inputCap)
    (hCount : input.words[dirBase + 2 * d]? = some countW)
    (hPackedV : input.words[dirBase + 2 * d + 1]? = some packedVW)
    (hRetTrueBound : retTruePC < code.size) :
    (countW.val = 0 →
      ∃ t, Steps code input 8 s t ∧ t.pc = retTruePC ∧ t.data = s.data) ∧
    (0 < countW.val →
      ∀ dropKeysW extraW : Word bits, ∀ boardBase : Nat,
        countW.val + 15 < 2 ^ bits →
        input.words[countW.val + 14]? = some dropKeysW →
        input.words[countW.val + 15]? = some extraW →
        dropKeysW.val + extraW.val = boardBase + 24 →
        boardBase + 24 ≤ 2 ^ bits →
        ∃ s29, Steps code input 29 s s29 ∧ s29.pc = base + 29 ∧ s29.data.size = 64 ∧
          readReg s29 r1 = uSlotW ∧ readReg s29 r2 = vSlotW ∧ readReg s29 r3 = ySlotW ∧
          readReg s29 r7 = countW ∧ (readReg s29 r9).val = boardBase ∧
          (s29.data[57]?).map Fin.val = some dropKeysW.val ∧
          s29.data[58]? = some countW ∧ s29.data[59]? = some packedVW ∧
          (∀ j < 57, s29.data[j]? = s.data[j]?)) := by
  have hLenEq := preludeList_length h24 base bodyBase retTruePC
  have hCodeBound : base + 97 ≤ code.size := by
    have h1 := hPre.1; rw [List.size_toArray, hLenEq, preludeLen] at h1; exact h1
  have hLtCode : ∀ i, i < 97 → base + i < code.size := fun i hi => by omega
  obtain ⟨s1, hs1, hpc1, hd1, hr1_6, hr1_keep⟩ :=
    step16_add code input (by rw [hpc]; exact codeAt_instr_of hPre hLenEq 0 (by decide) rfl) (by rw [hpc]; exact hLtCode 1 (by decide))
  have h6_1 : (readReg s1 r6).val = 2 * d := by
    rw [hr1_6, add_no_wrap _ _ (by rw [hd]; exact hd2), hd]; omega
  obtain ⟨s2, hs2, hpc2, hd2s, hr2_6, hr2_keep⟩ :=
    step16_add code input (by rw [hpc1, hpc]; exact codeAt_instr_of hPre hLenEq 1 (by decide) rfl) (by rw [hpc1, hpc]; exact hLtCode 2 (by decide))
  have h4_1 : (readReg s1 r4).val = dirBase := by rw [hr1_keep r4 (by decide), hdir]
  have h6_2 : (readReg s2 r6).val = dirBase + 2 * d := by
    rw [hr2_6, add_no_wrap _ _ (by rw [h4_1, h6_1]; omega), h4_1, h6_1]
  obtain ⟨s3, hs3, hpc3, hd3, hr3_7, hr3_keep⟩ :=
    step16_loadInput code input (by rw [hpc2, hpc1, hpc]; exact codeAt_instr_of hPre hLenEq 2 (by decide) rfl)
      (by rw [hpc2, hpc1, hpc]; exact hLtCode 3 (by decide)) (by rw [h6_2]; exact hCount)
  obtain ⟨s4, hs4, hpc4, hd4, hr4_8, hr4_keep⟩ :=
    step16_imm code input (by rw [hpc3, hpc2, hpc1, hpc]; exact codeAt_instr_of hPre hLenEq 3 (by decide) rfl)
      (by rw [hpc3, hpc2, hpc1, hpc]; exact hLtCode 4 (by decide))
  obtain ⟨s5, hs5, hpc5, hd5, hr5_6, hr5_keep⟩ :=
    step16_add code input (by rw [hpc4, hpc3, hpc2, hpc1, hpc]; exact codeAt_instr_of hPre hLenEq 4 (by decide) rfl)
      (by rw [hpc4, hpc3, hpc2, hpc1, hpc]; exact hLtCode 5 (by decide))
  have h6_4 : (readReg s4 r6).val = dirBase + 2 * d := by
    rw [hr4_keep r6 (by decide), hr3_keep r6 (by decide), h6_2]
  have h6_5 : (readReg s5 r6).val = dirBase + 2 * d + 1 := by
    rw [hr5_6, add_no_wrap _ _ (by rw [h6_4, hr4_8]; simp [wLit]; omega), h6_4, hr4_8]
    simp [wLit]
  obtain ⟨s6, hs6, hpc6, hd6, hr6_8, hr6_keep⟩ :=
    step16_loadInput code input (by rw [hpc5, hpc4, hpc3, hpc2, hpc1, hpc]; exact codeAt_instr_of hPre hLenEq 5 (by decide) rfl)
      (by rw [hpc5, hpc4, hpc3, hpc2, hpc1, hpc]; exact hLtCode 6 (by decide)) (by rw [h6_5]; exact hPackedV)
  obtain ⟨s7, hs7, hpc7, hd7, hr7_9, hr7_keep⟩ :=
    step16_imm code input (by rw [hpc6, hpc5, hpc4, hpc3, hpc2, hpc1, hpc]; exact codeAt_instr_of hPre hLenEq 6 (by decide) rfl)
      (by rw [hpc6, hpc5, hpc4, hpc3, hpc2, hpc1, hpc]; exact hLtCode 7 (by decide))
  have hr7_7 : readReg s7 r7 = countW := by
    rw [hr7_keep r7 (by decide), hr6_keep r7 (by decide), hr5_keep r7 (by decide),
      hr4_keep r7 (by decide), hr3_7]
  have hr7_8 : readReg s7 r8 = packedVW := by rw [hr7_keep r8 (by decide), hr6_8]
  have hr7_1 : readReg s7 r1 = uSlotW := by
    rw [hr7_keep r1 (by decide), hr6_keep r1 (by decide), hr5_keep r1 (by decide),
      hr4_keep r1 (by decide), hr3_keep r1 (by decide), hr2_keep r1 (by decide),
      hr1_keep r1 (by decide), hu]
  have hr7_2 : readReg s7 r2 = vSlotW := by
    rw [hr7_keep r2 (by decide), hr6_keep r2 (by decide), hr5_keep r2 (by decide),
      hr4_keep r2 (by decide), hr3_keep r2 (by decide), hr2_keep r2 (by decide),
      hr1_keep r2 (by decide), hv]
  have hr7_3 : readReg s7 r3 = ySlotW := by
    rw [hr7_keep r3 (by decide), hr6_keep r3 (by decide), hr5_keep r3 (by decide),
      hr4_keep r3 (by decide), hr3_keep r3 (by decide), hr2_keep r3 (by decide),
      hr1_keep r3 (by decide), hy]
  have hd7Eq : s7.data = s.data := hd7.trans (hd6.trans (hd5.trans (hd4.trans (hd3.trans (hd2s.trans hd1)))))
  have hPre7 : Steps code input 7 s s7 :=
    Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
      (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.zero _)))))))
  have hpc7Eq : s7.pc = base + 7 := by omega
  have hF7 : code[s7.pc]? = some (.branchLt r7 r9 retTruePC (base + 8)) := by
    rw [hpc7Eq]; exact codeAt_instr_of hPre hLenEq 7 (by decide) rfl
  constructor
  · intro hc0
    obtain ⟨t, ht, hpcT, hdT, _⟩ := step16_branchLt_true code input hF7
      (by rw [hr7_7, hr7_9, hc0]; simp [wLit]) hRetTrueBound
    exact ⟨t, steps_append hPre7 (Steps.cons ht (Steps.zero _)), hpcT, hdT.trans hd7Eq⟩
  · intro hcPos dropKeysW extraW boardBase hCountFits hDrp hExt hSum hb24
    obtain ⟨s8, hs8, hpc8Eq, hd8, hs8r⟩ := step16_branchLt_false code input hF7
      (by rw [hr7_7, hr7_9]; simp only [wLit, Fin.val_mk]; exact Nat.not_lt.mpr hcPos) (hLtCode 8 (by decide))
    have hsz8 : s8.data.size = 64 := by rw [hd8, hd7Eq, hsz]
    obtain ⟨s12, hs12, hpc12, hsz12, hd12_58, hd12_k, hr12_k⟩ :=
      run_storeSlot input h24 h64 r7 (by decide) 29 29 (by decide) (by decide)
        (by rw [hpc8Eq]; exact codeAt_storeSlot_of hPre hLenEq 8 (by decide) h24 r7 29 29 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc8Eq]; exact hLtCode 12 (by decide)) hsz8
    rw [show (29 : Nat) + 29 = 58 by decide] at hd12_58 hd12_k
    rw [hs8r r7, hr7_7] at hd12_58
    have hpc12Eq : s12.pc = base + 12 := by omega
    obtain ⟨s16, hs16, hpc16, hsz16, hd16_59, hd16_k, hr16_k⟩ :=
      run_storeSlot input h24 h64 r8 (by decide) 29 30 (by decide) (by decide)
        (by rw [hpc12Eq]; exact codeAt_storeSlot_of hPre hLenEq 12 (by decide) h24 r8 29 30 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc12Eq]; exact hLtCode 16 (by decide)) hsz12
    rw [show (29 : Nat) + 30 = 59 by decide] at hd16_59 hd16_k
    rw [hr12_k r8 (by decide), hs8r r8, hr7_8] at hd16_59
    have hpc16Eq : s16.pc = base + 16 := by omega
    have h16_7 : readReg s16 r7 = countW := by
      rw [hr16_k r7 (by decide), hr12_k r7 (by decide), hs8r r7, hr7_7]
    -- 16..18: read dropKeysW
    obtain ⟨s17, hs17, hpc17, hd17, hr17_9, hr17_k⟩ :=
      step16_imm code input (by rw [hpc16Eq]; exact codeAt_instr_of hPre hLenEq 16 (by decide) rfl) (by rw [hpc16Eq]; exact hLtCode 17 (by decide))
    obtain ⟨s18, hs18, hpc18, hd18, hr18_9, hr18_k⟩ :=
      step16_add code input (by rw [hpc17, hpc16Eq]; exact codeAt_instr_of hPre hLenEq 17 (by decide) rfl) (by rw [hpc17, hpc16Eq]; exact hLtCode 18 (by decide))
    have h18_9v : (readReg s18 r9).val = countW.val + 14 := by
      rw [hr18_9, hr17_k r7 (by decide), h16_7, hr17_9]
      exact add_no_wrap _ _ (by simp [wLit]; omega)
    obtain ⟨s19, hs19, hpc19, hd19, hr19_9, hr19_k⟩ :=
      step16_loadInput code input (by rw [hpc18, hpc17, hpc16Eq]; exact codeAt_instr_of hPre hLenEq 18 (by decide) rfl)
        (by rw [hpc18, hpc17, hpc16Eq]; exact hLtCode 19 (by decide)) (by rw [h18_9v]; exact hDrp)
    have hpc19Eq : s19.pc = base + 19 := by omega
    have hd19Eq : s19.data = s16.data := hd19.trans (hd18.trans hd17)
    have hr19_keep : ∀ r : Fin 16, r ≠ r9 → readReg s19 r = readReg s16 r := by
      intro r hr; rw [hr19_k r hr, hr18_k r hr, hr17_k r hr]
    -- 19..22: storeSlot r9 28 29 (57 := dropKeysW)
    obtain ⟨s23, hs23, hpc23, hsz23, hd23_57, hd23_k, hr23_k⟩ :=
      run_storeSlot input h24 h64 r9 (by decide) 28 29 (by decide) (by decide)
        (by rw [hpc19Eq]; exact codeAt_storeSlot_of hPre hLenEq 19 (by decide) h24 r9 28 29 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc19Eq]; exact hLtCode 23 (by decide)) (by rw [hd19Eq]; exact hsz16)
    rw [show (28 : Nat) + 29 = 57 by decide] at hd23_57 hd23_k
    rw [hr19_9] at hd23_57
    have hpc23Eq : s23.pc = base + 23 := by omega
    have h23_7 : readReg s23 r7 = countW := by rw [hr23_k r7 (by decide), hr19_keep r7 (by decide), h16_7]
    have h23_9 : readReg s23 r9 = dropKeysW := by rw [hr23_k r9 (by decide), hr19_9]
    -- 23..28: r10 := extraW; r9 := boardBase
    obtain ⟨s24, hs24, hpc24, hd24, hr24_10, hr24_k⟩ :=
      step16_imm code input (by rw [hpc23Eq]; exact codeAt_instr_of hPre hLenEq 23 (by decide) rfl) (by rw [hpc23Eq]; exact hLtCode 24 (by decide))
    obtain ⟨s25, hs25, hpc25, hd25, hr25_10, hr25_k⟩ :=
      step16_add code input (by rw [hpc24, hpc23Eq]; exact codeAt_instr_of hPre hLenEq 24 (by decide) rfl) (by rw [hpc24, hpc23Eq]; exact hLtCode 25 (by decide))
    have h25_10v : (readReg s25 r10).val = countW.val + 15 := by
      rw [hr25_10, hr24_k r7 (by decide), h23_7, hr24_10]
      exact add_no_wrap _ _ (by simp [wLit]; exact hCountFits)
    obtain ⟨s26, hs26, hpc26, hd26, hr26_10, hr26_k⟩ :=
      step16_loadInput code input (by rw [hpc25, hpc24, hpc23Eq]; exact codeAt_instr_of hPre hLenEq 25 (by decide) rfl)
        (by rw [hpc25, hpc24, hpc23Eq]; exact hLtCode 26 (by decide)) (by rw [h25_10v]; exact hExt)
    obtain ⟨s27, hs27, hpc27, hd27, hr27_9, hr27_k⟩ :=
      step16_add code input (by rw [hpc26, hpc25, hpc24, hpc23Eq]; exact codeAt_instr_of hPre hLenEq 26 (by decide) rfl)
        (by rw [hpc26, hpc25, hpc24, hpc23Eq]; exact hLtCode 27 (by decide))
    have h27_9v : (readReg s27 r9).val = (boardBase + 24) % 2 ^ bits := by
      have hr26_9 : readReg s26 r9 = dropKeysW := by
        rw [hr26_k r9 (by decide), hr25_k r9 (by decide), hr24_k r9 (by decide), h23_9]
      rw [hr27_9, WordOps.add_val, hr26_9, hr26_10, hSum]
    obtain ⟨s28, hs28, hpc28, hd28, hr28_10, hr28_k⟩ :=
      step16_imm code input (by rw [hpc27, hpc26, hpc25, hpc24, hpc23Eq]; exact codeAt_instr_of hPre hLenEq 27 (by decide) rfl)
        (by rw [hpc27, hpc26, hpc25, hpc24, hpc23Eq]; exact hLtCode 28 (by decide))
    obtain ⟨s29, hs29, hpc29, hd29, hr29_9, hr29_k⟩ :=
      step16_sub code input (by rw [hpc28, hpc27, hpc26, hpc25, hpc24, hpc23Eq]; exact codeAt_instr_of hPre hLenEq 28 (by decide) rfl)
        (by rw [hpc28, hpc27, hpc26, hpc25, hpc24, hpc23Eq]; exact hLtCode 29 (by decide))
    have h29_9v : (readReg s29 r9).val = boardBase := by
      have hr28_9v : (readReg s28 r9).val = (boardBase + 24) % 2 ^ bits := by rw [hr28_k r9 (by decide), h27_9v]
      rw [hr29_9, sub_val, hr28_9v, hr28_10]
      simp only [wLit, Fin.val_mk]
      by_cases hlt : boardBase + 24 < 2 ^ bits
      · rw [Nat.mod_eq_of_lt hlt, show 2 ^ bits + (boardBase + 24) - 24 = 2 ^ bits + boardBase by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have heq : boardBase + 24 = 2 ^ bits := by omega
        rw [heq, Nat.mod_self, show 2 ^ bits + 0 - 24 = boardBase by omega, Nat.mod_eq_of_lt (by omega)]
    have hs16_19 : Steps code input 3 s16 s19 :=
      Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19 (Steps.zero _)))
    have hs23_29 : Steps code input 6 s23 s29 :=
      Steps.cons hs24 (Steps.cons hs25 (Steps.cons hs26 (Steps.cons hs27
        (Steps.cons hs28 (Steps.cons hs29 (Steps.zero _))))))
    have hd29Eq : s29.data = s23.data := hd29.trans (hd28.trans (hd27.trans (hd26.trans (hd25.trans hd24))))
    have hr29_keep : ∀ r : Fin 16, r ≠ r9 → r ≠ r10 → readReg s29 r = readReg s23 r := by
      intro r h9 h10; rw [hr29_k r h9, hr28_k r h10, hr27_k r h9, hr26_k r h10, hr25_k r h10, hr24_k r h10]
    have h29_below : ∀ r : Fin 16, r ≠ r7 → r ≠ r8 → r ≠ r9 → r ≠ r10 → r.val < 13 → readReg s29 r = readReg s7 r := by
      intro r h7 h8 h9 h10 hlt
      rw [hr29_keep r h9 h10, hr23_k r hlt, hr19_keep r h9, hr16_k r hlt, hr12_k r hlt, hs8r r]
    refine ⟨s29, steps_append (steps_append (steps_append (steps_append (steps_append
      (steps_append hPre7 (Steps.cons hs8 (Steps.zero _))) hs12) hs16) hs16_19) hs23) hs23_29,
      by omega, by rw [hd29Eq]; exact hsz23,
      by rw [h29_below r1 (by decide) (by decide) (by decide) (by decide) (by decide), hr7_1],
      by rw [h29_below r2 (by decide) (by decide) (by decide) (by decide) (by decide), hr7_2],
      by rw [h29_below r3 (by decide) (by decide) (by decide) (by decide) (by decide), hr7_3],
      by rw [hr29_keep r7 (by decide) (by decide), h23_7],
      h29_9v,
      by rw [hd29Eq, hd23_57]; rfl,
      by rw [hd29Eq, hd23_k 58 (by omega), hd19Eq, hd16_k 58 (by omega)]; exact hd12_58,
      by rw [hd29Eq, hd23_k 59 (by omega), hd19Eq]; exact hd16_59,
      fun j hj => by rw [hd29Eq, hd23_k j (by omega), hd19Eq, hd16_k j (by omega), hd12_k j (by omega), hd8, hd7Eq]⟩

set_option maxHeartbeats 250000 in
private theorem run_prelude_p2 {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    {base bodyBase retTruePC : Nat}
    (hPre : CodeAt code (preludeList h24 base bodyBase retTruePC).toArray base)
    {s29 : State (layout16 bits inputCap 64 hi h64)}
    {uSlotW vSlotW ySlotW aW bW countW ranksW labelsW recordsW : Word bits}
    {boardBase : Nat}
    (hpc : s29.pc = base + 29) (hsz : s29.data.size = 64)
    (h1 : readReg s29 r1 = uSlotW) (h2 : readReg s29 r2 = vSlotW) (h3 : readReg s29 r3 = ySlotW)
    (h7 : readReg s29 r7 = countW) (h9 : (readReg s29 r9).val = boardBase)
    (hFit : countW.val + 15 < 2 ^ bits)
    (hRks : input.words[countW.val + 2]? = some ranksW)
    (hLbls : input.words[countW.val + 4]? = some labelsW)
    (hRecs : input.words[countW.val + 6]? = some recordsW)
    (haW : s29.data[scA]? = some aW) (hbW : s29.data[scB]? = some bW) :
    ∃ s62, Steps code input 33 s29 s62 ∧ s62.pc = base + 62 ∧ s62.data.size = 64 ∧
      readReg s62 r1 = uSlotW ∧ readReg s62 r2 = vSlotW ∧
      readReg s62 r9 = aW ∧ readReg s62 r10 = bW ∧
      s62.data[44]? = some ranksW ∧ s62.data[45]? = some labelsW ∧
      s62.data[48]? = some recordsW ∧ s62.data[51]? = some ySlotW ∧
      (s62.data[56]?).map Fin.val = some boardBase ∧
      s62.data[57]? = s29.data[57]? ∧ s62.data[58]? = s29.data[58]? ∧ s62.data[59]? = s29.data[59]? ∧
      (∀ j < 44, s62.data[j]? = s29.data[j]?) := by
  have hLenEq := preludeList_length h24 base bodyBase retTruePC
  have hCodeBound : base + 97 ≤ code.size := by
    have h1 := hPre.1; rw [List.size_toArray, hLenEq, preludeLen] at h1; exact h1
  have hLtCode : ∀ i, i < 97 → base + i < code.size := fun i hi => by omega
  have hRead3 : ∀ (off : Nat) (hoff : off < 32) (pc0 : Nat) (hpcLt : pc0 + 3 < 97)
      (st : State (layout16 bits inputCap 64 hi h64)) (w : Word bits),
      st.pc = base + pc0 → readReg st r7 = countW →
      code[base + pc0]? = some (.imm r9 (wLit h24 off hoff)) →
      code[base + (pc0 + 1)]? = some (.add r9 r7 r9) →
      code[base + (pc0 + 2)]? = some (.loadInput r9 r9) →
      input.words[countW.val + off]? = some w → off ≤ 15 →
      ∃ st', Steps code input 3 st st' ∧ st'.pc = base + (pc0 + 3) ∧ st'.data = st.data ∧
        readReg st' r9 = w ∧ ∀ r : Fin 16, r ≠ r9 → readReg st' r = readReg st r := by
    intro off hoff pc0 hpcLt st w hstp hst7 hF0 hF1 hF2 hIn hoff15
    obtain ⟨t1, ht1, pt1, dt1, rt1_9, kt1⟩ := step16_imm code input
      (by rw [hstp]; exact hF0) (by rw [hstp]; exact hLtCode (pc0 + 1) (by omega))
    obtain ⟨t2, ht2, pt2, dt2, rt2_9, kt2⟩ := step16_add code input
      (by rw [pt1, hstp, Nat.add_assoc]; exact hF1) (by rw [pt1, hstp]; exact hLtCode (pc0 + 2) (by omega))
    have h2r9 : (readReg t2 r9).val = countW.val + off := by
      rw [rt2_9, kt1 r7 (by decide), hst7, rt1_9]; exact add_no_wrap _ _ (by simp [wLit]; omega)
    obtain ⟨t3, ht3, pt3, dt3, rt3_9, kt3⟩ := step16_loadInput code input
      (by rw [pt2, pt1, hstp, Nat.add_assoc]; exact hF2) (by rw [pt2, pt1, hstp]; exact hLtCode (pc0 + 3) (by omega)) (by rw [h2r9]; exact hIn)
    refine ⟨t3, Steps.cons ht1 (Steps.cons ht2 (Steps.cons ht3 (Steps.zero _))), by omega,
      dt3.trans (dt2.trans dt1), rt3_9, fun r hr => by rw [kt3 r hr, kt2 r hr, kt1 r hr]⟩
  -- 29..32: 56 := boardBase
  obtain ⟨s33, hs33, hpc33, hsz33, hd33_56, hd33_k, hr33_k⟩ :=
    run_storeSlot input h24 h64 r9 (by decide) 28 28 (by decide) (by decide)
      (by rw [hpc]; exact codeAt_storeSlot_of hPre hLenEq 29 (by decide) h24 r9 28 28 (by decide) (by decide) rfl rfl rfl rfl)
      (by rw [hpc]; exact hLtCode 33 (by decide)) hsz
  rw [show (28 : Nat) + 28 = 56 by decide] at hd33_56 hd33_k
  have h33_7 : readReg s33 r7 = countW := by rw [hr33_k r7 (by decide), h7]
  -- 33..39: 44 := ranksW
  obtain ⟨s36, hs36, hpc36, hd36, hr36_9, hr36_k⟩ := hRead3 2 (by decide) 33 (by decide) s33 ranksW
    (by omega) h33_7 (codeAt_instr_of hPre hLenEq 33 (by decide) rfl)
    (codeAt_instr_of hPre hLenEq 34 (by decide) rfl) (codeAt_instr_of hPre hLenEq 35 (by decide) rfl) hRks (by decide)
  obtain ⟨s40, hs40, hpc40, hsz40, hd40_44, hd40_k, hr40_k⟩ :=
    run_storeSlot input h24 h64 r9 (by decide) 24 20 (by decide) (by decide)
      (by rw [hpc36]; exact codeAt_storeSlot_of hPre hLenEq 36 (by decide) h24 r9 24 20 (by decide) (by decide) rfl rfl rfl rfl)
      (by rw [hpc36]; exact hLtCode 40 (by decide)) (by rw [hd36]; exact hsz33)
  rw [show (24 : Nat) + 20 = 44 by decide] at hd40_44 hd40_k
  rw [hr36_9] at hd40_44
  have h40_7 : readReg s40 r7 = countW := by rw [hr40_k r7 (by decide), hr36_k r7 (by decide), h33_7]
  -- 40..46: 45 := labelsW
  obtain ⟨s43, hs43, hpc43, hd43, hr43_9, hr43_k⟩ := hRead3 4 (by decide) 40 (by decide) s40 labelsW
    (by omega) h40_7 (codeAt_instr_of hPre hLenEq 40 (by decide) rfl)
    (codeAt_instr_of hPre hLenEq 41 (by decide) rfl) (codeAt_instr_of hPre hLenEq 42 (by decide) rfl) hLbls (by decide)
  obtain ⟨s47, hs47, hpc47, hsz47, hd47_45, hd47_k, hr47_k⟩ :=
    run_storeSlot input h24 h64 r9 (by decide) 24 21 (by decide) (by decide)
      (by rw [hpc43]; exact codeAt_storeSlot_of hPre hLenEq 43 (by decide) h24 r9 24 21 (by decide) (by decide) rfl rfl rfl rfl)
      (by rw [hpc43]; exact hLtCode 47 (by decide)) (by rw [hd43]; exact hsz40)
  rw [show (24 : Nat) + 21 = 45 by decide] at hd47_45 hd47_k
  rw [hr43_9] at hd47_45
  have h47_7 : readReg s47 r7 = countW := by rw [hr47_k r7 (by decide), hr43_k r7 (by decide), h40_7]
  -- 47..53: 48 := recordsW
  obtain ⟨s50, hs50, hpc50, hd50, hr50_9, hr50_k⟩ := hRead3 6 (by decide) 47 (by decide) s47 recordsW
    (by omega) h47_7 (codeAt_instr_of hPre hLenEq 47 (by decide) rfl)
    (codeAt_instr_of hPre hLenEq 48 (by decide) rfl) (codeAt_instr_of hPre hLenEq 49 (by decide) rfl) hRecs (by decide)
  obtain ⟨s54, hs54, hpc54, hsz54, hd54_48, hd54_k, hr54_k⟩ :=
    run_storeSlot input h24 h64 r9 (by decide) 24 24 (by decide) (by decide)
      (by rw [hpc50]; exact codeAt_storeSlot_of hPre hLenEq 50 (by decide) h24 r9 24 24 (by decide) (by decide) rfl rfl rfl rfl)
      (by rw [hpc50]; exact hLtCode 54 (by decide)) (by rw [hd50]; exact hsz47)
  rw [show (24 : Nat) + 24 = 48 by decide] at hd54_48 hd54_k
  rw [hr50_9] at hd54_48
  -- 54..57: 51 := ySlotW
  have hpc54Eq : s54.pc = base + 54 := by omega
  obtain ⟨s58, hs58, hpc58, hsz58, hd58_51, hd58_k, hr58_k⟩ :=
    run_storeSlot input h24 h64 r3 (by decide) 24 27 (by decide) (by decide)
      (by rw [hpc54Eq]; exact codeAt_storeSlot_of hPre hLenEq 54 (by decide) h24 r3 24 27 (by decide) (by decide) rfl rfl rfl rfl)
      (by rw [hpc54Eq]; exact hLtCode 58 (by decide)) hsz54
  rw [show (24 : Nat) + 27 = 51 by decide] at hd58_51 hd58_k
  have hBelow44_58 : ∀ j < 44, s58.data[j]? = s29.data[j]? := by
    intro j hj
    rw [hd58_k j (by omega), hd54_k j (by omega), hd50, hd47_k j (by omega), hd43,
      hd40_k j (by omega), hd36, hd33_k j (by omega)]
  have h58_keep : ∀ r : Fin 16, r ≠ r9 → r.val < 13 → readReg s58 r = readReg s29 r := by
    intro r h9 hlt
    rw [hr58_k r hlt, hr54_k r hlt, hr50_k r h9, hr47_k r hlt, hr43_k r h9, hr40_k r hlt, hr36_k r h9, hr33_k r hlt]
  -- 58..61: r9 := aW, r10 := bW
  have hpc58Eq : s58.pc = base + 58 := by omega
  obtain ⟨s59, hs59, hpc59, hd59, hr59_9, hr59_k⟩ :=
    step16_imm code input (by rw [hpc58Eq]; exact codeAt_instr_of hPre hLenEq 58 (by decide) rfl) (by rw [hpc58Eq]; exact hLtCode 59 (by decide))
  obtain ⟨s60, hs60, hpc60, hd60, hr60_9, hr60_k⟩ :=
    step16_loadData code input (by rw [hpc59, hpc58Eq]; exact codeAt_instr_of hPre hLenEq 59 (by decide) rfl)
      (by rw [hpc59, hpc58Eq]; exact hLtCode 60 (by decide))
      (by rw [hr59_9, hd59]; simp only [wLit, Fin.val_mk]; rw [hBelow44_58 scA (by decide), haW])
  obtain ⟨s61, hs61, hpc61, hd61, hr61_10, hr61_k⟩ :=
    step16_imm code input (by rw [hpc60, hpc59, hpc58Eq]; exact codeAt_instr_of hPre hLenEq 60 (by decide) rfl) (by rw [hpc60, hpc59, hpc58Eq]; exact hLtCode 61 (by decide))
  obtain ⟨s62, hs62, hpc62, hd62, hr62_10, hr62_k⟩ :=
    step16_loadData code input (by rw [hpc61, hpc60, hpc59, hpc58Eq]; exact codeAt_instr_of hPre hLenEq 61 (by decide) rfl)
      (by rw [hpc61, hpc60, hpc59, hpc58Eq]; exact hLtCode 62 (by decide))
      (by rw [hr61_10, hd61, hd60, hd59]; simp only [wLit, Fin.val_mk]; rw [hBelow44_58 scB (by decide), hbW])
  have hs58_62 : Steps code input 4 s58 s62 :=
    Steps.cons hs59 (Steps.cons hs60 (Steps.cons hs61 (Steps.cons hs62 (Steps.zero _))))
  have hd62Eq : s62.data = s58.data := hd62.trans (hd61.trans (hd60.trans hd59))
  have h62_keep : ∀ r : Fin 16, r ≠ r9 → r ≠ r10 → r.val < 13 → readReg s62 r = readReg s29 r := by
    intro r h9 h10 hlt
    rw [hr62_k r h10, hr61_k r h10, hr60_k r h9, hr59_k r h9, h58_keep r h9 hlt]
  have ha := steps_append (steps_append (steps_append (steps_append hs33 hs36) hs40) hs43) hs47
  have hb := steps_append (steps_append (steps_append ha hs50) hs54) hs58
  have h54_3 : readReg s54 r3 = ySlotW := by
    rw [hr54_k r3 (by decide), hr50_k r3 (by decide), hr47_k r3 (by decide),
      hr43_k r3 (by decide), hr40_k r3 (by decide), hr36_k r3 (by decide),
      hr33_k r3 (by decide), h3]
  refine ⟨s62, steps_append hb hs58_62, by omega, by rw [hd62Eq]; exact hsz58,
    by rw [h62_keep r1 (by decide) (by decide) (by decide), h1],
    by rw [h62_keep r2 (by decide) (by decide) (by decide), h2],
    by rw [hr62_k r9 (by decide), hr61_k r9 (by decide), hr60_9],
    hr62_10,
    by rw [hd62Eq, hd58_k 44 (by omega), hd54_k 44 (by omega), hd50, hd47_k 44 (by omega), hd43]; exact hd40_44,
    by rw [hd62Eq, hd58_k 45 (by omega), hd54_k 45 (by omega), hd50]; exact hd47_45,
    by rw [hd62Eq, hd58_k 48 (by omega)]; exact hd54_48,
    by rw [hd62Eq, hd58_51, h54_3],
    by rw [hd62Eq, hd58_k 56 (by omega), hd54_k 56 (by omega), hd50, hd47_k 56 (by omega), hd43, hd40_k 56 (by omega), hd36, hd33_56, Option.map_some, h9],
    by rw [hd62Eq, hd58_k 57 (by omega), hd54_k 57 (by omega), hd50, hd47_k 57 (by omega), hd43, hd40_k 57 (by omega), hd36, hd33_k 57 (by omega)],
    by rw [hd62Eq, hd58_k 58 (by omega), hd54_k 58 (by omega), hd50, hd47_k 58 (by omega), hd43, hd40_k 58 (by omega), hd36, hd33_k 58 (by omega)],
    by rw [hd62Eq, hd58_k 59 (by omega), hd54_k 59 (by omega), hd50, hd47_k 59 (by omega), hd43, hd40_k 59 (by omega), hd36, hd33_k 59 (by omega)],
    fun j hj => by rw [hd62Eq, hBelow44_58 j hj]⟩

set_option maxHeartbeats 250000 in
private theorem run_prelude_tail {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    {base bodyBase retTruePC : Nat}
    (hPre : CodeAt code (preludeList h24 base bodyBase retTruePC).toArray base)
    {st : State (layout16 bits inputCap 64 hi h64)}
    (pc0 : Nat) (hpcOr : pc0 = 63 ∨ pc0 = 80)
    (f1 f2 f3 f4 : Fin 16) (w1 w2 w3 w4 : Word bits)
    (hstp : st.pc = base + pc0) (hsz : st.data.size = 64)
    (hw1 : readReg st f1 = w1) (hw2 : readReg st f2 = w2)
    (hw3 : readReg st f3 = w3) (hw4 : readReg st f4 = w4)
    (hf1 : f1.val < 13) (hf2 : f2.val < 13) (hf3 : f3.val < 13) (hf4 : f4.val < 13)
    (_h12 : f1 ≠ f2) (_h34 : f3 ≠ f4)
    (hF1 : ∀ i < 4, code[base + pc0 + i]? = (storeSlot h24 f1 24 22 (by decide) (by decide))[i]?)
    (hF2 : ∀ i < 4, code[base + (pc0 + 4) + i]? = (storeSlot h24 f2 24 23 (by decide) (by decide))[i]?)
    (hF3 : ∀ i < 4, code[base + (pc0 + 8) + i]? = (storeSlot h24 f3 30 30 (by decide) (by decide))[i]?)
    (hF4 : ∀ i < 4, code[base + (pc0 + 12) + i]? = (storeSlot h24 f4 30 31 (by decide) (by decide))[i]?)
    (hFG : code[base + (pc0 + 16)]? = some (.goto bodyBase))
    (hBodyBound : bodyBase < code.size) :
    ∃ t, Steps code input 17 st t ∧ t.pc = bodyBase ∧ t.data.size = 64 ∧
      t.data[46]? = some w1 ∧ t.data[47]? = some w2 ∧
      t.data[60]? = some w3 ∧ t.data[61]? = some w4 ∧
      t.data[44]? = st.data[44]? ∧ t.data[45]? = st.data[45]? ∧
      t.data[48]? = st.data[48]? ∧ t.data[51]? = st.data[51]? ∧
      t.data[56]? = st.data[56]? ∧ t.data[57]? = st.data[57]? ∧
      t.data[58]? = st.data[58]? ∧ t.data[59]? = st.data[59]? ∧
      (∀ j < 44, t.data[j]? = st.data[j]?) := by
  have hLenEq := preludeList_length h24 base bodyBase retTruePC
  have hCodeBound : base + 97 ≤ code.size := by
    have h1 := hPre.1; rw [List.size_toArray, hLenEq, preludeLen] at h1; exact h1
  have hLtCode : ∀ i, i < 97 → base + i < code.size := fun i hi => by omega
  have hpcBound : pc0 + 17 ≤ 97 := by rcases hpcOr with rfl | rfl <;> decide
  obtain ⟨t1, ht1, pt1, szt1, d1_46, d1_k, r1_k⟩ := run_storeSlot input h24 h64 f1 hf1 24 22 (by decide) (by decide)
    (fun i hi => by rw [hstp]; exact hF1 i hi)
    (by rw [hstp]; exact hLtCode (pc0 + 4) (by omega)) hsz
  rw [show (24 : Nat) + 22 = 46 by decide] at d1_46 d1_k
  rw [hw1] at d1_46
  obtain ⟨t2, ht2, pt2, szt2, d2_47, d2_k, r2_k⟩ := run_storeSlot input h24 h64 f2 hf2 24 23 (by decide) (by decide)
    (fun i hi => by rw [pt1, hstp, Nat.add_assoc base pc0 4]; exact hF2 i hi)
    (by rw [pt1, hstp]; exact hLtCode (pc0 + 8) (by omega)) szt1
  rw [show (24 : Nat) + 23 = 47 by decide] at d2_47 d2_k
  rw [r1_k f2 hf2, hw2] at d2_47
  obtain ⟨t3, ht3, pt3, szt3, d3_60, d3_k, r3_k⟩ := run_storeSlot input h24 h64 f3 hf3 30 30 (by decide) (by decide)
    (fun i hi => by rw [pt2, pt1, hstp, show base + pc0 + 4 + 4 = base + (pc0 + 8) by omega]; exact hF3 i hi)
    (by rw [pt2, pt1, hstp]; exact hLtCode (pc0 + 12) (by omega)) szt2
  rw [show (30 : Nat) + 30 = 60 by decide] at d3_60 d3_k
  rw [r2_k f3 hf3, r1_k f3 hf3, hw3] at d3_60
  obtain ⟨t4, ht4, pt4, szt4, d4_61, d4_k, r4_k⟩ := run_storeSlot input h24 h64 f4 hf4 30 31 (by decide) (by decide)
    (fun i hi => by rw [pt3, pt2, pt1, hstp, show base + pc0 + 4 + 4 + 4 = base + (pc0 + 12) by omega]; exact hF4 i hi)
    (by rw [pt3, pt2, pt1, hstp]; exact hLtCode (pc0 + 16) (by omega)) szt3
  rw [show (30 : Nat) + 31 = 61 by decide] at d4_61 d4_k
  rw [r3_k f4 hf4, r2_k f4 hf4, r1_k f4 hf4, hw4] at d4_61
  have hpc4Eq : t4.pc = base + (pc0 + 16) := by omega
  obtain ⟨t5, ht5, pt5, d5, _⟩ := step16_goto code input (by rw [hpc4Eq]; exact hFG) hBodyBound
  have hKeep : ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 60 → j ≠ 61 → t5.data[j]? = st.data[j]? := by
    intro j h46 h47 h60 h61
    rw [d5, d4_k j h61, d3_k j h60, d2_k j h47, d1_k j h46]
  refine ⟨t5, steps_append (steps_append (steps_append (steps_append ht1 ht2) ht3) ht4) (Steps.cons ht5 (Steps.zero _)),
    pt5, by rw [d5]; exact szt4,
    by rw [d5, d4_k 46 (by decide), d3_k 46 (by decide), d2_k 46 (by decide)]; exact d1_46,
    by rw [d5, d4_k 47 (by decide), d3_k 47 (by decide)]; exact d2_47,
    by rw [d5, d4_k 60 (by decide)]; exact d3_60,
    by rw [d5]; exact d4_61,
    hKeep 44 (by decide) (by decide) (by decide) (by decide),
    hKeep 45 (by decide) (by decide) (by decide) (by decide),
    hKeep 48 (by decide) (by decide) (by decide) (by decide),
    hKeep 51 (by decide) (by decide) (by decide) (by decide),
    hKeep 56 (by decide) (by decide) (by decide) (by decide),
    hKeep 57 (by decide) (by decide) (by decide) (by decide),
    hKeep 58 (by decide) (by decide) (by decide) (by decide),
    hKeep 59 (by decide) (by decide) (by decide) (by decide),
    fun j hj => hKeep j (by omega) (by omega) (by omega) (by omega)⟩

/-! ### Prelude & Postlude Execution -/

theorem run_prelude {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base)
    {s : State (layout16 bits inputCap 64 hi h64)}
    {d dirBase : Nat} {uSlotW vSlotW ySlotW aW bW countW packedVW : Word bits}
    (hpc : s.pc = base) (hsz : s.data.size = 64)
    (hd : (readReg s r0).val = d) (hd2 : d + d < 2 ^ bits)
    (hu : readReg s r1 = uSlotW) (hv : readReg s r2 = vSlotW) (hy : readReg s r3 = ySlotW)
    (hdir : (readReg s r4).val = dirBase) (hdirFit : dirBase + 2 * d + 1 < inputCap)
    (hCount : input.words[dirBase + 2 * d]? = some countW)
    (hPackedV : input.words[dirBase + 2 * d + 1]? = some packedVW)
    (haW : s.data[scA]? = some aW) (hbW : s.data[scB]? = some bW)
    (hRetTrueBound : base + preludeLen + symStride * symLookupLen + 46 < code.size)
    (hZeroOr : countW.val = 0 ∨
      ∃ ranksW labelsW recordsW dropKeysW extraW : Word bits,
        ∃ boardBase : Nat,
        countW.val + 15 < 2 ^ bits ∧
        input.words[countW.val + 2]? = some ranksW ∧
        input.words[countW.val + 4]? = some labelsW ∧
        input.words[countW.val + 6]? = some recordsW ∧
        input.words[countW.val + 14]? = some dropKeysW ∧
        input.words[countW.val + 15]? = some extraW ∧
        dropKeysW.val + extraW.val = boardBase + 24 ∧
        boardBase + 24 ≤ 2 ^ bits) :
    let bodyBase := base + preludeLen
    let postBase := bodyBase + symStride * symLookupLen
    let retTruePC := postBase + 46
    (countW.val = 0 →
      ∃ t, Steps code input 8 s t ∧ t.pc = retTruePC ∧ t.data = s.data) ∧
    (0 < countW.val →
      ∀ ranksW labelsW recordsW dropKeysW extraW : Word bits, ∀ boardBase : Nat,
        input.words[countW.val + 2]? = some ranksW →
        input.words[countW.val + 4]? = some labelsW →
        input.words[countW.val + 6]? = some recordsW →
        input.words[countW.val + 14]? = some dropKeysW →
        input.words[countW.val + 15]? = some extraW →
        dropKeysW.val + extraW.val = boardBase + 24 →
        boardBase + 24 ≤ 2 ^ bits →
        ∃ t, Steps code input 80 s t ∧ t.pc = bodyBase ∧ t.data.size = 64 ∧
          t.data[44]? = some ranksW ∧ t.data[45]? = some labelsW ∧
          t.data[48]? = some recordsW ∧ t.data[51]? = some ySlotW ∧
          (t.data[56]?).map Fin.val = some boardBase ∧
          (t.data[57]?).map Fin.val = some dropKeysW.val ∧
          t.data[58]? = some countW ∧ t.data[59]? = some packedVW ∧
          (if uSlotW.val < vSlotW.val then
            t.data[46]? = some uSlotW ∧ t.data[47]? = some vSlotW ∧
            t.data[60]? = some aW ∧ t.data[61]? = some bW
           else
            t.data[46]? = some vSlotW ∧ t.data[47]? = some uSlotW ∧
            t.data[60]? = some bW ∧ t.data[61]? = some aW) ∧
          (∀ j < 44, t.data[j]? = s.data[j]?)) := by
  intro bodyBase postBase retTruePC
  have hPre := codeAt_uniform_prelude h24 hCode
  have hLenEq := preludeList_length h24 base bodyBase retTruePC
  have hCodeBound : base + 97 ≤ code.size := by
    have h1 := hPre.1; rw [List.size_toArray, hLenEq, preludeLen] at h1; exact h1
  have hLtCode : ∀ i, i < 97 → base + i < code.size := fun i hi => by omega
  have hp1 := run_prelude_p1 h24 input hPre hpc hsz hd hd2 hu hv hy hdir hdirFit hCount hPackedV hRetTrueBound
  refine ⟨hp1.1, ?_⟩
  intro hcPos ranksW labelsW recordsW dropKeysW extraW boardBase hRks hLbls hRecs hDrp hExt hSum hb24
  have hCountFits : countW.val + 15 < 2 ^ bits := by
    rcases hZeroOr with h0 | ⟨_, _, _, _, _, _, hCF, _⟩
    · omega
    · exact hCF
  obtain ⟨s29, hs29, hpc29, hsz29, h29_1, h29_2, h29_3, h29_7, h29_9, h29_57, h29_58, h29_59, h29_low⟩ :=
    hp1.2 hcPos dropKeysW extraW boardBase hCountFits hDrp hExt hSum hb24
  have ha29 : s29.data[scA]? = some aW := by rw [h29_low scA (by decide)]; exact haW
  have hb29 : s29.data[scB]? = some bW := by rw [h29_low scB (by decide)]; exact hbW
  obtain ⟨s62, hs62, hpc62, hsz62, h62_1, h62_2, h62_9, h62_10,
      h62_44, h62_45, h62_48, h62_51, h62_56, h62_57, h62_58, h62_59, h62_low⟩ :=
    run_prelude_p2 h24 input hPre hpc29 hsz29 h29_1 h29_2 h29_3 h29_7 h29_9
      hCountFits hRks hLbls hRecs ha29 hb29
  have h57eq : s62.data[57]? = s29.data[57]? := h62_57
  have h58eq : s62.data[58]? = some countW := by rw [h62_58, h29_58]
  have h59eq : s62.data[59]? = some packedVW := by rw [h62_59, h29_59]
  have hPre62 : Steps code input 62 s s62 := steps_append hs29 hs62
  have hF62 : code[s62.pc]? = some (.branchLt r1 r2 (base + 63) (base + 80)) := by
    rw [hpc62]; exact codeAt_instr_of hPre hLenEq 62 (by decide) rfl
  have hBodyBound : bodyBase < code.size := by dsimp only [bodyBase, postBase] at hRetTrueBound ⊢; omega
  by_cases hUV : uSlotW.val < vSlotW.val
  · obtain ⟨s63, hs63, hpc63, hd63, hs63r⟩ := step16_branchLt_true code input hF62
      (by rw [h62_1, h62_2]; exact hUV) (hLtCode 63 (by decide))
    obtain ⟨t, ht, hpt, hszt, ht46, ht47, ht60, ht61, ht44, ht45, ht48, ht51, ht56, ht57, ht58, ht59, htlow⟩ :=
      run_prelude_tail h24 input hPre 63 (Or.inl rfl) r1 r2 r9 r10 uSlotW vSlotW aW bW
        hpc63 (by rw [hd63]; exact hsz62)
        (by rw [hs63r, h62_1]) (by rw [hs63r, h62_2]) (by rw [hs63r, h62_9]) (by rw [hs63r, h62_10])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (codeAt_storeSlot_of hPre hLenEq 63 (by decide) h24 r1 24 22 (by decide) (by decide) rfl rfl rfl rfl)
        (codeAt_storeSlot_of hPre hLenEq 67 (by decide) h24 r2 24 23 (by decide) (by decide) rfl rfl rfl rfl)
        (codeAt_storeSlot_of hPre hLenEq 71 (by decide) h24 r9 30 30 (by decide) (by decide) rfl rfl rfl rfl)
        (codeAt_storeSlot_of hPre hLenEq 75 (by decide) h24 r10 30 31 (by decide) (by decide) rfl rfl rfl rfl)
        (codeAt_instr_of hPre hLenEq 79 (by decide) rfl) hBodyBound
    refine ⟨t, steps_append (steps_append hPre62 (Steps.cons hs63 (Steps.zero _))) ht, hpt, hszt,
      by rw [ht44, hd63, h62_44], by rw [ht45, hd63, h62_45],
      by rw [ht48, hd63, h62_48], by rw [ht51, hd63, h62_51],
      by rw [ht56, hd63, h62_56], by rw [ht57, hd63, h57eq, h29_57],
      by rw [ht58, hd63, h58eq], by rw [ht59, hd63, h59eq], ?_,
      fun j hj => by rw [htlow j hj, hd63, h62_low j hj, h29_low j (by omega)]⟩
    simpa [hUV] using And.intro ht46 (And.intro ht47 (And.intro ht60 ht61))
  · obtain ⟨s80, hs80, hpc80, hd80, hs80r⟩ := step16_branchLt_false code input hF62
      (by rw [h62_1, h62_2]; exact hUV) (hLtCode 80 (by decide))
    obtain ⟨t, ht, hpt, hszt, ht46, ht47, ht60, ht61, ht44, ht45, ht48, ht51, ht56, ht57, ht58, ht59, htlow⟩ :=
      run_prelude_tail h24 input hPre 80 (Or.inr rfl) r2 r1 r10 r9 vSlotW uSlotW bW aW
        hpc80 (by rw [hd80]; exact hsz62)
        (by rw [hs80r, h62_2]) (by rw [hs80r, h62_1]) (by rw [hs80r, h62_10]) (by rw [hs80r, h62_9])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (codeAt_storeSlot_of hPre hLenEq 80 (by decide) h24 r2 24 22 (by decide) (by decide) rfl rfl rfl rfl)
        (codeAt_storeSlot_of hPre hLenEq 84 (by decide) h24 r1 24 23 (by decide) (by decide) rfl rfl rfl rfl)
        (codeAt_storeSlot_of hPre hLenEq 88 (by decide) h24 r10 30 30 (by decide) (by decide) rfl rfl rfl rfl)
        (codeAt_storeSlot_of hPre hLenEq 92 (by decide) h24 r9 30 31 (by decide) (by decide) rfl rfl rfl rfl)
        (codeAt_instr_of hPre hLenEq 96 (by decide) rfl) hBodyBound
    refine ⟨t, steps_append (steps_append hPre62 (Steps.cons hs80 (Steps.zero _))) ht, hpt, hszt,
      by rw [ht44, hd80, h62_44], by rw [ht45, hd80, h62_45],
      by rw [ht48, hd80, h62_48], by rw [ht51, hd80, h62_51],
      by rw [ht56, hd80, h62_56], by rw [ht57, hd80, h57eq, h29_57],
      by rw [ht58, hd80, h58eq], by rw [ht59, hd80, h59eq], ?_,
      fun j hj => by rw [htlow j hj, hd80, h62_low j hj, h29_low j (by omega)]⟩
    simpa [hUV] using And.intro ht46 (And.intro ht47 (And.intro ht60 ht61))

set_option maxHeartbeats 250000 in
theorem run_postlude_true {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base)
    (hRetBound : retPC < code.size)
    {s : State (layout16 bits inputCap 64 hi h64)}
    (hpc : s.pc = base + preludeLen + symStride * symLookupLen + 46) :
    ∃ t, Steps code input 2 s t ∧ t.pc = retPC ∧ (readReg t r0).val = 1 ∧ t.data = s.data := by
  let postBase := base + preludeLen + symStride * symLookupLen
  have hPost := codeAt_uniform_postlude h24 hCode
  have hLenEq := postludeList_length h24 postBase retPC
  have hBound : postBase + 50 ≤ code.size := by
    have h1 := hPost.1; rw [List.size_toArray, hLenEq, postludeLen] at h1; exact h1
  obtain ⟨s1, hs1, hpc1, hd1, hr1_0, _⟩ :=
    step16_imm code input (by rw [hpc]; exact codeAt_instr_of hPost hLenEq 46 (by decide) rfl)
      (by rw [hpc]; dsimp only [postBase] at hBound; omega)
  have hF47 : code[s1.pc]? = some (.goto retPC) := by
    rw [hpc1, hpc]; exact codeAt_instr_of hPost hLenEq 47 (by decide) rfl
  obtain ⟨t, ht, hpcT, hdT, hrT_eq⟩ := step16_goto code input hF47 hRetBound
  refine ⟨t, Steps.cons hs1 (Steps.cons ht (Steps.zero _)), hpcT, ?_, hdT.trans hd1⟩
  rw [hrT_eq r0, hr1_0]; simp [wLit]

set_option maxHeartbeats 250000 in
private theorem run_postlude_load {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    {postBase retPC : Nat}
    (hPost : CodeAt code (postludeList h24 postBase retPC).toArray postBase)
    {s : State (layout16 bits inputCap 64 hi h64)}
    {flagW leftLoW leftHiW rightLoW rightHiW slotAW slotBW eBaseW sBaseW : Word bits}
    (hpc : s.pc = postBase)
    (hFlag : s.data[44]? = some flagW)
    (hL0 : s.data[40]? = some leftLoW) (hL1 : s.data[41]? = some leftHiW)
    (hR0 : s.data[42]? = some rightLoW) (hR1 : s.data[43]? = some rightHiW)
    (hSA : s.data[60]? = some slotAW) (hSB : s.data[61]? = some slotBW)
    (hEBase : input.words[hdrEntryBase]? = some eBaseW)
    (hSBase : input.words[hdrStopBase]? = some sBaseW) :
    (flagW.val = 0 →
      ∃ s46, Steps code input 6 s s46 ∧ s46.pc = postBase + 46 ∧ s46.data = s.data) ∧
    (flagW.val ≠ 0 →
      ∃ s34, Steps code input 34 s s34 ∧ s34.pc = postBase + 34 ∧ s34.data = s.data ∧
        readReg s34 r0 = leftLoW ∧ readReg s34 r1 = leftHiW ∧
        readReg s34 r2 = rightLoW ∧ readReg s34 r3 = rightHiW ∧
        readReg s34 r4 = slotAW ∧ readReg s34 r5 = slotBW ∧
        readReg s34 r10 = eBaseW ∧ readReg s34 r11 = sBaseW) := by
  have hLenEq := postludeList_length h24 postBase retPC
  have hBound : postBase + 50 ≤ code.size := by
    have h1 := hPost.1; rw [List.size_toArray, hLenEq, postludeLen] at h1; exact h1
  have hLtCode : ∀ i, i < 50 → postBase + i < code.size := fun i hi => by omega
  obtain ⟨s4, hs4, hpc4, hd4, hr4_0, _⟩ :=
    run_loadSlot input h24 h64 r0 24 20 (by decide) (by decide)
      (by rw [hpc]; exact codeAt_loadSlot_of hPost hLenEq 0 (by decide) h24 r0 24 20 (by decide) (by decide) rfl rfl rfl rfl)
      (by rw [hpc]; exact hLtCode 4 (by decide)) (by rw [show (24 : Nat) + 20 = 44 by decide]; exact hFlag)
  obtain ⟨s5, hs5, hpc5, hd5, hr5_1, hr5_k⟩ :=
    step16_imm code input (by rw [hpc4, hpc]; exact codeAt_instr_of hPost hLenEq 4 (by decide) rfl)
      (by rw [hpc4, hpc]; exact hLtCode 5 (by decide))
  have h5_0 : readReg s5 r0 = flagW := by rw [hr5_k r0 (by decide), hr4_0]
  have hpc5Eq : s5.pc = postBase + 5 := by omega
  have hF5 : code[s5.pc]? = some (.branchLt r0 r1 (postBase + 46) (postBase + 6)) := by
    rw [hpc5Eq]; exact codeAt_instr_of hPost hLenEq 5 (by decide) rfl
  constructor
  · intro hFlag0
    obtain ⟨s46, hs46, hpc46, hd46, _⟩ := step16_branchLt_true code input hF5
      (by rw [h5_0, hr5_1, hFlag0]; simp [wLit]) (hLtCode 46 (by decide))
    exact ⟨s46, steps_append hs4 (Steps.cons hs5 (Steps.cons hs46 (Steps.zero _))),
      hpc46, hd46.trans (hd5.trans hd4)⟩
  · intro hFlag0
    obtain ⟨s6, hs6, hpc6Eq, hd6, _⟩ := step16_branchLt_false code input hF5
      (by rw [h5_0, hr5_1]; simp only [wLit, Fin.val_mk]; exact Nat.not_lt.mpr (Nat.pos_of_ne_zero hFlag0)) (hLtCode 6 (by decide))
    have hd6Eq : s6.data = s.data := hd6.trans (hd5.trans hd4)
    obtain ⟨s10, hs10, hpc10, hd10, hr10_0, _⟩ :=
      run_loadSlot input h24 h64 r0 24 16 (by decide) (by decide)
        (by rw [hpc6Eq]; exact codeAt_loadSlot_of hPost hLenEq 6 (by decide) h24 r0 24 16 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc6Eq]; exact hLtCode 10 (by decide)) (by rw [hd6Eq, show (24 : Nat) + 16 = 40 by decide]; exact hL0)
    obtain ⟨s14, hs14, hpc14, hd14, hr14_1, hr14_k⟩ :=
      run_loadSlot input h24 h64 r1 24 17 (by decide) (by decide)
        (by rw [hpc10, hpc6Eq]; exact codeAt_loadSlot_of hPost hLenEq 10 (by decide) h24 r1 24 17 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc10, hpc6Eq]; exact hLtCode 14 (by decide)) (by rw [hd10, hd6Eq, show (24 : Nat) + 17 = 41 by decide]; exact hL1)
    obtain ⟨s18, hs18, hpc18, hd18, hr18_2, hr18_k⟩ :=
      run_loadSlot input h24 h64 r2 24 18 (by decide) (by decide)
        (by rw [hpc14, hpc10, hpc6Eq]; exact codeAt_loadSlot_of hPost hLenEq 14 (by decide) h24 r2 24 18 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc14, hpc10, hpc6Eq]; exact hLtCode 18 (by decide)) (by rw [hd14, hd10, hd6Eq, show (24 : Nat) + 18 = 42 by decide]; exact hR0)
    obtain ⟨s22, hs22, hpc22, hd22, hr22_3, hr22_k⟩ :=
      run_loadSlot input h24 h64 r3 24 19 (by decide) (by decide)
        (by rw [hpc18, hpc14, hpc10, hpc6Eq]; exact codeAt_loadSlot_of hPost hLenEq 18 (by decide) h24 r3 24 19 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc18, hpc14, hpc10, hpc6Eq]; exact hLtCode 22 (by decide)) (by rw [hd18, hd14, hd10, hd6Eq, show (24 : Nat) + 19 = 43 by decide]; exact hR1)
    have hd22Eq : s22.data = s.data := hd22.trans (hd18.trans (hd14.trans (hd10.trans hd6Eq)))
    have hpc22Eq : s22.pc = postBase + 22 := by omega
    obtain ⟨s23, hs23, hpc23, hd23, hr23_10, hr23_k⟩ :=
      step16_imm code input (by rw [hpc22Eq]; exact codeAt_instr_of hPost hLenEq 22 (by decide) rfl) (by rw [hpc22Eq]; exact hLtCode 23 (by decide))
    obtain ⟨s24, hs24, hpc24, hd24, hr24_10, hr24_k⟩ :=
      step16_loadInput code input (by rw [hpc23, hpc22Eq]; exact codeAt_instr_of hPost hLenEq 23 (by decide) rfl)
        (by rw [hpc23, hpc22Eq]; exact hLtCode 24 (by decide)) (by rw [hr23_10]; simp only [wLit, Fin.val_mk]; exact hEBase)
    obtain ⟨s25, hs25, hpc25, hd25, hr25_11, hr25_k⟩ :=
      step16_imm code input (by rw [hpc24, hpc23, hpc22Eq]; exact codeAt_instr_of hPost hLenEq 24 (by decide) rfl) (by rw [hpc24, hpc23, hpc22Eq]; exact hLtCode 25 (by decide))
    obtain ⟨s26, hs26, hpc26, hd26, hr26_11, hr26_k⟩ :=
      step16_loadInput code input (by rw [hpc25, hpc24, hpc23, hpc22Eq]; exact codeAt_instr_of hPost hLenEq 25 (by decide) rfl)
        (by rw [hpc25, hpc24, hpc23, hpc22Eq]; exact hLtCode 26 (by decide)) (by rw [hr25_11]; simp only [wLit, Fin.val_mk]; exact hSBase)
    have hd26Eq : s26.data = s.data := hd26.trans (hd25.trans (hd24.trans (hd23.trans hd22Eq)))
    have hpc26Eq : s26.pc = postBase + 26 := by omega
    obtain ⟨s30, hs30, hpc30, hd30, hr30_4, hr30_k⟩ :=
      run_loadSlot input h24 h64 r4 30 30 (by decide) (by decide)
        (by rw [hpc26Eq]; exact codeAt_loadSlot_of hPost hLenEq 26 (by decide) h24 r4 30 30 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc26Eq]; exact hLtCode 30 (by decide)) (by rw [hd26Eq, show (30 : Nat) + 30 = 60 by decide]; exact hSA)
    obtain ⟨s34, hs34, hpc34, hd34, hr34_5, hr34_k⟩ :=
      run_loadSlot input h24 h64 r5 30 31 (by decide) (by decide)
        (by rw [hpc30, hpc26Eq]; exact codeAt_loadSlot_of hPost hLenEq 30 (by decide) h24 r5 30 31 (by decide) (by decide) rfl rfl rfl rfl)
        (by rw [hpc30, hpc26Eq]; exact hLtCode 34 (by decide)) (by rw [hd30, hd26Eq, show (30 : Nat) + 31 = 61 by decide]; exact hSB)
    have hr34_keep22 : ∀ r : Fin 16, r.val < 4 → readReg s34 r = readReg s22 r := by
      intro r hr
      have hr26 : readReg s26 r = readReg s22 r := by
        rw [hr26_k r (by intro h; subst h; exact absurd hr (by decide)),
          hr25_k r (by intro h; subst h; exact absurd hr (by decide)),
          hr24_k r (by intro h; subst h; exact absurd hr (by decide)),
          hr23_k r (by intro h; subst h; exact absurd hr (by decide))]
      rw [hr34_k r (by intro h; subst h; exact absurd hr (by decide)) (by omega),
        hr30_k r (by intro h; subst h; exact absurd hr (by decide)) (by omega), hr26]
    have ha := steps_append (steps_append hs4 (Steps.cons hs5 (Steps.cons hs6 (Steps.zero _)))) hs10
    have hb := steps_append (steps_append ha hs14) hs18
    have hc := steps_append (steps_append hb hs22)
      (Steps.cons hs23 (Steps.cons hs24 (Steps.cons hs25 (Steps.cons hs26 (Steps.zero _)))))
    refine ⟨s34, steps_append (steps_append hc hs30) hs34, by omega, hd34.trans (hd30.trans hd26Eq),
      by rw [hr34_keep22 r0 (by decide), hr22_k r0 (by decide) (by decide), hr18_k r0 (by decide) (by decide), hr14_k r0 (by decide) (by decide), hr10_0],
      by rw [hr34_keep22 r1 (by decide), hr22_k r1 (by decide) (by decide), hr18_k r1 (by decide) (by decide), hr14_1],
      by rw [hr34_keep22 r2 (by decide), hr22_k r2 (by decide) (by decide), hr18_2],
      by rw [hr34_keep22 r3 (by decide), hr22_3],
      by rw [hr34_k r4 (by decide) (by decide), hr30_4], hr34_5,
      by rw [hr34_k r10 (by decide) (by decide), hr30_k r10 (by decide) (by decide), hr26_k r10 (by decide), hr25_k r10 (by decide), hr24_10],
      by rw [hr34_k r11 (by decide) (by decide), hr30_k r11 (by decide) (by decide), hr26_11]⟩

set_option maxHeartbeats 250000 in
theorem run_postlude {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base)
    (hRetBound : retPC < code.size)
    {s : State (layout16 bits inputCap 64 hi h64)}
    {flagW leftLoW leftHiW rightLoW rightHiW slotAW slotBW eBaseW sBaseW eAW sAW eBW sBW : Word bits}
    (hpc : s.pc = base + preludeLen + symStride * symLookupLen)
    (hFlag : s.data[44]? = some flagW)
    (hL0 : s.data[40]? = some leftLoW) (hL1 : s.data[41]? = some leftHiW)
    (hR0 : s.data[42]? = some rightLoW) (hR1 : s.data[43]? = some rightHiW)
    (hSA : s.data[60]? = some slotAW) (hSB : s.data[61]? = some slotBW)
    (hEBase : input.words[hdrEntryBase]? = some eBaseW)
    (hSBase : input.words[hdrStopBase]? = some sBaseW)
    (hEA : input.words[eBaseW.val + slotAW.val]? = some eAW)
    (hSAv : input.words[sBaseW.val + slotAW.val]? = some sAW)
    (hEB : input.words[eBaseW.val + slotBW.val]? = some eBW)
    (hSBv : input.words[sBaseW.val + slotBW.val]? = some sBW)
    (hFitEA : eBaseW.val + slotAW.val < 2 ^ bits) (hFitSA : sBaseW.val + slotAW.val < 2 ^ bits)
    (hFitEB : eBaseW.val + slotBW.val < 2 ^ bits) (hFitSB : sBaseW.val + slotBW.val < 2 ^ bits) :
    ∃ k t, k ≤ 50 ∧ Steps code input k s t ∧ t.pc = retPC ∧ t.data = s.data ∧
      ((readReg t r0).val ≠ 0 ↔
        (flagW.val = 0 ∨ leftLoW.val < eAW.val ∨ sAW.val ≤ leftHiW.val ∨
         rightLoW.val < eBW.val ∨ sBW.val ≤ rightHiW.val)) := by
  let postBase := base + preludeLen + symStride * symLookupLen
  have hPost := codeAt_uniform_postlude h24 hCode
  have hLenEq := postludeList_length h24 postBase retPC
  have hBound : postBase + 50 ≤ code.size := by
    have h1 := hPost.1; rw [List.size_toArray, hLenEq, postludeLen] at h1; exact h1
  have hLtCode : ∀ i, i < 50 → postBase + i < code.size := fun i hi => by omega
  have hLoad := run_postlude_load h24 input hPost hpc hFlag hL0 hL1 hR0 hR1 hSA hSB hEBase hSBase
  by_cases hFlag0 : flagW.val = 0
  · obtain ⟨s46, hs46, hpc46, hd46⟩ := hLoad.1 hFlag0
    obtain ⟨t, ht, hpt, hrt0, hdt⟩ := run_postlude_true h24 input hCode hRetBound hpc46
    exact ⟨8, t, by decide, steps_append hs46 ht, hpt, hdt.trans hd46,
      iff_of_true (by rw [hrt0]; decide) (Or.inl hFlag0)⟩
  · obtain ⟨s34, hs34, hpc34, hd34Eq, h34_0, h34_1, h34_2, h34_3, h34_4, hr34_5, h34_10, h34_11⟩ :=
      hLoad.2 hFlag0
    have hReadES : ∀ (pc0 : Nat) (hpcLt : pc0 + 4 < 50)
        (st : State (layout16 bits inputCap 64 hi h64)) (slotReg : Fin 16) (slotW eW sW : Word bits),
        slotReg ≠ r6 → slotReg ≠ r7 →
        st.pc = postBase + pc0 → readReg st r10 = eBaseW → readReg st r11 = sBaseW →
        readReg st slotReg = slotW →
        code[postBase + pc0]? = some (.add r6 r10 slotReg) →
        code[postBase + (pc0 + 1)]? = some (.loadInput r6 r6) →
        code[postBase + (pc0 + 2)]? = some (.add r7 r11 slotReg) →
        code[postBase + (pc0 + 3)]? = some (.loadInput r7 r7) →
        eBaseW.val + slotW.val < 2 ^ bits → sBaseW.val + slotW.val < 2 ^ bits →
        input.words[eBaseW.val + slotW.val]? = some eW → input.words[sBaseW.val + slotW.val]? = some sW →
        ∃ st', Steps code input 4 st st' ∧ st'.pc = postBase + (pc0 + 4) ∧ st'.data = st.data ∧
          readReg st' r6 = eW ∧ readReg st' r7 = sW ∧
          ∀ r : Fin 16, r ≠ r6 → r ≠ r7 → readReg st' r = readReg st r := by
      intro pc0 hpcLt st sr sw eW sW hNe6 hNe7 hstp h10 h11 hsr hF0 hF1 hF2 hF3 hFE hFS hIE hIS
      obtain ⟨t1, ht1, pt1, dt1, rt1_6, kt1⟩ := step16_add code input
        (by rw [hstp]; exact hF0) (by rw [hstp]; exact hLtCode (pc0 + 1) (by omega))
      have h6_1 : (readReg t1 r6).val = eBaseW.val + sw.val := by rw [rt1_6, h10, hsr, add_no_wrap _ _ hFE]
      obtain ⟨t2, ht2, pt2, dt2, rt2_6, kt2⟩ := step16_loadInput code input
        (by rw [pt1, hstp, Nat.add_assoc]; exact hF1) (by rw [pt1, hstp]; exact hLtCode (pc0 + 2) (by omega)) (by rw [h6_1]; exact hIE)
      obtain ⟨t3, ht3, pt3, dt3, rt3_7, kt3⟩ := step16_add code input
        (by rw [pt2, pt1, hstp, Nat.add_assoc]; exact hF2) (by rw [pt2, pt1, hstp]; exact hLtCode (pc0 + 3) (by omega))
      have h7_3 : (readReg t3 r7).val = sBaseW.val + sw.val := by
        rw [rt3_7, kt2 r11 (by decide), kt1 r11 (by decide), h11, kt2 sr hNe6, kt1 sr hNe6, hsr, add_no_wrap _ _ hFS]
      obtain ⟨t4, ht4, pt4, dt4, rt4_7, kt4⟩ := step16_loadInput code input
        (by rw [pt3, pt2, pt1, hstp, Nat.add_assoc]; exact hF3) (by rw [pt3, pt2, pt1, hstp]; exact hLtCode (pc0 + 4) (by omega)) (by rw [h7_3]; exact hIS)
      refine ⟨t4, Steps.cons ht1 (Steps.cons ht2 (Steps.cons ht3 (Steps.cons ht4 (Steps.zero _)))),
        by omega, dt4.trans (dt3.trans (dt2.trans dt1)), by rw [kt4 r6 (by decide), kt3 r6 (by decide), rt2_6], rt4_7,
        fun r hr6 hr7 => by rw [kt4 r hr7, kt3 r hr7, kt2 r hr6, kt1 r hr6]⟩
    -- 34..37: r6 := eAW, r7 := sAW
    obtain ⟨s38, hs38, hpc38, hd38, hr38_6, hr38_7, hr38_k⟩ :=
      hReadES 34 (by decide) s34 r4 slotAW eAW sAW (by decide) (by decide) hpc34 h34_10 h34_11 h34_4
        (codeAt_instr_of hPost hLenEq 34 (by decide) rfl) (codeAt_instr_of hPost hLenEq 35 (by decide) rfl)
        (codeAt_instr_of hPost hLenEq 36 (by decide) rfl) (codeAt_instr_of hPost hLenEq 37 (by decide) rfl)
        hFitEA hFitSA hEA hSAv
    have hd38Eq : s38.data = s.data := hd38.trans hd34Eq
    have h38_0 : readReg s38 r0 = leftLoW := by rw [hr38_k r0 (by decide) (by decide), h34_0]
    have h38_1 : readReg s38 r1 = leftHiW := by rw [hr38_k r1 (by decide) (by decide), h34_1]
    have h38_2 : readReg s38 r2 = rightLoW := by rw [hr38_k r2 (by decide) (by decide), h34_2]
    have h38_3 : readReg s38 r3 = rightHiW := by rw [hr38_k r3 (by decide) (by decide), h34_3]
    have h38_5 : readReg s38 r5 = slotBW := by rw [hr38_k r5 (by decide) (by decide), hr34_5]
    have h38_10 : readReg s38 r10 = eBaseW := by rw [hr38_k r10 (by decide) (by decide), h34_10]
    have h38_11 : readReg s38 r11 = sBaseW := by rw [hr38_k r11 (by decide) (by decide), h34_11]
    have hF38 : code[s38.pc]? = some (.branchLt r0 r6 (postBase + 46) (postBase + 39)) := by
      rw [hpc38]; exact codeAt_instr_of hPost hLenEq 38 (by decide) rfl
    by_cases hLeftLo : leftLoW.val < eAW.val
    · obtain ⟨s46, hs46, hpc46, hd46, _⟩ := step16_branchLt_true code input hF38
        (by rw [h38_0, hr38_6]; exact hLeftLo) (hLtCode 46 (by decide))
      obtain ⟨t, ht, hpt, hrt0, hdt⟩ := run_postlude_true h24 input hCode hRetBound hpc46
      exact ⟨41, t, by decide, steps_append (steps_append (steps_append hs34 hs38) (Steps.cons hs46 (Steps.zero _))) ht,
        hpt, hdt.trans (hd46.trans hd38Eq), iff_of_true (by rw [hrt0]; decide) (Or.inr (Or.inl hLeftLo))⟩
    · obtain ⟨s39, hs39, hpc39Eq, hd39, hs39r⟩ := step16_branchLt_false code input hF38
        (by rw [h38_0, hr38_6]; exact hLeftLo) (hLtCode 39 (by decide))
      have hF39 : code[s39.pc]? = some (.branchLt r1 r7 (postBase + 40) (postBase + 46)) := by
        rw [hpc39Eq]; exact codeAt_instr_of hPost hLenEq 39 (by decide) rfl
      by_cases hLeftHi : leftHiW.val < sAW.val
      · obtain ⟨s40, hs40, hpc40, hd40, hs40r⟩ := step16_branchLt_true code input hF39
          (by rw [hs39r, hs39r, h38_1, hr38_7]; exact hLeftHi) (hLtCode 40 (by decide))
        -- 40..43: r6 := eBW, r7 := sBW
        obtain ⟨s44, hs44, hpc44, hd44, hr44_6, hr44_7, hr44_k⟩ :=
          hReadES 40 (by decide) s40 r5 slotBW eBW sBW (by decide) (by decide)
            hpc40 (by rw [hs40r, hs39r, h38_10]) (by rw [hs40r, hs39r, h38_11])
            (by rw [hs40r, hs39r, h38_5])
            (codeAt_instr_of hPost hLenEq 40 (by decide) rfl) (codeAt_instr_of hPost hLenEq 41 (by decide) rfl)
            (codeAt_instr_of hPost hLenEq 42 (by decide) rfl) (codeAt_instr_of hPost hLenEq 43 (by decide) rfl)
            hFitEB hFitSB hEB hSBv
        have hd44Eq : s44.data = s.data := hd44.trans (hd40.trans (hd39.trans hd38Eq))
        have h44_2 : readReg s44 r2 = rightLoW := by rw [hr44_k r2 (by decide) (by decide), hs40r, hs39r, h38_2]
        have h44_3 : readReg s44 r3 = rightHiW := by rw [hr44_k r3 (by decide) (by decide), hs40r, hs39r, h38_3]
        have hPre44 := steps_append (steps_append (steps_append (steps_append hs34 hs38)
          (Steps.cons hs39 (Steps.cons hs40 (Steps.zero _)))) hs44) (Steps.zero _)
        have hF44 : code[s44.pc]? = some (.branchLt r2 r6 (postBase + 46) (postBase + 45)) := by
          rw [hpc44]; exact codeAt_instr_of hPost hLenEq 44 (by decide) rfl
        by_cases hRightLo : rightLoW.val < eBW.val
        · obtain ⟨s46, hs46, hpc46, hd46, _⟩ := step16_branchLt_true code input hF44
            (by rw [h44_2, hr44_6]; exact hRightLo) (hLtCode 46 (by decide))
          obtain ⟨t, ht, hpt, hrt0, hdt⟩ := run_postlude_true h24 input hCode hRetBound hpc46
          exact ⟨47, t, by decide, steps_append (steps_append hPre44 (Steps.cons hs46 (Steps.zero _))) ht,
            hpt, hdt.trans (hd46.trans hd44Eq), iff_of_true (by rw [hrt0]; decide) (Or.inr (Or.inr (Or.inr (Or.inl hRightLo))))⟩
        · obtain ⟨s45, hs45, hpc45Eq, hd45, hs45r⟩ := step16_branchLt_false code input hF44
            (by rw [h44_2, hr44_6]; exact hRightLo) (hLtCode 45 (by decide))
          have hF45 : code[s45.pc]? = some (.branchLt r3 r7 (postBase + 48) (postBase + 46)) := by
            rw [hpc45Eq]; exact codeAt_instr_of hPost hLenEq 45 (by decide) rfl
          by_cases hRightHi : rightHiW.val < sBW.val
          · obtain ⟨s48, hs48, hpc48, hd48, _⟩ := step16_branchLt_true code input hF45
              (by rw [hs45r, hs45r, h44_3, hr44_7]; exact hRightHi) (hLtCode 48 (by decide))
            obtain ⟨s49, hs49, hpc49, hd49, hr49_0, _⟩ :=
              step16_imm code input (by rw [hpc48]; exact codeAt_instr_of hPost hLenEq 48 (by decide) rfl)
                (by rw [hpc48]; exact hLtCode 49 (by decide))
            have hF49 : code[s49.pc]? = some (.goto retPC) := by
              rw [hpc49, hpc48]; exact codeAt_instr_of hPost hLenEq 49 (by decide) rfl
            obtain ⟨t, ht, hpt, hdT, hrT_eq⟩ := step16_goto code input hF49 hRetBound
            refine ⟨48, t, by decide,
              steps_append hPre44 (Steps.cons hs45 (Steps.cons hs48 (Steps.cons hs49 (Steps.cons ht (Steps.zero _))))),
              hpt, hdT.trans (hd49.trans (hd48.trans (hd45.trans hd44Eq))), ?_⟩
            rw [hrT_eq r0, hr49_0]
            simp only [wLit, Fin.val_mk, ne_eq, not_true_eq_false, false_iff, not_or]
            exact ⟨hFlag0, hLeftLo, Nat.not_le.mpr hLeftHi, hRightLo, Nat.not_le.mpr hRightHi⟩
          · obtain ⟨s46, hs46, hpc46, hd46, _⟩ := step16_branchLt_false code input hF45
              (by rw [hs45r, hs45r, h44_3, hr44_7]; exact hRightHi) (hLtCode 46 (by decide))
            obtain ⟨t, ht, hpt, hrt0, hdt⟩ := run_postlude_true h24 input hCode hRetBound hpc46
            exact ⟨48, t, by decide,
              steps_append (steps_append hPre44 (Steps.cons hs45 (Steps.cons hs46 (Steps.zero _)))) ht,
              hpt, hdt.trans (hd46.trans (hd45.trans hd44Eq)),
              iff_of_true (by rw [hrt0]; decide) (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_of_not_lt hRightHi)))))⟩
      · obtain ⟨s46, hs46, hpc46, hd46, _⟩ := step16_branchLt_false code input hF39
          (by rw [hs39r, hs39r, h38_1, hr38_7]; exact hLeftHi) (hLtCode 46 (by decide))
        obtain ⟨t, ht, hpt, hrt0, hdt⟩ := run_postlude_true h24 input hCode hRetBound hpc46
        exact ⟨42, t, by decide,
          steps_append (steps_append (steps_append hs34 hs38) (Steps.cons hs39 (Steps.cons hs46 (Steps.zero _)))) ht,
          hpt, hdt.trans (hd46.trans (hd39.trans hd38Eq)),
          iff_of_true (by rw [hrt0]; decide) (Or.inr (Or.inr (Or.inl (Nat.le_of_not_lt hLeftHi))))⟩

end Simulation

/-! ### 4. Symbolic Body Simulation & `uniformOwnerCode_run_bank` -/

section BodySimulation

open PaperB.StaticLookup.RamOwnerRetention (Span Descriptors payloadWords retainedAddress
  retainedAddress_bounds initialQueryWord initialQueryMemory)
open PaperB.StaticLookup.RamLadder (atCell)

/-- Simulation invariant connecting the logical `outerLayout` state `sLog`
to the fixed `64`-word physical VM state `sPhy`. -/
structure SymVMRel {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} (h64 : 64 ≤ 2 ^ bits)
    (bodyBase boardBase dropKeys packedD packedV : Nat)
    (sLog : State (outerLayout bits logInCap workCap hiLog hw))
    (sPhy : State (layout16 bits phyInCap 64 hiPhy h64)) : Prop where
  pc_eq : sPhy.pc = bodyBase + symStride * sLog.pc
  phy_size : sPhy.data.size = 64
  board_agree : ∀ k < 24, sPhy.data[16 + k]? = sLog.data[boardBase + k]?
  regs_agree : ∀ r : Fin 16, sPhy.data[40 + r.val]? = some (readReg sLog r)
  slot56 : (sPhy.data[56]?).map Fin.val = some boardBase
  slot57 : (sPhy.data[57]?).map Fin.val = some dropKeys
  slot58 : (sPhy.data[58]?).map Fin.val = some packedD
  slot59 : (sPhy.data[59]?).map Fin.val = some packedV

private theorem codeAt_compileSymInstr {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    {bodyBase postPC : Nat} {src : Array (SymInstr bits)}
    (hBody : CodeAt code (symBodyArray h24 bodyBase postPC src) bodyBase)
    {pc : Nat} (hpc : pc < src.size)
    {j : Nat} (hj : j < (compileSymInstrList h24 bodyBase postPC pc src[pc]).length) :
    code[bodyBase + symStride * pc + j]? =
      some (compileSymInstrList h24 bodyBase postPC pc src[pc])[j] := by
  rw [Nat.add_assoc]
  have hFit := compileSymInstrList_length h24 bodyBase postPC pc src[pc]
  have hBound : symStride * pc + j < (symBodyArray h24 bodyBase postPC src).size := by
    rw [symBodyArray_size]
    have h1 : symStride * pc + j < symStride * (pc + 1) := by rw [Nat.mul_succ]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hpc)
  exact (hBody.2 (symStride * pc + j) hBound).trans
    (symBodyArray_at h24 bodyBase postPC src hpc hj hFit)

private theorem fetch_left {α : Type _} (xs ys : List α) (f : Nat → Option α)
    (h : ∀ i < (xs ++ ys).length, f i = (xs ++ ys)[i]?) :
    ∀ i < xs.length, f i = xs[i]? := by
  intro i hi
  have h1 := h i (by simp only [List.length_append]; omega)
  rwa [List.getElem?_append_left hi] at h1

private theorem fetch_right {α : Type _} (xs ys : List α) (f : Nat → Option α)
    (h : ∀ i < (xs ++ ys).length, f i = (xs ++ ys)[i]?) :
    ∀ i < ys.length, f (xs.length + i) = ys[i]? := by
  intro i hi
  have h1 := h (xs.length + i) (by simp only [List.length_append]; omega)
  rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1

private theorem map_val_some_iff {bits : Nat} {w? : Option (Word bits)} {n : Nat} :
    w?.map Fin.val = some n ↔ ∃ w, w? = some w ∧ w.val = n := by
  cases w? with
  | none => simp
  | some w => simp [eq_comm]

private theorem atCell_iff {bits : Nat} {mem : Array (Word bits)} {idx n : Nat} :
    atCell mem idx n ↔ ∃ w, mem[idx]? = some w ∧ w.val = n := by
  cases h : mem[idx]? with
  | none => simp [atCell, h]
  | some w => simp [atCell, h, eq_comm]

private theorem step16_imm_at {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (code : Program (layout16 bits inputCap workCap hi hw))
    (input : Input (layout16 bits inputCap workCap hi hw))
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst : Fin 16} {w : Word bits}
    (hFetch : code[s.pc]? = some (.imm dst w)) (hNext : s.pc + 1 < code.size) :
    ∃ t, step code input s = some (.next t) ∧ t.pc = s.pc + 1 ∧ t.data = s.data ∧
      readReg t dst = w ∧ ∀ r : Fin 16, r ≠ dst → readReg t r = readReg s r :=
  step16_imm code input hFetch hNext

private theorem run_loadRegList_scan {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    (here : Nat)
    (hFetch : ∀ i < 16, code[here + 29 + i]? =
      ([ .branchLt r4 r5 (here + 30) (here + 44),
         .loadInput r8 r2, .add r9 r2 r6, .loadInput r9 r9,
         .branchLt r1 r8 (here + 40) (here + 34),
         .add r10 r8 r9, .branchLt r1 r10 (here + 36) (here + 40),
         .sub r1 r1 r8, .add r1 r3 r1, .loadInput r1 r1, .goto (here + 45),
         .add r2 r2 r7, .add r3 r3 r9, .add r4 r4 r6, .goto (here + 29),
         .imm r1 (wLit h24 0) ] : List (Instr bits 16))[i]?)
    (hBound : here + 45 < code.size)
    (addrW : Word bits) :
    ∀ (rem : List Span) (curD curV idx : Nat) (st : State (layout16 bits inputCap 64 hi h64)),
      idx + rem.length = 8 →
      Descriptors input.words curD rem →
      curD + 2 * rem.length < 2 ^ bits →
      curV + payloadWords rem ≤ input.words.size →
      (∀ sp ∈ rem, sp.start + sp.words < 2 ^ bits) →
      st.pc = here + 29 →
      readReg st r1 = addrW →
      (readReg st r2).val = curD →
      (readReg st r3).val = curV % 2 ^ bits →
      (readReg st r4).val = idx →
      readReg st r5 = wLit h24 8 →
      readReg st r6 = wLit h24 1 →
      readReg st r7 = wLit h24 2 →
      ∃ t k, k ≤ 11 * rem.length + 2 ∧ Steps code input k st t ∧
        t.pc = here + 45 ∧ t.data = st.data ∧
        readReg t r1 = initialQueryWord input.words rem curV addrW.val := by
  have hAt : ∀ k (hk : k < 16), code[here + 29 + k]? =
      ([ .branchLt r4 r5 (here + 30) (here + 44),
         .loadInput r8 r2, .add r9 r2 r6, .loadInput r9 r9,
         .branchLt r1 r8 (here + 40) (here + 34),
         .add r10 r8 r9, .branchLt r1 r10 (here + 36) (here + 40),
         .sub r1 r1 r8, .add r1 r3 r1, .loadInput r1 r1, .goto (here + 45),
         .add r2 r2 r7, .add r3 r3 r9, .add r4 r4 r6, .goto (here + 29),
         .imm r1 (wLit h24 0) ] : List (Instr bits 16))[k]? := hFetch
  have hLtH : ∀ k, k ≤ 45 → here + k < code.size := fun k hk => by omega
  intro rem
  induction rem with
  | nil =>
      intro curD curV idx st hLen _ _ _ _ hpc hr1 _ _ hr4 hr5 _ _
      have hIdx8 : idx = 8 := by simp only [List.length_nil] at hLen; omega
      have hF0 : code[st.pc]? = some (.branchLt r4 r5 (here + 30) (here + 44)) := by
        rw [hpc]; exact hAt 0 (by decide)
      obtain ⟨s1, hs1, hpc1, hd1, _⟩ :=
        step16_branchLt_false code input hF0 (by rw [hr4, hr5, hIdx8]; simp [wLit]) (hLtH 44 (by decide))
      have hF15 : code[s1.pc]? = some (.imm r1 (wLit h24 0)) := by
        rw [hpc1]; exact hAt 15 (by decide)
      obtain ⟨s2, hs2, hpc2, hd2, hr2_1, _⟩ :=
        step16_imm code input hF15 (by rw [hpc1]; exact hLtH 45 (by decide))
      refine ⟨s2, 2, by simp, Steps.cons hs1 (Steps.cons hs2 (Steps.zero _)), by omega,
        hd2.trans hd1, ?_⟩
      rw [hr2_1]
      apply Fin.ext
      simp only [initialQueryWord, retainedAddress]
      rfl
  | cons sp rest ih =>
      intro curD curV idx st hLen hDesc hDFit hVFit hSpanFit hpc hr1 hr2 hr3 hr4 hr5 hr6 hr7
      have hIdxLt : idx < 8 := by simp only [List.length_cons] at hLen; omega
      have hF0 : code[st.pc]? = some (.branchLt r4 r5 (here + 30) (here + 44)) := by
        rw [hpc]; exact hAt 0 (by decide)
      obtain ⟨s1, hs1, hpc1, hd1, hs1r⟩ :=
        step16_branchLt_true code input hF0 (by rw [hr4, hr5]; simp [wLit]; exact hIdxLt) (hLtH 30 (by decide))
      obtain ⟨hAtD, hAtW, hDescRest⟩ := hDesc
      obtain ⟨wStart, hwStart, hwStartVal⟩ := atCell_iff.mp hAtD
      obtain ⟨wWords, hwWords, hwWordsVal⟩ := atCell_iff.mp hAtW
      have hs1_1 : readReg s1 r1 = addrW := (hs1r r1).trans hr1
      have hs1_2v : (readReg s1 r2).val = curD := by rw [hs1r r2, hr2]
      have hs1_3v : (readReg s1 r3).val = curV % 2 ^ bits := by rw [hs1r r3, hr3]
      have hs1_4v : (readReg s1 r4).val = idx := by rw [hs1r r4, hr4]
      have hs1_5 : readReg s1 r5 = wLit h24 8 := (hs1r r5).trans hr5
      have hs1_6 : readReg s1 r6 = wLit h24 1 := (hs1r r6).trans hr6
      have hs1_7 : readReg s1 r7 = wLit h24 2 := (hs1r r7).trans hr7
      obtain ⟨s2, hs2, hpc2, hd2, hr2_8, hr2_k⟩ :=
        step16_loadInput code input (by rw [hpc1]; exact hAt 1 (by decide))
          (by rw [hpc1]; exact hLtH 31 (by decide)) (by rw [hs1_2v]; exact hwStart)
      obtain ⟨s3, hs3, hpc3, hd3, hr3_9, hr3_k⟩ :=
        step16_add code input (by rw [hpc2, hpc1]; exact hAt 2 (by decide))
          (by rw [hpc2, hpc1]; exact hLtH 32 (by decide))
      have hr3_9v : (readReg s3 r9).val = curD + 1 := by
        rw [hr3_9, hr2_k r2 (by decide), hr2_k r6 (by decide), hs1_6]
        exact (add_no_wrap (readReg s1 r2) (wLit h24 1)
            (by rw [hs1_2v]; simp only [wLit, Fin.val_mk]; simp only [List.length_cons] at hDFit; omega)).trans
          (by rw [hs1_2v]; rfl)
      obtain ⟨s4, hs4, hpc4, hd4, hr4_9, hr4_k⟩ :=
        step16_loadInput code input (by rw [hpc3, hpc2, hpc1]; exact hAt 3 (by decide))
          (by rw [hpc3, hpc2, hpc1]; exact hLtH 33 (by decide)) (by rw [hr3_9v]; exact hwWords)
      have hs4_1 : readReg s4 r1 = addrW := by rw [hr4_k r1 (by decide), hr3_k r1 (by decide), hr2_k r1 (by decide), hs1_1]
      have hs4_2v : (readReg s4 r2).val = curD := by rw [hr4_k r2 (by decide), hr3_k r2 (by decide), hr2_k r2 (by decide), hs1_2v]
      have hs4_3v : (readReg s4 r3).val = curV % 2 ^ bits := by rw [hr4_k r3 (by decide), hr3_k r3 (by decide), hr2_k r3 (by decide), hs1_3v]
      have hs4_4v : (readReg s4 r4).val = idx := by rw [hr4_k r4 (by decide), hr3_k r4 (by decide), hr2_k r4 (by decide), hs1_4v]
      have hs4_5 : readReg s4 r5 = wLit h24 8 := by rw [hr4_k r5 (by decide), hr3_k r5 (by decide), hr2_k r5 (by decide), hs1_5]
      have hs4_6 : readReg s4 r6 = wLit h24 1 := by rw [hr4_k r6 (by decide), hr3_k r6 (by decide), hr2_k r6 (by decide), hs1_6]
      have hs4_7 : readReg s4 r7 = wLit h24 2 := by rw [hr4_k r7 (by decide), hr3_k r7 (by decide), hr2_k r7 (by decide), hs1_7]
      have hs4_8 : readReg s4 r8 = wStart := by rw [hr4_k r8 (by decide), hr3_k r8 (by decide), hr2_8]
      have hpc4Eq : s4.pc = here + 33 := by omega
      have hd4Eq : s4.data = st.data := hd4.trans (hd3.trans (hd2.trans hd1))
      have hF4 : code[s4.pc]? = some (.branchLt r1 r8 (here + 40) (here + 34)) := by
        rw [hpc4Eq]; exact hAt 4 (by decide)
      have hAdvance : ∀ (sa : State (layout16 bits inputCap 64 hi h64)),
          sa.pc = here + 40 →
          readReg sa r1 = addrW → (readReg sa r2).val = curD →
          (readReg sa r3).val = curV % 2 ^ bits → (readReg sa r4).val = idx →
          readReg sa r5 = wLit h24 8 → readReg sa r6 = wLit h24 1 →
          readReg sa r7 = wLit h24 2 → readReg sa r9 = wWords →
          ∃ sb, Steps code input 4 sa sb ∧ sb.pc = here + 29 ∧ sb.data = sa.data ∧
            readReg sb r1 = addrW ∧ (readReg sb r2).val = curD + 2 ∧
            (readReg sb r3).val = (curV + sp.words) % 2 ^ bits ∧ (readReg sb r4).val = idx + 1 ∧
            readReg sb r5 = wLit h24 8 ∧ readReg sb r6 = wLit h24 1 ∧ readReg sb r7 = wLit h24 2 := by
        intro sa hpca sa1 sa2v sa3v sa4v sa5 sa6 sa7 sa9
        have hF40 : code[sa.pc]? = some (.add r2 r2 r7) := by rw [hpca]; exact hAt 11 (by decide)
        have hF41 : ∀ (sb : State (layout16 bits inputCap 64 hi h64)), sb.pc = here + 41 → code[sb.pc]? = some (.add r3 r3 r9) :=
          fun sb h => by rw [h]; exact hAt 12 (by decide)
        have hF42 : ∀ (sb : State (layout16 bits inputCap 64 hi h64)), sb.pc = here + 42 → code[sb.pc]? = some (.add r4 r4 r6) :=
          fun sb h => by rw [h]; exact hAt 13 (by decide)
        have hF43 : ∀ (sb : State (layout16 bits inputCap 64 hi h64)), sb.pc = here + 43 → code[sb.pc]? = some (.goto (here + 29)) :=
          fun sb h => by rw [h]; exact hAt 14 (by decide)
        obtain ⟨sb1, hsb1, hpcb1, hdb1, hrb1_2, hrb1_k⟩ :=
          step16_add code input hF40 (by rw [hpca]; exact hLtH 41 (by decide))
        have hrb1_2v : (readReg sb1 r2).val = curD + 2 := by
          rw [hrb1_2, sa7]
          exact (add_no_wrap (readReg sa r2) (wLit h24 2)
              (by rw [sa2v]; simp only [wLit, Fin.val_mk]; simp only [List.length_cons] at hDFit; omega)).trans
            (by rw [sa2v]; rfl)
        obtain ⟨sb2, hsb2, hpcb2, hdb2, hrb2_3, hrb2_k⟩ :=
          step16_add code input (hF41 sb1 (by rw [hpcb1, hpca])) (by rw [hpcb1, hpca]; exact hLtH 42 (by decide))
        have hrb2_3v : (readReg sb2 r3).val = (curV + sp.words) % 2 ^ bits := by
          rw [hrb2_3, WordOps.add_val, hrb1_k r3 (by decide), hrb1_k r9 (by decide), sa3v, sa9, hwWordsVal, Nat.mod_add_mod]
        obtain ⟨sb3, hsb3, hpcb3, hdb3, hrb3_4, hrb3_k⟩ :=
          step16_add code input (hF42 sb2 (by rw [hpcb2, hpcb1, hpca])) (by rw [hpcb2, hpcb1, hpca]; exact hLtH 43 (by decide))
        have hrb3_4v : (readReg sb3 r4).val = idx + 1 := by
          rw [hrb3_4, hrb2_k r4 (by decide), hrb1_k r4 (by decide), hrb2_k r6 (by decide), hrb1_k r6 (by decide), sa6]
          exact (add_no_wrap (readReg sa r4) (wLit h24 1)
              (by rw [sa4v]; simp only [wLit, Fin.val_mk]; have := pow2_ge_32_of_gt_24 h24; omega)).trans
            (by rw [sa4v]; rfl)
        obtain ⟨sb4, hsb4, hpcb4, hdb4, hrb4_k⟩ :=
          step16_goto code input (hF43 sb3 (by rw [hpcb3, hpcb2, hpcb1, hpca])) (hLtH 29 (by decide))
        refine ⟨sb4, Steps.cons hsb1 (Steps.cons hsb2 (Steps.cons hsb3 (Steps.cons hsb4 (Steps.zero _)))),
          hpcb4, hdb4.trans (hdb3.trans (hdb2.trans hdb1)),
          by rw [hrb4_k r1, hrb3_k r1 (by decide), hrb2_k r1 (by decide), hrb1_k r1 (by decide), sa1],
          by rw [hrb4_k r2, hrb3_k r2 (by decide), hrb2_k r2 (by decide), hrb1_2v],
          by rw [hrb4_k r3, hrb3_k r3 (by decide), hrb2_3v],
          by rw [hrb4_k r4, hrb3_4v],
          by rw [hrb4_k r5, hrb3_k r5 (by decide), hrb2_k r5 (by decide), hrb1_k r5 (by decide), sa5],
          by rw [hrb4_k r6, hrb3_k r6 (by decide), hrb2_k r6 (by decide), hrb1_k r6 (by decide), sa6],
          by rw [hrb4_k r7, hrb3_k r7 (by decide), hrb2_k r7 (by decide), hrb1_k r7 (by decide), sa7]⟩
      by_cases hLtStart : addrW.val < sp.start
      · obtain ⟨s5, hs5, hpc5, hd5, hs5r⟩ :=
          step16_branchLt_true code input hF4 (by rw [hs4_1, hs4_8, hwStartVal]; exact hLtStart) (hLtH 40 (by decide))
        obtain ⟨sb, hsb, hpcb, hdb, sb1, sb2v, sb3v, sb4v, sb5, sb6, sb7⟩ := hAdvance s5 hpc5
          ((hs5r r1).trans hs4_1) (by rw [hs5r r2, hs4_2v]) (by rw [hs5r r3, hs4_3v]) (by rw [hs5r r4, hs4_4v])
          ((hs5r r5).trans hs4_5) ((hs5r r6).trans hs4_6) ((hs5r r7).trans hs4_7) ((hs5r r9).trans hr4_9)
        obtain ⟨t, k', hk', ht, hpt, hdt, hrt1⟩ := ih (curD + 2) (curV + sp.words) (idx + 1) sb
          (by simp only [List.length_cons] at hLen; omega) hDescRest
          (by simp only [List.length_cons] at hDFit; omega)
          (by simp only [payloadWords] at hVFit; omega)
          (fun x hx => hSpanFit x (List.mem_cons_of_mem _ hx))
          hpcb sb1 sb2v sb3v sb4v sb5 sb6 sb7
        have hPre9 : Steps code input 9 st sb :=
          steps_append (Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.zero _)))))) hsb
        refine ⟨t, 9 + k', by simp only [List.length_cons]; omega, steps_append hPre9 ht, hpt,
          hdt.trans (hdb.trans (hd5.trans hd4Eq)), ?_⟩
        rw [hrt1]; unfold initialQueryWord; simp [retainedAddress, show ¬ (sp.start ≤ addrW.val ∧ addrW.val < sp.start + sp.words) by omega]
      · obtain ⟨s5, hs5, hpc5, hd5, hs5r⟩ :=
          step16_branchLt_false code input hF4 (by rw [hs4_1, hs4_8, hwStartVal]; exact hLtStart) (hLtH 34 (by decide))
        have hSpFit := hSpanFit sp (List.mem_cons_self ..)
        obtain ⟨s6, hs6, hpc6, hd6, hr6_10, hr6_k⟩ :=
          step16_add code input (by rw [hpc5]; exact hAt 5 (by decide)) (by rw [hpc5]; exact hLtH 35 (by decide))
        have hr6_10v : (readReg s6 r10).val = sp.start + sp.words := by
          rw [hr6_10, hs5r r8, hs4_8, hs5r r9, hr4_9]
          exact (add_no_wrap wStart wWords (by rw [hwStartVal, hwWordsVal]; exact hSpFit)).trans
            (by rw [hwStartVal, hwWordsVal])
        have hs6_1 : readReg s6 r1 = addrW := by rw [hr6_k r1 (by decide), hs5r r1, hs4_1]
        have hs6_2v : (readReg s6 r2).val = curD := by rw [hr6_k r2 (by decide), hs5r r2, hs4_2v]
        have hs6_3v : (readReg s6 r3).val = curV % 2 ^ bits := by rw [hr6_k r3 (by decide), hs5r r3, hs4_3v]
        have hs6_4v : (readReg s6 r4).val = idx := by rw [hr6_k r4 (by decide), hs5r r4, hs4_4v]
        have hs6_5 : readReg s6 r5 = wLit h24 8 := by rw [hr6_k r5 (by decide), hs5r r5, hs4_5]
        have hs6_6 : readReg s6 r6 = wLit h24 1 := by rw [hr6_k r6 (by decide), hs5r r6, hs4_6]
        have hs6_7 : readReg s6 r7 = wLit h24 2 := by rw [hr6_k r7 (by decide), hs5r r7, hs4_7]
        have hs6_8 : readReg s6 r8 = wStart := by rw [hr6_k r8 (by decide), hs5r r8, hs4_8]
        have hs6_9 : readReg s6 r9 = wWords := by rw [hr6_k r9 (by decide), hs5r r9, hr4_9]
        have hd6Eq : s6.data = st.data := hd6.trans (hd5.trans hd4Eq)
        have hF6 : code[s6.pc]? = some (.branchLt r1 r10 (here + 36) (here + 40)) := by
          rw [hpc6, hpc5]; exact hAt 6 (by decide)
        by_cases hLtEnd : addrW.val < sp.start + sp.words
        · obtain ⟨s7, hs7, hpc7, hd7, hs7r⟩ :=
            step16_branchLt_true code input hF6 (by rw [hs6_1, hr6_10v]; exact hLtEnd) (hLtH 36 (by decide))
          obtain ⟨s8, hs8, hpc8, hd8, hr8_1, hr8_k⟩ :=
            step16_sub code input (by rw [hpc7]; exact hAt 7 (by decide)) (by rw [hpc7]; exact hLtH 37 (by decide))
          have hr8_1v : (readReg s8 r1).val = addrW.val - sp.start := by
            rw [hr8_1, sub_val, hs7r r1, hs6_1, hs7r r8, hs6_8, hwStartVal]
            have hGe : sp.start ≤ addrW.val := Nat.le_of_not_lt hLtStart
            have hSubLt : addrW.val - sp.start < 2 ^ bits := by omega
            rw [show 2 ^ bits + addrW.val - sp.start = 2 ^ bits + (addrW.val - sp.start) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hSubLt]
          have hPhysLt : curV + (addrW.val - sp.start) < input.words.size := by
            simp only [payloadWords] at hVFit; omega
          have hInSizeLt : input.words.size ≤ 2 ^ bits := by rw [input.size_eq]; exact hi
          have hCurVMod : curV % 2 ^ bits = curV := Nat.mod_eq_of_lt (by omega)
          obtain ⟨s9, hs9, hpc9, hd9, hr9_1, _⟩ :=
            step16_add code input (by rw [hpc8, hpc7]; exact hAt 8 (by decide)) (by rw [hpc8, hpc7]; exact hLtH 38 (by decide))
          have hr9_1v : (readReg s9 r1).val = curV + (addrW.val - sp.start) := by
            have hr8_3v : (readReg s8 r3).val = curV := by
              rw [hr8_k r3 (by decide), hs7r r3, hs6_3v, hCurVMod]
            rw [hr9_1]
            exact (add_no_wrap (readReg s8 r3) (readReg s8 r1) (by rw [hr8_3v, hr8_1v]; omega)).trans
              (by rw [hr8_3v, hr8_1v])
          let hitW := input.words[curV + (addrW.val - sp.start)]'hPhysLt
          obtain ⟨s10, hs10, hpc10, hd10, hr10_1, _⟩ :=
            step16_loadInput code input (by rw [hpc9, hpc8, hpc7]; exact hAt 9 (by decide))
              (by rw [hpc9, hpc8, hpc7]; exact hLtH 39 (by decide)) (by rw [hr9_1v, Array.getElem?_eq_getElem hPhysLt])
          have hF10 : code[s10.pc]? = some (.goto (here + 45)) := by rw [hpc10, hpc9, hpc8, hpc7]; exact hAt 10 (by decide)
          obtain ⟨s11, hs11, hpc11, hd11, hr11_k⟩ := step16_goto code input hF10 hBound
          have hSteps11 : Steps code input 11 st s11 :=
            steps_append
              (Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.zero _))))))
              (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9 (Steps.cons hs10 (Steps.cons hs11 (Steps.zero _)))))))
          refine ⟨s11, 11, by simp only [List.length_cons]; omega, hSteps11, hpc11,
            hd11.trans (hd10.trans (hd9.trans (hd8.trans (hd7.trans hd6Eq)))), ?_⟩
          rw [hr11_k r1, hr10_1]
          unfold initialQueryWord
          simp [retainedAddress, show sp.start ≤ addrW.val ∧ addrW.val < sp.start + sp.words by omega,
            Array.getElem?_eq_getElem hPhysLt]
        · obtain ⟨s7, hs7, hpc7, hd7, hs7r⟩ :=
            step16_branchLt_false code input hF6 (by rw [hs6_1, hr6_10v]; exact hLtEnd) (hLtH 40 (by decide))
          obtain ⟨sb, hsb, hpcb, hdb, sb1, sb2v, sb3v, sb4v, sb5, sb6, sb7⟩ := hAdvance s7 hpc7
            ((hs7r r1).trans hs6_1) (by rw [hs7r r2, hs6_2v]) (by rw [hs7r r3, hs6_3v]) (by rw [hs7r r4, hs6_4v])
            ((hs7r r5).trans hs6_5) ((hs7r r6).trans hs6_6) ((hs7r r7).trans hs6_7) ((hs7r r9).trans hs6_9)
          obtain ⟨t, k', hk', ht, hpt, hdt, hrt1⟩ := ih (curD + 2) (curV + sp.words) (idx + 1) sb
            (by simp only [List.length_cons] at hLen; omega) hDescRest
            (by simp only [List.length_cons] at hDFit; omega)
            (by simp only [payloadWords] at hVFit; omega)
            (fun x hx => hSpanFit x (List.mem_cons_of_mem _ hx))
            hpcb sb1 sb2v sb3v sb4v sb5 sb6 sb7
          have hPre11 : Steps code input 11 st sb :=
            steps_append
              (Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4 (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.zero _))))))))
              hsb
          refine ⟨t, 11 + k', by simp only [List.length_cons]; omega, steps_append hPre11 ht, hpt,
            hdt.trans (hdb.trans (hd7.trans hd6Eq)), ?_⟩
          rw [hrt1]; unfold initialQueryWord; simp [retainedAddress, show ¬ (sp.start ≤ addrW.val ∧ addrW.val < sp.start + sp.words) by omega]

private theorem fetch_split {α : Type _} (xs ys : List α) {k : Nat} (f : Nat → Option α)
    (hk : xs.length = k) (h : ∀ i < k + ys.length, f i = (xs ++ ys)[i]?) :
    (∀ i < k, f i = xs[i]?) ∧ (∀ i < ys.length, f (k + i) = ys[i]?) := by
  subst hk
  exact ⟨fetch_left xs ys f (by simpa [List.length_append] using h),
    fetch_right xs ys f (by simpa [List.length_append] using h)⟩

private theorem run_loadRegList {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) {boardBase dropKeys packedD packedV : Nat}
    (hb24Lt : boardBase + 24 < 2 ^ bits)
    {code : Program (layout16 bits phyInCap 64 hiPhy h64)}
    (input : Input (layout16 bits phyInCap 64 hiPhy h64))
    {bodyBase postPC pc : Nat} (d a : Fin 16)
    (hFetch : ∀ i < 50, code[bodyBase + symStride * pc + i]? =
      (loadRegList h24 (bodyBase + symStride * pc) (bodyBase + symStride * (pc + 1)) postPC d a)[i]?)
    (hHereBound : bodyBase + symStride * pc + 50 ≤ code.size)
    (hNextBound : bodyBase + symStride * (pc + 1) < code.size)
    {sLog : State (outerLayout bits logInCap workCap hiLog hw)}
    {sPhy : State (layout16 bits phyInCap 64 hiPhy h64)}
    (hRel : SymVMRel h64 bodyBase boardBase dropKeys packedD packedV sLog sPhy)
    (hpcLog : sLog.pc = pc)
    (rows : List Span) (hRowsLen : rows.length = 8)
    (hDesc : Descriptors input.words packedD rows)
    (hPackedDFit : packedD + 16 < 2 ^ bits)
    (hRetFit : packedV + payloadWords rows ≤ input.words.size)
    (hSpanFit : ∀ sp ∈ rows, sp.start + sp.words < 2 ^ bits)
    (val : Word bits)
    (hReadLog : sLog.data[(readReg sLog a).val]? = some val)
    (hOutside : (readReg sLog a).val < boardBase ∨ boardBase + 24 ≤ (readReg sLog a).val →
      sLog.data[(readReg sLog a).val]? = some (initialQueryWord input.words rows packedV (readReg sLog a).val)) :
    ∃ sPhy' k, k ≤ 120 ∧ Steps code input k sPhy sPhy' ∧
      sPhy'.pc = bodyBase + symStride * (pc + 1) ∧ sPhy'.data.size = 64 ∧
      sPhy'.data[40 + d.val]? = some val ∧
      (∀ j, j ≠ 40 + d.val → sPhy'.data[j]? = sPhy.data[j]?) := by
  let here := bodyBase + symStride * pc
  let next := bodyBase + symStride * (pc + 1)
  have hpcPhy : sPhy.pc = here := by rw [hRel.pc_eq, hpcLog]
  have hLtHere : ∀ i, i < 50 → here + i < code.size := fun i hi => by omega
  let p0 : List (Instr bits 16) := loadSymReg h24 r1 a
  let p1 : List (Instr bits 16) := loadSlot h24 r2 28 28
  let p2 : List (Instr bits 16) :=
    [.branchLt r1 r2 (here + 17) (here + 9), .imm r3 (wLit h24 24), .add r3 r2 r3,
     .branchLt r1 r3 (here + 12) (here + 17), .sub r1 r1 r2, .imm r3 (wLit h24 16),
     .add r1 r1 r3, .loadData r1 r1, .goto (here + 45)]
  let p3 : List (Instr bits 16) := loadSlot h24 r2 29 29
  let p4 : List (Instr bits 16) := loadSlot h24 r3 29 30
  let p5 : List (Instr bits 16) :=
    [.imm r4 (wLit h24 0), .imm r5 (wLit h24 8), .imm r6 (wLit h24 1), .imm r7 (wLit h24 2),
     .branchLt r4 r5 (here + 30) (here + 44),
     .loadInput r8 r2, .add r9 r2 r6, .loadInput r9 r9,
     .branchLt r1 r8 (here + 40) (here + 34),
     .add r10 r8 r9, .branchLt r1 r10 (here + 36) (here + 40),
     .sub r1 r1 r8, .add r1 r3 r1, .loadInput r1 r1, .goto (here + 45),
     .add r2 r2 r7, .add r3 r3 r9, .add r4 r4 r6, .goto (here + 29),
     .imm r1 (wLit h24 0)]
  let p6 : List (Instr bits 16) := storeSymReg h24 r1 d
  let p7 : List (Instr bits 16) := [.goto next]
  have hp0Len : p0.length = 4 := by simp [p0, loadSymReg, loadSlot, setSlotAddr]
  have hp1Len : p1.length = 4 := by simp [p1, loadSlot, setSlotAddr]
  have hp2Len : p2.length = 9 := rfl
  have hp3Len : p3.length = 4 := by simp [p3, loadSlot, setSlotAddr]
  have hp4Len : p4.length = 4 := by simp [p4, loadSlot, setSlotAddr]
  have hp5Len : p5.length = 20 := rfl
  have hp6Len : p6.length = 4 := by simp [p6, storeSymReg, storeSlot, setSlotAddr]
  have hAssoc : loadRegList h24 here next postPC d a =
      p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ p7)))))) := by
    change (((((((p0 ++ p1) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7) = _
    iterate 6 rw [List.append_assoc]
  let q6 := p6 ++ p7
  let q5 := p5 ++ q6
  let q4 := p4 ++ q5
  let q3 := p3 ++ q4
  let q2 := p2 ++ q3
  let q1 := p1 ++ q2
  have hq6Len : q6.length = 5 := by simp [q6, hp6Len, p7]
  have hq5Len : q5.length = 25 := by simp [q5, hp5Len, hq6Len]
  have hq4Len : q4.length = 29 := by simp [q4, hp4Len, hq5Len]
  have hq3Len : q3.length = 33 := by simp [q3, hp3Len, hq4Len]
  have hq2Len : q2.length = 42 := by simp [q2, hp2Len, hq3Len]
  have hq1Len : q1.length = 46 := by simp [q1, hp1Len, hq2Len]
  have hFAll : ∀ i < 4 + q1.length, code[here + i]? = (p0 ++ q1)[i]? := fun i hi => by
    rw [← hAssoc]; exact hFetch i (by rw [hq1Len] at hi; exact hi)
  have ⟨f0, g1⟩ := fetch_split p0 q1 (fun i => code[here + i]?) hp0Len hFAll
  have ⟨f1, g2⟩ := fetch_split p1 q2 (fun i => code[here + (4 + i)]?) hp1Len (fun i hi =>
    g1 i (by rw [hq1Len]; rw [hq2Len] at hi; omega))
  have ⟨f2, g3⟩ := fetch_split p2 q3 (fun i => code[here + (8 + i)]?) hp2Len (fun i hi => by
    rw [show here + (8 + i) = here + (4 + (4 + i)) by omega]; exact g2 i (by rw [hq2Len]; rw [hq3Len] at hi; omega))
  have ⟨f3, g4⟩ := fetch_split p3 q4 (fun i => code[here + (17 + i)]?) hp3Len (fun i hi => by
    rw [show here + (17 + i) = here + (8 + (9 + i)) by omega]; exact g3 i (by rw [hq3Len]; rw [hq4Len] at hi; omega))
  have ⟨f4, g5⟩ := fetch_split p4 q5 (fun i => code[here + (21 + i)]?) hp4Len (fun i hi => by
    rw [show here + (21 + i) = here + (17 + (4 + i)) by omega]; exact g4 i (by rw [hq4Len]; rw [hq5Len] at hi; omega))
  have ⟨f5, g6⟩ := fetch_split p5 q6 (fun i => code[here + (25 + i)]?) hp5Len (fun i hi => by
    rw [show here + (25 + i) = here + (21 + (4 + i)) by omega]; exact g5 i (by rw [hq5Len]; rw [hq6Len] at hi; omega))
  have ⟨f6, g7⟩ := fetch_split p6 p7 (fun i => code[here + (45 + i)]?) hp6Len (fun i hi => by
    rw [show here + (45 + i) = here + (25 + (20 + i)) by omega]; exact g6 i (by rw [hq6Len]; dsimp [p7] at hi; omega))
  have hF_0_3 : ∀ i < 4, code[sPhy.pc + i]? = (loadSymReg h24 r1 a)[i]? := fun i hi => by
    rw [hpcPhy]; exact f0 i hi
  obtain ⟨s4, hs4, hpc4, hd4, hr4_1, _⟩ :=
    run_loadSymReg input h24 h64 r1 a hF_0_3 (by rw [hpcPhy]; exact hLtHere 4 (by decide)) (hRel.regs_agree a)
  have hpc4Eq : s4.pc = here + 4 := by omega
  have hF_4_7 : ∀ i < 4, code[s4.pc + i]? = (loadSlot h24 r2 28 28)[i]? := fun i hi => by
    rw [hpc4Eq, Nat.add_assoc]; exact f1 i hi
  obtain ⟨w56, hw56, hw56v⟩ := map_val_some_iff.mp hRel.slot56
  obtain ⟨s8, hs8, hpc8, hd8, hr8_2, hr8_k⟩ :=
    run_loadSlot input h24 h64 r2 28 28 (by decide) (by decide) hF_4_7
      (by rw [hpc4Eq]; exact hLtHere 8 (by decide)) (by rw [hd4]; exact hw56)
  have hpc8Eq : s8.pc = here + 8 := by omega
  have hd8Eq : s8.data = sPhy.data := hd8.trans hd4
  have h8_1 : readReg s8 r1 = readReg sLog a := by rw [hr8_k r1 (by decide) (by decide), hr4_1]
  have h8_2v : (readReg s8 r2).val = boardBase := by rw [hr8_2, hw56v]
  have hF_8 : code[s8.pc]? = some (.branchLt r1 r2 (here + 17) (here + 9)) := by
    rw [hpc8Eq]; exact f2 0 (by decide)
  have hFinish45 : ∀ (st : State (layout16 bits phyInCap 64 hiPhy h64)),
      st.pc = here + 45 → st.data = sPhy.data → readReg st r1 = val →
      ∃ sPhy', Steps code input 5 st sPhy' ∧ sPhy'.pc = next ∧ sPhy'.data.size = 64 ∧
        sPhy'.data[40 + d.val]? = some val ∧ (∀ j, j ≠ 40 + d.val → sPhy'.data[j]? = sPhy.data[j]?) := by
    intro st hstpc hstdata hstr1
    have hF_45 : ∀ i < 4, code[st.pc + i]? = (storeSymReg h24 r1 d)[i]? := fun i hi => by
      rw [hstpc, Nat.add_assoc]; exact f6 i (by omega)
    obtain ⟨t1, ht1, pt1, szt1, d1_40, d1_k, _⟩ :=
      run_storeSymReg input h24 h64 r1 (by decide) d hF_45 (by rw [hstpc]; exact hLtHere 49 (by decide))
        (by rw [hstdata]; exact hRel.phy_size)
    have hF_49 : code[t1.pc]? = some (.goto next) := by
      rw [pt1, hstpc, show here + 45 + 4 = here + (45 + (4 + 0)) by omega]
      exact g7 0 (by dsimp [p7]; decide)
    obtain ⟨t2, ht2, pt2, dt2, _⟩ := step16_goto code input hF_49 hNextBound
    refine ⟨t2, steps_append ht1 (Steps.cons ht2 (Steps.zero _)), pt2, by rw [dt2]; exact szt1,
      by rw [dt2, d1_40, hstr1], fun j hj => by rw [dt2, d1_k j hj, hstdata]⟩
  have hJump17 : ∀ (st : State (layout16 bits phyInCap 64 hiPhy h64)),
      st.pc = here + 17 → st.data = sPhy.data → readReg st r1 = readReg sLog a →
      (readReg sLog a).val < boardBase ∨ boardBase + 24 ≤ (readReg sLog a).val →
      ∃ sPhy' k, k ≤ 107 ∧ Steps code input k st sPhy' ∧ sPhy'.pc = next ∧ sPhy'.data.size = 64 ∧
        sPhy'.data[40 + d.val]? = some val ∧ (∀ j, j ≠ 40 + d.val → sPhy'.data[j]? = sPhy.data[j]?) := by
    intro st hstpc hstdata hstr1 hOut
    have hF_17 : ∀ i < 4, code[st.pc + i]? = (loadSlot h24 r2 29 29)[i]? := fun i hi => by
      rw [hstpc, Nat.add_assoc]; exact f3 i (by omega)
    obtain ⟨w58, hw58, hw58v⟩ := map_val_some_iff.mp hRel.slot58
    obtain ⟨t1, ht1, pt1, dt1, r1_2, r1_k⟩ :=
      run_loadSlot input h24 h64 r2 29 29 (by decide) (by decide) hF_17
        (by rw [hstpc]; exact hLtHere 21 (by decide)) (by rw [hstdata]; exact hw58)
    have hpt1Eq : t1.pc = here + 21 := by omega
    have hF_21 : ∀ i < 4, code[t1.pc + i]? = (loadSlot h24 r3 29 30)[i]? := fun i hi => by
      rw [hpt1Eq, Nat.add_assoc]; exact f4 i (by omega)
    obtain ⟨w59, hw59, hw59v⟩ := map_val_some_iff.mp hRel.slot59
    obtain ⟨t2, ht2, pt2, dt2, r2_3, r2_k⟩ :=
      run_loadSlot input h24 h64 r3 29 30 (by decide) (by decide) hF_21
        (by rw [hpt1Eq]; exact hLtHere 25 (by decide)) (by rw [dt1, hstdata]; exact hw59)
    have hpt2Eq : t2.pc = here + 25 := by omega
    have hAtImm : ∀ k (_hk : k < 4), code[here + (25 + k)]? =
        ([.imm r4 (wLit h24 0), .imm r5 (wLit h24 8), .imm r6 (wLit h24 1), .imm r7 (wLit h24 2)] : List (Instr bits 16))[k]? :=
      fun k hk => by
        have h := f5 k (by omega)
        dsimp only [p5] at h
        rcases k with _ | _ | _ | _ | k
        · exact h
        · exact h
        · exact h
        · exact h
        · omega
    obtain ⟨t3, ht3, pt3, dt3, r3_4, r3_k⟩ :=
      step16_imm code input (by rw [hpt2Eq]; exact hAtImm 0 (by decide)) (by rw [hpt2Eq]; exact hLtHere 26 (by decide))
    obtain ⟨t4, ht4, pt4, dt4, r4_5, r4_k⟩ :=
      step16_imm code input (by rw [pt3, hpt2Eq]; exact hAtImm 1 (by decide)) (by rw [pt3, hpt2Eq]; exact hLtHere 27 (by decide))
    obtain ⟨t5, ht5, pt5, dt5, r5_6, r5_k⟩ :=
      step16_imm code input (by rw [pt4, pt3, hpt2Eq]; exact hAtImm 2 (by decide)) (by rw [pt4, pt3, hpt2Eq]; exact hLtHere 28 (by decide))
    obtain ⟨t6, ht6, pt6, dt6, r6_7, r6_k⟩ :=
      step16_imm code input (by rw [pt5, pt4, pt3, hpt2Eq]; exact hAtImm 3 (by decide)) (by rw [pt5, pt4, pt3, hpt2Eq]; exact hLtHere 29 (by decide))
    have hF_scan : ∀ i < 16, code[here + 29 + i]? =
        ([ .branchLt r4 r5 (here + 30) (here + 44),
           .loadInput r8 r2, .add r9 r2 r6, .loadInput r9 r9,
           .branchLt r1 r8 (here + 40) (here + 34),
           .add r10 r8 r9, .branchLt r1 r10 (here + 36) (here + 40),
           .sub r1 r1 r8, .add r1 r3 r1, .loadInput r1 r1, .goto (here + 45),
           .add r2 r2 r7, .add r3 r3 r9, .add r4 r4 r6, .goto (here + 29),
           .imm r1 (wLit h24 0) ] : List (Instr bits 16))[i]? := fun i hi => by
      have h := f5 (4 + i) (by omega)
      rw [show 4 + i = i + 1 + 1 + 1 + 1 by omega] at h
      dsimp only [p5] at h
      simp only [List.getElem?_cons_succ] at h
      rwa [show here + 29 + i = here + (25 + (i + 1 + 1 + 1 + 1)) by omega]
    have ht6_data : t6.data = sPhy.data := dt6.trans (dt5.trans (dt4.trans (dt3.trans (dt2.trans (dt1.trans hstdata)))))
    have ht6_1 : readReg t6 r1 = readReg sLog a := by
      rw [r6_k r1 (by decide), r5_k r1 (by decide), r4_k r1 (by decide), r3_k r1 (by decide),
        r2_k r1 (by decide) (by decide), r1_k r1 (by decide) (by decide), hstr1]
    have ht6_2v : (readReg t6 r2).val = packedD := by
      rw [r6_k r2 (by decide), r5_k r2 (by decide), r4_k r2 (by decide), r3_k r2 (by decide),
        r2_k r2 (by decide) (by decide), r1_2, hw58v]
    have ht6_3v : (readReg t6 r3).val = packedV % 2 ^ bits := by
      rw [r6_k r3 (by decide), r5_k r3 (by decide), r4_k r3 (by decide), r3_k r3 (by decide), r2_3, hw59v,
        Nat.mod_eq_of_lt (by rw [← hw59v]; exact w59.isLt)]
    have ht6_4v : (readReg t6 r4).val = 0 := by
      rw [r6_k r4 (by decide), r5_k r4 (by decide), r4_k r4 (by decide), r3_4]; rfl
    have ht6_5 : readReg t6 r5 = wLit h24 8 := by
      rw [r6_k r5 (by decide), r5_k r5 (by decide), r4_5]
    have ht6_6 : readReg t6 r6 = wLit h24 1 := by
      rw [r6_k r6 (by decide), r5_6]
    obtain ⟨t7, k7, hk7, ht7, pt7, dt7, r7_1⟩ :=
      run_loadRegList_scan h24 input here hF_scan (hLtHere 45 (by decide)) (readReg sLog a)
        rows packedD packedV 0 t6 (by omega) hDesc (by omega) hRetFit hSpanFit
        (by omega) ht6_1 ht6_2v ht6_3v ht6_4v ht6_5 ht6_6 r6_7
    have hValEq : initialQueryWord input.words rows packedV (readReg sLog a).val = val :=
      Option.some.inj ((hOutside hOut).symm.trans hReadLog)
    obtain ⟨t8, ht8, pt8, szt8, d8_40, d8_k⟩ :=
      hFinish45 t7 pt7 (dt7.trans ht6_data) (r7_1.trans hValEq)
    have hPre12 : Steps code input 12 st t6 :=
      steps_append (steps_append ht1 ht2)
        (Steps.cons ht3 (Steps.cons ht4 (Steps.cons ht5 (Steps.cons ht6 (Steps.zero _)))))
    refine ⟨t8, 12 + k7 + 5, by omega, steps_append (steps_append hPre12 ht7) ht8, pt8, szt8, d8_40, d8_k⟩
  by_cases hLtB : (readReg sLog a).val < boardBase
  · obtain ⟨s9, hs9, hpc9, hd9, hs9r⟩ :=
      step16_branchLt_true code input hF_8 (by rw [h8_1, h8_2v]; exact hLtB) (hLtHere 17 (by decide))
    obtain ⟨sPhy', k', hk', hs', hpc', hsz', d40', dk'⟩ :=
      hJump17 s9 hpc9 (hd9.trans hd8Eq) ((hs9r r1).trans h8_1) (Or.inl hLtB)
    exact ⟨sPhy', 9 + k', by omega,
      steps_append (steps_append hs4 (steps_append hs8 (Steps.cons hs9 (Steps.zero _)))) hs',
      hpc', hsz', d40', dk'⟩
  · obtain ⟨s9, hs9, hpc9, hd9, hs9r⟩ :=
      step16_branchLt_false code input hF_8 (by rw [h8_1, h8_2v]; exact hLtB) (hLtHere 9 (by decide))
    obtain ⟨s10, hs10, hpc10, hd10, hr10_3, hr10_k⟩ :=
      step16_imm code input (by rw [hpc9]; exact f2 1 (by decide)) (by rw [hpc9]; exact hLtHere 10 (by decide))
    obtain ⟨s11, hs11, hpc11, hd11, hr11_3, hr11_k⟩ :=
      step16_add code input (by rw [hpc10, hpc9]; exact f2 2 (by decide)) (by rw [hpc10, hpc9]; exact hLtHere 11 (by decide))
    have h11_3v : (readReg s11 r3).val = boardBase + 24 := by
      rw [hr11_3, hr10_k r2 (by decide), hs9r r2, hr10_3]
      exact (add_no_wrap (readReg s8 r2) (wLit h24 24) (by rw [h8_2v]; simp only [wLit, Fin.val_mk]; exact hb24Lt)).trans
        (by rw [h8_2v]; simp only [wLit, Fin.val_mk])
    have h11_1 : readReg s11 r1 = readReg sLog a := by
      rw [hr11_k r1 (by decide), hr10_k r1 (by decide), hs9r r1, h8_1]
    have h11_2v : (readReg s11 r2).val = boardBase := by
      rw [hr11_k r2 (by decide), hr10_k r2 (by decide), hs9r r2, h8_2v]
    have hd11Eq : s11.data = sPhy.data := hd11.trans (hd10.trans (hd9.trans hd8Eq))
    have hF_11 : code[s11.pc]? = some (.branchLt r1 r3 (here + 12) (here + 17)) := by
      rw [hpc11, hpc10, hpc9]; exact f2 3 (by decide)
    by_cases hLtTop : (readReg sLog a).val < boardBase + 24
    · obtain ⟨s12, hs12, hpc12, hd12, hs12r⟩ :=
        step16_branchLt_true code input hF_11 (by rw [h11_1, h11_3v]; exact hLtTop) (hLtHere 12 (by decide))
      obtain ⟨s13, hs13, hpc13, hd13, hr13_1, _⟩ :=
        step16_sub code input (by rw [hpc12]; exact f2 4 (by decide)) (by rw [hpc12]; exact hLtHere 13 (by decide))
      have hkOff : (readReg s13 r1).val = (readReg sLog a).val - boardBase := by
        rw [hr13_1, sub_val, hs12r r1, hs12r r2, h11_1, h11_2v]
        have hGe : boardBase ≤ (readReg sLog a).val := Nat.le_of_not_lt hLtB
        have hSubLt : (readReg sLog a).val - boardBase < 2 ^ bits := by omega
        rw [show 2 ^ bits + (readReg sLog a).val - boardBase = 2 ^ bits + ((readReg sLog a).val - boardBase) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hSubLt]
      obtain ⟨s14, hs14, hpc14, hd14, hr14_3, hr14_k⟩ :=
        step16_imm code input (by rw [hpc13, hpc12]; exact f2 5 (by decide)) (by rw [hpc13, hpc12]; exact hLtHere 14 (by decide))
      obtain ⟨s15, hs15, hpc15, hd15, hr15_1, _⟩ :=
        step16_add code input (by rw [hpc14, hpc13, hpc12]; exact f2 6 (by decide)) (by rw [hpc14, hpc13, hpc12]; exact hLtHere 15 (by decide))
      have h15_1v : (readReg s15 r1).val = 16 + ((readReg sLog a).val - boardBase) := by
        rw [hr15_1, hr14_k r1 (by decide), hr14_3]
        exact (add_no_wrap (readReg s13 r1) (wLit h24 16)
            (by rw [hkOff]; simp only [wLit, Fin.val_mk]; have := pow2_ge_32_of_gt_24 h24; omega)).trans
          (by rw [hkOff]; simp only [wLit, Fin.val_mk]; omega)
      have hReadPhy : s15.data[(readReg s15 r1).val]? = some val := by
        rw [hd15, hd14, hd13, hd12, hd11Eq, h15_1v, hRel.board_agree ((readReg sLog a).val - boardBase) (by omega),
          show boardBase + ((readReg sLog a).val - boardBase) = (readReg sLog a).val by omega]
        exact hReadLog
      obtain ⟨s16, hs16, hpc16, hd16, hr16_1, _⟩ :=
        step16_loadData code input (by rw [hpc15, hpc14, hpc13, hpc12]; exact f2 7 (by decide))
          (by rw [hpc15, hpc14, hpc13, hpc12]; exact hLtHere 16 (by decide)) hReadPhy
      obtain ⟨s45, hs45, hpc45, hd45, hr45_k⟩ :=
        step16_goto code input (by rw [hpc16, hpc15, hpc14, hpc13, hpc12]; exact f2 8 (by decide)) (hLtHere 45 (by decide))
      have hd45Eq : s45.data = sPhy.data := hd45.trans (hd16.trans (hd15.trans (hd14.trans (hd13.trans (hd12.trans hd11Eq)))))
      obtain ⟨sPhy', hs', hpc', hsz', d40', dk'⟩ :=
        hFinish45 s45 hpc45 hd45Eq ((hr45_k r1).trans hr16_1)
      have hPre17 : Steps code input 17 sPhy s45 :=
        steps_append (steps_append hs4 hs8)
          (Steps.cons hs9 (Steps.cons hs10 (Steps.cons hs11 (Steps.cons hs12
            (Steps.cons hs13 (Steps.cons hs14 (Steps.cons hs15 (Steps.cons hs16 (Steps.cons hs45 (Steps.zero _))))))))))
      exact ⟨sPhy', 22, by decide, steps_append hPre17 hs', hpc', hsz', d40', dk'⟩
    · obtain ⟨s12, hs12, hpc12, hd12, hs12r⟩ :=
        step16_branchLt_false code input hF_11 (by rw [h11_1, h11_3v]; exact hLtTop) (hLtHere 17 (by decide))
      obtain ⟨sPhy', k', hk', hs', hpc', hsz', d40', dk'⟩ :=
        hJump17 s12 hpc12 (hd12.trans hd11Eq) ((hs12r r1).trans h11_1) (Or.inr (Nat.le_of_not_lt hLtTop))
      have hPre12 : Steps code input 12 sPhy s12 :=
        steps_append (steps_append hs4 hs8)
          (Steps.cons hs9 (Steps.cons hs10 (Steps.cons hs11 (Steps.cons hs12 (Steps.zero _)))))
      exact ⟨sPhy', 12 + k', by omega, steps_append hPre12 hs', hpc', hsz', d40', dk'⟩

private theorem symRel_writeReg_of_storeSym {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    {bodyBase boardBase dropKeys packedD packedV : Nat}
    {sLog : State (outerLayout bits logInCap workCap hiLog hw)}
    {sPhy sPhy' : State (layout16 bits phyInCap 64 hiPhy h64)}
    (hRel : SymVMRel h64 bodyBase boardBase dropKeys packedD packedV sLog sPhy)
    (d : Fin 16) (val : Word bits) (nextPC : Nat)
    (hpc : sPhy'.pc = bodyBase + symStride * nextPC)
    (hsz : sPhy'.data.size = 64)
    (hd : sPhy'.data[40 + d.val]? = some val)
    (hkeep : ∀ j, j ≠ 40 + d.val → sPhy'.data[j]? = sPhy.data[j]?) :
    SymVMRel h64 bodyBase boardBase dropKeys packedD packedV
      { writeReg sLog d val with pc := nextPC } sPhy' := by
  refine ⟨hpc, hsz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hkeep (16 + k) (by omega)]
    exact hRel.board_agree k hk
  · intro r
    by_cases hr : r = d
    · subst hr; rw [hd]; simp [readReg, writeReg]
    · have hne : 40 + r.val ≠ 40 + d.val := fun h => hr (Fin.ext (by omega))
      rw [hkeep _ hne, hRel.regs_agree r]
      simp only [readReg, writeReg]
      rw [Array.getElem_set_ne _ _ (fun h => hr (Fin.ext h.symm))]
  · rw [hkeep 56 (by omega)]; exact hRel.slot56
  · rw [hkeep 57 (by omega)]; exact hRel.slot57
  · rw [hkeep 58 (by omega)]; exact hRel.slot58
  · rw [hkeep 59 (by omega)]; exact hRel.slot59

private theorem step_symCompile_ins {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) {boardBase dropKeys packedD packedV : Nat}
    (hb : boardBase + 24 ≤ 2 ^ bits) (hb24Lt : boardBase + 24 < 2 ^ bits)
    (hd : dropKeys < 2 ^ bits)
    {code : Program (layout16 bits phyInCap 64 hiPhy h64)}
    (inputPhy : Input (layout16 bits phyInCap 64 hiPhy h64))
    (inputLog : Input (outerLayout bits logInCap workCap hiLog hw))
    (bodyBase : Nat)
    (hCodeBound : bodyBase + symStride * symLookupLen ≤ code.size)
    {sLog sLog' : State (outerLayout bits logInCap workCap hiLog hw)}
    {sPhy : State (layout16 bits phyInCap 64 hiPhy h64)}
    (hRel : SymVMRel h64 bodyBase boardBase dropKeys packedD packedV sLog sPhy)
    (rows : List Span) (hRowsLen : rows.length = 8)
    (hDesc : Descriptors inputPhy.words packedD rows)
    (hPackedDFit : packedD + 16 < 2 ^ bits)
    (hRetFit : packedV + payloadWords rows ≤ inputPhy.words.size)
    (hSpanFit : ∀ sp ∈ rows, sp.start + sp.words < 2 ^ bits)
    (hOutside : ∀ j < workCap, j < boardBase ∨ boardBase + 24 ≤ j →
      sLog.data[j]? = some (initialQueryWord inputPhy.words rows packedV j))
    (ins : SymInstr bits)
    (srcCode : Program (outerLayout bits logInCap workCap hiLog hw))
    (hLogSize : srcCode.size = symLookupLen)
    (hAtLog : srcCode[sLog.pc]? = some (ins.eval boardBase dropKeys hb hd))
    (hFetchAll : ∀ i < (compileSymInstrList h24 bodyBase (bodyBase + symStride * symLookupLen) sLog.pc ins).length,
      code[bodyBase + symStride * sLog.pc + i]? =
        (compileSymInstrList h24 bodyBase (bodyBase + symStride * symLookupLen) sLog.pc ins)[i]?)
    (hPCLtSym : sLog.pc < symLookupLen)
    (hNotHalt : ins ≠ .fixed .halt)
    (hNoLoad : ∀ d a, ins ≠ .fixed (.loadInput d a))
    (hSafeStore : ∀ a v, ins.eval boardBase dropKeys hb hd = Instr.storeData a v →
      boardBase ≤ (readReg sLog a).val ∧ (readReg sLog a).val < boardBase + 24)
    (hJumps : symJumpsOk symLookupLen ins)
    (hStepLog : step srcCode inputLog sLog = some (.next sLog')) :
    ∃ sPhy' k, k ≤ 120 ∧ Steps code inputPhy k sPhy sPhy' ∧
      SymVMRel h64 bodyBase boardBase dropKeys packedD packedV sLog' sPhy' ∧
      (∀ j, j < 16 ∨ 56 ≤ j → sPhy'.data[j]? = sPhy.data[j]?) := by
  let postPC := bodyBase + symStride * symLookupLen
  have hStepBound : ∀ nextPC, nextPC < symLookupLen → bodyBase + symStride * nextPC < code.size := by
    intro nextPC hN
    have h1 : symStride * (nextPC + 1) ≤ symStride * symLookupLen := Nat.mul_le_mul_left _ hN
    rw [Nat.mul_succ] at h1
    have hS : 0 < symStride := by decide
    omega
  have hHere50 : bodyBase + symStride * sLog.pc + 50 ≤ code.size := by
    have h1 : symStride * (sLog.pc + 1) ≤ symStride * symLookupLen := Nat.mul_le_mul_left _ hPCLtSym
    rw [Nat.mul_succ] at h1
    change symStride * sLog.pc + 50 ≤ symStride * symLookupLen at *
    have : symStride = 50 := rfl
    omega
  have hLtHere : ∀ i, i < 50 → bodyBase + symStride * sLog.pc + i < code.size := fun i hi => by omega
  have hpcPhy : sPhy.pc = bodyBase + symStride * sLog.pc := hRel.pc_eq
  have hLogDataSz : sLog.data.size = workCap := sLog.data_size
  have hAdvNext : ∀ {u : State (outerLayout bits logInCap workCap hiLog hw)} {p : Nat},
      advance srcCode u p = some (.next sLog') →
      p < symLookupLen ∧ sLog' = { u with pc := p } := by
    intro u p h
    unfold advance at h
    split at h
    · next hp => rw [hLogSize] at hp; exact ⟨hp, Transition.next.inj (Option.some.inj h).symm⟩
    · cases h
  -- Shared storeSymReg d + goto (sLog.pc + 1) finisher
  have hStoreGoto : ∀ (off : Nat) (st : State (layout16 bits phyInCap 64 hiPhy h64))
      (d : Fin 16) (val : Word bits),
      off + 5 ≤ (compileSymInstrList h24 bodyBase postPC sLog.pc ins).length →
      st.pc = bodyBase + symStride * sLog.pc + off →
      st.data = sPhy.data →
      readReg st r1 = val →
      sLog.pc + 1 < symLookupLen →
      (∀ i < 5, (compileSymInstrList h24 bodyBase postPC sLog.pc ins)[off + i]? =
        (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))])[i]?) →
      ∃ sPhy' k, k ≤ 5 ∧ Steps code inputPhy k st sPhy' ∧
        SymVMRel h64 bodyBase boardBase dropKeys packedD packedV
          { writeReg sLog d val with pc := sLog.pc + 1 } sPhy' ∧
        (∀ j, j < 16 ∨ 56 ≤ j → sPhy'.data[j]? = sPhy.data[j]?) := by
    intro off st d val hOffFit hstpc hstdata hstr1 hNextLt hSlice
    dsimp only [postPC] at hOffFit
    have hOffLt50 : off + 5 ≤ 50 :=
      Nat.le_trans hOffFit (compileSymInstrList_length h24 bodyBase (bodyBase + symStride * symLookupLen) sLog.pc ins)
    have hF_st : ∀ i < 4, code[st.pc + i]? = (storeSymReg h24 r1 d)[i]? := by
      intro i hi
      rw [hstpc, show bodyBase + symStride * sLog.pc + off + i = bodyBase + symStride * sLog.pc + (off + i) by omega]
      have h1 := hFetchAll (off + i) (by omega)
      have h2 := hSlice i (by omega)
      rw [h1, h2]
      exact List.getElem?_append_left (by simp [storeSymReg, storeSlot, setSlotAddr]; exact hi)
    obtain ⟨t1, ht1, pt1, szt1, d1_40, d1_k, _⟩ :=
      run_storeSymReg inputPhy h24 h64 r1 (by decide) d hF_st (by rw [hstpc]; exact hLtHere (off + 4) (by omega))
        (by rw [hstdata]; exact hRel.phy_size)
    have hF_go : code[t1.pc]? = some (.goto (bodyBase + symStride * (sLog.pc + 1))) := by
      rw [pt1, hstpc, show bodyBase + symStride * sLog.pc + off + 4 = bodyBase + symStride * sLog.pc + (off + 4) by omega]
      have h1 := hFetchAll (off + 4) (by omega)
      have h2 := hSlice 4 (by decide)
      rw [h1, h2, List.getElem?_append_right (by simp [storeSymReg, storeSlot, setSlotAddr])]
      simp [storeSymReg, storeSlot, setSlotAddr]
    obtain ⟨t2, ht2, pt2, dt2, _⟩ := step16_goto code inputPhy hF_go (hStepBound _ hNextLt)
    have hKeep : ∀ j, j ≠ 40 + d.val → t2.data[j]? = sPhy.data[j]? := by
      intro j hj; rw [dt2, d1_k j hj, hstdata]
    refine ⟨t2, 5, by decide, steps_append ht1 (Steps.cons ht2 (Steps.zero _)), ?_, ?_⟩
    · exact symRel_writeReg_of_storeSym hRel d val (sLog.pc + 1) pt2 (by rw [dt2]; exact szt1)
        (by rw [dt2, d1_40, hstr1]) hKeep
    · intro j hj; exact hKeep j (by have := d.isLt; omega)
  cases ins with
  | immBoard d k hk =>
      have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.immBoard d k hk) =
          loadSlot h24 r1 28 28 ++ [.imm r2 (wLit h24 k (by omega)), .add r1 r1 r2] ++
            (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))]) := by
        simp [compileSymInstrList, List.append_assoc]
      simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
      obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
      have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSlot h24 r1 28 28)[i]? := by
        intro i hi; rw [hpcPhy]
        have h1 := hFetchAll i (by rw [hCEq]; simp [loadSlot, storeSymReg, storeSlot, setSlotAddr]; omega)
        rw [hCEq, List.getElem?_append_left (by simp [loadSlot, setSlotAddr]; omega),
          List.getElem?_append_left (by simp [loadSlot, setSlotAddr]; exact hi)] at h1
        exact h1
      obtain ⟨w56, hw56, hw56v⟩ := map_val_some_iff.mp hRel.slot56
      obtain ⟨t1, ht1, pt1, dt1, r1_1, r1_k⟩ :=
        run_loadSlot inputPhy h24 h64 r1 28 28 (by decide) (by decide) hF0
          (by rw [hpcPhy]; exact hLtHere 4 (by decide)) hw56
      have hpt1Eq : t1.pc = bodyBase + symStride * sLog.pc + 4 := by omega
      have hF4 : code[t1.pc]? = some (.imm r2 (wLit h24 k (by omega))) := by
        rw [hpt1Eq]
        have h1 := hFetchAll 4 (by rw [hCEq]; simp [loadSlot, storeSymReg, storeSlot, setSlotAddr])
        rw [hCEq] at h1
        simpa [loadSlot, setSlotAddr, storeSymReg, storeSlot] using h1
      obtain ⟨t2, ht2, pt2, dt2, r2_2, r2_k⟩ :=
        step16_imm_at code inputPhy hF4 (by rw [hpt1Eq]; exact hLtHere 5 (by decide))
      have hF5 : code[t2.pc]? = some (.add r1 r1 r2) := by
        rw [pt2, hpt1Eq]
        have h1 := hFetchAll 5 (by rw [hCEq]; simp [loadSlot, storeSymReg, storeSlot, setSlotAddr])
        rw [hCEq] at h1
        simpa [loadSlot, setSlotAddr, storeSymReg, storeSlot] using h1
      obtain ⟨t3, ht3, pt3, dt3, r3_1, _⟩ :=
        step16_add code inputPhy hF5 (by rw [pt2, hpt1Eq]; exact hLtHere 6 (by decide))
      have hValEq : readReg t3 r1 = ⟨boardBase + k, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk boardBase) hb⟩ := by
        apply Fin.ext
        rw [r3_1, r2_k r1 (by decide), r1_1, r2_2]
        exact (add_no_wrap _ _ (by rw [hw56v]; simp only [wLit, Fin.val_mk]; omega)).trans
          (by rw [hw56v]; simp [wLit])
      obtain ⟨sPhy', k', hk', hs', hRel', hkeep'⟩ := hStoreGoto 6 t3 d _
        (by rw [hCEq]; simp [loadSlot, storeSymReg, storeSlot, setSlotAddr])
        (by omega) (dt3.trans (dt2.trans dt1)) hValEq hNextLt
        (fun i hi => by
          have hlen : (loadSlot h24 r1 28 28 ++ ([.imm r2 (wLit h24 k (by omega)), .add r1 r1 r2] : List (Instr bits 16))).length = 6 := by
            simp [loadSlot, setSlotAddr]
          rw [hCEq, ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
      refine ⟨sPhy', 6 + k', by omega,
        steps_append (steps_append ht1 (Steps.cons ht2 (Steps.cons ht3 (Steps.zero _)))) hs',
        hsLog' ▸ hRel', hkeep'⟩
  | immDropKeys d =>
      have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.immDropKeys d) =
          loadSlot h24 r1 28 29 ++ (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))]) := by
        simp [compileSymInstrList, List.append_assoc]
      simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
      obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
      have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSlot h24 r1 28 29)[i]? := by
        intro i hi; rw [hpcPhy]
        have h1 := hFetchAll i (by rw [hCEq]; simp [loadSlot, storeSymReg, storeSlot, setSlotAddr]; omega)
        rw [hCEq] at h1
        rwa [List.getElem?_append_left (by simp [loadSlot, setSlotAddr]; exact hi)] at h1
      obtain ⟨w57, hw57, hw57v⟩ := map_val_some_iff.mp hRel.slot57
      obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
        run_loadSlot inputPhy h24 h64 r1 28 29 (by decide) (by decide) hF0
          (by rw [hpcPhy]; exact hLtHere 4 (by decide)) hw57
      have hValEq : readReg t1 r1 = ⟨dropKeys, hd⟩ := Fin.ext ((congrArg Fin.val r1_1).trans hw57v)
      obtain ⟨sPhy', k', hk', hs', hRel', hkeep'⟩ := hStoreGoto 4 t1 d _
        (by rw [hCEq]; simp [loadSlot, storeSymReg, storeSlot, setSlotAddr])
        (by rw [pt1, hpcPhy]) dt1 hValEq hNextLt
        (fun i hi => by
          have hlen : (loadSlot h24 r1 28 29).length = 4 := by simp [loadSlot, setSlotAddr]
          rw [hCEq, ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
      exact ⟨sPhy', 4 + k', by omega, steps_append ht1 hs', hsLog' ▸ hRel', hkeep'⟩
  | fixed op =>
      cases op with
      | imm d w =>
          have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.imm d w)) =
              [.imm r1 w] ++ (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))]) := by
            simp [compileSymInstrList]
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
          have hF0 : code[sPhy.pc]? = some (.imm r1 w) := by
            rw [hpcPhy]
            have h1 := hFetchAll 0 (by rw [hCEq]; simp [storeSymReg, storeSlot, setSlotAddr])
            rw [hCEq] at h1; simpa using h1
          obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
            step16_imm_at code inputPhy hF0 (by rw [hpcPhy]; exact hLtHere 1 (by decide))
          obtain ⟨sPhy', k', hk', hs', hRel', hkeep'⟩ := hStoreGoto 1 t1 d w
            (by rw [hCEq]; simp [storeSymReg, storeSlot, setSlotAddr])
            (by rw [pt1, hpcPhy]) dt1 r1_1 hNextLt
            (fun i hi => by
              rw [hCEq, show (1 : Nat) + i = ([Instr.imm r1 w] : List (Instr bits 16)).length + i from rfl,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
          exact ⟨sPhy', 1 + k', by omega, steps_append (Steps.cons ht1 (Steps.zero _)) hs', hsLog' ▸ hRel', hkeep'⟩
      | mov d x =>
          have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.mov d x)) =
              loadSymReg h24 r1 x ++ (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))]) := by
            simp [compileSymInstrList, List.append_assoc]
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
          have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSymReg h24 r1 x)[i]? := by
            intro i hi; rw [hpcPhy]
            have h1 := hFetchAll i (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]; omega)
            rw [hCEq] at h1
            rwa [List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; exact hi)] at h1
          obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
            run_loadSymReg inputPhy h24 h64 r1 x hF0 (by rw [hpcPhy]; exact hLtHere 4 (by decide)) (hRel.regs_agree x)
          obtain ⟨sPhy', k', hk', hs', hRel', hkeep'⟩ := hStoreGoto 4 t1 d (readReg sLog x)
            (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            (by rw [pt1, hpcPhy]) dt1 r1_1 hNextLt
            (fun i hi => by
              have hlen : (loadSymReg h24 r1 x).length = 4 := by simp [loadSymReg, loadSlot, setSlotAddr]
              rw [hCEq, ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
          exact ⟨sPhy', 4 + k', by omega, steps_append ht1 hs', hsLog' ▸ hRel', hkeep'⟩
      | shr1 d x =>
          have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.shr1 d x)) =
              loadSymReg h24 r1 x ++ [.shr1 r1 r1] ++ (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))]) := by
            simp [compileSymInstrList, List.append_assoc]
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
          have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSymReg h24 r1 x)[i]? := by
            intro i hi; rw [hpcPhy]
            have h1 := hFetchAll i (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]; omega)
            rw [hCEq, List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; exact hi)] at h1
            exact h1
          obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
            run_loadSymReg inputPhy h24 h64 r1 x hF0 (by rw [hpcPhy]; exact hLtHere 4 (by decide)) (hRel.regs_agree x)
          have hF4 : code[t1.pc]? = some (.shr1 r1 r1) := by
            rw [pt1, hpcPhy]
            have h1 := hFetchAll 4 (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            rw [hCEq] at h1; simpa [loadSymReg, loadSlot, setSlotAddr] using h1
          obtain ⟨t2, ht2, pt2, dt2, r2_1, _⟩ :=
            step16_shr1 code inputPhy hF4 (by rw [pt1, hpcPhy]; exact hLtHere 5 (by decide))
          obtain ⟨sPhy', k', hk', hs', hRel', hkeep'⟩ := hStoreGoto 5 t2 d (shr1Word (readReg sLog x))
            (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            (by omega) (dt2.trans dt1) (by rw [r2_1, r1_1]) hNextLt
            (fun i hi => by
              have hlen : (loadSymReg h24 r1 x ++ ([.shr1 r1 r1] : List (Instr bits 16))).length = 5 := by simp [loadSymReg, loadSlot, setSlotAddr]
              rw [hCEq, ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
          exact ⟨sPhy', 5 + k', by omega,
            steps_append (steps_append ht1 (Steps.cons ht2 (Steps.zero _))) hs', hsLog' ▸ hRel', hkeep'⟩
      | add d x y =>
          have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.add d x y)) =
              loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ [.add r1 r1 r2] ++
                (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))]) := by
            simp [compileSymInstrList, List.append_assoc]
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
          have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSymReg h24 r1 x)[i]? := by
            intro i hi; rw [hpcPhy]
            have h1 := hFetchAll i (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]; omega)
            rw [hCEq, List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; exact hi)] at h1
            exact h1
          obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
            run_loadSymReg inputPhy h24 h64 r1 x hF0 (by rw [hpcPhy]; exact hLtHere 4 (by decide)) (hRel.regs_agree x)
          have hF4 : ∀ i < 4, code[t1.pc + i]? = (loadSymReg h24 r2 y)[i]? := by
            intro i hi; rw [pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll (4 + i) (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]; omega)
            rw [hCEq] at h1
            have hlen : (loadSymReg h24 r1 x).length = 4 := by simp [loadSymReg, loadSlot, setSlotAddr]
            rw [List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
            exact h1
          obtain ⟨t2, ht2, pt2, dt2, r2_2, r2_k⟩ :=
            run_loadSymReg inputPhy h24 h64 r2 y hF4 (by rw [pt1, hpcPhy]; exact hLtHere 8 (by decide)) (by rw [dt1]; exact hRel.regs_agree y)
          have hF8 : code[t2.pc]? = some (.add r1 r1 r2) := by
            rw [pt2, pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll 8 (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            rw [hCEq] at h1; simpa [loadSymReg, loadSlot, setSlotAddr] using h1
          obtain ⟨t3, ht3, pt3, dt3, r3_1, _⟩ :=
            step16_add code inputPhy hF8 (by rw [pt2, pt1, hpcPhy]; exact hLtHere 9 (by decide))
          have hr3_eq : readReg t3 r1 = add (readReg sLog x) (readReg sLog y) := by
            rw [r3_1, r2_k r1 (by decide) (by decide), r1_1, r2_2]
          obtain ⟨sPhy', k', hk', hs', hRel', hkeep'⟩ := hStoreGoto 9 t3 d _
            (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            (by omega) (dt3.trans (dt2.trans dt1)) hr3_eq hNextLt
            (fun i hi => by
              have hlen : (loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ ([.add r1 r1 r2] : List (Instr bits 16))).length = 9 := by
                simp [loadSymReg, loadSlot, setSlotAddr]
              rw [hCEq, ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
          exact ⟨sPhy', 9 + k', by omega,
            steps_append (steps_append (steps_append ht1 ht2) (Steps.cons ht3 (Steps.zero _))) hs',
            hsLog' ▸ hRel', hkeep'⟩
      | sub d x y =>
          have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.sub d x y)) =
              loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ [.sub r1 r1 r2] ++
                (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))]) := by
            simp [compileSymInstrList, List.append_assoc]
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
          have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSymReg h24 r1 x)[i]? := by
            intro i hi; rw [hpcPhy]
            have h1 := hFetchAll i (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]; omega)
            rw [hCEq, List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; exact hi)] at h1
            exact h1
          obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
            run_loadSymReg inputPhy h24 h64 r1 x hF0 (by rw [hpcPhy]; exact hLtHere 4 (by decide)) (hRel.regs_agree x)
          have hF4 : ∀ i < 4, code[t1.pc + i]? = (loadSymReg h24 r2 y)[i]? := by
            intro i hi; rw [pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll (4 + i) (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]; omega)
            rw [hCEq] at h1
            have hlen : (loadSymReg h24 r1 x).length = 4 := by simp [loadSymReg, loadSlot, setSlotAddr]
            rw [List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
            exact h1
          obtain ⟨t2, ht2, pt2, dt2, r2_2, r2_k⟩ :=
            run_loadSymReg inputPhy h24 h64 r2 y hF4 (by rw [pt1, hpcPhy]; exact hLtHere 8 (by decide)) (by rw [dt1]; exact hRel.regs_agree y)
          have hF8 : code[t2.pc]? = some (.sub r1 r1 r2) := by
            rw [pt2, pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll 8 (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            rw [hCEq] at h1; simpa [loadSymReg, loadSlot, setSlotAddr] using h1
          obtain ⟨t3, ht3, pt3, dt3, r3_1, _⟩ :=
            step16_sub code inputPhy hF8 (by rw [pt2, pt1, hpcPhy]; exact hLtHere 9 (by decide))
          have hr3_eq : readReg t3 r1 = sub (readReg sLog x) (readReg sLog y) := by
            rw [r3_1, r2_k r1 (by decide) (by decide), r1_1, r2_2]
          obtain ⟨sPhy', k', hk', hs', hRel', hkeep'⟩ := hStoreGoto 9 t3 d _
            (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            (by omega) (dt3.trans (dt2.trans dt1)) hr3_eq hNextLt
            (fun i hi => by
              have hlen : (loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ ([.sub r1 r1 r2] : List (Instr bits 16))).length = 9 := by
                simp [loadSymReg, loadSlot, setSlotAddr]
              rw [hCEq, ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
          exact ⟨sPhy', 9 + k', by omega,
            steps_append (steps_append (steps_append ht1 ht2) (Steps.cons ht3 (Steps.zero _))) hs',
            hsLog' ▸ hRel', hkeep'⟩
      | band d x y =>
          have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.band d x y)) =
              loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ [.band r1 r1 r2] ++
                (storeSymReg h24 r1 d ++ [.goto (bodyBase + symStride * (sLog.pc + 1))]) := by
            simp [compileSymInstrList, List.append_assoc]
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
          have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSymReg h24 r1 x)[i]? := by
            intro i hi; rw [hpcPhy]
            have h1 := hFetchAll i (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]; omega)
            rw [hCEq, List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; exact hi)] at h1
            exact h1
          obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
            run_loadSymReg inputPhy h24 h64 r1 x hF0 (by rw [hpcPhy]; exact hLtHere 4 (by decide)) (hRel.regs_agree x)
          have hF4 : ∀ i < 4, code[t1.pc + i]? = (loadSymReg h24 r2 y)[i]? := by
            intro i hi; rw [pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll (4 + i) (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]; omega)
            rw [hCEq] at h1
            have hlen : (loadSymReg h24 r1 x).length = 4 := by simp [loadSymReg, loadSlot, setSlotAddr]
            rw [List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
            exact h1
          obtain ⟨t2, ht2, pt2, dt2, r2_2, r2_k⟩ :=
            run_loadSymReg inputPhy h24 h64 r2 y hF4 (by rw [pt1, hpcPhy]; exact hLtHere 8 (by decide)) (by rw [dt1]; exact hRel.regs_agree y)
          have hF8 : code[t2.pc]? = some (.band r1 r1 r2) := by
            rw [pt2, pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll 8 (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            rw [hCEq] at h1; simpa [loadSymReg, loadSlot, setSlotAddr] using h1
          obtain ⟨t3, ht3, pt3, dt3, r3_1, _⟩ :=
            step16_band code inputPhy hF8 (by rw [pt2, pt1, hpcPhy]; exact hLtHere 9 (by decide))
          have hr3_eq : readReg t3 r1 = band (readReg sLog x) (readReg sLog y) := by
            rw [r3_1, r2_k r1 (by decide) (by decide), r1_1, r2_2]
          obtain ⟨sPhy', k', hk', hs', hRel', hkeep'⟩ := hStoreGoto 9 t3 d _
            (by rw [hCEq]; simp [loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr])
            (by omega) (dt3.trans (dt2.trans dt1)) hr3_eq hNextLt
            (fun i hi => by
              have hlen : (loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++ ([.band r1 r1 r2] : List (Instr bits 16))).length = 9 := by
                simp [loadSymReg, loadSlot, setSlotAddr]
              rw [hCEq, ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
          exact ⟨sPhy', 9 + k', by omega,
            steps_append (steps_append (steps_append ht1 ht2) (Steps.cons ht3 (Steps.zero _))) hs',
            hsLog' ▸ hRel', hkeep'⟩
      | loadData d a =>
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          cases hRd : sLog.data[(readReg sLog a).val]? with
          | none => simp [hRd] at hStepLog
          | some val =>
              rw [hRd] at hStepLog
              obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
              have hAddrLt : (readReg sLog a).val < workCap :=
                Nat.lt_of_lt_of_eq (Array.getElem?_eq_some_iff.mp hRd).1 hLogDataSz
              have hF_lr : ∀ i < 50, code[bodyBase + symStride * sLog.pc + i]? =
                  (loadRegList h24 (bodyBase + symStride * sLog.pc) (bodyBase + symStride * (sLog.pc + 1)) postPC d a)[i]? := by
                intro i hi
                have hLenLR : (loadRegList h24 (bodyBase + symStride * sLog.pc)
                    (bodyBase + symStride * (sLog.pc + 1)) postPC d a).length = 50 := by
                  simp [loadRegList, loadSymReg, storeSymReg, loadSlot, storeSlot, setSlotAddr]
                have hi' : i < (compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.loadData d a))).length := by
                  simp only [compileSymInstrList]; omega
                exact hFetchAll i hi'
              obtain ⟨sPhy', k', hk', hs', hpc', hsz', d40', dk'⟩ :=
                run_loadRegList h24 hb24Lt inputPhy d a hF_lr hHere50 (hStepBound _ hNextLt) hRel rfl
                  rows hRowsLen hDesc hPackedDFit hRetFit hSpanFit val hRd (hOutside _ hAddrLt)
              refine ⟨sPhy', k', hk', hs', ?_, fun j hj => dk' j (by have := d.isLt; omega)⟩
              rw [hsLog']
              exact symRel_writeReg_of_storeSym hRel d val (sLog.pc + 1) hpc' hsz' d40' dk'
      | storeData a v =>
          have hSafe := hSafeStore a v rfl
          have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.storeData a v)) =
              loadSymReg h24 r1 a ++ loadSymReg h24 r2 v ++ loadSlot h24 r3 28 28 ++
                [.sub r1 r1 r3, .imm r3 (wLit h24 16), .add r1 r1 r3, .storeData r1 r2,
                 .goto (bodyBase + symStride * (sLog.pc + 1))] := by
            simp [compileSymInstrList, List.append_assoc]
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          have hInLog : (readReg sLog a).val < sLog.data.size := by
            by_cases h : (readReg sLog a).val < sLog.data.size
            · exact h
            · simp [dite_eq_right h] at hStepLog
          rw [dite_eq_left hInLog] at hStepLog
          obtain ⟨hNextLt, hsLog'⟩ := hAdvNext hStepLog
          have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSymReg h24 r1 a)[i]? := by
            intro i hi; rw [hpcPhy]
            have h1 := hFetchAll i (by rw [hCEq]; simp [loadSymReg, loadSlot, setSlotAddr]; omega)
            rw [hCEq, List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; exact hi)] at h1
            exact h1
          obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
            run_loadSymReg inputPhy h24 h64 r1 a hF0 (by rw [hpcPhy]; exact hLtHere 4 (by decide)) (hRel.regs_agree a)
          have hF4 : ∀ i < 4, code[t1.pc + i]? = (loadSymReg h24 r2 v)[i]? := by
            intro i hi; rw [pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll (4 + i) (by rw [hCEq]; simp [loadSymReg, loadSlot, setSlotAddr]; omega)
            rw [hCEq] at h1
            have hlen : (loadSymReg h24 r1 a).length = 4 := by simp [loadSymReg, loadSlot, setSlotAddr]
            rw [List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
            exact h1
          obtain ⟨t2, ht2, pt2, dt2, r2_2, r2_k⟩ :=
            run_loadSymReg inputPhy h24 h64 r2 v hF4 (by rw [pt1, hpcPhy]; exact hLtHere 8 (by decide)) (by rw [dt1]; exact hRel.regs_agree v)
          have hF8 : ∀ i < 4, code[t2.pc + i]? = (loadSlot h24 r3 28 28)[i]? := by
            intro i hi; rw [pt2, pt1, hpcPhy, show bodyBase + symStride * sLog.pc + 4 + 4 + i = bodyBase + symStride * sLog.pc + (8 + i) by omega]
            have h1 := hFetchAll (8 + i) (by rw [hCEq]; simp [loadSymReg, loadSlot, setSlotAddr]; omega)
            rw [hCEq] at h1
            have hlen : (loadSymReg h24 r1 a ++ loadSymReg h24 r2 v).length = 8 := by simp [loadSymReg, loadSlot, setSlotAddr]
            rw [List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
            exact h1
          obtain ⟨w56, hw56, hw56v⟩ := map_val_some_iff.mp hRel.slot56
          obtain ⟨t3, ht3, pt3, dt3, r3_3, r3_k⟩ :=
            run_loadSlot inputPhy h24 h64 r3 28 28 (by decide) (by decide) hF8
              (by rw [pt2, pt1, hpcPhy]; exact hLtHere 12 (by decide)) (by rw [dt2, dt1]; exact hw56)
          have hpc3Eq : t3.pc = bodyBase + symStride * sLog.pc + 12 := by omega
          have hAtTail : ∀ k (hk : k < 5), code[bodyBase + symStride * sLog.pc + (12 + k)]? =
              ([.sub r1 r1 r3, .imm r3 (wLit h24 16), .add r1 r1 r3, .storeData r1 r2,
                .goto (bodyBase + symStride * (sLog.pc + 1))] : List (Instr bits 16))[k]? := by
            intro k hk
            have h1 := hFetchAll (12 + k) (by rw [hCEq]; simp [loadSymReg, loadSlot, setSlotAddr]; omega)
            have hlen : (loadSymReg h24 r1 a ++ loadSymReg h24 r2 v ++ loadSlot h24 r3 28 28).length = 12 := by
              simp [loadSymReg, loadSlot, setSlotAddr]
            rw [hCEq, ← hlen] at h1
            rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
          obtain ⟨t4, ht4, pt4, dt4, r4_1, r4_k⟩ :=
            step16_sub code inputPhy (by rw [hpc3Eq]; exact hAtTail 0 (by decide)) (by rw [hpc3Eq]; exact hLtHere 13 (by decide))
          have ht4_1v : (readReg t4 r1).val = (readReg sLog a).val - boardBase := by
            rw [r4_1, sub_val, r3_k r1 (by decide) (by decide), r2_k r1 (by decide) (by decide), r1_1, r3_3, hw56v]
            have hSubLt : (readReg sLog a).val - boardBase < 2 ^ bits := by omega
            rw [show 2 ^ bits + (readReg sLog a).val - boardBase = 2 ^ bits + ((readReg sLog a).val - boardBase) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hSubLt]
          obtain ⟨t5, ht5, pt5, dt5, r5_3, r5_k⟩ :=
            step16_imm_at code inputPhy (by rw [pt4, hpc3Eq]; exact hAtTail 1 (by decide)) (by rw [pt4, hpc3Eq]; exact hLtHere 14 (by decide))
          obtain ⟨t6, ht6, pt6, dt6, r6_1, r6_k⟩ :=
            step16_add code inputPhy (by rw [pt5, pt4, hpc3Eq]; exact hAtTail 2 (by decide)) (by rw [pt5, pt4, hpc3Eq]; exact hLtHere 15 (by decide))
          have ht6_1v : (readReg t6 r1).val = 16 + ((readReg sLog a).val - boardBase) := by
            rw [r6_1, r5_k r1 (by decide), r5_3]
            exact (add_no_wrap _ _ (by rw [ht4_1v]; simp only [wLit, Fin.val_mk]; have := pow2_ge_32_of_gt_24 h24; omega)).trans
              (by rw [ht4_1v]; simp [wLit]; omega)
          have ht6_2 : readReg t6 r2 = readReg sLog v := by
            rw [r6_k r2 (by decide), r5_k r2 (by decide), r4_k r2 (by decide), r3_k r2 (by decide) (by decide), r2_2]
          have ht6_data : t6.data = sPhy.data := dt6.trans (dt5.trans (dt4.trans (dt3.trans (dt2.trans dt1))))
          obtain ⟨t7, ht7, pt7, _, sz7, d7_at, d7_k⟩ :=
            step16_storeData code inputPhy (by rw [pt6, pt5, pt4, hpc3Eq]; exact hAtTail 3 (by decide))
              (by rw [pt6, pt5, pt4, hpc3Eq]; exact hLtHere 16 (by decide))
              (by rw [ht6_1v, ht6_data, hRel.phy_size]; omega)
          obtain ⟨t8, ht8, pt8, dt8, _⟩ :=
            step16_goto code inputPhy (by rw [pt7, pt6, pt5, pt4, hpc3Eq]; exact hAtTail 4 (by decide)) (hStepBound _ hNextLt)
          have ht8_sz : t8.data.size = 64 := by rw [dt8, sz7, ht6_data, hRel.phy_size]
          have hKeep : ∀ j, j ≠ 16 + ((readReg sLog a).val - boardBase) → t8.data[j]? = sPhy.data[j]? := by
            intro j hj; rw [dt8, d7_k j (by rw [ht6_1v]; exact hj), ht6_data]
          refine ⟨t8, 17, by decide,
            steps_append (steps_append (steps_append ht1 ht2) ht3)
              (Steps.cons ht4 (Steps.cons ht5 (Steps.cons ht6 (Steps.cons ht7 (Steps.cons ht8 (Steps.zero _)))))),
            ?_, fun j hj => hKeep j (by omega)⟩
          rw [hsLog']
          refine ⟨pt8, ht8_sz, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro k hk
            by_cases hHit : k = (readReg sLog a).val - boardBase
            · rw [hHit, dt8, ← ht6_1v, d7_at, ht6_2]
              have hEqAddr : boardBase + ((readReg sLog a).val - boardBase) = (readReg sLog a).val := by omega
              rw [hEqAddr]
              change _ = (sLog.data.set (readReg sLog a).val (readReg sLog v) hInLog)[(readReg sLog a).val]?
              rw [Array.getElem?_set_self]
            · rw [hKeep (16 + k) (by omega), hRel.board_agree k hk]
              change _ = (sLog.data.set (readReg sLog a).val (readReg sLog v) hInLog)[boardBase + k]?
              rw [Array.getElem?_set_ne hInLog (by omega)]
          · intro r; rw [hKeep (40 + r.val) (by omega), hRel.regs_agree r]; rfl
          · rw [hKeep 56 (by omega)]; exact hRel.slot56
          · rw [hKeep 57 (by omega)]; exact hRel.slot57
          · rw [hKeep 58 (by omega)]; exact hRel.slot58
          · rw [hKeep 59 (by omega)]; exact hRel.slot59
      | branchLt x y t f =>
          simp only [symJumpsOk] at hJumps
          have hCEq : compileSymInstrList h24 bodyBase postPC sLog.pc (.fixed (.branchLt x y t f)) =
              loadSymReg h24 r1 x ++ loadSymReg h24 r2 y ++
                [.branchLt r1 r2 (bodyBase + symStride * t) (bodyBase + symStride * f)] := by
            simp [compileSymInstrList, List.append_assoc]
          have hF0 : ∀ i < 4, code[sPhy.pc + i]? = (loadSymReg h24 r1 x)[i]? := by
            intro i hi; rw [hpcPhy]
            have h1 := hFetchAll i (by rw [hCEq]; simp [loadSymReg, loadSlot, setSlotAddr]; omega)
            rw [hCEq, List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; exact hi)] at h1
            exact h1
          obtain ⟨t1, ht1, pt1, dt1, r1_1, _⟩ :=
            run_loadSymReg inputPhy h24 h64 r1 x hF0 (by rw [hpcPhy]; exact hLtHere 4 (by decide)) (hRel.regs_agree x)
          have hF4 : ∀ i < 4, code[t1.pc + i]? = (loadSymReg h24 r2 y)[i]? := by
            intro i hi; rw [pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll (4 + i) (by rw [hCEq]; simp [loadSymReg, loadSlot, setSlotAddr]; omega)
            rw [hCEq] at h1
            have hlen : (loadSymReg h24 r1 x).length = 4 := by simp [loadSymReg, loadSlot, setSlotAddr]
            rw [List.getElem?_append_left (by simp [loadSymReg, loadSlot, setSlotAddr]; omega),
              ← hlen, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
            exact h1
          obtain ⟨t2, ht2, pt2, dt2, r2_2, r2_k⟩ :=
            run_loadSymReg inputPhy h24 h64 r2 y hF4 (by rw [pt1, hpcPhy]; exact hLtHere 8 (by decide)) (by rw [dt1]; exact hRel.regs_agree y)
          have hF8 : code[t2.pc]? = some (.branchLt r1 r2 (bodyBase + symStride * t) (bodyBase + symStride * f)) := by
            rw [pt2, pt1, hpcPhy, Nat.add_assoc]
            have h1 := hFetchAll 8 (by rw [hCEq]; simp [loadSymReg, loadSlot, setSlotAddr])
            rw [hCEq] at h1; simpa [loadSymReg, loadSlot, setSlotAddr] using h1
          have ht2_1 : readReg t2 r1 = readReg sLog x := (r2_k r1 (by decide) (by decide)).trans r1_1
          have ht2_data : t2.data = sPhy.data := dt2.trans dt1
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          by_cases hCond : (readReg sLog x).val < (readReg sLog y).val
          · have hLtb : ltb (readReg sLog x) (readReg sLog y) = true := by rw [ltb_eq_true]; exact hCond
            rw [hLtb] at hStepLog
            obtain ⟨_, hsLog'⟩ := hAdvNext hStepLog
            obtain ⟨t3, ht3, pt3, dt3, _⟩ :=
              step16_branchLt_true code inputPhy hF8 (by rw [ht2_1, r2_2]; exact hCond) (hStepBound t hJumps.1)
            have hDataEq : t3.data = sPhy.data := dt3.trans ht2_data
            refine ⟨t3, 9, by decide, steps_append (steps_append ht1 ht2) (Steps.cons ht3 (Steps.zero _)), ?_,
              fun j _ => by rw [hDataEq]⟩
            rw [hsLog']
            exact ⟨pt3, by rw [hDataEq]; exact hRel.phy_size,
              fun k hk => by rw [hDataEq]; exact hRel.board_agree k hk,
              fun r => by rw [hDataEq]; exact hRel.regs_agree r,
              by rw [hDataEq]; exact hRel.slot56, by rw [hDataEq]; exact hRel.slot57,
              by rw [hDataEq]; exact hRel.slot58, by rw [hDataEq]; exact hRel.slot59⟩
          · have hLtb : ltb (readReg sLog x) (readReg sLog y) = false := by
              cases h : ltb (readReg sLog x) (readReg sLog y) with
              | false => rfl
              | true => rw [ltb_eq_true] at h; exact absurd h hCond
            rw [hLtb] at hStepLog
            obtain ⟨_, hsLog'⟩ := hAdvNext hStepLog
            obtain ⟨t3, ht3, pt3, dt3, _⟩ :=
              step16_branchLt_false code inputPhy hF8 (by rw [ht2_1, r2_2]; exact hCond) (hStepBound f hJumps.2)
            have hDataEq : t3.data = sPhy.data := dt3.trans ht2_data
            refine ⟨t3, 9, by decide, steps_append (steps_append ht1 ht2) (Steps.cons ht3 (Steps.zero _)), ?_,
              fun j _ => by rw [hDataEq]⟩
            rw [hsLog']
            exact ⟨pt3, by rw [hDataEq]; exact hRel.phy_size,
              fun k hk => by rw [hDataEq]; exact hRel.board_agree k hk,
              fun r => by rw [hDataEq]; exact hRel.regs_agree r,
              by rw [hDataEq]; exact hRel.slot56, by rw [hDataEq]; exact hRel.slot57,
              by rw [hDataEq]; exact hRel.slot58, by rw [hDataEq]; exact hRel.slot59⟩
      | goto dest =>
          simp only [symJumpsOk] at hJumps
          simp only [hAtLog, SymInstr.eval, step, Bind.bind, Option.bind] at hStepLog
          obtain ⟨_, hsLog'⟩ := hAdvNext hStepLog
          have hF0 : code[sPhy.pc]? = some (.goto (bodyBase + symStride * dest)) := by
            rw [hpcPhy]
            have h1 := hFetchAll 0 (by simp [compileSymInstrList])
            simpa [compileSymInstrList] using h1
          obtain ⟨t1, ht1, pt1, dt1, _⟩ := step16_goto code inputPhy hF0 (hStepBound dest hJumps)
          refine ⟨t1, 1, by decide, Steps.cons ht1 (Steps.zero _), ?_, fun j _ => by rw [dt1]⟩
          rw [hsLog']
          exact ⟨pt1, by rw [dt1]; exact hRel.phy_size,
            fun k hk => by rw [dt1]; exact hRel.board_agree k hk,
            fun r => by rw [dt1]; exact hRel.regs_agree r,
            by rw [dt1]; exact hRel.slot56, by rw [dt1]; exact hRel.slot57,
            by rw [dt1]; exact hRel.slot58, by rw [dt1]; exact hRel.slot59⟩
      | halt => exact absurd rfl hNotHalt
      | loadInput d a => exact absurd rfl (hNoLoad d a)

private theorem step_symCompile_arr {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) {boardBase dropKeys packedD packedV : Nat}
    (hb : boardBase + 24 ≤ 2 ^ bits) (hb24Lt : boardBase + 24 < 2 ^ bits)
    (hd : dropKeys < 2 ^ bits)
    {code : Program (layout16 bits phyInCap 64 hiPhy h64)}
    (inputPhy : Input (layout16 bits phyInCap 64 hiPhy h64))
    (inputLog : Input (outerLayout bits logInCap workCap hiLog hw))
    (base : Nat)
    (src : Array (SymInstr bits))
    (hSrcLen : src.size = symLookupLen)
    (hBody : CodeAt code (symBodyArray h24 (base + preludeLen) ((base + preludeLen) + symStride * symLookupLen) src) (base + preludeLen))
    {sLog sLog' : State (outerLayout bits logInCap workCap hiLog hw)}
    {sPhy : State (layout16 bits phyInCap 64 hiPhy h64)}
    (hRel : SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV sLog sPhy)
    (rows : List Span) (hRowsLen : rows.length = 8)
    (hDesc : Descriptors inputPhy.words packedD rows)
    (hPackedDFit : packedD + 16 < 2 ^ bits)
    (hRetFit : packedV + payloadWords rows ≤ inputPhy.words.size)
    (hSpanFit : ∀ sp ∈ rows, sp.start + sp.words < 2 ^ bits)
    (hOutside : ∀ j < workCap, j < boardBase ∨ boardBase + 24 ≤ j →
      sLog.data[j]? = some (initialQueryWord inputPhy.words rows packedV j))
    (hPCBound : sLog.pc < src.size)
    (hNotHalt : src[sLog.pc]? ≠ some (.fixed .halt))
    (hNoLoad : SymInstrNoLoadInput (src[sLog.pc]'hPCBound))
    (hSafeStore : ∀ a v,
      (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd))[sLog.pc]? =
        some (.storeData a v) →
      boardBase ≤ (readReg sLog a).val ∧ (readReg sLog a).val < boardBase + 24)
    (hJumps : ∀ op, src[sLog.pc]? = some op → symJumpsOk symLookupLen op)
    (hStepLog : step (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)) inputLog sLog = some (.next sLog')) :
    ∃ sPhy' k, k ≤ 120 ∧ Steps code inputPhy k sPhy sPhy' ∧
      SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV sLog' sPhy' ∧
      (∀ j, j < 16 ∨ 56 ≤ j → sPhy'.data[j]? = sPhy.data[j]?) := by
  have hCodeBound : (base + preludeLen) + symStride * symLookupLen ≤ code.size := by
    have h1 := hBody.1; rw [symBodyArray_size, hSrcLen] at h1; exact h1
  have hLogSize : (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)).size = symLookupLen := by
    rw [Array.size_map, hSrcLen]
  have hAtLog : (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd))[sLog.pc]? =
      some ((src[sLog.pc]'hPCBound).eval boardBase dropKeys hb hd) := by
    rw [Array.getElem?_map, Array.getElem?_eq_getElem hPCBound]
    rfl
  have hFetchAll : ∀ i < (compileSymInstrList h24 (base + preludeLen) ((base + preludeLen) + symStride * symLookupLen)
      sLog.pc (src[sLog.pc]'hPCBound)).length,
      code[(base + preludeLen) + symStride * sLog.pc + i]? =
        (compileSymInstrList h24 (base + preludeLen) ((base + preludeLen) + symStride * symLookupLen)
          sLog.pc (src[sLog.pc]'hPCBound))[i]? := by
    intro i hi
    rw [codeAt_compileSymInstr h24 hBody hPCBound hi, List.getElem?_eq_getElem hi]
  exact step_symCompile_ins h24 hb hb24Lt hd inputPhy inputLog (base + preludeLen) hCodeBound hRel
    rows hRowsLen hDesc hPackedDFit hRetFit hSpanFit hOutside
    (src[sLog.pc]'hPCBound)
    (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd))
    hLogSize hAtLog hFetchAll (by rw [← hSrcLen]; exact hPCBound)
    (fun h => hNotHalt (by rw [Array.getElem?_eq_getElem hPCBound, h]))
    (fun d a h => by have hn := hNoLoad; rw [h] at hn; exact hn)
    (fun a v h => hSafeStore a v (by rw [hAtLog]; exact congrArg some h))
    (hJumps _ (Array.getElem?_eq_getElem hPCBound))
    hStepLog

private theorem step_symCompile {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) {boardBase dropKeys packedD packedV : Nat}
    (hb : boardBase + 24 ≤ 2 ^ bits) (hb24Lt : boardBase + 24 < 2 ^ bits)
    (hd : dropKeys < 2 ^ bits)
    {code : Program (layout16 bits phyInCap 64 hiPhy h64)}
    (inputPhy : Input (layout16 bits phyInCap 64 hiPhy h64))
    (inputLog : Input (outerLayout bits logInCap workCap hiLog hw))
    {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base)
    {sLog sLog' : State (outerLayout bits logInCap workCap hiLog hw)}
    {sPhy : State (layout16 bits phyInCap 64 hiPhy h64)}
    (hRel : SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV sLog sPhy)
    (rows : List Span) (hRowsLen : rows.length = 8)
    (hDesc : Descriptors inputPhy.words packedD rows)
    (hPackedDFit : packedD + 16 < 2 ^ bits)
    (hRetFit : packedV + payloadWords rows ≤ inputPhy.words.size)
    (hSpanFit : ∀ sp ∈ rows, sp.start + sp.words < 2 ^ bits)
    (hOutside : ∀ j < workCap, j < boardBase ∨ boardBase + 24 ≤ j →
      sLog.data[j]? = some (initialQueryWord inputPhy.words rows packedV j))
    (hPCBound : sLog.pc < (symLookupPhase (wide28_of_gt_24 h24)).code.size)
    (hNotHalt : (symLookupPhase (wide28_of_gt_24 h24)).code[sLog.pc]? ≠ some (.fixed .halt))
    (hSafeStore : ∀ a v,
      ((symLookupPhase (wide28_of_gt_24 h24)).code.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd))[sLog.pc]? =
        some (.storeData a v) →
      boardBase ≤ (readReg sLog a).val ∧ (readReg sLog a).val < boardBase + 24)
    (hJumps : ∀ op, (symLookupPhase (wide28_of_gt_24 h24)).code[sLog.pc]? = some op → symJumpsOk symLookupLen op)
    (hStepLog : step ((symLookupPhase (wide28_of_gt_24 h24)).code.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)) inputLog sLog = some (.next sLog')) :
    ∃ sPhy' k, k ≤ 120 ∧ Steps code inputPhy k sPhy sPhy' ∧
      SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV sLog' sPhy' ∧
      (∀ j, j < 16 ∨ 56 ≤ j → sPhy'.data[j]? = sPhy.data[j]?) :=
  step_symCompile_arr h24 hb hb24Lt hd inputPhy inputLog base
    (symLookupPhase (wide28_of_gt_24 h24)).code
    (symLookupPhase_size (wide28_of_gt_24 h24))
    (codeAt_uniform_body h24 hCode)
    hRel rows hRowsLen hDesc hPackedDFit hRetFit hSpanFit hOutside
    hPCBound hNotHalt
    (symLookupPhase_noLoadInput (wide28_of_gt_24 h24) sLog.pc hPCBound)
    hSafeStore hJumps hStepLog

private theorem steps_of_run {bits : Nat} {L : Layout bits}
    {code : Program L} {input : Input L} :
    ∀ {fuel : Nat} {s t : State L} {w : Nat},
      run code input fuel s = some ⟨t, w⟩ →
      0 < w ∧ Steps code input (w - 1) s t ∧ code[t.pc]? = some .halt
  | 0, _, _, _, h => by simp [run] at h
  | fuel + 1, s, t, w, h => by
      cases hs : step code input s with
      | none => simp [run, hs] at h
      | some out =>
          cases out with
          | halted u =>
              have hEq : (⟨u, 1⟩ : Result L) = ⟨t, w⟩ := by simpa [run, hs] using h
              cases hEq
              have hAt : code[s.pc]? = some .halt ∧ t = s := by
                cases hc : code[s.pc]? with
                | none => simp [step, hc] at hs
                | some ins =>
                    cases ins <;> simp only [step, Bind.bind, Option.bind, hc] at hs
                    case halt => exact ⟨rfl, (Transition.halted.inj (Option.some.inj hs)).symm⟩
                    case loadInput dst addr =>
                      cases hrd : input.words[(readReg s addr).val]? <;> simp [hrd] at hs
                      unfold advance at hs; split at hs <;> cases hs
                    case loadData dst addr =>
                      cases hrd : s.data[(readReg s addr).val]? <;> simp [hrd] at hs
                      unfold advance at hs; split at hs <;> cases hs
                    case storeData addr src =>
                      by_cases hlt : (readReg s addr).val < s.data.size <;> simp [hlt] at hs
                      unfold advance at hs; split at hs <;> cases hs
                    case branchLt x y tt ff =>
                      cases hlt : ltb (readReg s x) (readReg s y) <;> simp [hlt] at hs <;>
                        (unfold advance at hs; split at hs <;> cases hs)
                    all_goals (unfold advance at hs; split at hs <;> cases hs)
              refine ⟨by decide, by rw [hAt.2]; exact Steps.zero _, by rw [hAt.2]; exact hAt.1⟩
          | next m =>
              cases hRest : run code input fuel m with
              | none => simp [run, hs, hRest] at h
              | some q =>
                  have hEq : { q with executed := q.executed + 1 } = ⟨t, w⟩ := by
                    simpa [run, hs, hRest] using h
                  rcases q with ⟨qt, qw⟩
                  cases hEq
                  obtain ⟨hqPos, hSteps, hHalt⟩ := steps_of_run hRest
                  exact ⟨by omega, by rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hqPos]; exact Steps.cons hs hSteps, hHalt⟩

private theorem run_symBody_prefix_arr {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) {boardBase dropKeys packedD packedV : Nat}
    (hb : boardBase + 24 ≤ 2 ^ bits) (hb24Lt : boardBase + 24 < 2 ^ bits)
    (hd : dropKeys < 2 ^ bits)
    {code : Program (layout16 bits phyInCap 64 hiPhy h64)}
    (inputPhy : Input (layout16 bits phyInCap 64 hiPhy h64))
    (inputLog : Input (outerLayout bits logInCap workCap hiLog hw))
    (base : Nat)
    (src : Array (SymInstr bits))
    (hSrcLen : src.size = symLookupLen)
    (hBody : CodeAt code (symBodyArray h24 (base + preludeLen) ((base + preludeLen) + symStride * symLookupLen) src) (base + preludeLen))
    (rows : List Span) (hRowsLen : rows.length = 8)
    (hDesc : Descriptors inputPhy.words packedD rows)
    (hPackedDFit : packedD + 16 < 2 ^ bits)
    (hRetFit : packedV + payloadWords rows ≤ inputPhy.words.size)
    (hSpanFit : ∀ sp ∈ rows, sp.start + sp.words < 2 ^ bits)
    (sLog0 : State (outerLayout bits logInCap workCap hiLog hw))
    (hOut0 : ∀ j < workCap, j < boardBase ∨ boardBase + 24 ≤ j →
      sLog0.data[j]? = some (initialQueryWord inputPhy.words rows packedV j))
    (hJumpsAll : ∀ i (hi : i < src.size), symJumpsOk src.size src[i])
    (hNoLoadAll : SymNoLoadInput src)
    (hRunSafe : ∀ k (t : State (outerLayout bits logInCap workCap hiLog hw)),
      Steps (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)) inputLog k sLog0 t →
      t.pc < src.size ∧ BoardStateFrame boardBase sLog0 t ∧
        ∀ a v, (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd))[t.pc]? = some (.storeData a v) →
          boardBase ≤ (reg t a).val ∧ (reg t a).val < boardBase + 24) :
    ∀ {m i : Nat} {sCur tLog : State (outerLayout bits logInCap workCap hiLog hw)}
      {sPhyCur : State (layout16 bits phyInCap 64 hiPhy h64)},
      Steps (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)) inputLog i sLog0 sCur →
      Steps (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)) inputLog m sCur tLog →
      SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV sCur sPhyCur →
      ∃ sPhyT k, k ≤ 120 * m ∧ Steps code inputPhy k sPhyCur sPhyT ∧
        SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV tLog sPhyT ∧
        (∀ j, j < 16 ∨ 56 ≤ j → sPhyT.data[j]? = sPhyCur.data[j]?) := by
  intro m i sCur tLog sPhyCur hReach hRem hRelCur
  induction hRem generalizing i sPhyCur with
  | zero s =>
      exact ⟨sPhyCur, 0, by simp, Steps.zero _, hRelCur, fun _ _ => rfl⟩
  | @cons m' sA sB sC hStep hRest ih =>
      obtain ⟨hPCLt, hFrame, hStoreSafe⟩ := hRunSafe i sA hReach
      have hNotHalt : src[sA.pc]? ≠ some (.fixed .halt) := by
        intro hEq
        have hMap : (src.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd))[sA.pc]? =
            some .halt := by
          rw [Array.getElem?_map, hEq]; rfl
        rw [step] at hStep
        simp only [hMap, Bind.bind, Option.bind] at hStep
        cases hStep
      have hOutside : ∀ j < workCap, j < boardBase ∨ boardBase + 24 ≤ j →
          sA.data[j]? = some (initialQueryWord inputPhy.words rows packedV j) := by
        intro j hjOut hjRange
        rw [hFrame j hjRange]
        exact hOut0 j hjOut hjRange
      obtain ⟨sPhyB, k1, hk1, hPhy1, hRelB, hKeep1⟩ :=
        step_symCompile_arr h24 hb hb24Lt hd inputPhy inputLog base src hSrcLen hBody
          hRelCur rows hRowsLen hDesc hPackedDFit hRetFit hSpanFit hOutside
          hPCLt hNotHalt (hNoLoadAll sA.pc hPCLt) hStoreSafe
          (fun op hop => by
            have hj := hJumpsAll sA.pc hPCLt
            rw [Array.getElem?_eq_getElem hPCLt] at hop
            cases hop
            rw [hSrcLen] at hj; exact hj) hStep
      have hReachB := steps_append hReach (Steps.cons hStep (Steps.zero _))
      obtain ⟨sPhyT, k2, hk2, hPhy2, hRelT, hKeep2⟩ := ih hReachB hRelB
      refine ⟨sPhyT, k1 + k2, by rw [Nat.mul_succ]; omega, steps_append hPhy1 hPhy2, hRelT,
        fun j hj => (hKeep2 j hj).trans (hKeep1 j hj)⟩

private theorem run_symBody_prefix {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) {boardBase dropKeys packedD packedV : Nat}
    (hb : boardBase + 24 ≤ 2 ^ bits) (hb24Lt : boardBase + 24 < 2 ^ bits)
    (hd : dropKeys < 2 ^ bits)
    (hBoardLo : 22 ≤ boardBase) (hBoardHi : boardBase + 24 ≤ workCap)
    {code : Program (layout16 bits phyInCap 64 hiPhy h64)}
    (inputPhy : Input (layout16 bits phyInCap 64 hiPhy h64))
    (inputLog : Input (outerLayout bits logInCap workCap hiLog hw))
    {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base)
    (rows : List Span) (hRowsLen : rows.length = 8)
    (hDesc : Descriptors inputPhy.words packedD rows)
    (hPackedDFit : packedD + 16 < 2 ^ bits)
    (hRetFit : packedV + payloadWords rows ≤ inputPhy.words.size)
    (hSpanFit : ∀ sp ∈ rows, sp.start + sp.words < 2 ^ bits)
    (sLog0 : State (outerLayout bits logInCap workCap hiLog hw))
    (h20 : (sLog0.data[20]?).map Fin.val = some (boardBase + 8))
    (h21 : (sLog0.data[21]?).map Fin.val = some (boardBase + 8))
    (hs0pc : sLog0.pc = 0)
    (hOut0 : ∀ j < workCap, j < boardBase ∨ boardBase + 24 ≤ j →
      sLog0.data[j]? = some (initialQueryWord inputPhy.words rows packedV j)) :
    ∀ {m i : Nat} {sCur tLog : State (outerLayout bits logInCap workCap hiLog hw)}
      {sPhyCur : State (layout16 bits phyInCap 64 hiPhy h64)},
      Steps ((symLookupPhase (wide28_of_gt_24 h24)).code.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)) inputLog i sLog0 sCur →
      Steps ((symLookupPhase (wide28_of_gt_24 h24)).code.map (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)) inputLog m sCur tLog →
      SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV sCur sPhyCur →
      ∃ sPhyT k, k ≤ 120 * m ∧ Steps code inputPhy k sPhyCur sPhyT ∧
        SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV tLog sPhyT ∧
        (∀ j, j < 16 ∨ 56 ≤ j → sPhyT.data[j]? = sPhyCur.data[j]?) :=
  run_symBody_prefix_arr h24 hb hb24Lt hd inputPhy inputLog base
    (symLookupPhase (wide28_of_gt_24 h24)).code
    (symLookupPhase_size (wide28_of_gt_24 h24))
    (codeAt_uniform_body h24 hCode)
    rows hRowsLen hDesc hPackedDFit hRetFit hSpanFit sLog0 hOut0
    (symLookupPhase_boardSafe (wide28_of_gt_24 h24)).2.2.1
    (symLookupPhase_noLoadInput (wide28_of_gt_24 h24))
    ((symLookupPhase_boardSafe (wide28_of_gt_24 h24)).2.2.2 hb hd hBoardLo hBoardHi inputLog sLog0 h20 h21 hs0pc)

private theorem symEval_eq_halt_iff {bits inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {boardBase dropKeys : Nat} (hb : boardBase + 24 ≤ 2 ^ bits) (hd : dropKeys < 2 ^ bits)
    {x : SymInstr bits} :
    symEval (hi := hi) (hw := hw) boardBase dropKeys hb hd x = .halt → x = .fixed .halt := by
  cases x with
  | fixed op => cases op <;> simp [symEval, SymInstr.eval]
  | immBoard _ _ _ => simp [symEval, SymInstr.eval]
  | immDropKeys _ => simp [symEval, SymInstr.eval]

private theorem halt_goto_at_sym {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    {bodyBase postPC pc : Nat} (src : Array (SymInstr bits))
    (hBody : CodeAt code (symBodyArray h24 bodyBase postPC src) bodyBase)
    (hpc : pc < src.size) (hHalt : src[pc]? = some (.fixed .halt)) :
    code[bodyBase + symStride * pc]? = some (.goto postPC) := by
  have hElem : src[pc] = .fixed .halt :=
    Option.some.inj ((Array.getElem?_eq_getElem hpc).symm.trans hHalt)
  have h1 := codeAt_compileSymInstr h24 hBody hpc (j := 0) (by simp only [hElem, compileSymInstrList]; exact Nat.zero_lt_succ _)
  simp only [hElem, compileSymInstrList, Nat.add_zero] at h1
  exact h1

theorem run_symBody {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) {boardBase dropKeys packedD packedV : Nat}
    (hb : boardBase + 24 ≤ 2 ^ bits) (hb24Lt : boardBase + 24 < 2 ^ bits)
    (hd : dropKeys < 2 ^ bits)
    (hBoardLo : 22 ≤ boardBase) (hBoardHi : boardBase + 24 ≤ workCap)
    {code : Program (layout16 bits phyInCap 64 hiPhy h64)}
    (inputPhy : Input (layout16 bits phyInCap 64 hiPhy h64))
    (inputLog : Input (outerLayout bits logInCap workCap hiLog hw))
    {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base)
    (rows : List Span) (hRowsLen : rows.length = 8)
    (hDesc : Descriptors inputPhy.words packedD rows)
    (hPackedDFit : packedD + 16 < 2 ^ bits)
    (hRetFit : packedV + payloadWords rows ≤ inputPhy.words.size)
    (hSpanFit : ∀ sp ∈ rows, sp.start + sp.words < 2 ^ bits)
    (sLog0 tLog : State (outerLayout bits logInCap workCap hiLog hw))
    (sPhy0 : State (layout16 bits phyInCap 64 hiPhy h64))
    (hRel0 : SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV sLog0 sPhy0)
    (h20 : (sLog0.data[20]?).map Fin.val = some (boardBase + 8))
    (h21 : (sLog0.data[21]?).map Fin.val = some (boardBase + 8))
    (hs0pc : sLog0.pc = 0)
    (hOut0 : ∀ j < workCap, j < boardBase ∨ boardBase + 24 ≤ j →
      sLog0.data[j]? = some (initialQueryWord inputPhy.words rows packedV j))
    {fuel work : Nat}
    (hRun : run ((symLookupPhase (wide28_of_gt_24 h24)).code.map
      (symEval (hi := hiLog) (hw := hw) boardBase dropKeys hb hd)) inputLog fuel sLog0 = some ⟨tLog, work⟩) :
    ∃ sPhyT k, k ≤ 120 * work ∧
      Steps code inputPhy k sPhy0 sPhyT ∧
      sPhyT.pc = base + preludeLen + symStride * symLookupLen ∧
      sPhyT.data.size = 64 ∧
      (∀ r : Fin 16, sPhyT.data[40 + r.val]? = some (readReg tLog r)) ∧
      (∀ j, j < 16 ∨ 56 ≤ j → sPhyT.data[j]? = sPhy0.data[j]?) := by
  obtain ⟨hwPos, hStepsLog, hHaltLog⟩ := steps_of_run hRun
  obtain ⟨sPhyPre, k1, hk1, hPhyPre, hRelPre, hKeepPre⟩ :=
    run_symBody_prefix h24 hb hb24Lt hd hBoardLo hBoardHi inputPhy inputLog hCode rows hRowsLen hDesc
      hPackedDFit hRetFit hSpanFit sLog0 h20 h21 hs0pc hOut0 (Steps.zero _) hStepsLog hRel0
  have hBS := symLookupPhase_boardSafe (wide28_of_gt_24 h24)
  obtain ⟨hPCLt, _, _⟩ := hBS.2.2.2 hb hd hBoardLo hBoardHi inputLog sLog0 h20 h21 hs0pc (work - 1) tLog hStepsLog
  have hSrcLen : (symLookupPhase (wide28_of_gt_24 h24)).code.size = symLookupLen :=
    symLookupPhase_size (wide28_of_gt_24 h24)
  have hHaltSym : (symLookupPhase (wide28_of_gt_24 h24)).code[tLog.pc]? = some (.fixed .halt) := by
    rw [Array.getElem?_eq_getElem hPCLt]
    rw [Array.getElem?_map, Array.getElem?_eq_getElem hPCLt] at hHaltLog
    exact congrArg some (symEval_eq_halt_iff hb hd (Option.some.inj hHaltLog))
  let postPC := base + preludeLen + symStride * symLookupLen
  have hF_halt : code[sPhyPre.pc]? = some (.goto postPC) := by
    rw [hRelPre.pc_eq]
    exact halt_goto_at_sym h24 (symLookupPhase (wide28_of_gt_24 h24)).code
      (codeAt_uniform_body h24 hCode) hPCLt hHaltSym
  have hPostBound : postPC < code.size := by
    have h1 := (codeAt_uniform_postlude h24 hCode).1
    rw [List.size_toArray, postludeList_length, postludeLen] at h1
    omega
  obtain ⟨sPhyT, htHalt, ptT, dtT, _⟩ := step16_goto code inputPhy hF_halt hPostBound
  refine ⟨sPhyT, k1 + 1, by omega, steps_append hPhyPre (Steps.cons htHalt (Steps.zero _)),
    ptT, by rw [dtT]; exact hRelPre.phy_size,
    fun r => by rw [dtT]; exact hRelPre.regs_agree r,
    fun j hj => by rw [dtT]; exact hKeepPre j hj⟩

end BodySimulation

/-! ### 5. M1 Uniform Quotient Query Entry Contract (`uniformOwnerCode_run_zero` & `uniformOwnerCode_run_bank`) -/

section Contract

open PaperB
open PaperB.LabelledQuotient
open PaperB.ExitActualContract
open PaperB.ExitMap
open PaperB.StaticLookup.RamLadder (atCell)

private theorem initialQueryWord_of_retained {bits : Nat}
    (physical source : Array (Word bits)) (rows : List Span) (base : Nat)
    (view : RetainedView source physical base rows)
    {j : Nat} (inside : j < source.size)
    (covered : ∃ span ∈ rows, span.start ≤ j ∧ j < span.start + span.words) :
    initialQueryWord physical rows base j = source[j] := by
  obtain ⟨address, found⟩ := retainedAddress_of_covered (base := base) covered
  have read := view j address found
  rw [Array.getElem?_eq_getElem inside] at read
  simp [initialQueryWord, found, read]

private theorem certificateSpans_lt_board {bits workCap : Nat}
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {p : PaperB.ForestDictionary.Rows H} {dataH : Array (ForestHead.Vertex H)}
    {sizeH : dataH.size = H.vertexCount} {rank : ForestHead.Vertex H → Nat}
    {large : 3 ≤ H.vertexCount}
    {rH : PaperB.OrderedReaderResult p dataH sizeH rank large}
    {entryRank : Fin H.origVertexCount → Nat}
    {rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v}
    {flat : H.IsFlat} {endpoints : Nat}
    (B : ActualBuiltBank H p dataH sizeH rank large rH entryRank rankArc flat bits endpoints)
    {floor bases mapsAt : Nat}
    (occupied : B.bundle.F.size ≤ H.vertexCount + 1)
    (columns : RamForestProgram.RawBuild.labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ floor)
    (maps : mapsAt + 18 * B.bundle.F.size ≤ floor)
    (baseLo : 22 ≤ bases) (baseHi : bases + 6 * H.vertexCount ≤ floor)
    (capacity : floor + RamQuotientArena.extraWords B.bundle.F.size ≤ workCap)
    (word : workCap < 2 ^ bits) :
    let X := RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
      (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity word
    ∀ a ∈ certificateSpans B X.C X.A X.L X.K bases, ∀ j < a.2,
      a.1 + j < X.L.recognition.search.board.base.val := by
  intro X a member j inside
  let n := B.bundle.F.size
  have weightedBase : X.C.weighted.base = floor + 21 * n + 26 := by
    change floor + 4 + 5 * n + 4 + 16 * n + 9 + 9 = floor + 21 * n + 26; omega
  have ordinaryBase : X.C.ordinary.base = X.C.weighted.base + RamWeightedSlices.totalWords n := rfl
  have board : X.L.read.reads.board.base.val = X.C.ordinary.base + RamPairTreeBuild.arenaWords n := rfl
  have searchBoard : X.L.recognition.search.board = X.L.read.reads.board := rfl
  have dropDir : X.L.read.drops.directory = floor + 21 * n + 8 := by
    change floor + 4 + 5 * n + 4 + 16 * n = floor + 21 * n + 8; omega
  have occDir : X.L.read.reads.directory = floor + 21 * n + 17 := by
    change floor + 4 + 5 * n + 4 + 16 * n + 9 = floor + 21 * n + 17; omega
  have desc : X.K.descriptor = floor := rfl
  have rows : X.K.rows = floor + 4 := rfl
  have dropBase : X.L.read.drops.window.base = X.C.weighted.base := rfl
  have lowerBase : X.L.read.reads.lower.base = X.C.weighted.base + RamWeightedSlices.sliceWords n := rfl
  have upperBase : X.L.read.reads.upper.base =
      X.C.weighted.base + RamWeightedSlices.sliceWords n + RamWeightedSlices.sliceWords (4 * n + 1) := rfl
  have searchBase : X.L.recognition.search.window.base = X.C.ordinary.base := rfl
  have ordSlot : X.C.ordinary.slot.base + X.C.ordinary.slot.words = X.L.read.reads.board.base.val := rfl
  have size := B.bases.size_data
  have hNonempty := H.root.isLt
  have hBoardGe : floor + 21 * n + 26 + RamWeightedSlices.totalWords n + RamPairTreeBuild.arenaWords n =
      X.L.recognition.search.board.base.val := by
    rw [searchBoard, board, ordinaryBase, weightedBase]
  have hWTotal : RamWeightedSlices.totalWords n =
      RamWeightedSlices.sliceWords n + RamWeightedSlices.sliceWords (4 * n + 1) +
        RamWeightedSlices.sliceWords (4 * n + 1) := by
    unfold RamWeightedSlices.totalWords; omega
  have hPos : 0 < RamWeightedSlices.sliceWords n := by unfold RamWeightedSlices.sliceWords; omega
  have hPosO : 0 < RamWeightedSlices.sliceWords (4 * n + 1) := by unfold RamWeightedSlices.sliceWords; omega
  have hFloor40 : 40 ≤ floor := by omega
  have hAllBefore := X.allBefore
  have hDescRoom := X.descriptorRoom
  have hTreePtr := X.treePointer
  have hReadPtr := X.readPointer
  have hCountAt := X.countAt
  have hLowW := X.windowsLow
  rcases X.layout.ordinary with ⟨hOrdBefore, hPinBefore, _, hSearchEq⟩
  simp only [certificateSpans, RamQuotientResident.spans, RamQuotientResident.packedSpans,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with ((h | h | h | h | h | h | h | h) | (h | h | h)) |
      (h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;>
    cases h <;> (try dsimp only at inside ⊢)
  · have := hAllBefore (X.L.recognition.ranks, H.vertexCount) (by simp); omega
  · have := hAllBefore (X.L.recognition.labels, H.vertexCount) (by simp); omega
  · have := hAllBefore (X.K.records, 3 * B.bundle.F.size) (by simp); omega
  · have := hAllBefore (X.K.left, B.bundle.F.size) (by simp); omega
  · have := hAllBefore (X.K.right, B.bundle.F.size) (by simp); omega
  · have := hAllBefore (X.K.descriptor, 4) (by simp); omega
  · have := hAllBefore (X.K.rows, 5 * B.bundle.F.size) (by simp); omega
  · have := hAllBefore (bases, 6 * H.vertexCount) (by simp); rw [size] at inside; omega
  · omega
  · omega
  · omega
  · change X.L.recognition.search.window.base + j < _
    have hj : j < X.L.recognition.search.window.words := inside
    rw [hSearchEq] at hj ⊢
    change j < RamPairBuiltTables.words (RamPairTreeBuild.banks B.bundle.F.size _) at hj
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj X.C.ordinary.base) hOrdBefore
  · change X.L.read.drops.window.base + j < _
    have hj : j < X.L.read.drops.window.words := inside
    rw [X.layout.dropWindow] at hj ⊢
    change X.C.weighted.base + j < _
    change j < RamWeightedSlices.sliceWords n at hj
    rw [weightedBase]; omega
  · change X.L.read.reads.lower.base + j < _
    have hj : j < X.L.read.reads.lower.words := inside
    rw [X.layout.lowerWindow] at hj ⊢
    change X.C.weighted.base + RamWeightedSlices.sliceWords n + j < _
    change j < RamWeightedSlices.sliceWords (4 * n + 1) at hj
    rw [weightedBase]; omega
  · change X.L.read.reads.upper.base + j < _
    have hj : j < X.L.read.reads.upper.words := inside
    rw [X.layout.upperWindow] at hj ⊢
    change X.C.weighted.base + RamWeightedSlices.sliceWords n + RamWeightedSlices.sliceWords (4 * n + 1) + j < _
    change j < RamWeightedSlices.sliceWords (4 * n + 1) at hj
    rw [weightedBase]; omega
  · change X.C.ordinary.slot.base + j < _
    have hj : j < X.C.ordinary.slot.words := inside
    rw [searchBoard, ← ordSlot]; exact Nat.add_lt_add_left hj _
  · omega
  · have : X.A.tree.val < 8 := hLowW _ (by simp)
    omega
  · have hPinEq : X.L.recognition.search.pin.val = X.A.tree.val := by rw [hSearchEq]; rfl
    rw [hPinEq]
    have : X.A.tree.val < 8 := hLowW _ (by simp)
    omega
  · rw [X.layout.dropPin]
    have : X.A.weighted.drop.val < 8 := hLowW _ (by simp [RamQuotientSeed.Pointers.addresses])
    omega
  · rw [X.layout.dropScratch, hReadPtr]; omega
  · rw [X.layout.lowerPin]
    have : X.A.weighted.lower.val < 8 := hLowW _ (by simp [RamQuotientSeed.Pointers.addresses])
    omega
  · rw [X.layout.upperPin]
    have : X.A.weighted.upper.val < 8 := hLowW _ (by simp [RamQuotientSeed.Pointers.addresses])
    omega
  · rw [dropDir]; omega
  · rw [occDir]; omega

private theorem descriptors_at {bits : Nat} {mem : Array (Word bits)} {idx : Nat} {sp : Span} {rest : List Span}
    (h : Descriptors mem idx (sp :: rest)) :
    atCell mem idx sp.start ∧ atCell mem (idx + 1) sp.words ∧ Descriptors mem (idx + 2) rest := h

private theorem encode_interval_lt_iff {top tin tout : Nat} {I : Interval}
    (hTin : tin < top) (hTout : 0 < tout) :
    (Occurrence.Weights.encode false top I < tin ∨ tout ≤ Occurrence.Weights.encode true top I) ↔
      ExitSummary.endpointsInside tin tout I = false := by
  cases I with
  | empty =>
      simp only [Occurrence.Weights.encode, Bool.false_eq_true, ↓reduceIte,
        ExitSummary.endpointsInside, Bool.true_eq_false, iff_false, not_or]
      omega
  | span lo hi =>
      simp only [Occurrence.Weights.encode, Bool.false_eq_true, ↓reduceIte,
        ExitSummary.endpointsInside, decide_eq_false_iff_not, not_and, Nat.not_lt]
      constructor
      · intro h hge
        rcases h with hlt | hle
        · omega
        · exact hle
      · intro h
        by_cases hlt : lo < tin
        · exact Or.inl hlt
        · exact Or.inr (h (Nat.le_of_not_lt hlt))

theorem uniformOwnerCode_run_zero {bits inputCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits} (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits inputCap 64 hi h64)}
    (input : Input (layout16 bits inputCap 64 hi h64))
    {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base)
    (hRetBound : retPC < code.size)
    {s : State (layout16 bits inputCap 64 hi h64)}
    {d dirBase : Nat} {uSlotW vSlotW ySlotW aW bW countW packedVW : Word bits}
    (hpc : s.pc = base) (hsz : s.data.size = 64)
    (hd : (readReg s r0).val = d) (hd2 : d + d < 2 ^ bits)
    (hu : readReg s r1 = uSlotW) (hv : readReg s r2 = vSlotW) (hy : readReg s r3 = ySlotW)
    (hdir : (readReg s r4).val = dirBase) (hdirFit : dirBase + 2 * d + 1 < inputCap)
    (hCount : input.words[dirBase + 2 * d]? = some countW)
    (hPackedV : input.words[dirBase + 2 * d + 1]? = some packedVW)
    (haW : s.data[scA]? = some aW) (hbW : s.data[scB]? = some bW)
    (hCountZero : countW.val = 0) :
    ∃ res k, k ≤ uniformOwnerStepBound ∧ Steps code input k s res ∧
      res.pc = retPC ∧ (readReg res r0).val ≠ 0 := by
  have hPost := codeAt_uniform_postlude h24 hCode
  have hPostSz : (postludeList h24 (base + preludeLen + symStride * symLookupLen) retPC).toArray.size = postludeLen := by
    rw [List.size_toArray, postludeList_length]
  have hRetTrueBound : base + preludeLen + symStride * symLookupLen + 46 < code.size := by
    have h1 := hPost.1; rw [hPostSz, postludeLen] at h1; omega
  obtain ⟨s46, hs46, hpc46, _⟩ :=
    (run_prelude h24 input hCode hpc hsz hd hd2 hu hv hy hdir hdirFit hCount hPackedV
      haW hbW hRetTrueBound (.inl hCountZero)).1 hCountZero
  obtain ⟨t, ht, hpt, hrt0, _⟩ := run_postlude_true h24 input hCode hRetBound hpc46
  exact ⟨t, 8 + 2, by unfold uniformOwnerStepBound; omega, steps_append hs46 ht, hpt, by rw [hrt0]; decide⟩

theorem uniformOwnerCode_run_bank {bits logInCap phyInCap workCap : Nat}
    {hiLog : logInCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {hiPhy : phyInCap ≤ 2 ^ bits} {h64 : 64 ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits)
    {code : Program (layout16 bits phyInCap 64 hiPhy h64)}
    (inputPhy : Input (layout16 bits phyInCap 64 hiPhy h64))
    {base retPC : Nat}
    (hCode : CodeAt code (uniformOwnerCode bits h24 base retPC) base)
    (hRetBound : retPC < code.size)
    {H : LabelledQuotient} [DecidableEq (CutPair H)]
    {p : PaperB.ForestDictionary.Rows H} {dataH : Array (ForestHead.Vertex H)}
    {sizeH : dataH.size = H.vertexCount} {rank : ForestHead.Vertex H → Nat}
    {large : 3 ≤ H.vertexCount}
    {rH : PaperB.OrderedReaderResult p dataH sizeH rank large}
    {entryRank : Fin H.origVertexCount → Nat}
    {rankArc : ∀ u v, H.HasQuotientArc u v → rank u < rank v}
    {flat : H.IsFlat} {endpoints : Nat}
    (B : ActualBuiltBank H p dataH sizeH rank large rH entryRank rankArc flat bits endpoints)
    {floor bases mapsAt top : Nat}
    (occupied : B.bundle.F.size ≤ H.vertexCount + 1)
    (columns : RamForestProgram.RawBuild.labelsBase H.vertexCount H.arcCount + H.vertexCount ≤ floor)
    (maps : mapsAt + 18 * B.bundle.F.size ≤ floor)
    (baseLo : 22 ≤ bases) (baseHi : bases + 6 * H.vertexCount ≤ floor)
    (capacity : floor + RamQuotientArena.extraWords B.bundle.F.size ≤ workCap)
    (hWorkLt : workCap < 2 ^ bits) (_hPhyLt : phyInCap < 2 ^ bits)
    (fitD : RamWeightedSlices.sliceWords B.bundle.F.size < 2 ^ bits)
    (fitO : RamWeightedSlices.sliceWords (4 * B.bundle.F.size + 1) < 2 ^ bits)
    (rankBound : ∀ z, ExitMap.Retention.RankBound top ((Occurrence.ActualBuiltBank.occurrenceForest B).entering z).2)
    (keyFit : H.vertexCount < 2 ^ bits)
    (sitesFit : 4 * B.bundle.F.size + 1 ≤ 2 ^ bits)
    {sBuilt : State (outerLayout bits logInCap workCap hiLog hw)}
    (hReady : RamQuotientResident.Prepared B
      (RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
        (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity hWorkLt).C
      (RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
        (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity hWorkLt).A
      (RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
        (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity hWorkLt).L
      (RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
        (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity hWorkLt).K
      (Nat.lt_trans (by decide : 16 < 28) (wide28_of_gt_24 h24)) fitD fitO top bases sBuilt)
    {s : State (layout16 bits phyInCap 64 hiPhy h64)}
    {d dirBase packedD packedV : Nat}
    {uSlotW vSlotW ySlotW aW bW countW packedVW eBaseW sBaseW eAW sAW eBW sBW : Word bits}
    (hpc : s.pc = base) (hsz : s.data.size = 64)
    (hd : (readReg s r0).val = d) (hd2 : d + d < 2 ^ bits)
    (hu : readReg s r1 = uSlotW) (hv : readReg s r2 = vSlotW) (hy : readReg s r3 = ySlotW)
    (hdir : (readReg s r4).val = dirBase) (hdirFit : dirBase + 2 * d + 1 < phyInCap)
    (hCount : inputPhy.words[dirBase + 2 * d]? = some countW)
    (hPackedV : inputPhy.words[dirBase + 2 * d + 1]? = some packedVW)
    (hCountEq : countW.val = packedD) (hCountPos : 0 < packedD)
    (hPackedVEq : packedVW.val = packedV)
    (hDFit : packedD + 16 < 2 ^ bits)
    (hDesc : Descriptors inputPhy.words packedD
      (lookupSpans (RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
        (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity hWorkLt)))
    (hRetView : RetainedView sBuilt.data inputPhy.words packedV
      (lookupSpans (RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
        (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity hWorkLt)))
    (hVFit : packedV + payloadWords (lookupSpans (RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
        (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity hWorkLt)) ≤
      inputPhy.words.size)
    (hSpanFit : ∀ sp ∈ lookupSpans (RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large
        (Occurrence.ActualBuiltBank.numbering B).positive occupied columns maps baseLo baseHi capacity hWorkLt),
      sp.start + sp.words < 2 ^ bits)
    (haW : s.data[scA]? = some aW) (hbW : s.data[scB]? = some bW)
    (hEBase : inputPhy.words[hdrEntryBase]? = some eBaseW)
    (hSBase : inputPhy.words[hdrStopBase]? = some sBaseW)
    (hEA : inputPhy.words[eBaseW.val + aW.val]? = some eAW)
    (hSAv : inputPhy.words[sBaseW.val + aW.val]? = some sAW)
    (hEB : inputPhy.words[eBaseW.val + bW.val]? = some eBW)
    (hSBv : inputPhy.words[sBaseW.val + bW.val]? = some sBW)
    (hFitEA : eBaseW.val + aW.val < 2 ^ bits) (hFitSA : sBaseW.val + aW.val < 2 ^ bits)
    (hFitEB : eBaseW.val + bW.val < 2 ^ bits) (hFitSB : sBaseW.val + bW.val < 2 ^ bits)
    {uH vH yH : ForestHead.Vertex H}
    (huNeRoot : uH ≠ H.root) (hvNeRoot : vH ≠ H.root) (hUVNe : uH ≠ vH)
    (huH : uSlotW.val = uH.val) (hvH : vSlotW.val = vH.val) (hyH : ySlotW.val = yH.val)
    (hTopA : eAW.val < top) (hPosA : 0 < sAW.val)
    (hTopB : eBW.val < top) (hPosB : 0 < sBW.val) :
    let cut : CutPair H := if _h : uH.val < vH.val then ⟨uH, vH, huNeRoot, hvNeRoot, hUVNe⟩
      else ⟨vH, uH, hvNeRoot, huNeRoot, hUVNe.symm⟩
    let eFstW := if uH.val < vH.val then eAW else eBW
    let sFstW := if uH.val < vH.val then sAW else sBW
    let eSndW := if uH.val < vH.val then eBW else eAW
    let sSndW := if uH.val < vH.val then sBW else sAW
    ∃ res k, k ≤ uniformOwnerStepBound ∧ Steps code inputPhy k s res ∧
      res.pc = retPC ∧
      ((readReg res r0).val ≠ 0 ↔
        (¬ H.ProperLoss cut yH ∨
         ExitSummary.endpointsInside eFstW.val sFstW.val (Two.get (B.model.ref cut yH) 0) = false ∨
         ExitSummary.endpointsInside eSndW.val sSndW.val (Two.get (B.model.ref cut yH) 1) = false)) := by
  intro cut eFstW sFstW eSndW sSndW
  let wide := wide28_of_gt_24 h24
  let D := Occurrence.ActualBuiltBank.numbering B
  let X := RamQuotientArena.fromFloor H B.bundle.F floor bases mapsAt large D.positive
    occupied columns maps baseLo baseHi capacity hWorkLt
  let rows := lookupSpans X
  let boardBase := X.L.recognition.search.board.base.val
  let dropKeys := X.L.read.dropKeys.val
  have hWide16 : 16 < 2 ^ bits := Nat.lt_trans (by decide : 16 < 28) wide
  have hBoardEq : boardBase = floor + RamQuotientArena.extraWords B.bundle.F.size - 24 := by
    have h1 : X.L.recognition.search.board.base.val + 24 = floor + RamQuotientArena.extraWords B.bundle.F.size := by
      change X.C.ordinary.base + RamPairTreeBuild.arenaWords B.bundle.F.size + 24 = _
      have hwb : X.C.weighted.base = floor + 21 * B.bundle.F.size + 26 := by
        change floor + 4 + 5 * B.bundle.F.size + 4 + 16 * B.bundle.F.size + 9 + 9 = _; omega
      have hob : X.C.ordinary.base = X.C.weighted.base + RamWeightedSlices.totalWords B.bundle.F.size := rfl
      rw [hob, hwb]; unfold RamQuotientArena.extraWords; omega
    omega
  have hb24Lt : boardBase + 24 < 2 ^ bits := by omega
  have hb24Le : boardBase + 24 ≤ 2 ^ bits := Nat.le_of_lt hb24Lt
  have hDropEq : dropKeys = floor := rfl
  have hdLt : dropKeys < 2 ^ bits := by omega
  have hBoardLo : 22 ≤ boardBase := by
    have hPos := RamPairTreeBuild.arena_fits (n := B.bundle.F.size) D.positive
    unfold RamQuotientArena.extraWords at hBoardEq
    omega
  have hBoardHi : boardBase + 24 ≤ workCap := by omega
  have hPost := codeAt_uniform_postlude h24 hCode
  have hPostSz : (postludeList h24 (base + preludeLen + symStride * symLookupLen) retPC).toArray.size = postludeLen := by
    rw [List.size_toArray, postludeList_length]
  have hRetTrueBound : base + preludeLen + symStride * symLookupLen + 46 < code.size := by
    have h1 := hPost.1; rw [hPostSz, postludeLen] at h1; omega
  -- Extract span descriptors at +2, +4, +6, +14, +15
  obtain ⟨_, _, dRest1⟩ := descriptors_at hDesc
  obtain ⟨hAtRanks, _, dRest2⟩ := descriptors_at dRest1
  obtain ⟨hAtLabels, _, dRest3⟩ := descriptors_at dRest2
  obtain ⟨hAtRecords, _, dRest4⟩ := descriptors_at dRest3
  obtain ⟨_, _, dRest5⟩ := descriptors_at dRest4
  obtain ⟨_, _, dRest6⟩ := descriptors_at dRest5
  obtain ⟨_, _, dRest7⟩ := descriptors_at dRest6
  obtain ⟨hAtDrop, hAtExtra, _⟩ := descriptors_at dRest7
  obtain ⟨ranksW, hRanksW, hRanksWv⟩ := atCell_iff.mp hAtRanks
  obtain ⟨labelsW, hLabelsW, hLabelsWv⟩ := atCell_iff.mp hAtLabels
  obtain ⟨recordsW, hRecordsW, hRecordsWv⟩ := atCell_iff.mp hAtRecords
  obtain ⟨dropKeysW, hDropKeysW, hDropKeysWv⟩ := atCell_iff.mp hAtDrop
  obtain ⟨extraW, hExtraW, hExtraWv⟩ := atCell_iff.mp hAtExtra
  rw [← hCountEq] at hRanksW hLabelsW hRecordsW hDropKeysW hExtraW
  have hExtraGe24 : 24 ≤ RamQuotientArena.extraWords B.bundle.F.size := by
    unfold RamQuotientArena.extraWords; omega
  have hDropSum : dropKeysW.val + extraW.val = boardBase + 24 := by
    rw [hDropKeysWv, hExtraWv]
    change floor + RamQuotientArena.extraWords B.bundle.F.size = boardBase + 24
    rw [hBoardEq]; omega
  have hCountFit : countW.val + 15 < 2 ^ bits := by omega
  have hZeroOr : countW.val = 0 ∨
      ∃ rW lW recW dkW exW : Word bits, ∃ bB : Nat,
        countW.val + 15 < 2 ^ bits ∧
        inputPhy.words[countW.val + 2]? = some rW ∧
        inputPhy.words[countW.val + 4]? = some lW ∧
        inputPhy.words[countW.val + 6]? = some recW ∧
        inputPhy.words[countW.val + 14]? = some dkW ∧
        inputPhy.words[countW.val + 15]? = some exW ∧
        dkW.val + exW.val = bB + 24 ∧ bB + 24 ≤ 2 ^ bits :=
    Or.inr ⟨ranksW, labelsW, recordsW, dropKeysW, extraW, boardBase,
      hCountFit, hRanksW, hLabelsW, hRecordsW, hDropKeysW, hExtraW, hDropSum, hb24Le⟩
  obtain ⟨sPhy0, hsPhy0, hpcPhy0, hszPhy0, hs44, hs45, hs48, hs51, hs56, hs57, hs58, hs59, hBranch, hBelow44⟩ :=
    (run_prelude h24 inputPhy hCode hpc hsz hd hd2 hu hv hy hdir hdirFit hCount hPackedV
      haW hbW hRetTrueBound hZeroOr).2
      (by rw [hCountEq]; exact hCountPos)
      ranksW labelsW recordsW dropKeysW extraW boardBase hRanksW hLabelsW hRecordsW hDropKeysW hExtraW hDropSum hb24Le
  -- Build logical initial state sLog0 agreeing with sBuilt on certificateSpans and sPhy0 on board/regs
  let inputLog : Input (outerLayout bits logInCap workCap hiLog hw) :=
    ⟨Array.replicate logInCap (wLit h24 0), by simp [outerLayout]⟩
  let sLogData : Array (Word bits) := Array.ofFn fun idx : Fin workCap =>
    if _h : boardBase ≤ idx.val ∧ idx.val < boardBase + 24 then
      sPhy0.data[16 + (idx.val - boardBase)]?.getD (wLit h24 0)
    else
      initialQueryWord inputPhy.words rows packedV idx.val
  let sLogRegs : Array (Word bits) := Array.ofFn fun r : Fin 16 =>
    sPhy0.data[40 + r.val]?.getD (wLit h24 0)
  let sLog0 : State (outerLayout bits logInCap workCap hiLog hw) :=
    { regs := sLogRegs
      data := sLogData
      pc := 0
      regs_size := by simp [sLogRegs, outerLayout]
      data_size := by simp [sLogData, outerLayout] }
  have hOut0 : ∀ j < workCap, j < boardBase ∨ boardBase + 24 ≤ j →
      sLog0.data[j]? = some (initialQueryWord inputPhy.words rows packedV j) := by
    intro j hj hjOut
    have hNot : ¬ (boardBase ≤ j ∧ j < boardBase + 24) := by omega
    simp [sLog0, sLogData, hj, hNot]
  have hBoard0 : ∀ k < 24, sPhy0.data[16 + k]? = sLog0.data[boardBase + k]? := by
    intro k hk
    have hInW : boardBase + k < workCap := by omega
    have hInB : boardBase ≤ boardBase + k ∧ boardBase + k < boardBase + 24 := by omega
    have hSome : ∃ w, sPhy0.data[16 + k]? = some w := by
      rw [Array.getElem?_eq_getElem (by rw [hszPhy0]; omega)]; exact ⟨_, rfl⟩
    rcases hSome with ⟨w, hwW⟩
    simp [sLog0, sLogData, hInW, hInB, show boardBase + k - boardBase = k by omega, hwW]
  have hRegs0 : ∀ r : Fin 16, sPhy0.data[40 + r.val]? = some (readReg sLog0 r) := by
    intro r
    have hInP : 40 + r.val < sPhy0.data.size := by rw [hszPhy0]; omega
    rw [Array.getElem?_eq_getElem hInP]
    congr 1
    change sPhy0.data[40 + r.val] = sLogRegs[r.val]'(by simp [sLogRegs])
    simp only [sLogRegs, Array.getElem_ofFn, Array.getElem?_eq_getElem hInP, Option.getD_some]
  have hs57' : (sPhy0.data[57]?).map Fin.val = some dropKeys := by
    simp only [hs57, hDropKeysWv]; rfl
  have hs58' : (sPhy0.data[58]?).map Fin.val = some packedD := by
    simp only [hs58, Option.map_some, hCountEq]
  have hs59' : (sPhy0.data[59]?).map Fin.val = some packedV := by
    simp only [hs59, Option.map_some, hPackedVEq]
  have hRel0 : SymVMRel h64 (base + preludeLen) boardBase dropKeys packedD packedV sLog0 sPhy0 :=
    ⟨hpcPhy0, hszPhy0, hBoard0, hRegs0, hs56, hs57', hs58', hs59'⟩
  have hAgree : ∀ a ∈ certificateSpans B X.C X.A X.L X.K bases, ∀ j < a.2,
      sLog0.data[a.1 + j]? = sBuilt.data[a.1 + j]? := by
    intro a ha j hj
    have hLtB := certificateSpans_lt_board B occupied columns maps baseLo baseHi capacity hWorkLt a ha j hj
    have hLtW : a.1 + j < workCap := Nat.lt_trans hLtB (by change boardBase < workCap; omega)
    have hCov := fromFloor_covers_certificate B occupied columns maps baseLo baseHi capacity hWorkLt a ha j hj
    have hSBuiltSz : sBuilt.data.size = workCap := sBuilt.data_size
    rw [hOut0 (a.1 + j) hLtW (Or.inl hLtB)]
    rw [initialQueryWord_of_retained inputPhy.words sBuilt.data rows packedV hRetView (by rw [hSBuiltSz]; exact hLtW) hCov]
    exact (Array.getElem?_eq_getElem (by rw [hSBuiltSz]; exact hLtW)).symm
  have hCompleted : RamQuotientResident.Prepared B X.C X.A X.L X.K hWide16 fitD fitO top bases sLog0 :=
    prepared_of_agreement B X.layout hReady hAgree
  have h20 : (sLog0.data[20]?).map Fin.val = some (boardBase + 8) := by
    obtain ⟨rec, _⟩ := hCompleted.recognize
    have hPtr20 : X.L.recognition.search.ptr.val = 20 := X.treePointer
    have hScBase : X.L.recognition.search.board.scratch.base = boardBase + 8 := rfl
    have hSc := rec.search.scratchPtr
    rw [hPtr20, hScBase] at hSc
    exact hSc
  have h21 : (sLog0.data[21]?).map Fin.val = some (boardBase + 8) := by
    have hp := (hCompleted.paired yH).read.scratchAt
    change (sLog0.data[21]?).map Fin.val = some (boardBase + 8) at hp
    exact hp
  have hRegAt : ∀ (r : Fin 15) (w : Word bits),
      sPhy0.data[40 + r.val]? = some w → (RamQuotientSeed.image sLog0).reg r = w.val := by
    intro r w hwW
    have hr := hRegs0 (RamDataSliceAdapter.liftReg r)
    change sPhy0.data[40 + r.val]? = some (reg sLog0 (RamDataSliceAdapter.liftReg r)) at hr
    rw [hwW] at hr
    exact congrArg Fin.val (Option.some.inj hr).symm
  have hRankReg : (RamQuotientSeed.image sLog0).reg 4 = X.L.recognition.ranks :=
    (hRegAt 4 ranksW hs44).trans hRanksWv
  have hLabelReg : (RamQuotientSeed.image sLog0).reg 5 = X.L.recognition.labels :=
    (hRegAt 5 labelsW hs45).trans hLabelsWv
  have hRecReg : (RamQuotientSeed.image sLog0).reg 8 = X.L.recognition.search.records :=
    (hRegAt 8 recordsW hs48).trans hRecordsWv
  have hTargetReg : (RamQuotientSeed.image sLog0).reg 11 = yH.val :=
    (hRegAt 11 ySlotW hs51).trans hyH
  have hCutOrdered : cut.fst < cut.snd := by
    dsimp only [cut]
    split
    · exact ‹_›
    · next h =>
        have hne : uH.val ≠ vH.val := fun e => hUVNe (Fin.ext e)
        show vH.val < uH.val
        omega
  have hLeftReg : (RamQuotientSeed.image sLog0).reg 6 = cut.fst.val := by
    dsimp only [cut]
    split <;> split at hBranch
    · exact (hRegAt 6 uSlotW hBranch.1).trans huH
    · next h1 h2 => exfalso; apply h2; rw [huH, hvH]; exact h1
    · next h1 h2 => exfalso; apply h1; rw [← huH, ← hvH]; exact h2
    · exact (hRegAt 6 vSlotW hBranch.1).trans hvH
  have hRightReg : (RamQuotientSeed.image sLog0).reg 7 = cut.snd.val := by
    dsimp only [cut]
    split <;> split at hBranch
    · exact (hRegAt 7 vSlotW hBranch.2.1).trans hvH
    · next h1 h2 => exfalso; apply h2; rw [huH, hvH]; exact h1
    · next h1 h2 => exfalso; apply h1; rw [← huH, ← hvH]; exact h2
    · exact (hRegAt 7 uSlotW hBranch.2.1).trans huH
  have hDescFit : X.L.recognition.descriptor.val + 7 ≤ X.L.recognition.search.board.base.val := by
    change 13 + 7 ≤ boardBase; omega
  obtain ⟨tLog, work, _, _, hRunLookup, _, _, _, hAns⟩ :=
    hCompleted.run_lookup B wide hWorkLt fitD fitO inputLog cut hCutOrdered yH rankBound
      hDescFit rfl keyFit sitesFit hRankReg hLabelReg hLeftReg hRightReg hRecReg hTargetReg
  have hEvalEq := (symLookupPhase_eval (hi := hiLog) (hw := hw) boardBase dropKeys hb24Le hdLt wide hWorkLt
    X.L ⟨X.A.args, X.A.tree⟩ D.positive rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1
  rw [← hEvalEq] at hRunLookup
  obtain ⟨sPhyT, kBody, hkBody, hStepsBody, hpcPhyT, _, hRegsPhyT, hKeepPhyT⟩ :=
    run_symBody h24 hb24Le hb24Lt hdLt hBoardLo hBoardHi inputPhy inputLog hCode rows rfl
      hDesc hDFit hVFit hSpanFit sLog0 tLog sPhy0 hRel0 h20 h21 rfl hOut0 hRunLookup
  have hFlagW := hRegsPhyT 4
  have hL0 := hRegsPhyT 0
  have hL1 := hRegsPhyT 1
  have hR0 := hRegsPhyT 2
  have hR1 := hRegsPhyT 3
  have hSA60 : sPhyT.data[60]? = sPhy0.data[60]? := hKeepPhyT 60 (by decide)
  have hSB61 : sPhyT.data[61]? = sPhy0.data[61]? := hKeepPhyT 61 (by decide)
  by_cases hUV : uSlotW.val < vSlotW.val
  · have hU : uH.val < vH.val := by rw [← huH, ← hvH]; exact hUV
    rw [ite_eq_left_iff.mpr fun hn => absurd hUV hn] at hBranch
    rw [hBranch.2.2.1] at hSA60
    rw [hBranch.2.2.2] at hSB61
    obtain ⟨kPost, res, hkPost, hStepsPost, hpcRes, _, hResIff⟩ :=
      run_postlude h24 inputPhy hCode hRetBound hpcPhyT hFlagW hL0 hL1 hR0 hR1 hSA60 hSB61
        hEBase hSBase hEA hSAv hEB hSBv hFitEA hFitSA hFitEB hFitSB
    have hPreBody := steps_append hsPhy0 hStepsBody
    refine ⟨res, 80 + kBody + kPost, by unfold uniformOwnerStepBound; omega,
      steps_append hPreBody hStepsPost, hpcRes, ?_⟩
    rw [hResIff]
    change _ ↔ ¬ H.ProperLoss cut yH ∨ _
    by_cases hFlag0 : (readReg tLog (4 : Fin 16)).val = 0
    · have hFlagImg : (RamQuotientSeed.image tLog).reg 4 = 0 := by
        change (readReg tLog (4 : Fin 16)).val = 0; exact hFlag0
      have hMiss : ¬ H.ProperLoss cut yH := hAns.miss.mp hFlagImg
      exact iff_of_true (Or.inl hFlag0) (Or.inl hMiss)
    · have hFlagImg : (RamQuotientSeed.image tLog).reg 4 = (readReg tLog (4 : Fin 16)).val := rfl
      have hPos : 0 < (RamQuotientSeed.image tLog).reg 4 := by
        rw [hFlagImg]; exact Nat.pos_of_ne_zero hFlag0
      obtain ⟨_, _, _, hPair⟩ := hAns.hit hPos
      have hNotMiss : H.ProperLoss cut yH := Classical.byContradiction fun hNot => by
        have hz : (RamQuotientSeed.image tLog).reg 4 = 0 := hAns.miss.mpr hNot
        rw [hFlagImg] at hz
        exact hFlag0 hz
      have h0 : (readReg tLog (0 : Fin 16)).val = Occurrence.Weights.encode false top (Two.get (B.model.ref cut yH) 0) :=
        hPair.leftLo
      have h1 : (readReg tLog (1 : Fin 16)).val = Occurrence.Weights.encode true top (Two.get (B.model.ref cut yH) 0) :=
        hPair.leftHi
      have h2 : (readReg tLog (2 : Fin 16)).val = Occurrence.Weights.encode false top (Two.get (B.model.ref cut yH) 1) :=
        hPair.rightLo
      have h3 : (readReg tLog (3 : Fin 16)).val = Occurrence.Weights.encode true top (Two.get (B.model.ref cut yH) 1) :=
        hPair.rightHi
      dsimp only [cut, eFstW, sFstW, eSndW, sSndW] at h0 h1 h2 h3 hNotMiss ⊢
      simp only [dite_eq_left_iff.mpr fun hn => absurd hU hn,
        ite_eq_left_iff.mpr fun hn => absurd hU hn] at h0 h1 h2 h3 hNotMiss ⊢
      rw [h0, h1, h2, h3]
      have hIA := encode_interval_lt_iff (I := Two.get (B.model.ref ⟨uH, vH, huNeRoot, hvNeRoot, hUVNe⟩ yH) 0) hTopA hPosA
      have hIB := encode_interval_lt_iff (I := Two.get (B.model.ref ⟨uH, vH, huNeRoot, hvNeRoot, hUVNe⟩ yH) 1) hTopB hPosB
      constructor
      · rintro (hF | hA1 | hA2 | hB1 | hB2)
        · exact absurd hF hFlag0
        · exact Or.inr (Or.inl (hIA.mp (Or.inl hA1)))
        · exact Or.inr (Or.inl (hIA.mp (Or.inr hA2)))
        · exact Or.inr (Or.inr (hIB.mp (Or.inl hB1)))
        · exact Or.inr (Or.inr (hIB.mp (Or.inr hB2)))
      · rintro (hN | hA | hB)
        · exact absurd hNotMiss hN
        · rcases hIA.mpr hA with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
        · rcases hIB.mpr hB with h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · have hU : ¬ uH.val < vH.val := by rw [← huH, ← hvH]; exact hUV
    rw [ite_eq_right_iff.mpr fun hp => absurd hp hUV] at hBranch
    rw [hBranch.2.2.1] at hSA60
    rw [hBranch.2.2.2] at hSB61
    obtain ⟨kPost, res, hkPost, hStepsPost, hpcRes, _, hResIff⟩ :=
      run_postlude h24 inputPhy hCode hRetBound hpcPhyT hFlagW hL0 hL1 hR0 hR1 hSA60 hSB61
        hEBase hSBase hEB hSBv hEA hSAv hFitEB hFitSB hFitEA hFitSA
    have hPreBody := steps_append hsPhy0 hStepsBody
    refine ⟨res, 80 + kBody + kPost, by unfold uniformOwnerStepBound; omega,
      steps_append hPreBody hStepsPost, hpcRes, ?_⟩
    rw [hResIff]
    change _ ↔ ¬ H.ProperLoss cut yH ∨ _
    by_cases hFlag0 : (readReg tLog (4 : Fin 16)).val = 0
    · have hFlagImg : (RamQuotientSeed.image tLog).reg 4 = 0 := by
        change (readReg tLog (4 : Fin 16)).val = 0; exact hFlag0
      have hMiss : ¬ H.ProperLoss cut yH := hAns.miss.mp hFlagImg
      exact iff_of_true (Or.inl hFlag0) (Or.inl hMiss)
    · have hFlagImg : (RamQuotientSeed.image tLog).reg 4 = (readReg tLog (4 : Fin 16)).val := rfl
      have hPos : 0 < (RamQuotientSeed.image tLog).reg 4 := by
        rw [hFlagImg]; exact Nat.pos_of_ne_zero hFlag0
      obtain ⟨_, _, _, hPair⟩ := hAns.hit hPos
      have hNotMiss : H.ProperLoss cut yH := Classical.byContradiction fun hNot => by
        have hz : (RamQuotientSeed.image tLog).reg 4 = 0 := hAns.miss.mpr hNot
        rw [hFlagImg] at hz
        exact hFlag0 hz
      have h0 : (readReg tLog (0 : Fin 16)).val = Occurrence.Weights.encode false top (Two.get (B.model.ref cut yH) 0) :=
        hPair.leftLo
      have h1 : (readReg tLog (1 : Fin 16)).val = Occurrence.Weights.encode true top (Two.get (B.model.ref cut yH) 0) :=
        hPair.leftHi
      have h2 : (readReg tLog (2 : Fin 16)).val = Occurrence.Weights.encode false top (Two.get (B.model.ref cut yH) 1) :=
        hPair.rightLo
      have h3 : (readReg tLog (3 : Fin 16)).val = Occurrence.Weights.encode true top (Two.get (B.model.ref cut yH) 1) :=
        hPair.rightHi
      dsimp only [cut, eFstW, sFstW, eSndW, sSndW] at h0 h1 h2 h3 hNotMiss ⊢
      simp only [dite_eq_right_iff.mpr fun hp => absurd hp hU,
        ite_eq_right_iff.mpr fun hp => absurd hp hU] at h0 h1 h2 h3 hNotMiss ⊢
      rw [h0, h1, h2, h3]
      have hIB := encode_interval_lt_iff (I := Two.get (B.model.ref ⟨vH, uH, hvNeRoot, huNeRoot, hUVNe.symm⟩ yH) 0) hTopB hPosB
      have hIA := encode_interval_lt_iff (I := Two.get (B.model.ref ⟨vH, uH, hvNeRoot, huNeRoot, hUVNe.symm⟩ yH) 1) hTopA hPosA
      constructor
      · rintro (hF | hB1 | hB2 | hA1 | hA2)
        · exact absurd hF hFlag0
        · exact Or.inr (Or.inl (hIB.mp (Or.inl hB1)))
        · exact Or.inr (Or.inl (hIB.mp (Or.inr hB2)))
        · exact Or.inr (Or.inr (hIA.mp (Or.inl hA1)))
        · exact Or.inr (Or.inr (hIA.mp (Or.inr hA2)))
      · rintro (hN | hB | hA)
        · exact absurd hNotMiss hN
        · rcases hIB.mpr hB with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
        · rcases hIA.mpr hA with h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Contract

end PaperB.StaticLookup.RamOwnerUniformVM
