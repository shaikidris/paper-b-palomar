module

public import PaperB.RamLayoutStraight
public import PaperB.RamLadderOffer

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace PaperB.StaticLookup.RamWeightedArguments

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamForestProgram (layout)
open RamLadder (atCell)
open RamLayoutStraight (Op Image Fits eval)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "M" => layout bits inputCap workCap hi hw

private def lit (wide : 12 < 2^bits) (j : Nat) (bound : j ≤ 12) : Word bits :=
  ⟨j, Nat.lt_of_le_of_lt bound wide⟩

def argument (j : Fin 7) : Fin 15 := ⟨7+j.val, Nat.lt_trans (Nat.add_lt_add_left j.isLt 7) (by decide)⟩

def Header (values : Fin 7 → Nat) (data : Array (Word bits)) : Prop :=
  ∀ j, atCell data (6+j.val) (values j)

private def ops (wide : 12 < 2^bits) : List (Op bits) :=
  [.constant 6 (lit wide 6 (by decide)), .read 7 6,
    .constant 6 (lit wide 7 (by decide)), .read 8 6,
    .constant 6 (lit wide 8 (by decide)), .read 9 6,
    .constant 6 (lit wide 9 (by decide)), .read 10 6,
    .constant 6 (lit wide 10 (by decide)), .read 11 6,
    .constant 6 (lit wide 11 (by decide)), .read 12 6,
    .constant 6 (lit wide 12 (by decide)), .read 13 6]

def load (wide : 12 < 2^bits) : Phase M := RamLayoutStraight.phase (ops wide)

/-- Load the seven scalar arguments from the local seed header. The
constructor may subsequently overwrite this area with its sorting scratch. -/
theorem run_load (wide : 12 < 2^bits) (input : Input M) (s : State M)
    (room : 13 ≤ workCap) (values : Fin 7 → Nat) (header : Header values s.data) :
    ∃ t, run (load (hi := hi) (hw := hw) wide).code input 15 (Phase.initial s) = some ⟨t, 15⟩ ∧
      (∀ j, (reg t (argument j)).val = values j) ∧ t.data = s.data := by
  let I : Image := ⟨fun r => (reg s r).val, fun a => (s.data[a]?).map Fin.val⟩
  have h0 : I.cell 6 = some (values 0) := header 0
  have h1 : I.cell 7 = some (values 1) := header 1
  have h2 : I.cell 8 = some (values 2) := header 2
  have h3 : I.cell 9 = some (values 3) := header 3
  have h4 : I.cell 10 = some (values 4) := header 4
  have h5 : I.cell 11 = some (values 5) := header 5
  have h6 : I.cell 12 = some (values 6) := header 6

  have safe : Fits workCap (ops wide) I := by
    simp [ops, Fits, Op.fits, Op.eval, Image.setReg, lit, h0, h1, h2, h3, h4, h5, h6]
    omega
  obtain ⟨t, _, ran, _, _, rep⟩ :=
    RamLayoutStraight.run_phase input s (ops wide) (I := I) ⟨fun _ => rfl, fun _ => rfl⟩ safe
  refine ⟨t, ran, ?_, ?_⟩
  · intro j
    have jLt := j.isLt
    have choices : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨
        j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by omega
    rcases choices with e | e | e | e | e | e | e
    · have idx : j = 0 := Fin.ext e
      subst j
      rw [rep.1]
      change (eval (ops wide) I).reg 7 = _
      simp [eval, ops, Op.eval, Image.setReg, lit, h0]
    · have idx : j = 1 := Fin.ext e
      subst j
      rw [rep.1]
      change (eval (ops wide) I).reg 8 = _
      simp [eval, ops, Op.eval, Image.setReg, lit, h1]
    · have idx : j = 2 := Fin.ext e
      subst j
      rw [rep.1]
      change (eval (ops wide) I).reg 9 = _
      simp [eval, ops, Op.eval, Image.setReg, lit, h2]
    · have idx : j = 3 := Fin.ext e
      subst j
      rw [rep.1]
      change (eval (ops wide) I).reg 10 = _
      simp [eval, ops, Op.eval, Image.setReg, lit, h3]
    · have idx : j = 4 := Fin.ext e
      subst j
      rw [rep.1]
      change (eval (ops wide) I).reg 11 = _
      simp [eval, ops, Op.eval, Image.setReg, lit, h4]
    · have idx : j = 5 := Fin.ext e
      subst j
      rw [rep.1]
      change (eval (ops wide) I).reg 12 = _
      simp [eval, ops, Op.eval, Image.setReg, lit, h5]
    · have idx : j = 6 := Fin.ext e
      subst j
      rw [rep.1]
      change (eval (ops wide) I).reg 13 = _
      simp [eval, ops, Op.eval, Image.setReg, lit, h6]

  · apply Array.ext_getElem?
    intro a
    exact Option.map_injective (f := (Fin.val : Word bits → Nat))
      (fun _ _ eq => Fin.ext eq) (rep.2 a)

end PaperB.StaticLookup.RamWeightedArguments
