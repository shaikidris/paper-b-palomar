module
public import V14MeteredFetch
public import PaperB.WordOps

@[expose] public section
set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram RamProgram.PackedROM

def registerField {bits : Nat} (wide : 16 ≤ 2 ^ bits) (word : Word bits) : Fin 16 :=
  let masked := WordOps.band word ⟨15, Nat.lt_of_lt_of_le (by decide) wide⟩
  ⟨masked.val, Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)⟩

private theorem registerField_val {bits : Nat} (wide : 16 ≤ 2 ^ bits) (word : Word bits) :
    registerField wide word = Fin.ofNat 16 word.val := by
  apply Fin.ext
  change word.val &&& 15 = word.val % 16
  exact Nat.and_two_pow_sub_one_eq_mod word.val 4

/-- A comparison followed by conditional control transfer. -/
def select {α : Type} (test : Bool) (yes no : Unit → Costed α) : Costed α :=
  let selected := if test then yes () else no ()
  { selected with work := selected.work + 2 }

private theorem select_work {α : Type} (test : Bool) (yes no : Unit → Costed α) (room : Nat)
   (hy : (yes ()).work ≤ room) (hn : (no ()).work ≤ room) :
    (select test yes no).work ≤ room + 2 := by
  cases test with
  | false => exact Nat.add_le_add_right hn 2
  | true => exact Nat.add_le_add_right hy 2

/-- Three register masks and up to twelve explicit opcode tests. -/
def decodeCosted {bits : Nat} (wide : 16 ≤ 2 ^ bits) (row : Row bits) : Costed (Instr bits 16) :=
  let a := registerField wide row.a
  let b := registerField wide row.b
  let c := registerField wide row.c
  let decoded :=
    select (row.opcode.val == 0) (fun _ => Costed.pure (.imm a row.b)) (fun _ =>
    select (row.opcode.val == 1) (fun _ => Costed.pure (.mov a b)) (fun _ =>
    select (row.opcode.val == 2) (fun _ => Costed.pure (.add a b c)) (fun _ =>
    select (row.opcode.val == 3) (fun _ => Costed.pure (.sub a b c)) (fun _ =>
    select (row.opcode.val == 4) (fun _ => Costed.pure (.band a b c)) (fun _ =>
    select (row.opcode.val == 5) (fun _ => Costed.pure (.loadInput a b)) (fun _ =>
    select (row.opcode.val == 6) (fun _ => Costed.pure (.loadData a b)) (fun _ =>
    select (row.opcode.val == 7) (fun _ => Costed.pure (.storeData a b)) (fun _ =>
    select (row.opcode.val == 8) (fun _ => Costed.pure (.branchLt a b row.c.val row.d.val)) (fun _ =>
    select (row.opcode.val == 9) (fun _ => Costed.pure (.goto row.a.val)) (fun _ =>
    select (row.opcode.val == 10) (fun _ => Costed.pure (.halt)) (fun _ =>
    select (row.opcode.val == 11) (fun _ => Costed.pure (.shr1 a b)) (fun _ =>
    ⟨none, 0⟩))))))))))))
  { decoded with work := decoded.work + 3 }

theorem decodeCosted_work {bits : Nat} (wide : 16 ≤ 2 ^ bits) (row : Row bits) :
    (decodeCosted wide row).work ≤ 27 := by
  unfold decodeCosted
  dsimp only
  exact Nat.add_le_add_right (select_work _ _ _ 22 (Nat.zero_le _) (select_work _ _ _ 20 (Nat.zero_le _) (select_work _ _ _ 18 (Nat.zero_le _) (select_work _ _ _ 16 (Nat.zero_le _) (select_work _ _ _ 14 (Nat.zero_le _) (select_work _ _ _ 12 (Nat.zero_le _) (select_work _ _ _ 10 (Nat.zero_le _) (select_work _ _ _ 8 (Nat.zero_le _) (select_work _ _ _ 6 (Nat.zero_le _) (select_work _ _ _ 4 (Nat.zero_le _) (select_work _ _ _ 2 (Nat.zero_le _) (select_work _ _ _ 0 (Nat.zero_le _) (by exact Nat.le_refl 0))))))))))))) 3

theorem decodeCosted_value {bits : Nat} (wide : 16 ≤ 2 ^ bits) (row : Row bits) :
    (decodeCosted wide row).value = decode row := by
  unfold decodeCosted decode
  dsimp only
  simp only [registerField_val]
  generalize row.opcode.val = op
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | op + 12 =>
    have neq (k : Nat) (fit : k ≤ 11) : (op + 12 == k) = false := by
      cases h : (op + 12 == k) with
      | false => rfl
      | true => rw [Nat.beq_eq_true_eq] at h; omega

    simp [select, neq]

end PaperB.RamV14ROMBanks

#print axioms PaperB.RamV14ROMBanks.decodeCosted_work
#print axioms PaperB.RamV14ROMBanks.decodeCosted_value
