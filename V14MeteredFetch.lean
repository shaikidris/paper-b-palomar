module

public import V14ROMBanks

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram RamProgram.PackedROM

/-- Result of a straight-line sequence of checked memory operations. -/
structure Costed (α : Type) where
  value : Option α
  work : Nat

namespace Costed

def pure {α : Type} (value : α) : Costed α := ⟨some value, 0⟩

def bind {α β : Type} (a : Costed α) (next : α → Costed β) : Costed β :=
  match a.value with
  | none => ⟨none, a.work⟩
  | some value =>
    let b := next value
    ⟨b.value, a.work + b.work⟩

/-- Same unit charge as a checked word access in the RAM model. -/
def read {α : Type} (bank : Array α) (pc : Nat) : Costed α := ⟨bank[pc]?, 1⟩

theorem value_bind {α β : Type} (a : Costed α) (next : α → Costed β) :
    (a.bind next).value = a.value.bind (fun x => (next x).value) := by
  cases a with
  | mk val steps => cases val <;> rfl

theorem work_bind {α β : Type} (a : Costed α) (next : α → Costed β) (bound : Nat)
    (h : ∀ x, (next x).work ≤ bound) : (a.bind next).work ≤ a.work + bound := by
  cases a with
  | mk res steps =>
    cases res with
    | none => exact Nat.le_add_right steps bound
    | some x => exact Nat.add_le_add_left (h x) steps

theorem value_read {α : Type} (a : Array α) (pc : Nat) :
    (read a pc).value = a[pc]? := rfl

theorem work_read {α : Type} (a : Array α) (pc : Nat) :
    (read a pc).work = 1 := rfl

theorem work_pure {α : Type} (a : α) : (pure a).work = 0 := rfl

end Costed

def Banks.fetchCosted {bits : Nat} (B : Banks bits) (pc : Nat) : Costed (Row bits) :=
  (Costed.read B.opcode pc).bind fun opcode =>
  (Costed.read B.a pc).bind fun a =>
  (Costed.read B.b pc).bind fun b =>
  (Costed.read B.c pc).bind fun c =>
  (Costed.read B.d pc).bind fun d =>
    Costed.pure ⟨opcode, a, b, c, d⟩

theorem Banks.fetchCosted_value {bits : Nat} (B : Banks bits) (pc : Nat) :
    (B.fetchCosted pc).value = B.fetch pc := by
  simp only [Banks.fetchCosted, Banks.fetch, Costed.value_bind, Costed.value_read, Costed.pure]
  rfl

theorem Banks.fetchCosted_work {bits : Nat} (B : Banks bits) (pc : Nat) :
    (B.fetchCosted pc).work ≤ 5 := by
  unfold Banks.fetchCosted
  calc
    _ ≤ 1 + 4 := Costed.work_bind _ _ 4 (fun _ =>
      Costed.work_bind _ _ 3 (fun _ =>
      Costed.work_bind _ _ 2 (fun _ =>
      Costed.work_bind _ _ 1 (fun _ =>
      Costed.work_bind _ _ 0 (fun _ => by simp only [Costed.work_pure, Nat.le_refl])))))
    _ = 5 := rfl

def BuilderBanks.fetchCosted {bits : Nat} (B : BuilderBanks bits) (pc : Nat) : Costed (TemplateRow bits) :=
  (B.body.fetchCosted pc).bind fun body =>
    (Costed.read B.tag pc).bind fun tag => Costed.pure ⟨body, tag⟩

theorem BuilderBanks.fetchCosted_value {bits : Nat} (B : BuilderBanks bits) (pc : Nat) :
    (B.fetchCosted pc).value = B.fetch pc := by
  simp only [BuilderBanks.fetchCosted, BuilderBanks.fetch, Costed.value_bind, Banks.fetchCosted_value,
    Costed.value_read, Costed.pure]
  rfl

theorem BuilderBanks.fetchCosted_work {bits : Nat} (B : BuilderBanks bits) (pc : Nat) :
    (B.fetchCosted pc).work ≤ 6 := by
  unfold BuilderBanks.fetchCosted
  apply Nat.le_trans (Costed.work_bind _ _ 1 ?_) (by
    have h := B.body.fetchCosted_work pc
    omega)
  intro body
  exact Costed.work_bind _ _ 0 (fun _ => by simp only [Costed.work_pure, Nat.le_refl])

end PaperB.RamV14ROMBanks

#print axioms PaperB.RamV14ROMBanks.BuilderBanks.fetchCosted_work
#print axioms PaperB.RamV14ROMBanks.BuilderBanks.fetchCosted_value
