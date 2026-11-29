module

public import V14MeteredDecode
public import V14MeteredFetch

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram RamProgram.PackedROM

def Costed.addWork {α : Type} (p : Costed α) (extra : Nat) : Costed α :=
  { p with work := p.work + extra }

def writePC {bits : Nat} {L : Layout bits} (size : Nat) (s : State L) (pc : Nat) :
    Costed (Transition L) :=
  ⟨if pc < size then some (.next { s with pc := pc }) else none, 3⟩

def put {bits : Nat} {L : Layout bits} (size : Nat) (s : State L)
    (dst : Fin L.registerCount) (value : Word bits) : Costed (Transition L) :=
  (writePC size (writeReg s dst value) (s.pc + 1)).addWork 2

def load {bits : Nat} {L : Layout bits} (size : Nat) (s : State L)
    (bank : Array (Word bits)) (dst addr : Fin L.registerCount) : Costed (Transition L) :=
  ((Costed.read bank (readReg s addr).val).bind (put size s dst)).addWork 1

theorem storedSize {bits : Nat} {L : Layout bits} (s : State L)
    (i : Nat) (value : Word bits) (h : i < s.data.size) :
    (s.data.set i value h).size = L.workCap :=
  Eq.trans (Array.size_set h) s.data_size

/-- Dispatch is charged by the decoder. Here only the selected primitive
reads, writes, arithmetic, and control transfer are counted. -/
def executeCosted {bits : Nat} {L : Layout bits} (size : Nat) (input : Input L)
    (s : State L) (op : Instr bits L.registerCount) : Costed (Transition L) :=
  Instr.casesOn (motive := fun _ => Costed (Transition L)) op
    (fun dst value => put size s dst value)
    (fun dst src => (put size s dst (readReg s src)).addWork 1)
    (fun dst x y => (put size s dst (WordOps.add (readReg s x) (readReg s y))).addWork 3)
    (fun dst x y => (put size s dst (WordOps.sub (readReg s x) (readReg s y))).addWork 3)
    (fun dst x y => (put size s dst (WordOps.band (readReg s x) (readReg s y))).addWork 3)
    (load size s input.words)
    (load size s s.data)
    (fun addr src =>
      let i := (readReg s addr).val
      if h : i < s.data.size then
        let value := readReg s src
        let next : State L := { s with
          data := s.data.set i value h
          data_size := storedSize s i value h }
        (writePC size next (s.pc + 1)).addWork 4
      else ⟨none, 3⟩)
    (fun x y yes no =>
      (writePC size s (if WordOps.ltb (readReg s x) (readReg s y) then yes else no)).addWork 4)
    (writePC size s)
    ⟨some (.halted s), 1⟩
    (fun dst src => (put size s dst (shr1Word (readReg s src))).addWork 2)

theorem executeCosted_value {bits : Nat} {L : Layout bits} (size : Nat) (input : Input L)
    (s : State L) (op : Instr bits L.registerCount) :
    (executeCosted size input s op).value = stepFrom size input s (some op) := by
  cases op with
  | loadInput dst addr =>
    change (load size s input.words dst addr).value =
      input.words[(readReg s addr).val]?.bind (fun x => (put size s dst x).value)
    unfold load Costed.addWork
    rw [Costed.value_bind, Costed.value_read]
  | loadData dst addr =>
    change (load size s s.data dst addr).value =
      s.data[(readReg s addr).val]?.bind (fun x => (put size s dst x).value)
    unfold load Costed.addWork
    rw [Costed.value_bind, Costed.value_read]
  | storeData addr src =>
    simp only [executeCosted, stepFrom, bind, Option.bind_some]
    split <;> rfl
  | imm | mov | add | sub | band | branchLt | goto | halt | shr1 => rfl

private theorem load_bound {bits : Nat} {L : Layout bits} (size : Nat) (s : State L)
    (bank : Array (Word bits)) (dst addr : Fin L.registerCount) : (load size s bank dst addr).work ≤ 7 := by
  unfold load Costed.addWork
  exact Nat.add_le_add_right (Costed.work_bind _ _ 5 (fun _ => Nat.le_refl _)) 1

theorem executeCosted_work {bits : Nat} {L : Layout bits} (size : Nat) (input : Input L)
    (s : State L) (op : Instr bits L.registerCount) :
    (executeCosted size input s op).work ≤ 8 := by
  cases op with
  | loadInput dst addr => exact Nat.le_trans (load_bound size s input.words dst addr) (by decide)
  | loadData dst addr => exact Nat.le_trans (load_bound size s s.data dst addr) (by decide)
  | storeData =>
    unfold executeCosted
    dsimp only
    split <;> simp [Costed.addWork, writePC]
  | imm | mov | add | sub | band | branchLt | goto | halt | shr1 => simp [executeCosted, Costed.addWork, put, writePC]

end PaperB.RamV14ROMBanks

#print axioms PaperB.RamV14ROMBanks.executeCosted_value
#print axioms PaperB.RamV14ROMBanks.executeCosted_work
