module

public import PaperB.RamOwnerRetainedRead

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace PaperB.StaticLookup.RamOwnerRetention

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamQuotientSeed (image opsPhase run_ops)
open RamLayoutStraight (Image Op Fits eval)
open RamLadder (atCell)

structure QueryPatch (bits : Nat) where
  address : Word bits
  value : Word bits

def patchSpans {bits : Nat} (patches : List (QueryPatch bits)) : List Span :=
  patches.map fun patch => ⟨patch.address.val,1⟩

theorem patchSpans_length {bits : Nat} (patches : List (QueryPatch bits)) :
    (patchSpans patches).length = patches.length := by simp [patchSpans]

theorem patchSpans_words {bits : Nat} (patches : List (QueryPatch bits)) :
    payloadWords (patchSpans patches) = patches.length := by
  induction patches with
  | nil => rfl
  | cons patch rest ih =>
    change 1+payloadWords (patchSpans rest) = rest.length+1
    rw [ih]
    omega

def patchValue {bits : Nat} (address : Nat) : List (QueryPatch bits) → Option (Word bits)
  | [] => none
  | patch :: rest => if address = patch.address.val then some patch.value else patchValue address rest

def PatchWords {bits : Nat} (data : Array (Word bits)) (base : Nat) : List (QueryPatch bits) → Prop
  | [] => True
  | patch :: rest => data[base]? = some patch.value ∧ PatchWords data (base+1) rest

structure QueryLogAt {bits : Nat} (data : Array (Word bits))
    (table base : Nat) (patches : List (QueryPatch bits)) : Prop where
  descriptors : Descriptors data table (patchSpans patches)
  values : PatchWords data base patches

theorem PatchWords.lookup {bits : Nat} {data : Array (Word bits)} {base address : Nat}
    {patches : List (QueryPatch bits)} (cells : PatchWords data base patches) :
    (retainedAddress address (patchSpans patches) base).bind (fun p => data[p]?) =
      patchValue address patches := by
  induction patches generalizing base with
  | nil => rfl
  | cons patch rest ih =>
    change (if patch.address.val ≤ address ∧ address < patch.address.val+1
      then some (base+(address-patch.address.val))
      else retainedAddress address (patchSpans rest) (base+1)).bind (fun p => data[p]?) = _
    by_cases hit : address = patch.address.val
    · subst address
      simpa [patchValue] using cells.1
    · have miss : ¬ (patch.address.val ≤ address ∧ address < patch.address.val+1) := by omega
      simpa [miss,patchValue,hit] using ih cells.2

private theorem descriptors_range {bits cap table : Nat} {before after : Array (Word bits)}
    {rows : List Span} (tableAt : Descriptors before table rows) (room : table+2*rows.length ≤ cap)
    (frame : ∀ a, table ≤ a → a < cap → after[a]? = before[a]?) :
    Descriptors after table rows := by
  induction rows generalizing table with
  | nil => exact True.intro
  | cons row rest ih =>
    obtain ⟨head,count,tail⟩ := tableAt
    simp only [List.length_cons] at room
    refine ⟨?_,?_,ih tail (by omega) (fun a lo hi => frame a (by omega) hi)⟩
    · unfold atCell at head ⊢
      rwa [frame table (by omega) (by omega)]
    · unfold atCell at count ⊢
      rwa [frame (table+1) (by omega) (by omega)]

private theorem patch_range {bits cap base : Nat} {before after : Array (Word bits)}
    {patches : List (QueryPatch bits)} (old : PatchWords before base patches)
    (room : base+patches.length ≤ cap)
    (frame : ∀ a, base ≤ a → a < cap → after[a]? = before[a]?) :
    PatchWords after base patches := by
  induction patches generalizing base with
  | nil => exact True.intro
  | cons patch rest ih =>
    simp only [List.length_cons] at room
    refine ⟨?_,ih old.2 (by omega) (fun a lo hi => frame a (by omega) hi)⟩
    rw [frame base (by omega) (by omega)]
    exact old.1

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}

private abbrev queryLogLayout (inFit : inputCap ≤ 2^bits) (workFit : workCap ≤ 2^bits) :
    RamProgram.Layout bits := ⟨16,inputCap,workCap,inFit,workFit⟩

local notation "M" => queryLogLayout hi hw

private def pushOps (wide : 2 < 2^bits) : List (Op bits) :=
  [.constant 4 ⟨1, Nat.lt_trans (by decide : 1 < 2) wide⟩, .constant 9 ⟨2,wide⟩,
   .subtract 1 1 9, .subtract 3 3 4,
   .store 1 0, .add 5 1 4, .store 5 4, .store 3 10]

/-- Prepend one length-one range and its word. Both log cursors move down.
The descriptor limit in register two is independent of the number of writes. -/
def pushQueryPatch (wide : 2 < 2^bits) : Phase M :=
  opsPhase (pushOps wide)

theorem run_pushQueryPatch (wide : 2 < 2^bits) (input : Input M) (s : State M)
    (patches : List (QueryPatch bits)) {table base : Nat}
    (tableReg : (image s).reg 1 = table) (baseReg : (image s).reg 3 = base)
    (old : QueryLogAt s.data table base patches)
    (tableStart : 2 ≤ table) (baseStart : 1 ≤ base)
    (separate : table+2*patches.length ≤ base-1)
    (space : base+patches.length ≤ workCap) (word : workCap < 2^bits) :
    let patch : QueryPatch bits := ⟨reg s (0 : Fin 16), reg s (10 : Fin 16)⟩
    ∃ t, run (pushQueryPatch (hi := hi) (hw := hw) wide).code input 9 (Phase.initial s) = some ⟨t,9⟩ ∧
      (image t).reg 1 = table-2 ∧ (image t).reg 3 = base-1 ∧ (image t).reg 2 = (image s).reg 2 ∧
      QueryLogAt t.data (table-2) (base-1) (patch::patches) ∧
      (∀ j, j ≠ table-2 → j ≠ table-1 → j ≠ base-1 → t.data[j]? = s.data[j]?) := by
  intro patch
  have fits : Fits workCap (pushOps wide) (image s) := by
    simp [pushOps, Fits, Op.fits, Op.eval, Image.setReg, Image.setCell, tableReg, baseReg] <;> omega
  obtain ⟨t,ran,effect⟩ := run_ops input s (pushOps wide) fits
  let I := image s
  have fields {r : Fin 15} : (image t).reg r = (eval (pushOps wide) I).reg r :=
    congrArg (fun x => x.reg r) effect
  have after {j : Nat} : (image t).cell j =
      if j = base-1 then some patch.value.val
      else if j = table-1 then some 1
      else if j = table-2 then some patch.address.val else I.cell j := by
    have middle : table-2+1 = table-1 := by omega
    rw [effect]
    simp [pushOps,eval,Op.eval,Image.setReg,Image.setCell,tableReg,baseReg,middle,I,patch]
    rfl
  have frame (j : Nat) (a : j ≠ table-2) (b : j ≠ table-1) (c : j ≠ base-1) :
      t.data[j]? = s.data[j]? := by
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    change (image t).cell j = I.cell j
    simp [after,a,b,c]
  have saveDesc : Descriptors t.data table (patchSpans patches) :=
    descriptors_range old.descriptors (by rw [patchSpans_length]; exact separate)
      (fun j lo hi => frame j (by omega) (by omega) (by omega))
  have saveValues : PatchWords t.data base patches :=
    patch_range old.values space (fun j lo _ => frame j (by omega) (by omega) (by omega))
  have newKey : atCell t.data (table-2) patch.address.val := by
    change (image t).cell (table-2) = _
    rw [after]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have newLength : atCell t.data (table-2+1) 1 := by
    have middle : table-2+1 = table-1 := by omega
    change (image t).cell (table-2+1) = _
    rw [middle,after,ite_eq_right (by omega),ite_eq_left rfl]
  have newValue : t.data[base-1]? = some patch.value := by
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    change (image t).cell (base-1) = _
    rw [after,ite_eq_left rfl]
    rfl
  refine ⟨t,ran,?_,?_,?_,⟨?_,?_⟩,frame⟩
  · rw [fields]
    exact congrArg (·-2) tableReg
  · rw [fields]
    exact congrArg (·-1) baseReg
  · rw [fields]
    rfl
  · refine ⟨newKey,newLength,?_⟩
    rwa [show table-2+2 = table by omega]
  · refine ⟨newValue,?_⟩
    rwa [show base-1+1 = base by omega]

/-- Search the patch log with the original range-scanning machine. The log
descriptors have singleton ranges, with the newest patch first. -/
theorem run_findQueryPatch (input : Input M) (s : State M)
    (patches : List (QueryPatch bits)) {address table base : Nat}
    (query : (reg s (0 : Fin 16)).val = address)
    (tableReg : (reg s (1 : Fin 16)).val = table)
    (endReg : (reg s (2 : Fin 16)).val = table+2*patches.length)
    (baseReg : (reg s (3 : Fin 16)).val = base)
    (one : (reg s (4 : Fin 16)).val = 1) (two : (reg s (9 : Fin 16)).val = 2)
    (old : QueryLogAt s.data table base patches)
    (tableFit : table+2*patches.length ≤ workCap)
    (basePositive : 0 < base) (space : base+patches.length ≤ workCap) (word : workCap < 2^bits) :
    ∃ t steps, steps ≤ 10*patches.length+3 ∧
      run (scanRetained (hi := hi) (hw := hw)).code input steps (Phase.initial s) =
        some ⟨t,steps⟩ ∧ t.data = s.data ∧
      (∀ r : Fin 16, r = 0 ∨ 10 ≤ r.val → reg t r = reg s r) ∧
      ((reg t (8 : Fin 16)).val = 0 ∨ (reg t (8 : Fin 16)).val < workCap) ∧
      (if (reg t (8 : Fin 16)).val = 0 then none else t.data[(reg t (8 : Fin 16)).val]?) =
        patchValue address patches := by
  obtain ⟨t,work,bound,ran,location,kept,memoryT⟩ :=
    run_scanRetained input s (patchSpans patches) query tableReg
      (by rwa [patchSpans_length]) baseReg one two old.descriptors
      (by rwa [patchSpans_length]) (by rwa [patchSpans_words]) word
  refine ⟨t,work,by rwa [patchSpans_length] at bound,ran,memoryT,
    fun r fixed => kept r (fixed.imp_right fun saved => .inr (.inr (.inr saved))),?_,?_⟩
  · rw [location]
    cases hit : retainedAddress address (patchSpans patches) base with
    | none => exact .inl rfl
    | some a =>
      have room := (retainedAddress_bounds hit).2
      rw [patchSpans_words] at room
      exact .inr (Nat.lt_of_lt_of_le room space)
  · have lookup := old.values.lookup (address := address)
    rw [location,memoryT]
    cases hit : retainedAddress address (patchSpans patches) base with
    | none => simpa [hit] using lookup
    | some a =>
      have notZero : a ≠ 0 := by have := (retainedAddress_bounds hit).1; omega
      simpa [hit,notZero] using lookup

end PaperB.StaticLookup.RamOwnerRetention
