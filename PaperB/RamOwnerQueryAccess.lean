module

public import PaperB.RamOwnerQueryOverlay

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

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}

private abbrev accessLayout (inFit : inputCap ≤ 2^bits) (workFit : workCap ≤ 2^bits) :
    RamProgram.Layout bits := ⟨16,inputCap,workCap,inFit,workFit⟩

local notation "M" => accessLayout hi hw

/-- Before a query writes a word, use its retained initial value when present
and zero in the remainder of the temporary logical workspace. -/
def initialQueryWord (data : Array (Word bits)) (rows : List Span)
    (base address : Nat) : Word bits :=
  ((retainedAddress address rows base).bind (fun j => data[j]?)).getD 0

def overlayQueryWord (data : Array (Word bits)) (rows : List Span) (patches : List (QueryPatch bits))
    (base address : Nat) : Word bits :=
  (patchValue address patches).getD (initialQueryWord data rows base address)

private def readProbe : Phase M :=
  Phase.ofLast (#[.loadData 8 8,.halt] : Program M) 1 rfl rfl rfl

private def returnZero : Phase M :=
  Phase.ofLast (#[.halt] : Program M) 0 rfl rfl rfl

private def readIfPresent : Phase M :=
  Compare.branch (12 : Fin 16) (8 : Fin 16)
    (readProbe (hi := hi) (hw := hw)).code (returnZero (hi := hi) (hw := hw)).code

private def loadStaticArgs : List (Op bits) := [.copy 1 10,.copy 3 11]

private def probeStatic (wide : 16 < 2^bits) : Phase M :=
  (opsPhase loadStaticArgs).link ((translateRetained wide).link readIfPresent)

/-- Search the temporary write log before using the packed initial workspace.
Registers 10, 11 and 12 hold the static descriptor, static base and zero. -/
def readQueryOverlay (wide : 16 < 2^bits) : Phase M :=
  (scanRetained (hi := hi) (hw := hw)).link
    (Compare.branch (12 : Fin 16) (8 : Fin 16) (readProbe (hi := hi) (hw := hw)).code
      (probeStatic wide).code)

private theorem reg_eq {s t : State M} (same : s.regs = t.regs) (r : Fin 16) :
    reg s r = reg t r := by
  unfold reg readReg
  simp only [same]

private theorem run_probe (input : Input M) (s : State M) {value : Word bits}
    (stamped : s.data[(reg s (8 : Fin 16)).val]? = some value) :
    ∃ t, run (readProbe (hi := hi) (hw := hw)).code input 2 (Phase.initial s) = some ⟨t,2⟩ ∧
      reg t (8 : Fin 16) = value ∧ t.data = s.data := by
  obtain ⟨t,stepRead,pc,found,_,memoryT⟩ :=
    step_loadData_at (input := input) (s := Phase.initial s)
      (code := (readProbe (hi := hi) (hw := hw)).code) (dst := (8 : Fin 16)) (addr := (8 : Fin 16)) rfl
      stamped (by exact of_decide_eq_true rfl)
  have stop := step_halt_at (code := (readProbe (hi := hi) (hw := hw)).code) (input := input)
    (s := t) (by rw [show t.pc = 1 from pc]; rfl)
  exact ⟨t,(Steps.cons stepRead (.zero t)).halts stop,found,memoryT⟩

private theorem run_readIfPresent (input : Input M) (s : State M)
    (zero : (reg s (12 : Fin 16)).val = 0)
    (valid : (reg s (8 : Fin 16)).val = 0 ∨ (reg s (8 : Fin 16)).val < workCap) :
    ∃ t steps, steps ≤ 4 ∧
      run (readIfPresent (hi := hi) (hw := hw)).code input steps (Phase.initial s) = some ⟨t,steps⟩ ∧
      reg t (8 : Fin 16) =
        (if (reg s (8 : Fin 16)).val = 0 then none else s.data[(reg s (8 : Fin 16)).val]?).getD 0 ∧
      t.data = s.data := by
  let P := readProbe (hi := hi) (hw := hw)
  let Q := returnZero (hi := hi) (hw := hw)
  let c := (reg s (8 : Fin 16)).val
  by_cases present : 0 < c
  · have hiC : c < s.data.size := by
      rw [s.data_size]
      rcases valid with empty | found
      · change c = 0 at empty
        omega
      · exact found
    let value := s.data[c]'hiC
    have stamp : s.data[c]? = some value := by simp [hiC, value]
    obtain ⟨a,loaded,out,fa⟩ := run_probe input s stamp
    have path : run (if (reg s (12 : Fin 16)).val < c then P.code else Q.code)
        input 2 (Phase.initial s) = some ⟨a,2⟩ := by rwa [zero,ite_eq_left present]
    obtain ⟨t,ran,regsT,dataT⟩ := Compare.run_branch input s (12 : Fin 16) (8 : Fin 16)
      P.code Q.code path
    refine ⟨t,4,by decide,ran,?_,dataT.trans fa⟩
    rw [reg_eq regsT,out]
    change value = (if c = 0 then none else s.data[c]?).getD 0
    rw [ite_eq_right (by omega),stamp]
    rfl
  · have empty : c = 0 := by omega
    have ranZero : run Q.code input 1 (Phase.initial s) = some ⟨Phase.initial s,1⟩ := rfl
    have path : run (if (reg s (12 : Fin 16)).val < c then P.code else Q.code)
        input 1 (Phase.initial s) = some ⟨Phase.initial s,1⟩ := by rwa [zero,ite_eq_right present]
    obtain ⟨t,ran,regsT,dataT⟩ := Compare.run_branch input s (12 : Fin 16) (8 : Fin 16)
      P.code Q.code path
    refine ⟨t,3,by decide,ran,?_,dataT⟩
    rw [reg_eq regsT]
    apply Fin.ext
    change c = ((if c = 0 then none else s.data[c]?).getD 0).val
    simp [empty]

private theorem run_probeStatic (wide : 16 < 2^bits) (input : Input M) (s : State M)
    (rows : List Span) (count : rows.length = 8) {address table base : Nat}
    (query : (reg s (0 : Fin 16)).val = address)
    (tableReg : (reg s (10 : Fin 16)).val = table)
    (baseReg : (reg s (11 : Fin 16)).val = base)
    (zero : (reg s (12 : Fin 16)).val = 0)
    (desc : Descriptors s.data table rows)
    (tableRoom : table+16 ≤ workCap) (basePositive : 0 < base)
    (shape : base+payloadWords rows ≤ workCap) (word : workCap < 2^bits) :
    ∃ t steps, steps ≤ 95 ∧
      run (probeStatic (hi := hi) (hw := hw) wide).code input steps (Phase.initial s) = some ⟨t,steps⟩ ∧
      reg t (8 : Fin 16) = initialQueryWord s.data rows base address ∧ t.data = s.data := by
  obtain ⟨u,setup,effect⟩ := run_ops input s (loadStaticArgs (bits := bits)) ⟨trivial,trivial,trivial⟩
  have memU : u.data = s.data := by
    apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ eq => Fin.ext eq)
    change (image u).cell j = (image s).cell j
    rw [effect]
    rfl
  have addrU : (reg u (0 : Fin 16)).val = address := by
    change (image u).reg 0 = _
    rw [effect]
    exact query
  have tableU : (reg u (1 : Fin 16)).val = table := by
    change (image u).reg 1 = _
    rw [effect]
    exact tableReg
  have baseU : (reg u (3 : Fin 16)).val = base := by
    change (image u).reg 3 = _
    rw [effect]
    exact baseReg
  have zeroU : (reg u (12 : Fin 16)).val = 0 := by
    change (image u).reg 12 = _
    rw [effect]
    exact zero
  obtain ⟨v, k, _, bound, translate, _, _, out, hold, memV⟩ :=
    run_translateRetained wide input u rows count addrU tableU baseU (by rwa [memU])
      tableRoom shape word
  have zeroV : (reg v (12 : Fin 16)).val = 0 :=
    (congrArg Fin.val (hold 12 (by decide) (by decide))).trans zeroU
  have valid : (reg v (8 : Fin 16)).val = 0 ∨ (reg v (8 : Fin 16)).val < workCap := by
    rw [out]
    cases hit : retainedAddress address rows base with
    | none => exact .inl rfl
    | some a => exact .inr (Nat.lt_of_lt_of_le (retainedAddress_bounds hit).2 shape)
  obtain ⟨a,j,k4,finish,outA,memA⟩ := run_readIfPresent input v zeroV valid
  obtain ⟨b,_,regsB,dataB,second,_,_⟩ :=
    run_linked_pair (translateRetained wide) (readIfPresent (hi := hi) (hw := hw)).code
      (Nat.zero_lt_of_lt (readIfPresent (hi := hi) (hw := hw)).haltFits) translate finish
  obtain ⟨t,_,regsT,dataT,ran,_,_⟩ :=
    run_linked_pair (opsPhase (loadStaticArgs (bits := bits)))
      ((translateRetained wide).link (readIfPresent (hi := hi) (hw := hw))).code
      (Nat.zero_lt_of_lt ((translateRetained wide).link (readIfPresent (hi := hi) (hw := hw))).haltFits) setup second
  refine ⟨t,3+(k+j),by omega,ran,?_,dataT.trans (dataB.trans (memA.trans (memV.trans memU)))⟩
  rw [reg_eq regsT,reg_eq regsB,outA,out,memV,memU]
  unfold initialQueryWord
  cases hit : retainedAddress address rows base with
  | none => rfl
  | some a =>
    have notZero : a ≠ 0 := by have := (retainedAddress_bounds hit).1; omega
    simp [notZero]

theorem run_readQueryOverlay (wide : 16 < 2^bits) (input : Input M) (s : State M)
    (rows : List Span) (count : rows.length = 8) (patches : List (QueryPatch bits))
    {address logTable logBase table base : Nat}
    (query : (reg s (0 : Fin 16)).val = address)
    (logTableReg : (reg s (1 : Fin 16)).val = logTable)
    (logLimit : (reg s (2 : Fin 16)).val = logTable+2*patches.length)
    (logBaseReg : (reg s (3 : Fin 16)).val = logBase)
    (one : (reg s (4 : Fin 16)).val = 1) (two : (reg s (9 : Fin 16)).val = 2)
    (tableReg : (reg s (10 : Fin 16)).val = table)
    (baseReg : (reg s (11 : Fin 16)).val = base)
    (zero : (reg s (12 : Fin 16)).val = 0)
    (logAt : QueryLogAt s.data logTable logBase patches)
    (desc : Descriptors s.data table rows)
    (logTableRoom : logTable+2*patches.length ≤ workCap) (logPositive : 0 < logBase)
    (logRoom : logBase+patches.length ≤ workCap)
    (tableRoom : table+16 ≤ workCap) (basePositive : 0 < base)
    (shape : base+payloadWords rows ≤ workCap) (word : workCap < 2^bits) :
    ∃ t steps, steps ≤ 10*patches.length+100 ∧
      run (readQueryOverlay (hi := hi) (hw := hw) wide).code input steps (Phase.initial s) = some ⟨t,steps⟩ ∧
      reg t (8 : Fin 16) = overlayQueryWord s.data rows patches base address ∧ t.data = s.data := by
  let yes := readProbe (hi := hi) (hw := hw)
  let no := probeStatic (hi := hi) (hw := hw) wide
  obtain ⟨u,k,bound,ran,memU,keepU,valid,stamped⟩ :=
    run_findQueryPatch input s patches query logTableReg logLimit logBaseReg one two logAt
      logTableRoom logPositive logRoom word
  have zeroU : (reg u (12 : Fin 16)).val = 0 := by rw [keepU 12 (.inr (by decide)),zero]
  let pointer := (reg u (8 : Fin 16)).val
  have selected : ∃ v j, j ≤ 95 ∧
      run (if (reg u (12 : Fin 16)).val < pointer then yes.code else no.code)
        input j (Phase.initial u) = some ⟨v,j⟩ ∧
      reg v (8 : Fin 16) = overlayQueryWord s.data rows patches base address ∧ v.data = u.data := by
    by_cases hit : 0 < pointer
    · have room : pointer < u.data.size := by
        rw [u.data_size]
        rcases valid with none | found
        · change pointer = 0 at none
          omega
        · exact found
      let value := u.data[pointer]'room
      have cell : u.data[pointer]? = some value := by simp [value,room]
      have patch : patchValue address patches = some value := by
        change (if pointer = 0 then none else u.data[pointer]?) = _ at stamped
        rw [ite_eq_right (by omega),cell] at stamped
        exact stamped.symm
      obtain ⟨v,read,out,memV⟩ := run_probe input u cell
      refine ⟨v,2,by decide,?_,?_,memV⟩
      · rwa [zeroU,ite_eq_left hit]
      · rw [out]
        simp [overlayQueryWord,patch]
    · have empty : pointer = 0 := by omega
      have patch : patchValue address patches = none := by
        change (if pointer = 0 then none else u.data[pointer]?) = _ at stamped
        simpa [empty] using stamped.symm
      obtain ⟨v,j,bounded,read,out,memV⟩ :=
        run_probeStatic wide input u rows count
          ((congrArg Fin.val (keepU 0 (.inl rfl))).trans query)
          ((congrArg Fin.val (keepU 10 (.inr (by decide)))).trans tableReg)
          ((congrArg Fin.val (keepU 11 (.inr (by decide)))).trans baseReg)
          zeroU (by rwa [memU]) tableRoom basePositive shape word
      refine ⟨v,j,bounded,?_,?_,memV⟩
      · rwa [zeroU,ite_eq_right hit]
      · simpa [overlayQueryWord,patch,memU] using out
  obtain ⟨v,j,bounded,read,value,memV⟩ := selected
  obtain ⟨w,branch,regsW,dataW⟩ :=
    Compare.run_branch input u (12 : Fin 16) (8 : Fin 16) yes.code no.code read
  let choice := Compare.branch (12 : Fin 16) (8 : Fin 16) yes.code no.code
  obtain ⟨t,_,regsT,dataT,combined,_,_⟩ :=
    run_linked_pair (scanRetained (hi := hi) (hw := hw)) choice.code
      (Nat.zero_lt_of_lt choice.haltFits) ran branch
  exact ⟨t,k+(j+2),by omega,combined,(reg_eq regsT 8).trans ((reg_eq regsW 8).trans value),
    dataT.trans (dataW.trans (memV.trans memU))⟩


/-- The array seen by the logical query. Only the physical log and packed
initial words are stored in the machine constructing this view. -/
def QueryMemoryView (logical data : Array (Word bits)) (rows : List Span)
    (patches : List (QueryPatch bits)) (base : Nat) : Prop :=
  ∀ a < logical.size, logical[a]? = some (overlayQueryWord data rows patches base a)

def initialQueryMemory (data : Array (Word bits)) (rows : List Span) (base logicalSize : Nat) :
    Array (Word bits) :=
  Array.ofFn fun a : Fin logicalSize => initialQueryWord data rows base a.val

theorem initialQueryMemory_view (data : Array (Word bits)) (rows : List Span) (base logicalSize : Nat) :
    QueryMemoryView (initialQueryMemory data rows base logicalSize) data rows [] base := by
  intro a inside
  have valid : a < logicalSize := by simpa [initialQueryMemory] using inside
  simp [initialQueryMemory, overlayQueryWord, patchValue, valid]


/-- The completion agrees with every original word covered by a retained
range. This lets reader certificates transfer to the zero-filled workspace. -/
theorem initialQueryMemory_retains (data source : Array (Word bits)) (rows : List Span)
    (base : Nat) (packed : PackedAt source data base rows)
    {address : Nat} (inside : address < source.size)
    (covered : ∃ span ∈ rows, span.start ≤ address ∧ address < span.start+span.words) :
    (initialQueryMemory data rows base source.size)[address]? = source[address]? := by
  obtain ⟨physical,found⟩ := retainedAddress_of_covered (base := base) covered
  have wordAt := (retainedAddress_read packed found).2.2
  rw [Array.getElem?_eq_getElem inside] at wordAt ⊢
  have inModel : address < (initialQueryMemory data rows base source.size).size := by
    simpa [initialQueryMemory] using inside
  rw [Array.getElem?_eq_getElem inModel]
  simp [initialQueryMemory,initialQueryWord,found,wordAt]

/-- Reserve two descriptor words and one data word per possible store.
The descriptor and value ranges grow downwards independently. -/
theorem queryLog_nextRoom {start limit count workCap : Nat}
    (openSlot : count < limit) (fits : start+3*limit ≤ workCap) :
    let table := start+2*(limit-count)
    let base := start+3*limit-count
    2 ≤ table ∧ 1 ≤ base ∧ table+2*count ≤ base-1 ∧
      start ≤ table-2 ∧ base+count ≤ workCap ∧
      table-2 = start+2*(limit-(count+1)) ∧ base-1 = start+3*limit-(count+1) := by
  dsimp
  omega

theorem QueryMemoryView.push {logical before after : Array (Word bits)}
    {rows : List Span} {patches : List (QueryPatch bits)} {packedBase : Nat}
    (view : QueryMemoryView logical before rows patches packedBase)
    (patch : QueryPatch bits) (addressFit : patch.address.val < logical.size)
    (frame : ∀ j, packedBase ≤ j → j < packedBase+payloadWords rows → after[j]? = before[j]?) :
    QueryMemoryView (logical.set patch.address.val patch.value addressFit)
      after rows (patch::patches) packedBase := by
  intro a inside
  have aFit : a < logical.size := by simpa only [Array.size_set] using inside
  have initial : initialQueryWord after rows packedBase a = initialQueryWord before rows packedBase a := by
    unfold initialQueryWord
    cases found : retainedAddress a rows packedBase with
    | none => rfl
    | some j =>
      have range := retainedAddress_bounds found
      simp only [Option.bind_some, frame j range.1 range.2]
  by_cases hit : a = patch.address.val
  · subst a
    simp [overlayQueryWord,patchValue]
  · simpa only [Array.getElem?_set, Ne.symm hit, ite_false, overlayQueryWord, patchValue,
      hit, initial] using view a aFit

/-- Simulate one logical store by appending a patch. The static bytes and
their descriptor table are shared across the entire query. -/
theorem run_storeQueryMemory (wide : 2 < 2^bits) (input : Input M) (s : State M)
    (rows : List Span) (patches : List (QueryPatch bits)) (logical : Array (Word bits))
    {table base packedTable packedBase : Nat}
    (tableReg : (image s).reg 1 = table) (baseReg : (image s).reg 3 = base)
    (log : QueryLogAt s.data table base patches)
    (descriptors : Descriptors s.data packedTable rows)
    (view : QueryMemoryView logical s.data rows patches packedBase)
    (addressFit : (reg s (0 : Fin 16)).val < logical.size)
    (tableStart : 2 ≤ table) (baseStart : 1 ≤ base)
    (separate : table+2*patches.length ≤ base-1)
    (packedBefore : packedBase+payloadWords rows ≤ table-2)
    (descBefore : packedTable+2*rows.length ≤ packedBase)
    (space : base+patches.length ≤ workCap) (word : workCap < 2^bits) :
    let patch : QueryPatch bits := ⟨reg s (0 : Fin 16), reg s (10 : Fin 16)⟩
    ∃ t, run (pushQueryPatch (hi := hi) (hw := hw) wide).code input 9 (Phase.initial s) = some ⟨t,9⟩ ∧
      (image t).reg 1 = table-2 ∧ (image t).reg 3 = base-1 ∧ (image t).reg 2 = (image s).reg 2 ∧
      QueryLogAt t.data (table-2) (base-1) (patch::patches) ∧ Descriptors t.data packedTable rows ∧
      QueryMemoryView (logical.set patch.address.val patch.value addressFit) t.data rows
        (patch::patches) packedBase ∧
      (∀ j, j ≠ table-2 → j ≠ table-1 → j ≠ base-1 → t.data[j]? = s.data[j]?) := by
  intro patch
  obtain ⟨t,ran,tableT,baseT,limitT,logT,frame⟩ :=
    run_pushQueryPatch wide input s patches tableReg baseReg log tableStart baseStart separate space word
  have saved (j : Nat) (inside : j < table-2) : t.data[j]? = s.data[j]? :=
    frame j (by omega) (by omega) (by omega)
  refine ⟨t,ran,tableT,baseT,limitT,logT,descriptors.keep (stop := table-2) (by omega) saved,?_,frame⟩
  exact view.push patch addressFit (fun j _ inside => saved j (by omega))

end PaperB.StaticLookup.RamOwnerRetention
