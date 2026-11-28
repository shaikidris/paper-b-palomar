module

public import PaperB.RamOwnerLookupComplete

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace PaperB.StaticLookup.RamOwnerRetention

open Machine (Word)
open RamProgram RamProgram.FixedROM
open RamWeightedSlices (outerLayout)
open RamQuotientSeed (image opsPhase run_ops copyPhase run_copy)
open RamLayoutStraight (Op Fits eval)
open RamLadder (atCell)

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2^bits} {hw : workCap ≤ 2^bits}
local notation "M" => outerLayout bits inputCap workCap hi hw

/-- The start address and length of one retained range. -/
structure Span where
  start : Nat
  words : Nat

def payloadWords : List Span → Nat
  | [] => 0
  | a :: rest => a.words + payloadWords rest

/-- Runtime descriptors are laid out as successive address-length pairs. -/
def Descriptors (mem : Array (Word bits)) (base : Nat) : List Span → Prop
  | [] => True
  | a :: rest =>
    atCell mem base a.start ∧ atCell mem (base+1) a.words ∧ Descriptors mem (base+2) rest

def PackedAt (source target : Array (Word bits)) (base : Nat) : List Span → Prop
  | [] => True
  | a :: rest =>
    (∀ j < a.words, target[base+j]? = source[a.start+j]?) ∧
      PackedAt source target (base+a.words) rest

theorem Descriptors.keep {before after : Array (Word bits)}
    {base stop : Nat} {rows : List Span}
    (table : Descriptors before base rows) (ends : base+2*rows.length ≤ stop)
    (frame : ∀ j < stop, after[j]? = before[j]?) :
    Descriptors after base rows := by
  induction rows generalizing base with
  | nil => exact True.intro
  | cons a rest ih =>
    obtain ⟨address,len,tail⟩ := table
    refine ⟨?_,?_,ih tail (by simp only [List.length_cons] at ends; omega)⟩
    · unfold atCell at address ⊢
      rw [frame base (by simp only [List.length_cons] at ends; omega)]
      exact address
    · unfold atCell at len ⊢
      rw [frame (base+1) (by simp only [List.length_cons] at ends; omega)]
      exact len

theorem PackedAt.source_keep {before after target : Array (Word bits)}
    {base stop : Nat} {rows : List Span}
    (packed : PackedAt after target base rows)
    (ends : ∀ a ∈ rows, a.start+a.words ≤ stop)
    (frame : ∀ j < stop, after[j]? = before[j]?) :
    PackedAt before target base rows := by
  induction rows generalizing base with
  | nil => exact True.intro
  | cons a rest ih =>
    have left := ends a (List.mem_cons_self ..)
    exact ⟨fun j hj => (packed.1 j hj).trans (frame _ (by omega)),
      ih packed.2 (fun x hx => ends x (List.mem_cons_of_mem _ hx))⟩

private def setupOps (wide : 1 < 2^bits) : List (Op bits) :=
  [.constant 1 ⟨1,wide⟩, .read 11 0, .add 0 0 1, .read 13 0,
    .add 0 0 1, .copy 12 2, .add 2 2 13, .add 13 11 13]

private def spanPhase (wide : 1 < 2^bits) : Phase M :=
  (opsPhase (setupOps wide)).link copyPhase

/-- The copier preserves the descriptor and output cursors outside the
registers used by the existing contiguous copy loop. -/
private theorem run_span (wide : 1 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (a : Span) {table dst : Nat}
    (cursor : (image s).reg 0 = table) (output : (image s).reg 2 = dst)
    (address : atCell s.data table a.start) (length : atCell s.data (table+1) a.words)
    (tableFit : table+2 ≤ workCap) (sourceBefore : a.start+a.words ≤ dst)
    (destinationFit : dst+a.words ≤ workCap) :
    ∃ t, run (spanPhase (hi := hi) (hw := hw) wide).code input (6*a.words+11)
        (Phase.initial s) = some ⟨t,6*a.words+11⟩ ∧
      (∀ j < a.words, t.data[dst+j]? = s.data[a.start+j]?) ∧
      (∀ j, j < dst ∨ dst+a.words ≤ j → t.data[j]? = s.data[j]?) ∧
      (image t).reg 0 = table+2 ∧ (image t).reg 2 = dst+a.words := by
  have sourceAt : (image s).cell table = some a.start := address
  have lenAt : (image s).cell (table+1) = some a.words := length
  have fits : Fits workCap (setupOps wide) (image s) := by
    simp [setupOps, Fits, Op.fits, Op.eval, RamLayoutStraight.Image.setReg, cursor,
      output, sourceAt, lenAt]
    omega
  obtain ⟨s₁, setup, result⟩ := run_ops input s (setupOps wide) fits
  have memory : s₁.data = s.data := by
    apply Array.ext_getElem?
    intro j
    apply Option.map_injective (f := (Fin.val : Word bits → Nat)) (fun _ _ h => Fin.ext h)
    change (image s₁).cell j = (image s).cell j
    rw [result]
    rfl
  have fields (r : Fin 15) : (image s₁).reg r = (eval (setupOps wide) (image s)).reg r :=
    congrArg (fun i => i.reg r) result
  have one : (image s₁).reg 1 = 1 := by
    rw [fields]
    simp [setupOps, eval, Op.eval, RamLayoutStraight.Image.setReg]
  have sourceReg : (image s₁).reg 11 = a.start := by
    rw [fields]
    simp [setupOps, eval, Op.eval, RamLayoutStraight.Image.setReg, cursor, sourceAt]
  have into : (image s₁).reg 12 = dst := by
    rw [fields]
    simp [setupOps, eval, Op.eval, RamLayoutStraight.Image.setReg, output]
  have last : (image s₁).reg 13 = a.start+a.words := by
    rw [fields]
    simp [setupOps, eval, Op.eval, RamLayoutStraight.Image.setReg, cursor, sourceAt, lenAt]
  obtain ⟨s₂, copied, payload, frame, keep⟩ :=
    run_copy input s₁ word (by omega) destinationFit sourceBefore one sourceReg into last
  obtain ⟨t, _, regs, data, ran, _, _⟩ :=
    run_linked_pair (opsPhase (setupOps wide)) copyPhase.code
      (Nat.zero_lt_of_lt copyPhase.haltFits) setup copied
  have runs : (setupOps wide).length+1+(6*a.words+2) = 6*a.words+11 := by
    change 8+1+(6*a.words+2) = _
    omega
  rw [runs] at ran
  have transferred (r : Fin 15) : (image t).reg r = (image s₂).reg r := by
    simp only [image, reg, readReg, regs]
  refine ⟨t, ran, ?_, ?_, ?_, ?_⟩
  · intro j ok
    rw [data, payload j ok, memory]
  · intro j outside
    rw [data, frame j outside, memory]
  · rw [transferred, keep 0 (by decide), fields]
    simp [setupOps, eval, Op.eval, RamLayoutStraight.Image.setReg, cursor]
  · rw [transferred, keep 2 (by decide), fields]
    simp [setupOps, eval, Op.eval, RamLayoutStraight.Image.setReg, cursor, output, lenAt]

private def packPhases (wide : 1 < 2^bits) : Nat → Phase M
  | 0 => Phase.ofLast (#[.halt] : Program M) 0 rfl rfl rfl
  | n+1 => (spanPhase wide).link (packPhases wide n)

theorem run_packPhases (wide : 1 < 2^bits) (word : workCap < 2^bits)
    (input : Input M) (s : State M) (rows : List Span) {table dst : Nat}
    (cursor : (image s).reg 0 = table) (output : (image s).reg 2 = dst)
    (descriptors : Descriptors s.data table rows)
    (tableBefore : table+2*rows.length ≤ dst)
    (sourceBefore : ∀ a ∈ rows, a.start+a.words ≤ dst)
    (destinationFit : dst+payloadWords rows ≤ workCap) :
    ∃ t, run (packPhases (hi := hi) (hw := hw) wide rows.length).code input
        (6*payloadWords rows+11*rows.length+1) (Phase.initial s) =
      some ⟨t,6*payloadWords rows+11*rows.length+1⟩ ∧
      PackedAt s.data t.data dst rows ∧
      (∀ j, j < dst ∨ dst+payloadWords rows ≤ j → t.data[j]? = s.data[j]?) := by
  induction rows generalizing s table dst with
  | nil => exact ⟨Phase.initial s, rfl, True.intro, fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨address,len,tail⟩ := descriptors
    have tableRoom : table+2 ≤ workCap := by
      simp only [List.length_cons] at tableBefore
      unfold payloadWords at destinationFit
      omega
    have destRoom : dst+a.words ≤ workCap := by unfold payloadWords at destinationFit; omega
    obtain ⟨middle, first, written, frame, cursorM, outputM⟩ :=
      run_span wide word input s a cursor output address len tableRoom
        (sourceBefore a (List.mem_cons_self ..)) destRoom
    have below (j : Nat) (hj : j < dst) := frame j (.inl hj)
    have beforeTail : table+2+2*rest.length ≤ dst := by
      simp only [List.length_cons] at tableBefore
      omega
    have keptTable := tail.keep beforeTail below
    have beforeSources (x : Span) (member : x ∈ rest) : x.start+x.words ≤ dst :=
      sourceBefore x (List.mem_cons_of_mem _ member)
    obtain ⟨complete, second, packed, keep⟩ :=
      ih middle cursorM outputM keptTable (by omega) (fun x hx => by have := beforeSources x hx; omega)
        (by unfold payloadWords at destinationFit; omega)
    let tailPhase := packPhases (hi := hi) (hw := hw) wide rest.length
    obtain ⟨t, _, _, same, ran, _, _⟩ :=
      run_linked_pair (spanPhase wide) tailPhase.code (Nat.zero_lt_of_lt tailPhase.haltFits) first second
    have work : (6*a.words+11)+(6*payloadWords rest+11*rest.length+1) =
        6*payloadWords (a::rest)+11*(a::rest).length+1 := by
      simp only [payloadWords, List.length_cons]
      omega
    rw [work] at ran
    refine ⟨t, ran, ?_, ?_⟩
    · rw [same]
      exact ⟨fun j hj => (keep _ (.inl (by omega))).trans (written j hj),
        packed.source_keep beforeSources below⟩
    · intro j outside
      rw [same, keep _ (by unfold payloadWords at outside; omega),
        frame _ (by unfold payloadWords at outside; omega)]

/-- Each query needs at most these eight ranges of the completed owner's
arena. The extension includes the drops, occurrence and lookup windows. -/
def lookupSpans {H : LabelledQuotient} {F : JumpForest}
    {floor bases : Nat} {positive : 0 < F.size}
    (X : RamQuotientArena.Layout H F bits workCap floor bases positive) : List Span :=
  [⟨3,19⟩, ⟨X.L.recognition.ranks,H.vertexCount⟩, ⟨X.L.recognition.labels,H.vertexCount⟩,
    ⟨X.K.records,3*F.size⟩, ⟨X.K.left,F.size⟩, ⟨X.K.right,F.size⟩,
    ⟨bases,6*H.vertexCount⟩, ⟨floor,RamQuotientArena.extraWords F.size⟩]

theorem lookupSpans_words {H : LabelledQuotient} {F : JumpForest}
    {floor bases : Nat} {positive : 0 < F.size}
    (X : RamQuotientArena.Layout H F bits workCap floor bases positive) :
    payloadWords (lookupSpans X) = RamQuotientArena.extraWords F.size + 8*H.vertexCount + 5*F.size + 19 := by
  simp only [lookupSpans, payloadWords]
  omega

theorem lookupSpans_linear {H : LabelledQuotient} {F : JumpForest}
    {floor bases : Nat} {positive : 0 < F.size}
    (X : RamQuotientArena.Layout H F bits workCap floor bases positive)
    (forestSize : F.size ≤ H.vertexCount+1)
    (arenaSize : RamQuotientArena.extraWords F.size ≤ 43911*H.vertexCount) :
    payloadWords (lookupSpans X) ≤ 43950*H.vertexCount := by
  have nonempty := H.root.isLt
  rw [lookupSpans_words]
  omega

theorem lookupSpans_before {H : LabelledQuotient} {F : JumpForest}
    {floor bases stop : Nat} {positive : 0 < F.size}
    (X : RamQuotientArena.Layout H F bits workCap floor bases positive)
    (directory : X.L.read.drops.directory ≤ stop)
    (arena : floor + RamQuotientArena.extraWords F.size ≤ stop) :
    ∀ a ∈ lookupSpans X, a.start+a.words ≤ stop := by
  have header : 3+19 ≤ stop := Nat.le_trans X.directoriesHigh directory
  have precedes start words (row : (start,words) ∈
      [(X.L.recognition.ranks,H.vertexCount),(X.L.recognition.labels,H.vertexCount),
        (X.K.records,3*F.size),(X.K.left,F.size),(X.K.right,F.size),(X.K.descriptor,4),
        (X.K.rows,5*F.size),(bases,6*H.vertexCount),(X.S.occurrence,16*F.size+4)]) :
      start + words ≤ stop := Nat.le_trans (X.allBefore (start,words) row) directory
  intro a member
  simp only [lookupSpans, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact header
  · exact precedes _ _ (by simp)
  · exact precedes _ _ (by simp)
  · exact precedes _ _ (by simp)
  · exact precedes _ _ (by simp)
  · exact precedes _ _ (by simp)
  · exact precedes _ _ (by simp)
  · exact arena

/-- Serialize the selected owner words by a fixed eight-range program. -/
def packLookup (wide : 1 < 2^bits) : Phase M := packPhases wide 8

theorem run_packLookup {H : LabelledQuotient} {F : JumpForest}
    {floor bases : Nat} {positive : 0 < F.size}
    (X : RamQuotientArena.Layout H F bits workCap floor bases positive)
    (wide : 1 < 2^bits) (word : workCap < 2^bits) (input : Input M) (s : State M)
    {table dst : Nat} (cursor : (image s).reg 0 = table) (output : (image s).reg 2 = dst)
    (descriptors : Descriptors s.data table (lookupSpans X)) (tableBefore : table+16 ≤ dst)
    (sourceBefore : ∀ a ∈ lookupSpans X, a.start+a.words ≤ dst)
    (destinationFit : dst+payloadWords (lookupSpans X) ≤ workCap) :
    let cost := 6*payloadWords (lookupSpans X)+89
    ∃ t, run (packLookup (hi := hi) (hw := hw) wide).code input cost (Phase.initial s) =
      some ⟨t,cost⟩ ∧ PackedAt s.data t.data dst (lookupSpans X) ∧
      (∀ j, j < dst ∨ dst+payloadWords (lookupSpans X) ≤ j → t.data[j]? = s.data[j]?) := by
  intro cost
  have tableFit : table+2*(lookupSpans X).length ≤ dst := tableBefore
  have certified := run_packPhases wide word input s (lookupSpans X) cursor output descriptors
    tableFit sourceBefore destinationFit
  exact certified

end PaperB.StaticLookup.RamOwnerRetention
