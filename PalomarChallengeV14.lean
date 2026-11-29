module

public import Std

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.proofsInPublic true

/-! Paper B's finite DAGs, bounded failures, and deterministic Word-RAM model.
The input is the outgoing adjacency lists in compressed sparse row form.
Construction keeps a flat index. Each later query can read that index and
its failure and target registers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PaperB

/-- Directed path over an explicit step relation `edge`, avoiding `failed` at every
    visited vertex including both endpoints (`refl` has length zero). -/
inductive AvoidPath {V : Type} (edge : V → V → Prop) (failed : V → Prop) :
    V → V → Prop where
  | refl (u : V) (alive : ¬ failed u) :
      AvoidPath edge failed u u
  | step (u w v : V)
      (alive : ¬ failed u)
      (arc : edge u w)
      (rest : AvoidPath edge failed w v) :
      AvoidPath edge failed u v

/-- Sum of list lengths, counting parallel arc occurrences with multiplicity. -/
def listLengthSum {α : Type} : List (List α) → Nat
  | [] => 0
  | xs :: xss => xs.length + listLengthSum xss

/-- Explicit query failure specification of at most two original vertex IDs.
    Two equal IDs `two a a` denote a singleton failure. -/
inductive FailureSet (n : Nat) : Type where
  | none : FailureSet n
  | one (a : Fin n) : FailureSet n
  | two (a b : Fin n) : FailureSet n
  deriving DecidableEq

namespace FailureSet

def Mem {n : Nat} (F : FailureSet n) (x : Fin n) : Prop :=
  match F with
  | .none => False
  | .one a => x = a
  | .two a b => x = a ∨ x = b

end FailureSet

/-- Explicit finite directed multigraph on original `Fin vertexCount` identifiers.
    Adjacency lists are concrete data (`Array` of `List`), with parallel arcs
    preserved as repeated list entries. -/
structure Digraph where
  vertexCount : Nat
  adj : Array (List (Fin vertexCount))
  adj_size : adj.size = vertexCount

namespace Digraph

/-- Outgoing adjacency list of `u`, preserving parallel arcs. -/
def outArcs (g : Digraph) (u : Fin g.vertexCount) : List (Fin g.vertexCount) :=
  g.adj[u.val]'(by rw [g.adj_size]; exact u.isLt)

/-- Existence of at least one arc `u → v` in `g`. -/
def HasArc (g : Digraph) (u v : Fin g.vertexCount) : Prop :=
  v ∈ g.outArcs u

/-- Total directed arc count `m = |E(G)|`, counting parallel arcs. -/
def arcCount (g : Digraph) : Nat :=
  listLengthSum g.adj.toList

/-- Separate acyclicity condition witnessed in `Prop` by a topological rank. -/
def IsAcyclic (g : Digraph) : Prop :=
  ∃ rank : Fin g.vertexCount → Nat,
    ∀ u v : Fin g.vertexCount, g.HasArc u v → rank u < rank v

/-- Surviving directed path in `g` avoiding `failed` (includes both endpoints and length zero). -/
abbrev SurvivingPath (g : Digraph) (failed : Fin g.vertexCount → Prop) :
    Fin g.vertexCount → Fin g.vertexCount → Prop :=
  AvoidPath g.HasArc failed

/-- Surviving `r`-to-`t` reachability in `g - F`. -/
def ReachableAvoiding (g : Digraph) (F : FailureSet g.vertexCount)
    (r t : Fin g.vertexCount) : Prop :=
  g.SurvivingPath F.Mem r t

end Digraph

end PaperB

/-! The instruction semantics, packed input ABI, and cost observations used
by the checked two-vertex-failure reachability oracle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PaperB.Machine

abbrev Word (bits : Nat) := Fin (2 ^ bits)

end PaperB.Machine

namespace PaperB.WordOps

open PaperB.Machine

def zero (bits : Nat) : Word bits :=
  ⟨0, Nat.two_pow_pos bits⟩

/-- One word addition, modulo `2^bits`. -/
def add {bits : Nat} (x y : Word bits) : Word bits :=
  ⟨(x.val + y.val) % (2 ^ bits), Nat.mod_lt _ (Nat.two_pow_pos bits)⟩

/-- One word subtraction. Adding the modulus avoids truncated subtraction. -/
def sub {bits : Nat} (x y : Word bits) : Word bits :=
  ⟨(2 ^ bits + x.val - y.val) % (2 ^ bits),
    Nat.mod_lt _ (Nat.two_pow_pos bits)⟩

/-- One word bitwise AND. -/
def band {bits : Nat} (x y : Word bits) : Word bits :=
  ⟨x.val &&& y.val, by
    have hx : x.val < 2 ^ bits := x.isLt
    have hy : y.val < 2 ^ bits := y.isLt
    first
    | apply Nat.and_lt_two_pow <;> assumption
    | exact Nat.lt_of_le_of_lt (by apply Nat.and_le_left) hx
    | exact Nat.lt_of_le_of_lt (by apply Nat.and_le_right) hy⟩

/-- One unsigned word comparison. -/
def ltb {bits : Nat} (x y : Word bits) : Bool :=
  decide (x.val < y.val)

end PaperB.WordOps

namespace PaperB.RamProgram

open PaperB.Machine (Word)
open PaperB.WordOps (add sub band ltb)

structure Layout (bits : Nat) where
  registerCount : Nat
  inputCap : Nat
  workCap : Nat
  inputFits : inputCap ≤ 2 ^ bits
  workFits : workCap ≤ 2 ^ bits

-- The full preallocated input array is readable. It is not part of mutable state.
structure Input {bits : Nat} (L : Layout bits) where
  words : Array (Word bits)
  size_eq : words.size = L.inputCap

structure State {bits : Nat} (L : Layout bits) where
  regs : Array (Word bits)
  data : Array (Word bits)
  pc : Nat
  regs_size : regs.size = L.registerCount
  data_size : data.size = L.workCap

inductive Instr (bits registerCount : Nat) where
  | imm (dst : Fin registerCount) (value : Word bits)
  | mov (dst src : Fin registerCount)
  | add (dst lhs rhs : Fin registerCount)
  | sub (dst lhs rhs : Fin registerCount)
  | band (dst lhs rhs : Fin registerCount)
  | loadInput (dst addr : Fin registerCount)
  | loadData (dst addr : Fin registerCount)
  | storeData (addr src : Fin registerCount)
  | branchLt (lhs rhs : Fin registerCount) (ltPC gePC : Nat)
  | goto (target : Nat)
  | halt
  | shr1 (dst src : Fin registerCount)

abbrev Program {bits : Nat} (L : Layout bits) :=
  Array (Instr bits L.registerCount)

inductive Transition {bits : Nat} (L : Layout bits) where
  | next (state : State L)
  | halted (state : State L)

variable {bits : Nat} {L : Layout bits}

def readReg (s : State L) (r : Fin L.registerCount) : Word bits :=
  s.regs[r.val]'(by simpa only [s.regs_size] using r.isLt)

def writeReg (s : State L) (r : Fin L.registerCount) (w : Word bits) :
    State L :=
  let h : r.val < s.regs.size := by simpa only [s.regs_size] using r.isLt
  { s with
    regs := s.regs.set r.val w h
    regs_size := by simp only [Array.size_set, s.regs_size] }

def advance (code : Program L) (s : State L) (pc : Nat) :
    Option (Transition L) :=
  if pc < code.size then some (.next { s with pc := pc }) else none

/-- Unsigned right shift by one: exact natural division, without wraparound. -/
def shr1Word (w : Word bits) : Word bits :=
  ⟨w.val / 2, Nat.lt_of_le_of_lt (Nat.div_le_self w.val 2) w.isLt⟩

/-- Reject an invalid fetch, memory access, or chosen successor PC. -/
def step (code : Program L) (input : Input L) (s : State L) :
    Option (Transition L) := do
  let instr ← code[s.pc]?
  let put (dst : Fin L.registerCount) (w : Word bits) :=
    advance code (writeReg s dst w) (s.pc + 1)
  match instr with
  | .imm dst w => put dst w
  | .mov dst src => put dst (readReg s src)
  | .add dst x y => put dst (add (readReg s x) (readReg s y))
  | .sub dst x y => put dst (sub (readReg s x) (readReg s y))
  | .band dst x y => put dst (band (readReg s x) (readReg s y))
  | .loadInput dst addr => do
    let w ← input.words[(readReg s addr).val]?
    put dst w
  | .loadData dst addr => do
    let w ← s.data[(readReg s addr).val]?
    put dst w
  | .storeData addr src =>
    let i := (readReg s addr).val
    if h : i < s.data.size then
      advance code
        { s with
          data := s.data.set i (readReg s src) h
          data_size := by simp only [Array.size_set, s.data_size] }
        (s.pc + 1)
    else none
  | .branchLt x y ltPC gePC =>
    advance code s (if ltb (readReg s x) (readReg s y) then ltPC else gePC)
  | .goto target => advance code s target
  | .halt => some (.halted s)
  | .shr1 dst src => put dst (shr1Word (readReg s src))

structure Result {bits : Nat} (L : Layout bits) where
  finalState : State L
  executed : Nat

/-- Return a result only on halt. Halt counts as one executed instruction. -/
def run (code : Program L) (input : Input L) :
    Nat → State L → Option (Result L)
  | 0, _ => none
  | n + 1, s =>
    match step code input s with
    | none => none
    | some (.halted t) => some ⟨t, 1⟩
    | some (.next t) =>
      match run code input n t with
      | none => none
      | some r => some { r with executed := r.executed + 1 }

/-- Model word slots only: input, data, and registers; excludes code and PC. -/
def storageWords (input : Input L) (s : State L) : Nat :=
  input.words.size + s.data.size + s.regs.size

def footprint (L : Layout bits) : Nat :=
  L.inputCap + L.workCap + L.registerCount

end PaperB.RamProgram

namespace PaperB.OracleContract

def L (n : Nat) : Nat :=
  Nat.log2 (n + 1) + 1

theorem one_le_L (n : Nat) : 1 ≤ L n :=
  Nat.succ_le_succ (Nat.zero_le (Nat.log2 (n + 1)))

/-- The base width plus fixed, layout-dependent slack. Here `m`
counts arc occurrences, including parallel arcs. -/
def wordBits (wordSlack n m : Nat) : Nat :=
  L (n + m) + wordSlack

/-- `L s` is the ceiling of `log₂ (s + 2)`, so for fixed `wordSlack`
these bounds give Θ(log(n + m + 2)) bits uniformly in `n` and `m`,
including the single-vertex case. -/
theorem wordBits_bounds (wordSlack n m : Nat) :
    L (n + m) ≤ wordBits wordSlack n m ∧
    wordBits wordSlack n m ≤ (wordSlack + 1) * L (n + m) := by
  constructor
  · unfold wordBits
    exact Nat.le_add_right _ _
  · calc
      wordBits wordSlack n m = wordSlack + L (n + m) :=
        Nat.add_comm (L (n + m)) wordSlack
      _ = wordSlack * 1 + L (n + m) := by rw [Nat.mul_one]
      _ ≤ wordSlack * L (n + m) + L (n + m) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left wordSlack (one_le_L (n + m))) _
      _ = (wordSlack + 1) * L (n + m) := by rw [Nat.add_mul, Nat.one_mul]

/-- The single-vertex, zero-arc input uses two base bits. -/
theorem wordBits_single_vertex (wordSlack : Nat) :
    wordBits wordSlack 1 0 = 2 + wordSlack := by
  have h : L (1 + 0) = 2 := by decide
  rw [wordBits, h]

/-- The immutable index has only layout metadata and a flat word payload. -/
structure WordIndex where
  vertices : Nat
  bits : Nat
  words : Array (Fin (2 ^ bits))

structure BuildObservation (bits : Nat) where
  words : Array (Fin (2 ^ bits))
  operations : Nat
  peakLiveWords : Nat
  retainedWords : Nat

def BuildObservation.index {bits : Nat}
    (b : BuildObservation bits) (n : Nat) : WordIndex :=
  ⟨n, bits, b.words⟩

structure QueryObservation where
  answer : Bool
  operations : Nat

/--
Candidate interface, not an executable word-machine semantics. The fixed
`wordSlack` determines the build width and thus the index width seen by
the query program. The build observer takes the graph itself, which
stores its explicit adjacency lists.
EX0.3 must justify the layout and the interpretation of each observation as
a machine run. In particular, the build observation must charge for the
index header and the full retained footprint, not just the logical length
of the payload. `none` supplies no completed-run observation.
-/
structure CandidateInterface (wordSlack : Nat) where
  BuildProgram : Type
  QueryProgram : Type
  observeBuild : BuildProgram → (g : Digraph) → Fin g.vertexCount →
    Option (BuildObservation (wordBits wordSlack g.vertexCount g.arcCount))
  observeQuery : QueryProgram → (I : WordIndex) →
    FailureSet I.vertices → Fin I.vertices → Option QueryObservation

end PaperB.OracleContract

namespace BinaryCapacity

def logWidth (n : Nat) : Nat := Nat.log2 (n + 1) + 1

theorem base_fits (n : Nat) : n + 1 < 2 ^ logWidth n := by
  unfold logWidth
  exact Nat.lt_log2_self

theorem cap_fits (n k slack : Nat) (hk : k ≤ 2 ^ slack) :
    k * (n + 1) < 2 ^ (logWidth n + slack) := by
  have hp : 0 < (2 : Nat) ^ slack := Nat.pow_pos (by decide)
  calc
    k * (n + 1) ≤ 2 ^ slack * (n + 1) := Nat.mul_le_mul_right _ hk
    _ < 2 ^ slack * 2 ^ logWidth n :=
      Nat.mul_lt_mul_of_pos_left (base_fits n) hp
    _ = 2 ^ (logWidth n + slack) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ slack) (2 ^ logWidth n)]

end BinaryCapacity

namespace PaperB.OracleContract

/-- A physically measured linear payload fits the fixed-slack word width. -/
theorem linear_payload_fits (wordSlack n m factor cells : Nat)
    (hFactor : factor ≤ 2 ^ wordSlack) (hCells : cells ≤ factor * (n + m + 1)) :
    cells < 2 ^ wordBits wordSlack n m :=
  Nat.lt_of_le_of_lt hCells (BinaryCapacity.cap_fits (n + m) factor wordSlack hFactor)

end PaperB.OracleContract

namespace PaperB.OracleSealedIndexLayout

/-- Uniform fixed slack `wordSlack = 10` (`2^10 = 1024`) covering peak build
workspace, all retained words (`≤ 128 * n`), and all dense timestamps (`< 2 * n`). -/
def oracleWordSlack : Nat := 10

abbrev hdrTotalWords : Nat := 15

/-- Uniform fixed query scratch workspace (`workCap = 32`), zero-initialized
before each query without copying the sealed index. -/
abbrev queryWorkCap : Nat := 32

theorem oracle_slack_linear_fits (n m factor cells : Nat)
    (hFactor : factor ≤ 1024) (hCells : cells ≤ factor * (n + m + 1)) :
    cells < 2 ^ OracleContract.wordBits oracleWordSlack n m :=
  OracleContract.linear_payload_fits oracleWordSlack n m factor cells
    (Nat.le_trans hFactor (by decide : 1024 ≤ 2 ^ oracleWordSlack)) hCells

end PaperB.OracleSealedIndexLayout

namespace PaperB.RamDagReach

open PaperB
open PaperB.Machine (Word)
open PaperB.RamProgram
open PaperB.Digraph

abbrev layout16 (bits inputCap workCap : Nat)
    (hi : inputCap ≤ 2 ^ bits) (hw : workCap ≤ 2 ^ bits) : Layout bits :=
  ⟨16, inputCap, workCap, hi, hw⟩

/-- Exact immutable input length: `[n, m, r]`, `n + 1` CSR out-offsets, and `m` out-targets. -/
def rawDagInputCap (n m : Nat) : Nat := 4 + n + m

theorem rawDagInputCap_le (n m : Nat) : rawDagInputCap n m ≤ 4 * (n + m + 1) := by
  calc
    rawDagInputCap n m = (n + m) + 4 := by
      simp only [rawDagInputCap, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ ≤ 4 * (n + m) + 4 := by
      apply Nat.add_le_add_right
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n + m) (by decide : 1 ≤ 4)
    _ = 4 * (n + m + 1) := by simp only [Nat.mul_add, Nat.mul_one]

/-- Cumulative CSR outgoing-arc prefix offset `outPrefix g u`. -/
def outPrefix (g : Digraph) : Nat → Nat
  | 0 => 0
  | u + 1 => outPrefix g u + if h : u < g.vertexCount then (g.outArcs ⟨u, h⟩).length else 0

theorem listLengthSum_eq_sum_lengths {α : Type} (xss : List (List α)) :
    listLengthSum xss = (xss.map List.length).sum := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp only [listLengthSum, List.map_cons, List.sum_cons, ih]

/-- Flattened list of all outgoing target vertex IDs in CSR order. -/
def outTargetsList (g : Digraph) : List (Fin g.vertexCount) :=
  g.adj.toList.flatten

theorem outTargetsList_length (g : Digraph) :
    (outTargetsList g).length = g.arcCount := by
  unfold outTargetsList Digraph.arcCount
  rw [List.length_flatten, listLengthSum_eq_sum_lengths]

/-- Total construction of immutable raw DAG input words directly from `g.adj` and `r`. -/
def rawInputWords (bits : Nat) (g : Digraph) (r : Fin g.vertexCount) : Array (Word bits) :=
  let n := g.vertexCount
  let m := g.arcCount
  let header : Array (Word bits) :=
    #[Fin.ofNat (2 ^ bits) n, Fin.ofNat (2 ^ bits) m, Fin.ofNat (2 ^ bits) r.val]
  let offs : Array (Word bits) :=
    Array.ofFn fun u : Fin (n + 1) => Fin.ofNat (2 ^ bits) (outPrefix g u.val)
  let targets : Array (Word bits) :=
    (outTargetsList g).toArray.map (fun v => Fin.ofNat (2 ^ bits) v.val)
  header ++ offs ++ targets

theorem rawInputWords_size (bits : Nat) (g : Digraph) (r : Fin g.vertexCount) :
    (rawInputWords bits g r).size = rawDagInputCap g.vertexCount g.arcCount := by
  unfold rawInputWords rawDagInputCap
  simp only [Array.size_append, Array.size_map, Array.size_ofFn,
    List.size_toArray, outTargetsList_length]
  change 3 + (g.vertexCount + 1) + g.arcCount = 4 + g.vertexCount + g.arcCount
  rw [← Nat.add_assoc 3 g.vertexCount 1, Nat.add_right_comm 3 g.vertexCount 1]

/-- Construct an `Input` directly from `(g, r)` whenever `rawDagInputCap n m ≤ 2 ^ bits`. -/
def rawInputOfDigraph {bits workCap : Nat} (g : Digraph) (r : Fin g.vertexCount)
    (hi : rawDagInputCap g.vertexCount g.arcCount ≤ 2 ^ bits)
    (hw : workCap ≤ 2 ^ bits) :
    Input (layout16 bits (rawDagInputCap g.vertexCount g.arcCount) workCap hi hw) where
  words := rawInputWords bits g r
  size_eq := rawInputWords_size bits g r

end PaperB.RamDagReach

namespace PaperB.SealedBuild

open PaperB.Machine (Word)
open PaperB.RamProgram (Layout Input State Program Result run)

structure SealLayout {bits : Nat} (L : Layout bits) where
  registerFits : L.registerCount ≤ 2 ^ bits
  k : Nat
  k_le_workCap : k ≤ L.workCap

variable {bits : Nat} {L : Layout bits}

def initialState (L : Layout bits) : State L :=
  let zero : Word bits := ⟨0, Nat.pow_pos (by decide : 0 < (2 : Nat))⟩
  { regs := Array.replicate L.registerCount zero
    data := Array.replicate L.workCap zero
    pc := 0
    regs_size := by simp
    data_size := by simp }

/-- Copy exactly the chosen prefix. Its adequacy is a separate obligation. -/
def copyPrefix (cfg : SealLayout L) (s : State L) : Array (Word bits) :=
  Array.ofFn fun i : Fin cfg.k =>
    s.data[i.val]'(by
      rw [s.data_size]
      exact Nat.lt_of_lt_of_le i.isLt cfg.k_le_workCap)

end PaperB.SealedBuild

namespace PaperB.SealedQuery

open PaperB.Machine (Word)

structure Params (bits : Nat) where
  tag : Word bits
  failure0 : Word bits
  failure1 : Word bits
  target : Word bits

def zeroWord (bits : Nat) : Word bits :=
  ⟨0, Nat.pow_pos (by decide : 0 < (2 : Nat))⟩

/-- The register order is tag, first failure, second failure, target. -/
def Params.reg {bits : Nat} (q : Params bits) (i : Fin 4) : Word bits :=
  match i.val with
  | 0 => q.tag
  | 1 => q.failure0
  | 2 => q.failure1
  | _ => q.target

/-- Tags 0, 1, and 2 give the number of occupied failure slots.
Unused slots are zero; zero is also a valid ID in an occupied slot. -/
def Params.encode {bits n : Nat} (hn : n ≤ 2 ^ bits) (htag : 2 < 2 ^ bits)
    (failures : FailureSet n) (target : Fin n) : Params bits :=
  let vertexWord (v : Fin n) : Word bits :=
    ⟨v.val, Nat.lt_of_lt_of_le v.isLt hn⟩
  let z := zeroWord bits
  let t := vertexWord target
  match failures with
  | .none => ⟨z, z, z, t⟩
  | .one a => ⟨⟨1, Nat.lt_trans (by decide : 1 < 2) htag⟩, vertexWord a, z, t⟩
  | .two a b => ⟨⟨2, htag⟩, vertexWord a, vertexWord b, t⟩

structure Observation where
  answer : Bool
  executed : Nat
  initializedRegisters : Nat
  initializedWorkspace : Nat
  operations : Nat
  words : Nat

end PaperB.SealedQuery

namespace PaperB.SealedQueryR

open PaperB.Machine (Word)
open PaperB.SealedQuery (Params Observation)

def zeroWord (bits : Nat) : Word bits :=
  ⟨0, Nat.pow_pos (by decide : 0 < (2 : Nat))⟩

def layoutFor {bits : Nat} (R : Nat) (_hR : 4 ≤ R)
    (index : Array (Word bits)) (workCap : Nat)
    (hI : index.size ≤ 2 ^ bits) (hWork : workCap ≤ 2 ^ bits) :
    RamProgram.Layout bits where
  registerCount := R
  inputCap := index.size
  workCap := workCap
  inputFits := hI
  workFits := hWork

/-- The register count is fixed by the type. The workspace cap is chosen
with the bytecode; the only read-only RAM payload is `index`. -/
structure Phase (bits R : Nat) where
  hR : 4 ≤ R
  index : Array (Word bits)
  workCap : Nat
  hI : index.size ≤ 2 ^ bits
  hWork : workCap ≤ 2 ^ bits
  code : RamProgram.Program (layoutFor R hR index workCap hI hWork)

namespace Phase

variable {bits R : Nat}

def layout (p : Phase bits R) : RamProgram.Layout bits :=
  layoutFor R p.hR p.index p.workCap p.hI p.hWork

def input (p : Phase bits R) : RamProgram.Input p.layout :=
  ⟨p.index, rfl⟩

def initReg (q : Params bits) (i : Fin R) : Word bits :=
  if h : i.val < 4 then q.reg ⟨i.val, h⟩ else zeroWord bits

/-- Every run starts at PC zero with the ABI prefix, a zero register suffix,
and fresh zero workspace. The index is not copied into workspace. -/
def initialState (p : Phase bits R) (q : Params bits) :
    RamProgram.State p.layout where
  regs := Array.ofFn (initReg (R := R) q)
  data := Array.replicate p.workCap (zeroWord bits)
  pc := 0
  regs_size := by simp [layout, layoutFor]
  data_size := by simp [layout, layoutFor]

def report (p : Phase bits R) (s : RamProgram.State p.layout)
    (r : RamProgram.Result p.layout) : Observation :=
  let w := r.finalState.regs[0]'(by
    rw [r.finalState.regs_size]
    exact Nat.lt_of_lt_of_le (by decide : 0 < (4 : Nat)) p.hR)
  let nr := s.regs.size
  let nw := s.data.size
  { answer := decide (w.val ≠ 0)
    executed := r.executed
    initializedRegisters := nr
    initializedWorkspace := nw
    operations := r.executed + nr + nw
    words := RamProgram.storageWords p.input s }

/-- Report successful halts only. Charge the executed instructions (including
halt) and one operation per initialized word. Reading the answer is free. -/
def observe (p : Phase bits R) (q : Params bits) (fuel : Nat) :
    Option Observation :=
  let s := p.initialState q
  (RamProgram.run p.code p.input fuel s).map (p.report s)

end Phase

end PaperB.SealedQueryR

namespace PaperB.RamSealedOracleObservation

open PaperB.Machine (Word)
open PaperB.OracleContract
open PaperB.OracleSealedIndexLayout
open PaperB.RamProgram

def observeSealedState {bits : Nat} {L : Layout bits} (code : Program L)
    (input : Input L) (fuel : Nat) (hRegs : L.registerCount ≤ 2 ^ bits) :
    Option (BuildObservation bits) :=
  match run code input fuel (SealedBuild.initialState L) with
  | none => none
  | some res =>
    let k := ((res.finalState.data[hdrTotalWords]?).map Fin.val).getD 0
    if hk : k ≤ L.workCap then
      let cfg : SealedBuild.SealLayout L := ⟨hRegs, k, hk⟩
      let retained := SealedBuild.copyPrefix cfg res.finalState
      some ⟨retained, res.executed + L.registerCount + L.workCap + retained.size,
        input.words.size + L.registerCount + L.workCap + retained.size, retained.size⟩
    else none

/-- Observe one successful execution and retain exactly the prefix named in
the halted state's header. -/
abbrev executeSealedState {bits : Nat} {L : Layout bits} (code : Program L)
    (input : Input L) (fuel : Nat) (hRegs : L.registerCount ≤ 2 ^ bits) :
    Option (BuildObservation bits) :=
  observeSealedState code input fuel hRegs

end PaperB.RamSealedOracleObservation

namespace PaperB.Digraph

/-- Ordinary reachability from `r`, before applying any query failures. -/
def InitiallyReachable (g : Digraph) (r v : Fin g.vertexCount) : Prop :=
  g.SurvivingPath (fun _ => False) r v

/-- No path from `r` to `v` avoids `d`. The intended targets are initially
reachable; on other targets this predicate holds vacuously. -/
def Dominates (g : Digraph) (r d v : Fin g.vertexCount) : Prop :=
  ¬ g.SurvivingPath (fun x => x = d) r v

/-- A retained occurrence keeps its original source and destination.
Filtering also discards rows of unreachable vertices. -/
def KeptArc (g : Digraph) (r u v : Fin g.vertexCount) : Prop :=
  g.HasArc u v ∧ g.InitiallyReachable r u ∧ ¬ g.Dominates r v u

/-- The reachable flowgraph is reducible when removing the retreat arcs
admits a topological ordering. The arc predicate includes the original
vertex IDs, so this definition also applies with unreachable vertices. -/
def IsReducibleFrom (g : Digraph) (r : Fin g.vertexCount) : Prop :=
  ∃ rank : Fin g.vertexCount → Nat, ∀ u v, g.KeptArc r u v → rank u < rank v

end PaperB.Digraph


-- Use the same proof elaboration as the Solution's v1.4 contract.
set_option backward.proofsInPublic false

namespace PaperB.OracleContractV14

open PaperB
open PaperB.Machine (Word)
open PaperB.OracleContract
open PaperB.OracleSealedIndexLayout (hdrTotalWords)
open PaperB.RamProgram
open PaperB.RamDagReach

/-- Literal published Paper B v1.4 Theorem 1.1 contract over reducible flow graphs
`(g, r)` (`g.IsReducibleFrom r`), with parallel-arc count `m = g.arcCount` and
word size `wordBits wordSlack n m = Θ(log(n + m + 2))`. -/
def OracleContractV14 {wordSlack : Nat} (M : CandidateInterface wordSlack) : Prop :=
  ∃ (build : M.BuildProgram) (query : M.QueryProgram) (C : Nat),
    0 < C ∧
    ∀ (g : Digraph) (r : Fin g.vertexCount),
      g.IsReducibleFrom r →
      ∃ b : BuildObservation (wordBits wordSlack g.vertexCount g.arcCount),
        M.observeBuild build g r = some b ∧
        b.operations ≤ C * ((g.vertexCount + g.arcCount) * L g.vertexCount) ∧
        b.peakLiveWords ≤ C * (g.vertexCount + g.arcCount) ∧
        b.words.size ≤ b.retainedWords ∧
        b.retainedWords ≤ C * g.vertexCount ∧
        ∀ (F : FailureSet g.vertexCount) (t : Fin g.vertexCount),
          ∃ q : QueryObservation,
            M.observeQuery query (b.index g.vertexCount) F t = some q ∧
            q.operations ≤ C ∧
            (q.answer = true ↔ g.ReachableAvoiding F r t)

/-- Uniform fixed slack `wordSlack = 20` (`2^20 = 1,048,576`) covering all v1.4
peak build workspaces, retained owner/global-tree tables, and dense timestamps. -/
def oracleWordSlackV14 : Nat := 20

/-- Constant query scratch capacity independent of `n` and `m`. -/
abbrev queryWorkCapV14 : Nat := 64

/-- Uniform linear mutable workspace capacity `250000 * (n + m + 1)`, strictly below
`2 ^ wordBits oracleWordSlackV14 n m` (`250000 ≤ 2 ^ 20`). -/
def masterWorkCapV14 (n m : Nat) : Nat :=
  250000 * (n + m + 1)

/-- Uniform `O((n + m) * L n)` preprocessing fuel budget for v1.4 builders. -/
def masterBuildFuelV14 (n m : Nat) : Nat :=
  1000000000 * ((n + m + 1) * L n)

/-- Uniform `O(1)` worst-case query fuel budget independent of `n` and `m`.
Satisfies `1130 + uniformOwnerLookup.stepBound ≤ masterQueryFuelV14` (`779950 ≤ 1048576`). -/
def masterQueryFuelV14 : Nat :=
  1048576

theorem wordBits_theta_v14 (n m : Nat) :
    L (n + m) ≤ wordBits oracleWordSlackV14 n m ∧
      wordBits oracleWordSlackV14 n m ≤ 21 * L (n + m) := by
  simpa [oracleWordSlackV14] using wordBits_bounds oracleWordSlackV14 n m

theorem oracle_v14_slack_linear_fits (n m factor cells : Nat)
    (hFactor : factor ≤ 1048576) (hCells : cells ≤ factor * (n + m + 1)) :
    cells < 2 ^ wordBits oracleWordSlackV14 n m :=
  linear_payload_fits oracleWordSlackV14 n m factor cells
    (Nat.le_trans hFactor (by decide : 1048576 ≤ 2 ^ oracleWordSlackV14)) hCells

theorem rawDagInputCap_fits_v14 (n m : Nat) :
    rawDagInputCap n m ≤ 2 ^ wordBits oracleWordSlackV14 n m :=
  Nat.le_of_lt (oracle_v14_slack_linear_fits n m 4 (rawDagInputCap n m)
    (by decide) (rawDagInputCap_le n m))

theorem masterWorkCapV14_lt (n m : Nat) :
    masterWorkCapV14 n m < 2 ^ wordBits oracleWordSlackV14 n m :=
  oracle_v14_slack_linear_fits n m 250000 (masterWorkCapV14 n m)
    (by decide) (Nat.le_refl _)

theorem masterWorkCapV14_fits (n m : Nat) :
    masterWorkCapV14 n m ≤ 2 ^ wordBits oracleWordSlackV14 n m :=
  Nat.le_of_lt (masterWorkCapV14_lt n m)

theorem masterV14_h64 (n m : Nat) :
    64 ≤ 2 ^ wordBits oracleWordSlackV14 n m := by
  have hMin : 64 ≤ masterWorkCapV14 n m :=
    Nat.le_trans (by decide : 64 ≤ 250000)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos (n + m)))
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt hMin (masterWorkCapV14_lt n m))

theorem masterV14_h32 (n m : Nat) :
    32 ≤ 2 ^ wordBits oracleWordSlackV14 n m :=
  Nat.le_trans (by decide : 32 ≤ 64) (masterV14_h64 n m)

end PaperB.OracleContractV14

set_option backward.proofsInPublic true
set_option warningAsError false

namespace PaperB.RamProgram.PackedROM

open Machine (Word)

structure Row (bits : Nat) where
  opcode : Word bits
  a : Word bits
  b : Word bits
  c : Word bits
  d : Word bits

def widenCell {small big : Nat} (width : small ≤ big)
    (x : Word small) : Word big :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) width)⟩

def Row.widen {small big : Nat} (width : small ≤ big) (x : Row small) : Row big :=
  ⟨widenCell width x.opcode, widenCell width x.a, widenCell width x.b,
   widenCell width x.c, widenCell width x.d⟩

structure Parameters (bits : Nat) where
  filteredArena : Word bits
  treePointer : Word bits
  ownerCapacity : Word bits

structure TemplateRow (bits : Nat) where
  fixed : Row bits
  parameter : Fin 4

end PaperB.RamProgram.PackedROM

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram.PackedROM

structure Banks (bits : Nat) where
  opcode : Array (Word bits)
  a : Array (Word bits)
  b : Array (Word bits)
  c : Array (Word bits)
  d : Array (Word bits)

def Banks.wordCount {bits : Nat} (B : Banks bits) : Nat :=
  B.opcode.size + B.a.size + B.b.size + B.c.size + B.d.size

structure BuilderBanks (bits : Nat) where
  body : Banks bits
  tag : Array (Fin 4)

def BuilderBanks.wordCount {bits : Nat} (B : BuilderBanks bits) : Nat :=
  B.body.wordCount + B.tag.size

end PaperB.RamV14ROMBanks

namespace PaperB.RamV14ROMBanks

open RamProgram.PackedROM

structure Costed (α : Type) where
  value : Option α
  work : Nat

def Costed.pure {α : Type} (value : α) : Costed α := ⟨some value, 0⟩

def Costed.bind {α β : Type} (a : Costed α) (next : α → Costed β) : Costed β :=
  match a.value with
  | none => ⟨none, a.work⟩
  | some value =>
    let b := next value
    ⟨b.value, a.work + b.work⟩

def Costed.read {α : Type} (bank : Array α) (pc : Nat) : Costed α := ⟨bank[pc]?, 1⟩

def Banks.fetchCosted {bits : Nat} (B : Banks bits) (pc : Nat) : Costed (Row bits) :=
  (Costed.read B.opcode pc).bind fun opcode =>
  (Costed.read B.a pc).bind fun a =>
  (Costed.read B.b pc).bind fun b =>
  (Costed.read B.c pc).bind fun c =>
  (Costed.read B.d pc).bind fun d =>
    Costed.pure ⟨opcode, a, b, c, d⟩

def BuilderBanks.fetchCosted {bits : Nat} (B : BuilderBanks bits) (pc : Nat) : Costed (TemplateRow bits) :=
  (B.body.fetchCosted pc).bind fun body =>
    (Costed.read B.tag pc).bind fun tag => Costed.pure ⟨body, tag⟩

end PaperB.RamV14ROMBanks

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram
open RamProgram.PackedROM

def registerField {bits : Nat} (wide : 16 ≤ 2 ^ bits) (word : Word bits) : Fin 16 :=
  let masked := WordOps.band word ⟨15, Nat.lt_of_lt_of_le (by decide) wide⟩
  ⟨masked.val, Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)⟩

def select {α : Type} (test : Bool) (yes no : Unit → Costed α) : Costed α :=
  let selected := if test then yes () else no ()
  { selected with work := selected.work + 2 }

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

end PaperB.RamV14ROMBanks

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram
open RamProgram.PackedROM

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

end PaperB.RamV14ROMBanks

namespace PaperB.RamV14ROMBanks

open Machine (Word)
open RamProgram
open RamProgram.PackedROM
open RamDagReach (layout16)

def parameterBank {bits : Nat} (p : Parameters bits) : Array (Word bits) :=
  #[p.filteredArena, p.treePointer, p.ownerCapacity]

def resolveCosted {small bits : Nat} (width : small ≤ bits) (parameters : Array (Word bits))
    (entry : TemplateRow small) : Costed (Row bits) :=
  let base := entry.fixed.widen width
  if entry.parameter.val = 0 then ⟨some base, 2⟩
  else ((Costed.read parameters (entry.parameter.val - 1)).bind
    (fun arg => ⟨some { base with b := arg }, 1⟩)).addWork 3

def queryStepCosted {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (B : Banks small) (width : small ≤ bits)
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) : Costed (Transition (layout16 bits inputCap workCap hi hw)) :=
  (B.fetchCosted s.pc).bind fun row =>
    (decodeCosted wide (row.widen width)).bind (executeCosted B.opcode.size input s)

def builderStepCosted {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (wide : 16 ≤ 2 ^ bits) (B : BuilderBanks small)
    (width : small ≤ bits) (params : Array (Word bits))
    (input : Input (layout16 bits inputCap workCap hi hw))
    (s : State (layout16 bits inputCap workCap hi hw)) : Costed (Transition (layout16 bits inputCap workCap hi hw)) :=
  (B.fetchCosted s.pc).bind fun entry =>
    (resolveCosted width params entry).bind fun row =>
      (decodeCosted wide row).bind (executeCosted B.body.opcode.size input s)

end PaperB.RamV14ROMBanks

namespace PaperB.RamV14ROMBanks

open RamProgram

structure MeteredResult {bits : Nat} (L : Layout bits) where
  result : Result L
  operations : Nat

def runMetered {bits : Nat} {L : Layout bits} (next : State L → Costed (Transition L)) (control : Nat) :
    Nat → Nat → Nat → State L → Option (MeteredResult L)
  | 0, _, _, _ => none
  | k + 1, count, spent, s =>
    let event := next s
    let done := spent + event.work + control
    Option.casesOn event.value none fun transition =>
      Transition.casesOn transition
        (fun t => runMetered next control k (count + 1) done t)
        (fun t => some ⟨⟨t, count + 1⟩, done⟩)

end PaperB.RamV14ROMBanks

namespace PaperB.RamV14MeteredSeal

open Machine (Word)
open RamProgram
open OracleContract (BuildObservation)
open OracleSealedIndexLayout (hdrTotalWords)

structure CopyResult (bits : Nat) where
  words : Array (Word bits)
  work : Nat

def copyFill {bits : Nat} (source : Array (Word bits)) :
    Nat → Nat → Array (Word bits) → Nat → CopyResult bits
  | 0, _, out, work => ⟨out, work + 2⟩
  | n + 1, i, out, work =>
    Option.casesOn source[i]? ⟨out, work + 3⟩ fun cell =>
      copyFill source n (i + 1) (out.setIfInBounds i cell) (work + 7)

theorem positiveWordCapacity (bits : Nat) : 0 < 2 ^ bits := Nat.pow_pos (Nat.succ_pos 1)

def sealCopy {bits : Nat} (source : Array (Word bits)) (k : Nat) : CopyResult bits :=
  copyFill source k 0 (Array.replicate k ⟨0, positiveWordCapacity bits⟩) (k + 1)

def reportMetered {bits : Nat} {L : Layout bits} (input : Input L)
    (_hRegs : L.registerCount ≤ 2 ^ bits) (out : Result L)
    (execution preparation romWords : Nat) : Option (BuildObservation bits) :=
  let k := ((out.finalState.data[hdrTotalWords]?).map Fin.val).getD 0
  if _h : k ≤ L.workCap then
    let retained := sealCopy out.finalState.data k
    some ⟨retained.words, preparation + execution + L.registerCount + L.workCap + retained.work + 12,
      input.words.size + L.registerCount + L.workCap + retained.words.size + romWords + 64,
      retained.words.size + romWords⟩
  else none

end PaperB.RamV14MeteredSeal

namespace PaperB.RamV14UniformBuild

open OracleContract
open OracleContractV14

theorem width_fits (n m : Nat) : 21 ≤ wordBits oracleWordSlackV14 n m :=
  Nat.add_le_add_right (one_le_L (n + m)) 20

end PaperB.RamV14UniformBuild

namespace PaperB.RamV14MeteredBuild

open RamProgram
open RamProgram.PackedROM
open RamV14ROMBanks
open RamDagReach (layout16)
open OracleContract (BuildObservation)
open RamV14MeteredSeal (reportMetered)

def meterPrepareWith {bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (width : 21 ≤ bits) (wide : 16 ≤ 2 ^ bits)
    (prep : Banks 21) (input : Input (layout16 bits inputCap workCap hi hw)) : Option (Parameters bits × Nat) :=
  let zeroInput : Input (layout16 bits inputCap 0 hi (Nat.zero_le _)) := ⟨input.words, input.size_eq⟩
  (runMetered (queryStepCosted wide prep width zeroInput)
      12 44 0 0 (SealedBuild.initialState _)).map fun m =>
    let t := m.result.finalState
    (⟨readReg t (4 : Fin 16), readReg t (5 : Fin 16), readReg t (6 : Fin 16)⟩, m.operations + 32)

def observeInputWith {small bits inputCap workCap : Nat} {hi : inputCap ≤ 2 ^ bits}
    {hw : workCap ≤ 2 ^ bits} (prep : Banks 21) (body : BuilderBanks small)
    (width : 21 ≤ bits) (romWidth : small ≤ bits)
    (romSpace fuel : Nat) (wide : 16 ≤ 2 ^ bits)
    (input : Input (layout16 bits inputCap workCap hi hw)) : Option (BuildObservation bits) :=
  (meterPrepareWith width wide prep input).bind fun (p, prep) =>
    (runMetered (builderStepCosted wide body romWidth (parameterBank p) input)
      12 fuel 0 0 (SealedBuild.initialState _)).bind fun result =>
        reportMetered input wide result.result result.operations prep romSpace

end PaperB.RamV14MeteredBuild

namespace PaperB.RamV14MeteredQuery

open RamProgram
open RamProgram.PackedROM
open RamV14ROMBanks
open OracleContract
open OracleContractV14

def observeWith (rom : Banks 21) (I : WordIndex) (width : 21 ≤ I.bits)
    (F : FailureSet I.vertices) (t : Fin I.vertices) : Option QueryObservation :=
  if h : I.words.size ≤ 2 ^ I.bits ∧ queryWorkCapV14 ≤ 2 ^ I.bits ∧
      2 < 2 ^ I.bits ∧ I.vertices ≤ 2 ^ I.bits then
    let wide : 16 ≤ 2 ^ I.bits := Nat.le_trans (by decide : 16 ≤ 2 ^ 21)
      (Nat.pow_le_pow_right (by decide) width)
    let p : SealedQueryR.Phase I.bits 16 :=
      {index := I.words, workCap := queryWorkCapV14, hR := by decide, hI := h.1,
       hWork := h.2.1, code := #[]}
    let s := p.initialState (SealedQuery.Params.encode h.2.2.2 h.2.2.1 F t)
    (runMetered (queryStepCosted wide rom width p.input) 12 masterQueryFuelV14 0 0 s).map
      fun out => ⟨(p.report s out.result).answer, out.operations + 16 + queryWorkCapV14 + 12⟩
  else none

end PaperB.RamV14MeteredQuery

namespace PaperB.RamV14ResidentOracle

open OracleContract
open OracleContractV14
open RamProgram
open RamProgram.PackedROM
open RamV14ROMBanks
open RamDagReach (layout16 rawDagInputCap rawInputOfDigraph)

structure ProgramImage where
  preparation : Banks 21
  construction : BuilderBanks 21
  query : Banks 21

def BanksFit (B : Banks 21) : Prop :=
  B.opcode.size < 2 ^ 21 ∧ B.a.size < 2 ^ 21 ∧ B.b.size < 2 ^ 21 ∧
    B.c.size < 2 ^ 21 ∧ B.d.size < 2 ^ 21

def ProgramImage.addressable (P : ProgramImage) : Prop :=
  BanksFit P.preparation ∧ BanksFit P.construction.body ∧
    P.construction.tag.size < 2 ^ 21 ∧ BanksFit P.query

def ProgramImage.wordCount (P : ProgramImage) : Nat :=
  P.preparation.wordCount + (P.construction.wordCount + 3) + P.query.wordCount

def ProgramImage.buildRaw (P : ProgramImage) (n m : Nat)
    (input : Input (layout16 (wordBits oracleWordSlackV14 n m)
      (rawDagInputCap n m) (masterWorkCapV14 n m)
      (rawDagInputCap_fits_v14 n m) (masterWorkCapV14_fits n m))) :
    Option (BuildObservation (wordBits oracleWordSlackV14 n m)) :=
  let width := RamV14UniformBuild.width_fits n m
  RamV14MeteredBuild.observeInputWith P.preparation P.construction width width P.wordCount
    (masterBuildFuelV14 n m) (Nat.le_trans (by decide : 16 ≤ 32) (masterV14_h32 n m)) input

def ProgramImage.build (P : ProgramImage) (g : Digraph) (r : Fin g.vertexCount) :
    Option (BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)) :=
  P.buildRaw g.vertexCount g.arcCount
    (rawInputOfDigraph g r (rawDagInputCap_fits_v14 g.vertexCount g.arcCount)
      (masterWorkCapV14_fits g.vertexCount g.arcCount))

def ProgramImage.runQuery (P : ProgramImage) (I : WordIndex)
    (F : FailureSet I.vertices) (t : Fin I.vertices) : Option QueryObservation :=
  if h : 21 ≤ I.bits then RamV14MeteredQuery.observeWith P.query I h F t else none

def ProgramImage.interface (P : ProgramImage) : CandidateInterface oracleWordSlackV14 where
  BuildProgram := Unit
  QueryProgram := Unit
  observeBuild := fun () g r => P.build g r
  observeQuery := fun () I F t => P.runQuery I F t

end PaperB.RamV14ResidentOracle


namespace PaperB.Palomar

open OracleContractV14 RamV14ResidentOracle

/-- Paper B v1.4, Theorem 1.1. Fixed resident word-RAM instruction banks
construct a linear-word index for reachability from a fixed source in
a reducible flowgraph, including a DAG. On an input with \(n\) vertices
and \(m\) listed arcs, the construction including preparation and
serialization takes \(O((n+m)\log(n+2))\) operations and \(O(n+m)\)
peak words. A query gives a target and at most two failed vertices,
and takes \(O(1)\) operations. -/
theorem twoFailureOracleV14 :
    ∃ P : ProgramImage, P.addressable ∧ OracleContractV14 P.interface := by
  sorry

end PaperB.Palomar
