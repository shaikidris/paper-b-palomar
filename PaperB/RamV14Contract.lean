module

public import Challenge
public import PaperB.OracleContract
public import PaperB.ReducibleFlowgraph

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
# Paper B v1.4 Oracle Contract & Bytecode Interface (`Theorem 1.1`)

Defines the literal published Paper B v1.4 Theorem 1.1 Word-RAM oracle contract:
- reducible flow graphs `(g, r)` with `g.IsReducibleFrom r` (including parallel arcs `m = g.arcCount`),
- word width `wordBits wordSlack n m = L (n + m) + wordSlack = Θ(log (n + m + 2))`,
- `O((n + m) * L n)` preprocessing operations,
- `O(n + m)` peak live workspace words,
- `O(n)` retained index words (with `b.words.size ≤ b.retainedWords`),
- `O(1)` worst-case query operations (exponent `0`),
and proves that `OracleContractV14` implies `CandidateV14DAG`, `CandidateV13`, and `CandidateV12`.
-/

namespace PaperB.OracleContractV14

open PaperB
open PaperB.Machine (Word)
open PaperB.OracleContract
open PaperB.OracleSealedIndexLayout (hdrTotalWords)
open PaperB.RamProgram
open PaperB.RamDagReach

/-- The DAG specialization of the v1.4 bounds: `O((n+m) L n)` build and `O(1)` query. -/
def CandidateV14DAG {wordSlack : Nat} (M : CandidateInterface wordSlack) : Prop :=
  Candidate M 1 0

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

/-- Any v1.4 reducible-flowgraph oracle satisfies the DAG `Candidate M 1 0` bound. -/
theorem oracleContractV14_implies_dag {wordSlack : Nat}
    {M : CandidateInterface wordSlack} (h : OracleContractV14 M) :
    CandidateV14DAG M := by
  rcases h with ⟨build, query, C, hCpos, hSpec⟩
  refine ⟨build, query, C, hCpos, fun g r hAcyc => ?_⟩
  rcases hSpec g r (Digraph.reducible_of_acyclic r hAcyc) with
    ⟨b, hbObs, hbOps, hbPeak, hbSize, hbRet, hQuery⟩
  refine ⟨b, hbObs, ?_, hbPeak, hbSize, hbRet, fun F t => ?_⟩
  · simpa [Nat.pow_one] using hbOps
  · rcases hQuery F t with ⟨q, hqObs, hqOps, hqAns⟩
    exact ⟨q, hqObs, by simpa [Nat.pow_zero, Nat.mul_one] using hqOps, hqAns⟩

/-- Any v1.4 oracle also satisfies the v1.3 `CandidateV13` (`O((n+m)L^2)` build, `O(L)` query) bound. -/
theorem oracleContractV14_implies_v13 {wordSlack : Nat}
    {M : CandidateInterface wordSlack} (h : OracleContractV14 M) :
    CandidateV13 M := by
  rcases oracleContractV14_implies_dag h with ⟨build, query, C, hCpos, hSpec⟩
  refine ⟨build, query, C, hCpos, fun g r hAcyc => ?_⟩
  rcases hSpec g r hAcyc with ⟨b, hbObs, hbOps, hbPeak, hbSize, hbRet, hQuery⟩
  have hL : 1 ≤ L g.vertexCount := one_le_L g.vertexCount
  have hPow12 : L g.vertexCount ^ 1 ≤ L g.vertexCount ^ 2 := by
    rw [Nat.pow_one, Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hL
  refine ⟨b, hbObs, ?_, hbPeak, hbSize, hbRet, fun F t => ?_⟩
  · exact Nat.le_trans hbOps (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPow12))
  · rcases hQuery F t with ⟨q, hqObs, hqOps, hqAns⟩
    have hPow01 : 1 ≤ L g.vertexCount ^ 1 := by
      simpa [Nat.pow_one] using hL
    have hq' : C ≤ C * L g.vertexCount ^ 1 := Nat.le_mul_of_pos_right C hPow01
    exact ⟨q, hqObs, Nat.le_trans (by simpa [Nat.pow_zero, Nat.mul_one] using hqOps) hq', hqAns⟩

/-- Any v1.4 oracle satisfies `CandidateV12`. -/
theorem oracleContractV14_implies_v12 {wordSlack : Nat}
    {M : CandidateInterface wordSlack} (h : OracleContractV14 M) :
    CandidateV12 M :=
  v13_implies_v12 M (oracleContractV14_implies_v13 h)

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

/-- Uniform parameterized 16-register Word-RAM builder program for v1.4. -/
def BuildCodeV14 : Type :=
  ∀ n m : Nat,
    Program (layout16 (wordBits oracleWordSlackV14 n m) (rawDagInputCap n m)
      (masterWorkCapV14 n m) (rawDagInputCap_fits_v14 n m) (masterWorkCapV14_fits n m))

/-- Uniform parameterized 16-register Word-RAM `O(1)` query program for v1.4. -/
def QueryCodeV14 : Type :=
  ∀ (bits cap : Nat), cap ≤ 2 ^ bits → queryWorkCapV14 ≤ 2 ^ bits →
    2 < 2 ^ bits → Array (Instr bits 16)

/-- Execute a v1.4 bytecode builder on `(g, r)`, reading the retained length from
`data[hdrTotalWords]` (`15`) and charging full initialization + execution + retained copy. -/
def executeBuilderV14 (build : BuildCodeV14) (g : Digraph) (r : Fin g.vertexCount) :
    Option (BuildObservation (wordBits oracleWordSlackV14 g.vertexCount g.arcCount)) :=
  let n := g.vertexCount
  let m := g.arcCount
  let bits := wordBits oracleWordSlackV14 n m
  let L16 := layout16 bits (rawDagInputCap n m) (masterWorkCapV14 n m)
    (rawDagInputCap_fits_v14 n m) (masterWorkCapV14_fits n m)
  let input := rawInputOfDigraph g r (rawDagInputCap_fits_v14 n m) (masterWorkCapV14_fits n m)
  RamSealedOracleObservation.executeSealedState (build n m) input (masterBuildFuelV14 n m)
    (show L16.registerCount ≤ 2 ^ bits from Nat.le_trans (by decide : 16 ≤ 32) (masterV14_h32 n m))

/-- Execute a v1.4 bytecode query with fixed `queryWorkCapV14 = 64` scratch and fixed
constant fuel `masterQueryFuelV14`. -/
def executeQueryV14 (query : QueryCodeV14) (I : WordIndex) (F : FailureSet I.vertices)
    (t : Fin I.vertices) : Option QueryObservation :=
  if h : I.words.size ≤ 2 ^ I.bits ∧ queryWorkCapV14 ≤ 2 ^ I.bits ∧
      2 < 2 ^ I.bits ∧ I.vertices ≤ 2 ^ I.bits then
    let phase : SealedQueryR.Phase I.bits 16 :=
      { index := I.words
        workCap := queryWorkCapV14
        hR := by decide
        hI := h.1
        hWork := h.2.1
        code := query I.bits I.words.size h.1 h.2.1 h.2.2.1 }
    (phase.observe (SealedQuery.Params.encode h.2.2.2 h.2.2.1 F t)
      masterQueryFuelV14).map fun o => ⟨o.answer, o.operations⟩
  else none

/-- The fixed Word-RAM bytecode interface for Paper B v1.4 Theorem 1.1. -/
def fixedInterfaceV14 (build : BuildCodeV14) (query : QueryCodeV14) :
    CandidateInterface oracleWordSlackV14 where
  BuildProgram := Unit
  QueryProgram := Unit
  observeBuild := fun () g r => executeBuilderV14 build g r
  observeQuery := fun () I F t => executeQueryV14 query I F t

end PaperB.OracleContractV14
