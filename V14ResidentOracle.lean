module

public import V14MeteredBuild
public import V14MeteredQuery

@[expose] public section

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option warningAsError true

namespace PaperB.RamV14ResidentOracle

open OracleContract OracleContractV14
open RamProgram RamProgram.PackedROM RamV14ROMBanks
open RamDagReach (layout16 rawDagInputCap rawInputOfDigraph)

/-- All arrays are fixed before the graph is supplied. The tag bank and the
five banks for each instruction image use independent word addresses. -/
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

/-- Includes three words for the prepared operands. -/
def ProgramImage.wordCount (P : ProgramImage) : Nat :=
  P.preparation.wordCount + (P.construction.wordCount + 3) + P.query.wordCount

/-- The caller supplies the original read-only CSR block, never a copied
input or an input-dependent code array. Dimensions specify its machine
layout. Fuel is a bound in the semantics of the successful halt trace. -/
def ProgramImage.buildRaw (P : ProgramImage) (n m : Nat)
    (input : Input (layout16 (wordBits oracleWordSlackV14 n m)
      (rawDagInputCap n m) (masterWorkCapV14 n m)
      (rawDagInputCap_fits_v14 n m) (masterWorkCapV14_fits n m))) :
    Option (BuildObservation (wordBits oracleWordSlackV14 n m)) :=
  let width := RamV14UniformBuild.width_fits n m
  RamV14MeteredBuild.observeInputWith P.preparation P.construction width width P.wordCount
    (masterBuildFuelV14 n m) (Nat.le_trans (by decide : 16 ≤ 32) (masterV14_h32 n m)) input

/-- The graph-indexed view states which CSR contents the contract covers. -/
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
