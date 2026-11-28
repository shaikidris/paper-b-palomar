module

public import Challenge
public import PaperB.ReducibleFlowgraph
public import PaperB.RamDomBuild
public import PaperB.RamLevelQuery
public import PaperB.RamEulerLCA
public import PaperB.AllOrigOracleCases
public import PaperB.BothReachableRoute
public import PaperB.TreeLookupExistence
public import PaperB.DominatorTree
public import PaperB.ForestIntervals

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

/-!
# Uniform `O(1)` Word-RAM Original-ID Query Shell (`M2a`, Paper B v1.4 `Theorem 1.1`)

Self-contained 16-register Word-RAM original-ID query program (`queryWorkCapV14 = 64`)
and end-to-end correctness + `O(1)` worst-case step bound for reducible flow graphs
(`g.IsReducibleFrom r`) and DAGs (`g.IsAcyclic`):
1. Embedded `15 -> 16` input-offset & small-workspace relocator (`Reloc`),
   running `RamEulerLCA.queryPhase` (`workCap₀ = 2`) and three calls to
   `RamLevelQuery.queryPhase` (`workCap₀ = 0`) directly against the embedded
   `RamGlobalStaticTree` slice at `I[treeBase .. treeBase + retainedLen)` in `O(1)`.
2. All v1.4 Theorem 1.1 dispatch branches:
   target reachability, 0-failure, 1-failure (unreachable / source / target / dominance),
   2-failure (unreachable combinations / source / target / comparable `a ≤ b` or `b ≤ a`),
   `d = lca(a, b)`, `u, v, y = la(..., depth[d] + 1)`, `tD = d` / outside `D(d)`,
   `y = u` / `y = v` subtree tests, and third-block `y ∉ {u, v}` dispatch via an
   explicit `OwnerCodeFactory` + `OwnerDirectoryBridge` matching `RamOwnerIteration` /
   `RamOwnerRetainedCertificate` (`M1`).
-/

namespace PaperB.RamV14QueryDispatch

open PaperB
open PaperB.Digraph
open PaperB.Machine (Word)
open PaperB.WordOps (add sub band ltb add_no_wrap sub_val ltb_eq_true)
open PaperB.RamProgram
open PaperB.RamDagReach (layout16)
open PaperB.RamForestProgram (layout)
open PaperB.SealedQuery (Params Observation)
open PaperB.SealedQueryR (Phase)
open PaperB.StaticLookup

/-! ### 1. Standalone `15 -> 16` Input-Offset & Small-Workspace Relocator -/

section Relocator

def ρ15 (r : Fin 15) : Fin 16 :=
  ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩

def rBase15 : Fin 16 := ⟨15, by decide⟩

theorem ρ15_inj {a b : Fin 15} (h : ρ15 a = ρ15 b) : a = b :=
  Fin.ext (congrArg (Fin.val : Fin 16 → Nat) h)

theorem ρ15_ne_base (r : Fin 15) : ρ15 r ≠ rBase15 := by
  intro h
  have hv := congrArg (Fin.val : Fin 16 → Nat) h
  change r.val = 15 at hv
  omega

def opLen {bits : Nat} : Instr bits 15 → Nat
  | .loadInput _ _ => 2
  | _ => 1

def pcOffset {bits : Nat} (sub : Array (Instr bits 15)) : Nat → Nat
  | 0 => 0
  | i + 1 => pcOffset sub i + match sub[i]? with | some op => opLen op | none => 1

theorem pcOffset_succ {bits : Nat} (sub : Array (Instr bits 15)) {i : Nat} {op : Instr bits 15}
    (h : sub[i]? = some op) :
    pcOffset sub (i + 1) = pcOffset sub i + opLen op := by
  simp [pcOffset, h]

private theorem pcOffset_mono {bits : Nat} (sub : Array (Instr bits 15))
    {a b : Nat} (hab : a ≤ b) :
    pcOffset sub a ≤ pcOffset sub b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [← Nat.add_assoc]
    exact Nat.le_trans (ih (by omega)) (by simp [pcOffset])

def translateOp {bits : Nat} (base retPC : Nat) (pcOff : Nat → Nat) :
    Instr bits 15 → List (Instr bits 16)
  | .imm d w => [.imm (ρ15 d) w]
  | .mov d r => [.mov (ρ15 d) (ρ15 r)]
  | .add d x y => [.add (ρ15 d) (ρ15 x) (ρ15 y)]
  | .sub d x y => [.sub (ρ15 d) (ρ15 x) (ρ15 y)]
  | .band d x y => [.band (ρ15 d) (ρ15 x) (ρ15 y)]
  | .loadInput d a => [.add (ρ15 d) (ρ15 a) rBase15, .loadInput (ρ15 d) (ρ15 d)]
  | .loadData d a => [.loadData (ρ15 d) (ρ15 a)]
  | .storeData a r => [.storeData (ρ15 a) (ρ15 r)]
  | .branchLt x y yes no => [.branchLt (ρ15 x) (ρ15 y) (base + pcOff yes) (base + pcOff no)]
  | .goto target => [.goto (base + pcOff target)]
  | .halt => [.goto retPC]
  | .shr1 d r => [.shr1 (ρ15 d) (ρ15 r)]

def translateRange {bits : Nat} (base retPC : Nat) (sub : Array (Instr bits 15)) :
    Nat → Nat → List (Instr bits 16)
  | _, 0 => []
  | i, n + 1 =>
    let ops := match sub[i]? with
      | some op => translateOp base retPC (pcOffset sub) op
      | none => []
    ops ++ translateRange base retPC sub (i + 1) n

def translateProgram {bits : Nat} (base retPC : Nat) (sub : Array (Instr bits 15)) :
    Array (Instr bits 16) :=
  (translateRange base retPC sub 0 sub.size).toArray

private theorem translateOp_length {bits : Nat} (base retPC : Nat) (pcOff : Nat → Nat)
    (op : Instr bits 15) :
    (translateOp base retPC pcOff op).length = opLen op := by
  cases op <;> rfl

private theorem translateRange_length {bits : Nat} (base retPC : Nat) (sub : Array (Instr bits 15))
    (i n : Nat) (hin : i + n ≤ sub.size) :
    (translateRange base retPC sub i n).length = pcOffset sub (i + n) - pcOffset sub i := by
  induction n generalizing i with
  | zero => simp [translateRange]
  | succ n ih =>
    have hi : i < sub.size := by omega
    have hop : sub[i]? = some (sub[i]'hi) := getElem?_pos sub i hi
    have ih' := ih (i + 1) (by omega)
    have hpc : pcOffset sub (i + 1) = pcOffset sub i + opLen (sub[i]'hi) := pcOffset_succ sub hop
    have hlen : (translateOp base retPC (pcOffset sub) (sub[i]'hi)).length = opLen (sub[i]'hi) :=
      translateOp_length base retPC (pcOffset sub) (sub[i]'hi)
    have hmono : pcOffset sub (i + 1) ≤ pcOffset sub (i + (n + 1)) :=
      pcOffset_mono sub (by omega)
    simp only [translateRange, hop, List.length_append, hlen, ih']
    rw [show i + (n + 1) = (i + 1) + n by omega, hpc] at hmono ⊢
    omega

private theorem getElem?_translateRange {bits : Nat} (base retPC : Nat)
    (sub : Array (Instr bits 15)) (i n j : Nat) (hj : j < sub.size)
    (hlo : i ≤ j) (hhi : j < i + n) (hin : i + n ≤ sub.size)
    {op : Instr bits 15} (hop : sub[j]? = some op)
    {k : Nat} (hk : k < (translateOp base retPC (pcOffset sub) op).length) :
    (translateRange base retPC sub i n)[pcOffset sub j - pcOffset sub i + k]? =
      some ((translateOp base retPC (pcOffset sub) op)[k]'hk) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hi : i < sub.size := by omega
    cases Nat.eq_or_lt_of_le hlo with
    | inl heq =>
      subst heq
      simp only [translateRange, hop, Nat.sub_self, Nat.zero_add]
      rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    | inr hlt =>
      have hopI : sub[i]? = some (sub[i]'hi) := getElem?_pos sub i hi
      have hpcI : pcOffset sub (i + 1) = pcOffset sub i + opLen (sub[i]'hi) :=
        pcOffset_succ sub hopI
      have hlenI : (translateOp base retPC (pcOffset sub) (sub[i]'hi)).length =
          opLen (sub[i]'hi) :=
        translateOp_length base retPC (pcOffset sub) (sub[i]'hi)
      have hle : pcOffset sub (i + 1) ≤ pcOffset sub j := pcOffset_mono sub hlt
      have ih' := ih (i + 1) hlt (by omega) (by omega)
      simp only [translateRange, hopI]
      rw [List.getElem?_append_right (by rw [hlenI]; omega), hlenI]
      rw [show pcOffset sub j - pcOffset sub i + k - opLen (sub[i]'hi) =
        pcOffset sub j - pcOffset sub (i + 1) + k by omega]
      exact ih'

theorem translateProgram_size {bits : Nat} (base retPC : Nat) (sub : Array (Instr bits 15)) :
    (translateProgram base retPC sub).size = pcOffset sub sub.size := by
  unfold translateProgram
  rw [List.size_toArray, translateRange_length base retPC sub 0 sub.size (by omega)]
  simp [pcOffset]

theorem getElem?_translateProgram {bits : Nat} (base retPC : Nat) (sub : Array (Instr bits 15))
    {j : Nat} {op : Instr bits 15} (hop : sub[j]? = some op)
    {k : Nat} (hk : k < (translateOp base retPC (pcOffset sub) op).length) :
    (translateProgram base retPC sub)[pcOffset sub j + k]? =
      some ((translateOp base retPC (pcOffset sub) op)[k]'hk) := by
  have hj : j < sub.size := (Array.getElem?_eq_some_iff.mp hop).1
  unfold translateProgram
  rw [List.getElem?_toArray]
  have h := getElem?_translateRange base retPC sub 0 sub.size j hj (Nat.zero_le _) (by omega)
    (by omega) hop hk
  simpa [pcOffset] using h

structure RelocatedWithInputOffset {bits inputCap₀ workCap₀ inputCap workCap : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (sub : Program (layout bits inputCap₀ workCap₀ hi₀ hw₀))
    (linked : Program (layout16 bits inputCap workCap hi hw))
    (base retPC : Nat) : Prop where
  work_le : workCap₀ ≤ workCap
  ret_fits : retPC < linked.size
  placed : ∀ (i : Nat) (op : Instr bits 15),
    sub[i]? = some op →
    let off := base + pcOffset sub i
    let ops := translateOp base retPC (pcOffset sub) op
    ∀ (k : Nat) (hk : k < ops.length),
      linked[off + k]? = some (ops[k]'hk)

structure OffsetAgreement {bits inputCap₀ workCap₀ inputCap workCap : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (base : Nat) (sub : Program (layout bits inputCap₀ workCap₀ hi₀ hw₀))
    (s₀ : State (layout bits inputCap₀ workCap₀ hi₀ hw₀))
    (s : State (layout16 bits inputCap workCap hi hw)) : Prop where
  pc_eq : s.pc = base + pcOffset sub s₀.pc
  reg_eq : ∀ r : Fin 15, readReg s (ρ15 r) = readReg s₀ r
  data_agree : ∀ j < workCap₀, s.data[j]? = s₀.data[j]?

private theorem getElem?_set_if {α : Type} (a : Array α) {i : Nat} (hi : i < a.size) (w : α) (j : Nat) :
    (a.set i w hi)[j]? = if i = j then some w else a[j]? := by
  by_cases h : i = j
  · subst h; rw [Array.getElem?_set_self hi]; simp
  · rw [Array.getElem?_set_ne hi h]; simp [h]

private theorem readReg_setPC {bits : Nat} {L : Layout bits} (s : State L) (p : Nat)
    (r : Fin L.registerCount) :
    readReg { s with pc := p } r = readReg s r := rfl

private theorem read_writeReg_self {bits : Nat} {L : Layout bits} (s : State L)
    (d : Fin L.registerCount) (w : Word bits) :
    readReg (writeReg s d w) d = w := by
  unfold readReg writeReg; simp

private theorem read_writeReg_ne {bits : Nat} {L : Layout bits} (s : State L)
    {d j : Fin L.registerCount} (w : Word bits) (hne : j ≠ d) :
    readReg (writeReg s d w) j = readReg s j := by
  unfold readReg writeReg
  have hv : d.val ≠ j.val := fun h => hne (Fin.ext h.symm)
  exact Array.getElem_set_ne (by simpa only [s.regs_size] using d.isLt)
    (by simpa only [s.regs_size] using j.isLt) hv

private theorem linked_has_pc {bits inputCap₀ workCap₀ inputCap workCap : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {sub : Program (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {linked : Program (layout16 bits inputCap workCap hi hw)} {base retPC i : Nat}
    (rel : RelocatedWithInputOffset sub linked base retPC)
    (hiSub : i < sub.size) :
    base + pcOffset sub i < linked.size := by
  have hop : sub[i]? = some (sub[i]'hiSub) := getElem?_pos sub i hiSub
  have hlen : 0 < (translateOp base retPC (pcOffset sub) (sub[i]'hiSub)).length := by
    cases (sub[i]'hiSub) <;> simp [translateOp]
  have hp := rel.placed i (sub[i]'hiSub) hop 0 hlen
  simp only [Nat.add_zero] at hp
  exact (Array.getElem?_eq_some_iff.mp hp).1

private theorem fallthrough_writeReg {bits inputCap₀ workCap₀ inputCap workCap : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {sub : Program (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {linked : Program (layout16 bits inputCap workCap hi hw)} {base : Nat}
    {s₀ : State (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {i : Input (layout16 bits inputCap workCap hi hw)}
    (ha : OffsetAgreement base sub s₀ s)
    (d : Fin 15) (w : Word bits)
    {op : Instr bits 15} (hf : sub[s₀.pc]? = some op) (hop : opLen op = 1)
    (hstepL : step linked i s = some (.next { writeReg s (ρ15 d) w with pc := s.pc + 1 })) :
    let t₀ : State (layout bits inputCap₀ workCap₀ hi₀ hw₀) := { writeReg s₀ d w with pc := s₀.pc + 1 }
    let t : State (layout16 bits inputCap workCap hi hw) := { writeReg s (ρ15 d) w with pc := s.pc + 1 }
    Steps linked i 1 s t ∧
    OffsetAgreement base sub t₀ t ∧
    readReg t rBase15 = readReg s rBase15 ∧
    (∀ j, workCap₀ ≤ j → t.data[j]? = s.data[j]?) := by
  have hpc1 : s.pc + 1 = base + pcOffset sub (s₀.pc + 1) := by
    rw [ha.pc_eq, pcOffset_succ sub hf, hop, Nat.add_assoc]
  refine ⟨Steps.cons hstepL (.zero _), ⟨hpc1, fun r => ?_, fun j hj => ha.data_agree j hj⟩, ?_, fun j _ => rfl⟩
  · by_cases hr : r = d
    · subst hr
      exact (read_writeReg_self _ _ _).trans (read_writeReg_self _ _ _).symm
    · have hm : ρ15 r ≠ ρ15 d := fun h => hr (ρ15_inj h)
      exact (read_writeReg_ne s w hm).trans ((ha.reg_eq r).trans (read_writeReg_ne s₀ w hr).symm)
  · exact read_writeReg_ne s w (ρ15_ne_base d).symm

private theorem step_one_relocated {bits inputCap₀ workCap₀ inputCap workCap : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {sub : Program (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {linked : Program (layout16 bits inputCap workCap hi hw)} {base retPC inputOff : Nat}
    (rel : RelocatedWithInputOffset sub linked base retPC)
    {i₀ : Input (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {i : Input (layout16 bits inputCap workCap hi hw)}
    (hiFit : inputOff + i₀.words.size ≤ i.words.size)
    (hiSlice : ∀ j < i₀.words.size, i.words[inputOff + j]? = i₀.words[j]?)
    {s₀ t₀ : State (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (ha : OffsetAgreement base sub s₀ s)
    (hBaseReg : (readReg s rBase15).val = inputOff)
    (hstep : step sub i₀ s₀ = some (.next t₀)) :
    ∃ t : State (layout16 bits inputCap workCap hi hw), ∃ k : Nat,
      (k = 1 ∨ k = 2) ∧
      Steps linked i k s t ∧
      OffsetAgreement base sub t₀ t ∧
      readReg t rBase15 = readReg s rBase15 ∧
      (∀ j, workCap₀ ≤ j → t.data[j]? = s.data[j]?) := by
  cases hf : sub[s₀.pc]? with
  | none => simp [step, hf] at hstep
  | some op =>
    have hplaced := rel.placed s₀.pc op hf
    have hpcS : s.pc = base + pcOffset sub s₀.pc := ha.pc_eq
    have hRegEq : ∀ r : Fin 15, readReg s (ρ15 r) = readReg s₀ r := ha.reg_eq
    cases op with
    | imm d w =>
      have hk : linked[s.pc]? = some (.imm (ρ15 d) w) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      simp [step, hf, advance] at hstep
      obtain ⟨hsub, ht₀⟩ := hstep
      have hlinked : s.pc + 1 < linked.size := by
        have hnx := linked_has_pc rel hsub
        rw [pcOffset_succ sub hf] at hnx
        change base + (pcOffset sub s₀.pc + 1) < linked.size at hnx
        rw [hpcS]; omega
      have hs : step linked i s = some (.next { writeReg s (ρ15 d) w with pc := s.pc + 1 }) := by
        simp [step, hk, advance, hlinked]
      obtain ⟨hst, ha', hb', hd'⟩ := fallthrough_writeReg ha d w hf rfl hs
      exact ⟨_, 1, Or.inl rfl, hst, ht₀ ▸ ha', hb', hd'⟩
    | mov d src =>
      have hk : linked[s.pc]? = some (.mov (ρ15 d) (ρ15 src)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      simp [step, hf, advance] at hstep
      obtain ⟨hsub, ht₀⟩ := hstep
      have hlinked : s.pc + 1 < linked.size := by
        have hnx := linked_has_pc rel hsub
        rw [pcOffset_succ sub hf] at hnx
        change base + (pcOffset sub s₀.pc + 1) < linked.size at hnx
        rw [hpcS]; omega
      have hs : step linked i s =
          some (.next { writeReg s (ρ15 d) (readReg s₀ src) with pc := s.pc + 1 }) := by
        simp [step, hk, advance, hlinked, hRegEq src]
      obtain ⟨hst, ha', hb', hd'⟩ := fallthrough_writeReg ha d (readReg s₀ src) hf rfl hs
      exact ⟨_, 1, Or.inl rfl, hst, ht₀ ▸ ha', hb', hd'⟩
    | add d x y =>
      have hk : linked[s.pc]? = some (.add (ρ15 d) (ρ15 x) (ρ15 y)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      simp [step, hf, advance] at hstep
      obtain ⟨hsub, ht₀⟩ := hstep
      have hlinked : s.pc + 1 < linked.size := by
        have hnx := linked_has_pc rel hsub
        rw [pcOffset_succ sub hf] at hnx
        change base + (pcOffset sub s₀.pc + 1) < linked.size at hnx
        rw [hpcS]; omega
      have hs : step linked i s =
          some (.next { writeReg s (ρ15 d) (add (readReg s₀ x) (readReg s₀ y)) with pc := s.pc + 1 }) := by
        simp [step, hk, advance, hlinked, hRegEq x, hRegEq y]
      obtain ⟨hst, ha', hb', hd'⟩ :=
        fallthrough_writeReg ha d (add (readReg s₀ x) (readReg s₀ y)) hf rfl hs
      exact ⟨_, 1, Or.inl rfl, hst, ht₀ ▸ ha', hb', hd'⟩
    | sub d x y =>
      have hk : linked[s.pc]? = some (.sub (ρ15 d) (ρ15 x) (ρ15 y)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      simp [step, hf, advance] at hstep
      obtain ⟨hsub, ht₀⟩ := hstep
      have hlinked : s.pc + 1 < linked.size := by
        have hnx := linked_has_pc rel hsub
        rw [pcOffset_succ sub hf] at hnx
        change base + (pcOffset sub s₀.pc + 1) < linked.size at hnx
        rw [hpcS]; omega
      have hs : step linked i s =
          some (.next { writeReg s (ρ15 d) (WordOps.sub (readReg s₀ x) (readReg s₀ y)) with pc := s.pc + 1 }) := by
        simp [step, hk, advance, hlinked, hRegEq x, hRegEq y]
      obtain ⟨hst, ha', hb', hd'⟩ :=
        fallthrough_writeReg ha d (WordOps.sub (readReg s₀ x) (readReg s₀ y)) hf rfl hs
      exact ⟨_, 1, Or.inl rfl, hst, ht₀ ▸ ha', hb', hd'⟩
    | band d x y =>
      have hk : linked[s.pc]? = some (.band (ρ15 d) (ρ15 x) (ρ15 y)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      simp [step, hf, advance] at hstep
      obtain ⟨hsub, ht₀⟩ := hstep
      have hlinked : s.pc + 1 < linked.size := by
        have hnx := linked_has_pc rel hsub
        rw [pcOffset_succ sub hf] at hnx
        change base + (pcOffset sub s₀.pc + 1) < linked.size at hnx
        rw [hpcS]; omega
      have hs : step linked i s =
          some (.next { writeReg s (ρ15 d) (band (readReg s₀ x) (readReg s₀ y)) with pc := s.pc + 1 }) := by
        simp [step, hk, advance, hlinked, hRegEq x, hRegEq y]
      obtain ⟨hst, ha', hb', hd'⟩ :=
        fallthrough_writeReg ha d (band (readReg s₀ x) (readReg s₀ y)) hf rfl hs
      exact ⟨_, 1, Or.inl rfl, hst, ht₀ ▸ ha', hb', hd'⟩
    | shr1 d src =>
      have hk : linked[s.pc]? = some (.shr1 (ρ15 d) (ρ15 src)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      simp [step, hf, advance] at hstep
      obtain ⟨hsub, ht₀⟩ := hstep
      have hlinked : s.pc + 1 < linked.size := by
        have hnx := linked_has_pc rel hsub
        rw [pcOffset_succ sub hf] at hnx
        change base + (pcOffset sub s₀.pc + 1) < linked.size at hnx
        rw [hpcS]; omega
      have hs : step linked i s =
          some (.next { writeReg s (ρ15 d) (shr1Word (readReg s₀ src)) with pc := s.pc + 1 }) := by
        simp [step, hk, advance, hlinked, hRegEq src]
      obtain ⟨hst, ha', hb', hd'⟩ :=
        fallthrough_writeReg ha d (shr1Word (readReg s₀ src)) hf rfl hs
      exact ⟨_, 1, Or.inl rfl, hst, ht₀ ▸ ha', hb', hd'⟩
    | loadData d a =>
      have hk : linked[s.pc]? = some (.loadData (ρ15 d) (ρ15 a)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      cases hwData : s₀.data[(readReg s₀ a).val]? with
      | none => simp [step, hf, hwData] at hstep
      | some w =>
        have haLt : (readReg s₀ a).val < workCap₀ :=
          Nat.lt_of_lt_of_eq (Array.getElem?_eq_some_iff.mp hwData).1 s₀.data_size
        have hw : s.data[(readReg s (ρ15 a)).val]? = some w := by
          rw [hRegEq a, ha.data_agree _ haLt]; exact hwData
        simp [step, hf, hwData, advance] at hstep
        obtain ⟨hsub, ht₀⟩ := hstep
        have hlinked : s.pc + 1 < linked.size := by
          have hnx := linked_has_pc rel hsub
          rw [pcOffset_succ sub hf] at hnx
          change base + (pcOffset sub s₀.pc + 1) < linked.size at hnx
          rw [hpcS]; omega
        have hs : step linked i s = some (.next { writeReg s (ρ15 d) w with pc := s.pc + 1 }) := by
          simp [step, hk, hw, advance, hlinked]
        obtain ⟨hst, ha', hb', hd'⟩ := fallthrough_writeReg ha d w hf rfl hs
        exact ⟨_, 1, Or.inl rfl, hst, ht₀ ▸ ha', hb', hd'⟩
    | storeData a src =>
      have hk : linked[s.pc]? = some (.storeData (ρ15 a) (ρ15 src)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      by_cases hfit0 : (readReg s₀ a).val < s₀.data.size
      · have haCap : (readReg s₀ a).val < workCap₀ := Nat.lt_of_lt_of_eq hfit0 s₀.data_size
        have hfitS : (readReg s (ρ15 a)).val < s.data.size := by
          rw [s.data_size, hRegEq a]; exact Nat.lt_of_lt_of_le haCap rel.work_le
        simp [step, hf, dite_eq_left hfit0, advance] at hstep
        obtain ⟨hsub, ht₀⟩ := hstep
        have hlinked : s.pc + 1 < linked.size := by
          have hnx := linked_has_pc rel hsub
          rw [pcOffset_succ sub hf] at hnx
          change base + (pcOffset sub s₀.pc + 1) < linked.size at hnx
          rw [hpcS]; omega
        let t : State (layout16 bits inputCap workCap hi hw) :=
          { s with
            data := s.data.set (readReg s (ρ15 a)).val (readReg s (ρ15 src)) hfitS
            pc := s.pc + 1
            data_size := by simp [s.data_size] }
        have hs : step linked i s = some (.next t) := by
          simp [step, hk, dite_eq_left hfitS, advance, hlinked, t]
        refine ⟨t, 1, Or.inl rfl, Steps.cons hs (.zero t), ⟨?_, fun r => ?_, fun j hj => ?_⟩, rfl, fun j hj => ?_⟩
        · rw [← ht₀]; dsimp [t]; rw [ha.pc_eq, pcOffset_succ sub hf, Nat.add_assoc]; rfl
        · rw [← ht₀]; exact ha.reg_eq r
        · rw [← ht₀]; dsimp [t]
          rw [getElem?_set_if s.data hfitS, getElem?_set_if s₀.data hfit0, hRegEq a, hRegEq src]
          by_cases hje : (readReg s₀ a).val = j
          · simp [hje]
          · simp [hje, ha.data_agree j hj]
        · dsimp [t]
          have hne : (readReg s (ρ15 a)).val ≠ j := by rw [hRegEq a]; omega
          exact Array.getElem?_set_ne hfitS hne
      · simp [step, hf, dite_eq_right hfit0] at hstep
    | loadInput d a =>
      have hk0 : linked[s.pc]? = some (.add (ρ15 d) (ρ15 a) rBase15) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      have hk1 : linked[s.pc + 1]? = some (.loadInput (ρ15 d) (ρ15 d)) := by
        simpa [hpcS, translateOp] using hplaced 1 (by simp [translateOp])
      cases hwIn : i₀.words[(readReg s₀ a).val]? with
      | none => simp [step, hf, hwIn] at hstep
      | some w =>
        have haWord : (readReg s₀ a).val < i₀.words.size := (Array.getElem?_eq_some_iff.mp hwIn).1
        simp [step, hf, hwIn, advance] at hstep
        obtain ⟨hsub, ht₀⟩ := hstep
        have hlinked1 : s.pc + 1 < linked.size := (Array.getElem?_eq_some_iff.mp hk1).1
        have hlinked2 : s.pc + 2 < linked.size := by
          have hnx := linked_has_pc rel hsub
          rw [pcOffset_succ sub hf] at hnx
          change base + (pcOffset sub s₀.pc + 2) < linked.size at hnx
          rw [hpcS]; omega
        have hNoWrap : (readReg s (ρ15 a)).val + (readReg s rBase15).val < 2 ^ bits := by
          rw [hRegEq a, hBaseReg]
          have : inputOff + i₀.words.size ≤ 2 ^ bits :=
            Nat.le_trans hiFit (by rw [i.size_eq]; exact hi)
          omega
        let sumW : Word bits := add (readReg s (ρ15 a)) (readReg s rBase15)
        have hSumVal : sumW.val = inputOff + (readReg s₀ a).val := by
          dsimp [sumW]
          rw [add_no_wrap _ _ hNoWrap, hRegEq a, hBaseReg, Nat.add_comm]
        let s1 : State (layout16 bits inputCap workCap hi hw) :=
          { writeReg s (ρ15 d) sumW with pc := s.pc + 1 }
        have hs1 : step linked i s = some (.next s1) := by
          simp [step, hk0, advance, hlinked1]; rfl
        have hS1d : readReg s1 (ρ15 d) = sumW :=
          (readReg_setPC _ _ _).trans (read_writeReg_self s (ρ15 d) sumW)
        have hwI : i.words[(readReg s1 (ρ15 d)).val]? = some w := by
          rw [hS1d, hSumVal, hiSlice _ haWord, hwIn]
        let t : State (layout16 bits inputCap workCap hi hw) :=
          { writeReg s1 (ρ15 d) w with pc := s.pc + 2 }
        have hs2 : step linked i s1 = some (.next t) := by
          simp [step, s1, hk1, hwI, advance, hlinked2]; rfl
        refine ⟨t, 2, Or.inr rfl, Steps.cons hs1 (Steps.cons hs2 (.zero t)),
          ⟨?_, fun r => ?_, fun j hj => ?_⟩, ?_, fun j _ => rfl⟩
        · rw [← ht₀]; dsimp [t]; rw [ha.pc_eq, pcOffset_succ sub hf]
          change _ = base + (pcOffset sub s₀.pc + 2); omega
        · rw [← ht₀]; dsimp [t, s1]
          by_cases hr : r = d
          · subst hr
            simp only [readReg_setPC]
            exact (read_writeReg_self _ _ _).trans (read_writeReg_self _ _ _).symm
          · have hm : ρ15 r ≠ ρ15 d := fun h => hr (ρ15_inj h)
            simp only [readReg_setPC]
            rw [read_writeReg_ne _ w hm]
            simp only [readReg_setPC]
            rw [read_writeReg_ne _ sumW hm, ha.reg_eq r]
            exact (read_writeReg_ne s₀ w hr).symm
        · rw [← ht₀]; exact ha.data_agree j hj
        · change readReg (writeReg s1 (ρ15 d) w) rBase15 = _
          rw [read_writeReg_ne _ w (ρ15_ne_base d).symm]
          change readReg (writeReg s (ρ15 d) sumW) rBase15 = _
          rw [read_writeReg_ne _ sumW (ρ15_ne_base d).symm]
    | branchLt x y yes no =>
      have hk : linked[s.pc]? =
          some (.branchLt (ρ15 x) (ρ15 y) (base + pcOffset sub yes) (base + pcOffset sub no)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      let tgt₀ := if ltb (readReg s₀ x) (readReg s₀ y) then yes else no
      simp [step, hf, advance] at hstep
      obtain ⟨hsub, ht₀⟩ := hstep
      change tgt₀ < sub.size at hsub
      have hlinked : base + pcOffset sub tgt₀ < linked.size := linked_has_pc rel hsub
      have hltb : ltb (readReg s (ρ15 x)) (readReg s (ρ15 y)) = ltb (readReg s₀ x) (readReg s₀ y) := by
        rw [hRegEq x, hRegEq y]
      have hCond : (if ltb (readReg s (ρ15 x)) (readReg s (ρ15 y)) = true
          then base + pcOffset sub yes else base + pcOffset sub no) = base + pcOffset sub tgt₀ := by
        rw [hltb]; dsimp [tgt₀]; cases ltb (readReg s₀ x) (readReg s₀ y) <;> rfl
      have hs : step linked i s = some (.next { s with pc := base + pcOffset sub tgt₀ }) := by
        simp [step, hk, advance, hCond, hlinked]
      refine ⟨{ s with pc := base + pcOffset sub tgt₀ }, 1, Or.inl rfl, Steps.cons hs (.zero _),
        ⟨ht₀ ▸ rfl, fun r => ht₀ ▸ ha.reg_eq r, fun j hj => ht₀ ▸ ha.data_agree j hj⟩,
        rfl, fun j _ => rfl⟩
    | goto target =>
      have hk : linked[s.pc]? = some (.goto (base + pcOffset sub target)) := by
        simpa [hpcS, translateOp] using hplaced 0 (by simp [translateOp])
      simp [step, hf, advance] at hstep
      obtain ⟨hsub, ht₀⟩ := hstep
      have hlinked : base + pcOffset sub target < linked.size := linked_has_pc rel hsub
      have hs : step linked i s = some (.next { s with pc := base + pcOffset sub target }) := by
        simp [step, hk, advance, hlinked]
      refine ⟨{ s with pc := base + pcOffset sub target }, 1, Or.inl rfl, Steps.cons hs (.zero _),
        ⟨ht₀ ▸ rfl, fun r => ht₀ ▸ ha.reg_eq r, fun j hj => ht₀ ▸ ha.data_agree j hj⟩,
        rfl, fun j _ => rfl⟩
    | halt =>
      simp [step, hf] at hstep

private theorem step_halted_iff {bits : Nat} {L : Layout bits}
    {code : Program L} {input : Input L} {s t : State L}
    (h : step code input s = some (.halted t)) :
    t = s ∧ code[s.pc]? = some .halt := by
  cases hf : code[s.pc]? with
  | none => simp [step, hf] at h
  | some op =>
    cases op with
    | imm _ _ | mov _ _ | add _ _ _ | sub _ _ _ | band _ _ _ | shr1 _ _
    | branchLt _ _ _ _ | goto _ => simp [step, hf, advance] at h
    | loadInput d a =>
      simp [step, hf] at h
      cases h1 : input.words[(readReg s a).val]? with
      | none => simp [h1] at h
      | some w => simp [h1, advance] at h
    | loadData d a =>
      simp [step, hf] at h
      cases h1 : s.data[(readReg s a).val]? with
      | none => simp [h1] at h
      | some w => simp [h1, advance] at h
    | storeData a r =>
      by_cases hfit : (readReg s a).val < s.data.size
      · simp [step, hf, dite_eq_left hfit, advance] at h
      · simp [step, hf, dite_eq_right hfit] at h
    | halt => simp [step, hf] at h; exact ⟨h.symm, rfl⟩

theorem run_relocatedInputOffset {bits inputCap₀ workCap₀ inputCap workCap : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {sub : Program (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {linked : Program (layout16 bits inputCap workCap hi hw)}
    {base retPC inputOff : Nat}
    (rel : RelocatedWithInputOffset sub linked base retPC)
    {i₀ : Input (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {i : Input (layout16 bits inputCap workCap hi hw)}
    (hiFit : inputOff + i₀.words.size ≤ i.words.size)
    (hiSlice : ∀ j < i₀.words.size, i.words[inputOff + j]? = i₀.words[j]?)
    {fuel : Nat} {s₀ : State (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    {res : Result (layout bits inputCap₀ workCap₀ hi₀ hw₀)}
    (hrun : run sub i₀ fuel s₀ = some res)
    {s : State (layout16 bits inputCap workCap hi hw)}
    (ha : OffsetAgreement base sub s₀ s)
    (hBaseReg : (readReg s rBase15).val = inputOff) :
    ∃ t : State (layout16 bits inputCap workCap hi hw), ∃ steps : Nat,
      steps ≤ 2 * res.executed ∧
      Steps linked i steps s t ∧
      t.pc = retPC ∧
      (∀ r : Fin 15, readReg t (ρ15 r) = readReg res.finalState r) ∧
      readReg t rBase15 = readReg s rBase15 ∧
      (∀ j < workCap₀, t.data[j]? = res.finalState.data[j]?) ∧
      (∀ j, workCap₀ ≤ j → t.data[j]? = s.data[j]?) := by
  induction fuel generalizing s₀ s res with
  | zero => simp [run] at hrun
  | succ fuel ih =>
    cases hst₀ : step sub i₀ s₀ with
    | none => simp [run, hst₀] at hrun
    | some tr =>
      cases tr with
      | halted t₀ =>
        simp [run, hst₀] at hrun
        rcases hrun with rfl
        obtain ⟨ht0Eq, hf⟩ := step_halted_iff hst₀
        subst ht0Eq
        have hk : linked[s.pc]? = some (.goto retPC) := by
          have hp := rel.placed t₀.pc .halt hf 0 (by simp [translateOp])
          rwa [ha.pc_eq]
        have hstepL : step linked i s = some (.next { s with pc := retPC }) := by
          simp [step, hk, advance, rel.ret_fits]
        exact ⟨{ s with pc := retPC }, 1, by simp, Steps.cons hstepL (.zero _), rfl,
          fun r => ha.reg_eq r, rfl, fun j hj => ha.data_agree j hj, fun j _ => rfl⟩
      | next mid₀ =>
        cases hrem : run sub i₀ fuel mid₀ with
        | none => simp [run, hst₀, hrem] at hrun
        | some resMid =>
          simp only [run, hst₀, hrem] at hrun
          have hresEq : res = { resMid with executed := resMid.executed + 1 } :=
            (Option.some.inj hrun).symm
          rw [hresEq]
          obtain ⟨s1, k, hk12, hst1, ha1, hbase1, hdata1⟩ :=
            step_one_relocated rel hiFit hiSlice ha hBaseReg hst₀
          obtain ⟨t, k2, hk2, hst2, htpc, htreg, htbase, htdataAgree, htdataFrame⟩ :=
            ih hrem ha1 (by rw [hbase1]; exact hBaseReg)
          refine ⟨t, k + k2, ?_, hst1.append hst2, htpc, htreg, htbase.trans hbase1, htdataAgree, fun j hj => ?_⟩
          · simp only; omega
          · rw [htdataFrame j hj, hdata1 j hj]

end Relocator

/-! ### 2. Fixed Sealed-Index Header, Scratch Layout & `v14QueryCode` -/

abbrev queryWorkCapV14 : Nat := 64
abbrev masterQueryFuelV14 : Nat := 1048576

abbrev hdrOrigN : Nat := 0
abbrev hdrSourceOrig : Nat := 1
abbrev hdrQ : Nat := 2
abbrev hdrOrigToDense : Nat := 3
abbrev hdrDenseToOrig : Nat := 4
abbrev hdrGlobalTreeBase : Nat := 5
abbrev hdrGlobalTreeLen : Nat := 6
abbrev hdrTreeHeader : Nat := 7
abbrev hdrFirstBase : Nat := 8
abbrev hdrVisitBase : Nat := 9
abbrev hdrEulerOwner : Nat := 10
abbrev hdrMicroBase : Nat := 11
abbrev hdrEulerControl : Nat := 12
abbrev hdrTourDepth : Nat := 13
abbrev hdrSelfSlot : Nat := 14
abbrev hdrRetainedWords : Nat := 15
abbrev hdrEntryBase : Nat := 16
abbrev hdrStopBase : Nat := 17
abbrev hdrDepthBase : Nat := 18
abbrev hdrOwnerDir : Nat := 19
abbrev hdrOwnerCountBase : Nat := 20
abbrev hdrV14Size : Nat := 24

abbrev scTag : Nat := 2
abbrev scT : Nat := 3
abbrev scA : Nat := 4
abbrev scB : Nat := 5
abbrev scHasA : Nat := 6
abbrev scHasB : Nat := 7
abbrev scX : Nat := 8
abbrev scD : Nat := 9
abbrev scH : Nat := 10
abbrev scU : Nat := 11
abbrev scV : Nat := 12
abbrev scY : Nat := 13

/-- Parameterized third-block owner-directory subroutine factory (`M1`).
Inputs on entry at `pcOwner`:
`r0 = d`, `r1 = uLocal`, `r2 = vLocal`, `r3 = yLocal`, `r4 = ownerDirBase`, `r15 = treeBase`.
Exits to `retPC` with `r0 = 1` iff `yLocal` survives in `H_d - {uLocal, vLocal}`, else `0`. -/
structure OwnerCodeFactory where
  codeLen : Nat
  stepBound : Nat
  code : ∀ (bits : Nat), 24 < 2 ^ bits → (base retPC : Nat) → Array (Instr bits 16)
  size_eq : ∀ (bits : Nat) (h24 : 24 < 2 ^ bits) (base retPC : Nat),
    (code bits h24 base retPC).size = codeLen

private abbrev r0 : Fin 16 := ⟨0, by decide⟩
private abbrev r1 : Fin 16 := ⟨1, by decide⟩
private abbrev r2 : Fin 16 := ⟨2, by decide⟩
private abbrev r3 : Fin 16 := ⟨3, by decide⟩
private abbrev r4 : Fin 16 := ⟨4, by decide⟩
private abbrev r5 : Fin 16 := ⟨5, by decide⟩
private abbrev r6 : Fin 16 := ⟨6, by decide⟩
private abbrev r7 : Fin 16 := ⟨7, by decide⟩
private abbrev r8 : Fin 16 := ⟨8, by decide⟩
private abbrev r9 : Fin 16 := ⟨9, by decide⟩
private abbrev r10 : Fin 16 := ⟨10, by decide⟩
private abbrev r11 : Fin 16 := ⟨11, by decide⟩
private abbrev r12 : Fin 16 := ⟨12, by decide⟩
private abbrev r13 : Fin 16 := ⟨13, by decide⟩
private abbrev r14 : Fin 16 := ⟨14, by decide⟩
private abbrev r15 : Fin 16 := ⟨15, by decide⟩

def wImm {bits : Nat} (h24 : 24 < 2 ^ bits) (n : Nat) (hn : n ≤ 24 := by decide) : Word bits :=
  ⟨n, Nat.lt_of_le_of_lt hn h24⟩

def oneW {bits : Nat} (h24 : 24 < 2 ^ bits) : Word bits := wImm h24 1 (by decide)
def zeroW (bits : Nat) : Word bits := ⟨0, Nat.two_pow_pos bits⟩

section Segments

variable (bits : Nat) (h24 : 24 < 2 ^ bits)

def lcaRawCode : Array (Instr bits 15) :=
  let hi : 0 ≤ 2 ^ bits := Nat.zero_le _
  let hw : 0 ≤ 2 ^ bits := Nat.zero_le _
  let wide : 1 < 2 ^ bits := Nat.lt_trans (by decide : 1 < 24) h24
  (PaperB.StaticLookup.RamEulerLCA.queryPhase (hi := hi) (hw := hw) wide).code

def laRawCode : Array (Instr bits 15) :=
  let hi : 0 ≤ 2 ^ bits := Nat.zero_le _
  let hw : 0 ≤ 2 ^ bits := Nat.zero_le _
  let wide : 11 < 2 ^ bits := Nat.lt_trans (by decide : 11 < 24) h24
  (PaperB.StaticLookup.RamLevelQuery.queryPhase (hi := hi) (hw := hw) wide).code

def lcaSegSize : Nat := pcOffset (lcaRawCode bits h24) (lcaRawCode bits h24).size
def laSegSize : Nat := pcOffset (laRawCode bits h24) (laRawCode bits h24).size

def segTSize : Nat := 14
def segFail0Size : Nat := 21
def segFail1Size : Nat := 26
def segCompSize : Nat := 26
def segLCAPrepSize : Nat := 18
def segCheckDSize : Nat := 30
def segPrepVSize : Nat := 8
def segPrepYSize : Nat := 8
def segUVYSize : Nat := 38
def segSingleSize : Nat := 18
def segFalseSize : Nat := 2
def segTrueSize : Nat := 2
def segHaltSize : Nat := 1

structure LayoutPCs where
  offT : Nat := 0
  offFail0 : Nat
  offFail1 : Nat
  offComp : Nat
  offLCAPrep : Nat
  offLCA : Nat
  offCheckD : Nat
  offLAu : Nat
  offPrepV : Nat
  offLAv : Nat
  offPrepY : Nat
  offLAy : Nat
  offUVY : Nat
  offOwner : Nat
  offSingle : Nat
  offFalse : Nat
  offTrue : Nat
  offHalt : Nat

def computeLayoutPCs (ownerLen : Nat) : LayoutPCs :=
  let lcaSz := lcaSegSize bits h24
  let laSz := laSegSize bits h24
  let offT := 0
  let offFail0 := offT + segTSize
  let offFail1 := offFail0 + segFail0Size
  let offComp := offFail1 + segFail1Size
  let offLCAPrep := offComp + segCompSize
  let offLCA := offLCAPrep + segLCAPrepSize
  let offCheckD := offLCA + lcaSz
  let offLAu := offCheckD + segCheckDSize
  let offPrepV := offLAu + laSz
  let offLAv := offPrepV + segPrepVSize
  let offPrepY := offLAv + laSz
  let offLAy := offPrepY + segPrepYSize
  let offUVY := offLAy + laSz
  let offOwner := offUVY + segUVYSize
  let offSingle := offOwner + ownerLen
  let offFalse := offSingle + segSingleSize
  let offTrue := offFalse + segFalseSize
  let offHalt := offTrue + segTrueSize
  { offT, offFail0, offFail1, offComp, offLCAPrep, offLCA, offCheckD,
    offLAu, offPrepV, offLAv, offPrepY, offLAy, offUVY, offOwner,
    offSingle, offFalse, offTrue, offHalt }

def segT (b pcFalse pcTrue : Nat) : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 scTag),
    .storeData r5 r0,
    .mov r8 r1,
    .mov r9 r2,
    .imm r5 (wImm h24 hdrOrigToDense),
    .loadInput r6 r5,
    .add r6 r6 r3,
    .loadInput r7 r6,
    .imm r10 (oneW h24),
    .branchLt r7 r10 pcFalse (b + 10),
    .sub r7 r7 r10,
    .imm r5 (wImm h24 scT),
    .storeData r5 r7,
    .branchLt r0 r10 pcTrue (b + 14)
  ]

def segFail0 (b pcSingle pcFalse pcTrue : Nat) : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 hdrOrigToDense),
    .loadInput r6 r5,
    .add r6 r6 r8,
    .loadInput r11 r6,
    .imm r12 (zeroW bits),
    .branchLt r11 r10 (b + 13) (b + 6),
    .sub r11 r11 r10,
    .branchLt r11 r10 pcFalse (b + 8),
    .branchLt r11 r7 (b + 10) (b + 9),
    .branchLt r7 r11 (b + 10) pcFalse,
    .imm r12 (oneW h24),
    .imm r5 (wImm h24 scA),
    .storeData r5 r11,
    .imm r5 (wImm h24 scHasA),
    .storeData r5 r12,
    .imm r13 (wImm h24 2),
    .branchLt r0 r13 (b + 17) (b + 21),
    .branchLt r12 r10 pcTrue (b + 18),
    .imm r5 (wImm h24 scX),
    .storeData r5 r11,
    .goto pcSingle
  ]

def segFail1 (b pcSingle pcFalse pcTrue : Nat) : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 hdrOrigToDense),
    .loadInput r6 r5,
    .add r6 r6 r9,
    .loadInput r11 r6,
    .imm r12 (zeroW bits),
    .branchLt r11 r10 (b + 13) (b + 6),
    .sub r11 r11 r10,
    .branchLt r11 r10 pcFalse (b + 8),
    .branchLt r11 r7 (b + 10) (b + 9),
    .branchLt r7 r11 (b + 10) pcFalse,
    .imm r12 (oneW h24),
    .imm r5 (wImm h24 scB),
    .storeData r5 r11,
    .imm r5 (wImm h24 scHasA),
    .loadData r13 r5,
    .branchLt r13 r10 (b + 16) (b + 20),
    .branchLt r12 r10 pcTrue (b + 17),
    .imm r5 (wImm h24 scX),
    .storeData r5 r11,
    .goto pcSingle,
    .branchLt r12 r10 (b + 21) (b + 26),
    .imm r5 (wImm h24 scA),
    .loadData r11 r5,
    .imm r5 (wImm h24 scX),
    .storeData r5 r11,
    .goto pcSingle
  ]

def segComp (b pcSingle : Nat) : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 scA),
    .loadData r7 r5,
    .imm r5 (wImm h24 scB),
    .loadData r8 r5,
    .imm r5 (wImm h24 hdrEntryBase),
    .loadInput r9 r5,
    .imm r5 (wImm h24 hdrStopBase),
    .loadInput r10 r5,
    .add r11 r9 r7,
    .loadInput r11 r11,
    .add r12 r10 r7,
    .loadInput r12 r12,
    .add r13 r9 r8,
    .loadInput r13 r13,
    .add r14 r10 r8,
    .loadInput r14 r14,
    .branchLt r13 r11 (b + 21) (b + 17),
    .branchLt r13 r12 (b + 18) (b + 21),
    .imm r5 (wImm h24 scX),
    .storeData r5 r7,
    .goto pcSingle,
    .branchLt r11 r13 (b + 26) (b + 22),
    .branchLt r11 r14 (b + 23) (b + 26),
    .imm r5 (wImm h24 scX),
    .storeData r5 r8,
    .goto pcSingle
  ]

def segLCAPrep : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 hdrGlobalTreeBase),
    .loadInput r15 r5,
    .imm r5 (wImm h24 scA),
    .loadData r10 r5,
    .imm r5 (wImm h24 scB),
    .loadData r11 r5,
    .imm r5 (wImm h24 hdrFirstBase),
    .loadInput r2 r5,
    .imm r5 (wImm h24 hdrVisitBase),
    .loadInput r3 r5,
    .imm r5 (wImm h24 hdrEulerOwner),
    .loadInput r0 r5,
    .imm r5 (wImm h24 hdrMicroBase),
    .loadInput r12 r5,
    .imm r5 (wImm h24 hdrEulerControl),
    .loadInput r13 r5,
    .imm r5 (wImm h24 hdrTourDepth),
    .loadInput r14 r5
  ]

def segCheckD (b pcTrue : Nat) : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 scD),
    .storeData r5 r0,
    .imm r5 (wImm h24 scT),
    .loadData r7 r5,
    .branchLt r7 r0 (b + 6) (b + 5),
    .branchLt r0 r7 (b + 6) pcTrue,
    .imm r5 (wImm h24 hdrEntryBase),
    .loadInput r8 r5,
    .imm r5 (wImm h24 hdrStopBase),
    .loadInput r9 r5,
    .add r10 r8 r0,
    .loadInput r10 r10,
    .add r11 r9 r0,
    .loadInput r11 r11,
    .add r12 r8 r7,
    .loadInput r12 r12,
    .branchLt r12 r10 pcTrue (b + 17),
    .branchLt r12 r11 (b + 18) pcTrue,
    .imm r5 (wImm h24 hdrDepthBase),
    .loadInput r8 r5,
    .add r8 r8 r0,
    .loadInput r14 r8,
    .imm r5 (oneW h24),
    .add r14 r14 r5,
    .imm r5 (wImm h24 scH),
    .storeData r5 r14,
    .imm r5 (wImm h24 scA),
    .loadData r3 r5,
    .imm r5 (wImm h24 hdrTreeHeader),
    .loadInput r13 r5
  ]

def segPrepV : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 scU),
    .storeData r5 r3,
    .imm r5 (wImm h24 scB),
    .loadData r3 r5,
    .imm r5 (wImm h24 scH),
    .loadData r14 r5,
    .imm r5 (wImm h24 hdrTreeHeader),
    .loadInput r13 r5
  ]

def segPrepY : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 scV),
    .storeData r5 r3,
    .imm r5 (wImm h24 scT),
    .loadData r3 r5,
    .imm r5 (wImm h24 scH),
    .loadData r14 r5,
    .imm r5 (wImm h24 hdrTreeHeader),
    .loadInput r13 r5
  ]

def segUVY (b pcSingle pcTrue : Nat) : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 scY),
    .storeData r5 r3,
    .imm r5 (wImm h24 scU),
    .loadData r7 r5,
    .imm r5 (wImm h24 scV),
    .loadData r8 r5,
    .branchLt r3 r7 (b + 13) (b + 7),
    .branchLt r7 r3 (b + 13) (b + 8),
    .imm r5 (wImm h24 scA),
    .loadData r9 r5,
    .imm r5 (wImm h24 scX),
    .storeData r5 r9,
    .goto pcSingle,
    .branchLt r3 r8 (b + 20) (b + 14),
    .branchLt r8 r3 (b + 20) (b + 15),
    .imm r5 (wImm h24 scB),
    .loadData r9 r5,
    .imm r5 (wImm h24 scX),
    .storeData r5 r9,
    .goto pcSingle,
    .imm r5 (wImm h24 scD),
    .loadData r0 r5,
    .imm r5 (wImm h24 hdrOwnerCountBase),
    .loadInput r9 r5,
    .add r9 r9 r0,
    .loadInput r9 r9,
    .imm r5 (wImm h24 3),
    .branchLt r9 r5 pcTrue (b + 28),
    .imm r5 (wImm h24 hdrSelfSlot),
    .loadInput r9 r5,
    .add r1 r9 r7,
    .loadInput r1 r1,
    .add r2 r9 r8,
    .loadInput r2 r2,
    .add r3 r9 r3,
    .loadInput r3 r3,
    .imm r5 (wImm h24 hdrOwnerDir),
    .loadInput r4 r5
  ]

def segSingle (b pcFalse pcTrue : Nat) : Array (Instr bits 16) :=
  #[
    .imm r5 (wImm h24 scX),
    .loadData r7 r5,
    .imm r5 (wImm h24 scT),
    .loadData r8 r5,
    .imm r5 (wImm h24 hdrEntryBase),
    .loadInput r9 r5,
    .add r9 r9 r7,
    .loadInput r9 r9,
    .imm r5 (wImm h24 hdrStopBase),
    .loadInput r10 r5,
    .add r10 r10 r7,
    .loadInput r10 r10,
    .imm r5 (wImm h24 hdrEntryBase),
    .loadInput r11 r5,
    .add r11 r11 r8,
    .loadInput r11 r11,
    .branchLt r11 r9 pcTrue (b + 17),
    .branchLt r11 r10 pcFalse pcTrue
  ]

def segFalse : Array (Instr bits 16) := #[.imm r0 (zeroW bits), .halt]
def segTrue : Array (Instr bits 16) := #[.imm r0 (oneW h24), .halt]
def segHalt : Array (Instr bits 16) := #[.halt]

theorem segSizes :
    ∀ (b pcS pcF pcT : Nat),
      (segT bits h24 b pcF pcT).size = segTSize ∧
      (segFail0 bits h24 b pcS pcF pcT).size = segFail0Size ∧
      (segFail1 bits h24 b pcS pcF pcT).size = segFail1Size ∧
      (segComp bits h24 b pcS).size = segCompSize ∧
      (segLCAPrep bits h24).size = segLCAPrepSize ∧
      (segCheckD bits h24 b pcT).size = segCheckDSize ∧
      (segPrepV bits h24).size = segPrepVSize ∧
      (segPrepY bits h24).size = segPrepYSize ∧
      (segUVY bits h24 b pcS pcT).size = segUVYSize ∧
      (segSingle bits h24 b pcF pcT).size = segSingleSize ∧
      (segFalse bits).size = segFalseSize ∧
      (segTrue bits h24).size = segTrueSize ∧
      (segHalt bits).size = segHaltSize := by
  intro _ _ _ _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def v14SegList (owner : OwnerCodeFactory) : List (Array (Instr bits 16)) :=
  let P := computeLayoutPCs bits h24 owner.codeLen
  [ segT bits h24 P.offT P.offFalse P.offTrue,
    segFail0 bits h24 P.offFail0 P.offSingle P.offFalse P.offTrue,
    segFail1 bits h24 P.offFail1 P.offSingle P.offFalse P.offTrue,
    segComp bits h24 P.offComp P.offSingle,
    segLCAPrep bits h24,
    translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24),
    segCheckD bits h24 P.offCheckD P.offTrue,
    translateProgram P.offLAu P.offPrepV (laRawCode bits h24),
    segPrepV bits h24,
    translateProgram P.offLAv P.offPrepY (laRawCode bits h24),
    segPrepY bits h24,
    translateProgram P.offLAy P.offUVY (laRawCode bits h24),
    segUVY bits h24 P.offUVY P.offSingle P.offTrue,
    owner.code bits h24 P.offOwner P.offHalt,
    segSingle bits h24 P.offSingle P.offFalse P.offTrue,
    segFalse bits,
    segTrue bits h24,
    segHalt bits ]

def concatSegs {α : Type} : List (Array α) → Array α
  | [] => #[]
  | a :: rest => a ++ concatSegs rest

def sumSegSizes {α : Type} : List (Array α) → Nat
  | [] => 0
  | a :: rest => a.size + sumSegSizes rest

theorem concatSegs_size {α : Type} (xs : List (Array α)) :
    (concatSegs xs).size = sumSegSizes xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [concatSegs, sumSegSizes, Array.size_append, ih]

private theorem getElem?_concatSegs_cons_left {α : Type} (a : Array α) (rest : List (Array α))
    {k : Nat} (hk : k < a.size) :
    (concatSegs (a :: rest))[k]? = a[k]? :=
  Array.getElem?_append_left hk

private theorem getElem?_concatSegs_cons_right {α : Type} (a : Array α) (rest : List (Array α))
    (off m : Nat) (hoff : a.size = off) :
    (concatSegs (a :: rest))[off + m]? = (concatSegs rest)[m]? := by
  subst hoff
  simp only [concatSegs]
  rw [Array.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

def v14QueryArray (owner : OwnerCodeFactory) : Array (Instr bits 16) :=
  concatSegs (v14SegList bits h24 owner)

end Segments

/-- Uniform fixed `QueryCodeV14` bytecode generator parameterized by `owner : OwnerCodeFactory`. -/
def v14QueryCode (owner : OwnerCodeFactory) :
    ∀ (bits cap : Nat), cap ≤ 2 ^ bits → queryWorkCapV14 ≤ 2 ^ bits →
      2 < 2 ^ bits → Array (Instr bits 16) :=
  fun bits _ _ _ _ =>
    if h24 : 24 < 2 ^ bits then v14QueryArray bits h24 owner
    else #[.halt]

/-! ### 3. Segment Placement & Relocated Subprogram Lemmas -/

section Placement

variable {bits : Nat} (h24 : 24 < 2 ^ bits) (owner : OwnerCodeFactory)

private theorem segT_size (b pcF pcT : Nat) : (segT bits h24 b pcF pcT).size = segTSize := rfl
private theorem segFail0_size (b pcS pcF pcT : Nat) : (segFail0 bits h24 b pcS pcF pcT).size = segFail0Size := rfl
private theorem segFail1_size (b pcS pcF pcT : Nat) : (segFail1 bits h24 b pcS pcF pcT).size = segFail1Size := rfl
private theorem segComp_size (b pcS : Nat) : (segComp bits h24 b pcS).size = segCompSize := rfl
private theorem segLCAPrep_size : (segLCAPrep bits h24).size = segLCAPrepSize := rfl
private theorem segCheckD_size (b pcT : Nat) : (segCheckD bits h24 b pcT).size = segCheckDSize := rfl
private theorem segPrepV_size : (segPrepV bits h24).size = segPrepVSize := rfl
private theorem segPrepY_size : (segPrepY bits h24).size = segPrepYSize := rfl
private theorem segUVY_size (b pcS pcT : Nat) : (segUVY bits h24 b pcS pcT).size = segUVYSize := rfl
private theorem segSingle_size (b pcF pcT : Nat) : (segSingle bits h24 b pcF pcT).size = segSingleSize := rfl
private theorem segFalse_size : (segFalse bits).size = segFalseSize := rfl
private theorem segTrue_size : (segTrue bits h24).size = segTrueSize := rfl
private theorem segHalt_size : (segHalt bits).size = segHaltSize := rfl

theorem v14QueryArray_size :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner).size = P.offHalt + segHaltSize := by
  unfold v14QueryArray
  rw [concatSegs_size]
  dsimp [v14SegList, sumSegSizes, computeLayoutPCs, lcaSegSize, laSegSize]
  rw [segT_size, segFail0_size, segFail1_size, segComp_size, segLCAPrep_size,
    translateProgram_size, segCheckD_size, translateProgram_size, segPrepV_size,
    translateProgram_size, segPrepY_size, translateProgram_size, segUVY_size,
    owner.size_eq bits h24 _ _, segSingle_size, segFalse_size, segTrue_size, segHalt_size]
  omega

private theorem relocated_congr {inputCap₀ workCap₀ inputCap workCap : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {sub₁ sub₂ : Array (Instr bits 15)} (hEq : sub₁ = sub₂)
    {linked : Array (Instr bits 16)} {base retPC : Nat}
    (rel : @RelocatedWithInputOffset bits inputCap₀ workCap₀ inputCap workCap hi₀ hw₀ hi hw
      sub₂ linked base retPC) :
    @RelocatedWithInputOffset bits inputCap₀ workCap₀ inputCap workCap hi₀ hw₀ hi hw
      sub₁ linked base retPC := by
  subst hEq; exact rel

private theorem lcaRawCode_eq {bits inputCap₀ workCap₀ : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) :
    (PaperB.StaticLookup.RamEulerLCA.queryPhase (hi := hi₀) (hw := hw₀)
      (Nat.lt_trans (by decide : 1 < 24) h24)).code = lcaRawCode bits h24 :=
  rfl

private theorem laRawCode_eq {bits inputCap₀ workCap₀ : Nat}
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : workCap₀ ≤ 2 ^ bits}
    (h24 : 24 < 2 ^ bits) :
    (PaperB.StaticLookup.RamLevelQuery.queryPhase (hi := hi₀) (hw := hw₀)
      (Nat.lt_trans (by decide : 11 < 24) h24)).code = laRawCode bits h24 :=
  rfl

theorem relocated_lca (inputCap₀ inputCap workCap : Nat)
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : 2 ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (hWork : 2 ≤ workCap) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    let wide : 1 < 2 ^ bits := Nat.lt_trans (by decide : 1 < 24) h24
    @RelocatedWithInputOffset bits inputCap₀ 2 inputCap workCap hi₀ hw₀ hi hw
      (PaperB.StaticLookup.RamEulerLCA.queryPhase (hi := hi₀) (hw := hw₀) wide).code
      (v14QueryArray bits h24 owner) P.offLCA P.offCheckD := by
  intro P wide
  apply relocated_congr (lcaRawCode_eq h24)
  refine ⟨hWork, ?_, fun i op hop k hk => ?_⟩
  · change P.offCheckD < (v14QueryArray bits h24 owner).size
    rw [v14QueryArray_size h24 owner]
    dsimp [P, computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize]
    omega
  · have hT := getElem?_translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24) hop hk
    have hkProg : pcOffset (lcaRawCode bits h24) i + k <
        (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size :=
      (Array.getElem?_eq_some_iff.mp hT).1
    change (concatSegs (v14SegList bits h24 owner))[P.offLCA + pcOffset (lcaRawCode bits h24) i + k]? = _
    dsimp only [v14SegList]
    have hOff1 : P.offLCA + pcOffset (lcaRawCode bits h24) i + k =
        segTSize + (segFail0Size + (segFail1Size + (segCompSize + (segLCAPrepSize +
          (pcOffset (lcaRawCode bits h24) i + k))))) := by
      dsimp [P, computeLayoutPCs]; omega
    rw [hOff1,
      getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
      getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
      getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
      getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
      getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
      getElem?_concatSegs_cons_left _ _ hkProg]
    exact hT

theorem relocated_la (inputCap₀ inputCap workCap : Nat)
    {hi₀ : inputCap₀ ≤ 2 ^ bits} {hw₀ : 0 ≤ 2 ^ bits}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (which : Fin 3) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    let wide : 11 < 2 ^ bits := Nat.lt_trans (by decide : 11 < 24) h24
    let base := match which with | 0 => P.offLAu | 1 => P.offLAv | 2 => P.offLAy
    let retPC := match which with | 0 => P.offPrepV | 1 => P.offPrepY | 2 => P.offUVY
    @RelocatedWithInputOffset bits inputCap₀ 0 inputCap workCap hi₀ hw₀ hi hw
      (PaperB.StaticLookup.RamLevelQuery.queryPhase (hi := hi₀) (hw := hw₀) wide).code
      (v14QueryArray bits h24 owner) base retPC := by
  intro P wide base retPC
  apply relocated_congr (laRawCode_eq h24)
  refine ⟨Nat.zero_le _, ?_, fun i op hop k hk => ?_⟩
  · change retPC < (v14QueryArray bits h24 owner).size
    rw [v14QueryArray_size h24 owner]
    rcases (show which = 0 ∨ which = 1 ∨ which = 2 by
      rcases which with ⟨w, hwW⟩; rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl <;> simp) with
      rfl | rfl | rfl
    · dsimp [retPC, P, computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize]; omega
    · dsimp [retPC, P, computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize]; omega
    · dsimp [retPC, P, computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize]; omega
  · have hT := getElem?_translateProgram base retPC (laRawCode bits h24) hop hk
    have hkProg : pcOffset (laRawCode bits h24) i + k <
        (translateProgram base retPC (laRawCode bits h24)).size :=
      (Array.getElem?_eq_some_iff.mp hT).1
    have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
      translateProgram_size _ _ _
    have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
      translateProgram_size _ _ _
    have h9 : (translateProgram P.offLAv P.offPrepY (laRawCode bits h24)).size = laSegSize bits h24 :=
      translateProgram_size _ _ _
    change (concatSegs (v14SegList bits h24 owner))[base + pcOffset (laRawCode bits h24) i + k]? = _
    rcases (show which = 0 ∨ which = 1 ∨ which = 2 by
      rcases which with ⟨w, hwW⟩; rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl <;> simp) with
      rfl | rfl | rfl
    · dsimp only [v14SegList]
      have hOff : P.offLAu + pcOffset (laRawCode bits h24) i + k =
          segTSize + (segFail0Size + (segFail1Size + (segCompSize + (segLCAPrepSize +
            (lcaSegSize bits h24 + (segCheckDSize + (pcOffset (laRawCode bits h24) i + k))))))) := by
        dsimp [P, computeLayoutPCs]; omega
      rw [hOff,
        getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
        getElem?_concatSegs_cons_right _ _ _ _ h5,
        getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
        getElem?_concatSegs_cons_left _ _ hkProg]
      exact hT
    · dsimp only [v14SegList]
      have hOff : P.offLAv + pcOffset (laRawCode bits h24) i + k =
          segTSize + (segFail0Size + (segFail1Size + (segCompSize + (segLCAPrepSize +
            (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 + (segPrepVSize +
              (pcOffset (laRawCode bits h24) i + k))))))))) := by
        dsimp [P, computeLayoutPCs]; omega
      rw [hOff,
        getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
        getElem?_concatSegs_cons_right _ _ _ _ h5,
        getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
        getElem?_concatSegs_cons_right _ _ _ _ h7,
        getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
        getElem?_concatSegs_cons_left _ _ hkProg]
      exact hT
    · dsimp only [v14SegList]
      have hOff : P.offLAy + pcOffset (laRawCode bits h24) i + k =
          segTSize + (segFail0Size + (segFail1Size + (segCompSize + (segLCAPrepSize +
            (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 + (segPrepVSize +
              (laSegSize bits h24 + (segPrepYSize + (pcOffset (laRawCode bits h24) i + k))))))))))) := by
        dsimp [P, computeLayoutPCs]; omega
      rw [hOff,
        getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
        getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
        getElem?_concatSegs_cons_right _ _ _ _ h5,
        getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
        getElem?_concatSegs_cons_right _ _ _ _ h7,
        getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
        getElem?_concatSegs_cons_right _ _ _ _ h9,
        getElem?_concatSegs_cons_right _ _ _ _ (segPrepY_size h24),
        getElem?_concatSegs_cons_left _ _ hkProg]
      exact hT

end Placement

/-! ### 4. Segment Fetch & Execution Lemmas -/

section Execution

theorem run_mono {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {k fuel : Nat} {s : State L} {r : Result L}
    (hrun : run code input k s = some r) (hle : k ≤ fuel) :
    run code input fuel s = some r := by
  induction k generalizing fuel s r with
  | zero => simp [run] at hrun
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show k + 1 + m = (k + m) + 1 by omega]
    cases hst : step code input s with
    | none => simp [run, hst] at hrun
    | some tr =>
      cases tr with
      | halted t => simpa [run, hst] using hrun
      | next mid =>
        cases hrem : run code input k mid with
        | none => simp [run, hst, hrem] at hrun
        | some rMid =>
          have ih' := ih hrem (by omega : k ≤ k + m)
          simpa [run, hst, hrem, ih'] using hrun

theorem steps_halts_run {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {k : Nat} {s t : State L}
    (hst : Steps code input k s t)
    (hhalt : step code input t = some (.halted t)) :
    run code input (k + 1) s = some ⟨t, k + 1⟩ := by
  induction hst with
  | zero _ => simp [run, hhalt]
  | cons h1 _ ih =>
    change run code input (_ + 1) _ = _
    rw [run, h1]
    dsimp only
    rw [Nat.succ_eq_add_one, ih hhalt]

theorem steps_halts_mono {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {k fuel : Nat} {s t : State L}
    (hst : Steps code input k s t)
    (hhalt : step code input t = some (.halted t))
    (hle : k + 1 ≤ fuel) :
    run code input fuel s = some ⟨t, k + 1⟩ :=
  run_mono (steps_halts_run hst hhalt) hle

variable {bits : Nat} (h24 : 24 < 2 ^ bits) (owner : OwnerCodeFactory)

section SegmentFetch

private theorem offFalse_lt_size :
    (computeLayoutPCs bits h24 owner.codeLen).offFalse < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]; dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize]; omega

private theorem offT_add_lt {k : Nat} (hk : k ≤ segTSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offT + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize,
    segPrepYSize, segPrepVSize, segCheckDSize, segLCAPrepSize, segCompSize, segFail1Size, segFail0Size,
    segTSize] at hk ⊢; omega

private theorem offFail0_add_lt {k : Nat} (hk : k ≤ segFail0Size) :
    (computeLayoutPCs bits h24 owner.codeLen).offFail0 + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize,
    segPrepYSize, segPrepVSize, segCheckDSize, segLCAPrepSize, segCompSize, segFail1Size, segFail0Size] at hk ⊢
  omega

private theorem offFail1_add_lt {k : Nat} (hk : k ≤ segFail1Size) :
    (computeLayoutPCs bits h24 owner.codeLen).offFail1 + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize,
    segPrepYSize, segPrepVSize, segCheckDSize, segLCAPrepSize, segCompSize, segFail1Size] at hk ⊢
  omega

private theorem offComp_add_lt {k : Nat} (hk : k ≤ segCompSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offComp + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize,
    segPrepYSize, segPrepVSize, segCheckDSize, segLCAPrepSize, segCompSize] at hk ⊢
  omega

private theorem offLCAPrep_add_lt {k : Nat} (hk : k ≤ segLCAPrepSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offLCAPrep + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize,
    segPrepYSize, segPrepVSize, segCheckDSize, segLCAPrepSize] at hk ⊢
  omega

private theorem offCheckD_add_lt {k : Nat} (hk : k ≤ segCheckDSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offCheckD + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize,
    segPrepYSize, segPrepVSize, segCheckDSize] at hk ⊢
  omega

private theorem offPrepV_add_lt {k : Nat} (hk : k ≤ segPrepVSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offPrepV + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize,
    segPrepYSize, segPrepVSize] at hk ⊢
  omega

private theorem offPrepY_add_lt {k : Nat} (hk : k ≤ segPrepYSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offPrepY + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize,
    segPrepYSize] at hk ⊢
  omega

private theorem offUVY_add_lt {k : Nat} (hk : k ≤ segUVYSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offUVY + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize, segUVYSize] at hk ⊢
  omega

private theorem offSingle_add_lt {k : Nat} (hk : k < segSingleSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offSingle + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize] at hk ⊢
  omega

private theorem offFalse_add_lt {k : Nat} (hk : k < segFalseSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offFalse + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize] at hk ⊢
  omega

private theorem offTrue_add_lt {k : Nat} (hk : k < segTrueSize) :
    (computeLayoutPCs bits h24 owner.codeLen).offTrue + k < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize] at hk ⊢
  omega

private theorem offTrue_lt_size :
    (computeLayoutPCs bits h24 owner.codeLen).offTrue < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]; dsimp [computeLayoutPCs, segHaltSize, segTrueSize]; omega

private theorem offHalt_lt_size :
    (computeLayoutPCs bits h24 owner.codeLen).offHalt < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]; dsimp [computeLayoutPCs, segHaltSize]; omega

private theorem offSingle_lt_size :
    (computeLayoutPCs bits h24 owner.codeLen).offSingle < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize]; omega

private theorem offOwner_lt_size :
    (computeLayoutPCs bits h24 owner.codeLen).offOwner < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize]; omega

private theorem offCheckD_lt_size :
    (computeLayoutPCs bits h24 owner.codeLen).offCheckD < (v14QueryArray bits h24 owner).size := by
  rw [v14QueryArray_size h24 owner]
  dsimp [computeLayoutPCs, segHaltSize, segTrueSize, segFalseSize, segSingleSize]; omega

private theorem getElem?_v14_segT {k : Nat} (hk : k < segTSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offT + k]? =
      (segT bits h24 P.offT P.offFalse P.offTrue)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[0 + k]? = _
  dsimp only [v14SegList]
  rw [Nat.zero_add, getElem?_concatSegs_cons_left _ _ (by rw [segT_size]; exact hk)]

private theorem getElem?_v14_segFail0 {k : Nat} (hk : k < segFail0Size) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offFail0 + k]? =
      (segFail0 bits h24 P.offFail0 P.offSingle P.offFalse P.offTrue)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offFail0 + k]? = _
  dsimp only [v14SegList]
  have hOff : P.offFail0 + k = segTSize + k := by dsimp [P, computeLayoutPCs]; omega
  rw [hOff, getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_left _ _ (by rw [segFail0_size]; exact hk)]

private theorem getElem?_v14_segFail1 {k : Nat} (hk : k < segFail1Size) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offFail1 + k]? =
      (segFail1 bits h24 P.offFail1 P.offSingle P.offFalse P.offTrue)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offFail1 + k]? = _
  dsimp only [v14SegList]
  have hOff : P.offFail1 + k = segTSize + (segFail0Size + k) := by dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_left _ _ (by rw [segFail1_size]; exact hk)]

private theorem getElem?_v14_segComp {k : Nat} (hk : k < segCompSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offComp + k]? =
      (segComp bits h24 P.offComp P.offSingle)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offComp + k]? = _
  dsimp only [v14SegList]
  have hOff : P.offComp + k = segTSize + (segFail0Size + (segFail1Size + k)) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_left _ _ (by rw [segComp_size]; exact hk)]

private theorem getElem?_v14_segLCAPrep {k : Nat} (hk : k < segLCAPrepSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offLCAPrep + k]? =
      (segLCAPrep bits h24)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offLCAPrep + k]? = _
  dsimp only [v14SegList]
  have hOff : P.offLCAPrep + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize + k))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_left _ _ (by rw [segLCAPrep_size]; exact hk)]

private theorem getElem?_v14_segCheckD {k : Nat} (hk : k < segCheckDSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offCheckD + k]? =
      (segCheckD bits h24 P.offCheckD P.offTrue)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offCheckD + k]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have hOff : P.offCheckD + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + k))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_left _ _ (by rw [segCheckD_size]; exact hk)]

private theorem getElem?_v14_segPrepV {k : Nat} (hk : k < segPrepVSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offPrepV + k]? =
      (segPrepV bits h24)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offPrepV + k]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have hOff : P.offPrepV + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 + k))))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h7,
    getElem?_concatSegs_cons_left _ _ (by rw [segPrepV_size]; exact hk)]

private theorem getElem?_v14_segPrepY {k : Nat} (hk : k < segPrepYSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offPrepY + k]? =
      (segPrepY bits h24)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offPrepY + k]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h9 : (translateProgram P.offLAv P.offPrepY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have hOff : P.offPrepY + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 +
        (segPrepVSize + (laSegSize bits h24 + k))))))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h7,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h9,
    getElem?_concatSegs_cons_left _ _ (by rw [segPrepY_size]; exact hk)]

private theorem getElem?_v14_segUVY {k : Nat} (hk : k < segUVYSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offUVY + k]? =
      (segUVY bits h24 P.offUVY P.offSingle P.offTrue)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offUVY + k]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h9 : (translateProgram P.offLAv P.offPrepY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h11 : (translateProgram P.offLAy P.offUVY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have hOff : P.offUVY + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 +
        (segPrepVSize + (laSegSize bits h24 + (segPrepYSize + (laSegSize bits h24 + k))))))))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h7,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h9,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepY_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h11,
    getElem?_concatSegs_cons_left _ _ (by rw [segUVY_size]; exact hk)]

theorem getElem?_v14_owner {k : Nat} (hk : k < owner.codeLen) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offOwner + k]? =
      (owner.code bits h24 P.offOwner P.offHalt)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offOwner + k]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h9 : (translateProgram P.offLAv P.offPrepY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h11 : (translateProgram P.offLAy P.offUVY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have hOff : P.offOwner + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 +
        (segPrepVSize + (laSegSize bits h24 + (segPrepYSize + (laSegSize bits h24 +
          (segUVYSize + k)))))))))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h7,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h9,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepY_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h11,
    getElem?_concatSegs_cons_right _ _ _ _ (segUVY_size h24 _ _ _),
    getElem?_concatSegs_cons_left _ _ (by rw [owner.size_eq]; exact hk)]

private theorem getElem?_v14_segSingle {k : Nat} (hk : k < segSingleSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offSingle + k]? =
      (segSingle bits h24 P.offSingle P.offFalse P.offTrue)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offSingle + k]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h9 : (translateProgram P.offLAv P.offPrepY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h11 : (translateProgram P.offLAy P.offUVY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h13 : (owner.code bits h24 P.offOwner P.offHalt).size = owner.codeLen := owner.size_eq _ _ _ _
  have hOff : P.offSingle + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 +
        (segPrepVSize + (laSegSize bits h24 + (segPrepYSize + (laSegSize bits h24 +
          (segUVYSize + (owner.codeLen + k))))))))))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h7,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h9,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepY_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h11,
    getElem?_concatSegs_cons_right _ _ _ _ (segUVY_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h13,
    getElem?_concatSegs_cons_left _ _ (by rw [segSingle_size]; exact hk)]

private theorem getElem?_v14_segFalse {k : Nat} (hk : k < segFalseSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offFalse + k]? = (segFalse bits)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offFalse + k]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h9 : (translateProgram P.offLAv P.offPrepY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h11 : (translateProgram P.offLAy P.offUVY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h13 : (owner.code bits h24 P.offOwner P.offHalt).size = owner.codeLen := owner.size_eq _ _ _ _
  have hOff : P.offFalse + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 +
        (segPrepVSize + (laSegSize bits h24 + (segPrepYSize + (laSegSize bits h24 +
          (segUVYSize + (owner.codeLen + (segSingleSize + k)))))))))))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h7,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h9,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepY_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h11,
    getElem?_concatSegs_cons_right _ _ _ _ (segUVY_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h13,
    getElem?_concatSegs_cons_right _ _ _ _ (segSingle_size h24 _ _ _),
    getElem?_concatSegs_cons_left _ _ (by rw [segFalse_size]; exact hk)]

private theorem getElem?_v14_segTrue {k : Nat} (hk : k < segTrueSize) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offTrue + k]? = (segTrue bits h24)[k]? := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offTrue + k]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h9 : (translateProgram P.offLAv P.offPrepY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h11 : (translateProgram P.offLAy P.offUVY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h13 : (owner.code bits h24 P.offOwner P.offHalt).size = owner.codeLen := owner.size_eq _ _ _ _
  have hOff : P.offTrue + k = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 +
        (segPrepVSize + (laSegSize bits h24 + (segPrepYSize + (laSegSize bits h24 +
          (segUVYSize + (owner.codeLen + (segSingleSize + (segFalseSize + k))))))))))))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h7,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h9,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepY_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h11,
    getElem?_concatSegs_cons_right _ _ _ _ (segUVY_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h13,
    getElem?_concatSegs_cons_right _ _ _ _ (segSingle_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFalse_size (bits := bits)),
    getElem?_concatSegs_cons_left _ _ (by rw [segTrue_size]; exact hk)]

private theorem getElem?_v14_segHalt :
    let P := computeLayoutPCs bits h24 owner.codeLen
    (v14QueryArray bits h24 owner)[P.offHalt]? = some .halt := by
  intro P
  change (concatSegs (v14SegList bits h24 owner))[P.offHalt + 0]? = _
  dsimp only [v14SegList]
  have h5 : (translateProgram P.offLCA P.offCheckD (lcaRawCode bits h24)).size = lcaSegSize bits h24 :=
    translateProgram_size _ _ _
  have h7 : (translateProgram P.offLAu P.offPrepV (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h9 : (translateProgram P.offLAv P.offPrepY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h11 : (translateProgram P.offLAy P.offUVY (laRawCode bits h24)).size = laSegSize bits h24 :=
    translateProgram_size _ _ _
  have h13 : (owner.code bits h24 P.offOwner P.offHalt).size = owner.codeLen := owner.size_eq _ _ _ _
  have hOff : P.offHalt + 0 = segTSize + (segFail0Size + (segFail1Size + (segCompSize +
      (segLCAPrepSize + (lcaSegSize bits h24 + (segCheckDSize + (laSegSize bits h24 +
        (segPrepVSize + (laSegSize bits h24 + (segPrepYSize + (laSegSize bits h24 +
          (segUVYSize + (owner.codeLen + (segSingleSize + (segFalseSize + (segTrueSize + 0)))))))))))))))) := by
    dsimp [P, computeLayoutPCs]; omega
  rw [hOff,
    getElem?_concatSegs_cons_right _ _ _ _ (segT_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail0_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFail1_size h24 _ _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segComp_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segLCAPrep_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h5,
    getElem?_concatSegs_cons_right _ _ _ _ (segCheckD_size h24 _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h7,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepV_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h9,
    getElem?_concatSegs_cons_right _ _ _ _ (segPrepY_size h24),
    getElem?_concatSegs_cons_right _ _ _ _ h11,
    getElem?_concatSegs_cons_right _ _ _ _ (segUVY_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ h13,
    getElem?_concatSegs_cons_right _ _ _ _ (segSingle_size h24 _ _ _),
    getElem?_concatSegs_cons_right _ _ _ _ (segFalse_size (bits := bits)),
    getElem?_concatSegs_cons_right _ _ _ _ (segTrue_size h24),
    getElem?_concatSegs_cons_left _ _ (by rw [segHalt_size]; decide)]
  rfl

end SegmentFetch

section StepHelpers

private theorem data_writeReg {bits : Nat} {L : Layout bits} (s : State L)
    (d : Fin L.registerCount) (w : Word bits) :
    (writeReg s d w).data = s.data := rfl

private theorem data_write_setPC16 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s : State (layout16 bits inputCap workCap hi hw)) (d : Fin 16) (w : Word bits) (p : Nat) :
    ({ writeReg s d w with pc := p } : State (layout16 bits inputCap workCap hi hw)).data = s.data := rfl

private theorem data_setPC16 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s : State (layout16 bits inputCap workCap hi hw)) (p : Nat) :
    ({ s with pc := p } : State (layout16 bits inputCap workCap hi hw)).data = s.data := rfl

private theorem sub_val_exact {bits : Nat} (x y : Word bits) (h : y.val ≤ x.val) :
    (sub x y).val = x.val - y.val := by
  rw [sub_val x y]
  have hx : x.val < 2 ^ bits := x.isLt
  rw [show 2 ^ bits + x.val - y.val = 2 ^ bits + (x.val - y.val) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem reg_setPC_write_self {bits : Nat} {L : Layout bits}
    (s : State L) (d : Fin L.registerCount) (w : Word bits) (p : Nat) :
    readReg { writeReg s d w with pc := p } d = w :=
  read_writeReg_self s d w

private theorem reg_setPC_write_ne {bits : Nat} {L : Layout bits}
    (s : State L) {d j : Fin L.registerCount} (w : Word bits) (p : Nat) (hne : j ≠ d) :
    readReg { writeReg s d w with pc := p } j = readReg s j :=
  read_writeReg_ne s w hne

private theorem reg_setPC_write_ne16 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s : State (layout16 bits inputCap workCap hi hw)) {d j : Fin 16}
    (w : Word bits) (p : Nat) (hne : j ≠ d) :
    readReg { writeReg s d w with pc := p } j = readReg s j :=
  read_writeReg_ne s w hne

private theorem getElem?_set_self {α : Type} (xs : Array α) (i : Nat) (v : α)
    (hi : i < xs.size) :
    (xs.set i v hi)[i]? = some v := by
  rw [getElem?_set_if]; simp only [↓reduceIte]

private theorem getElem?_set_ne {α : Type} {xs : Array α} {i j : Nat} {v : α}
    {hi : i < xs.size} (hne : j ≠ i) :
    (xs.set i v hi)[j]? = xs[j]? := by
  rw [getElem?_set_if]; simp only [hne.symm, ↓reduceIte]

private theorem stepReg_eq16 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s₁ s₂ : State (layout16 bits inputCap workCap hi hw)) (d j : Fin 16) (w : Word bits)
    (hregs : s₂.regs = (writeReg s₁ d w).regs) (hne : j ≠ d) :
    readReg s₂ j = readReg s₁ j := by
  have h : ∀ hr hd, readReg (L := layout16 bits inputCap workCap hi hw)
      ⟨s₂.regs, s₂.data, s₂.pc, hr, hd⟩ j = readReg (writeReg s₁ d w) j := by
    intro hr hd; simp only [readReg, hregs]
  exact (h s₂.regs_size s₂.data_size).trans (read_writeReg_ne s₁ w hne)

private theorem stepReg_same16 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s₁ s₂ : State (layout16 bits inputCap workCap hi hw)) (j : Fin 16)
    (hregs : s₂.regs = s₁.regs) :
    readReg s₂ j = readReg s₁ j := by
  have h : ∀ hr hd, readReg (L := layout16 bits inputCap workCap hi hw)
      ⟨s₂.regs, s₂.data, s₂.pc, hr, hd⟩ j = readReg s₁ j := by
    intro hr hd; simp only [readReg, hregs]
  exact h s₂.regs_size s₂.data_size

private theorem stepReg_eq16_pair {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {s₀ s₁ s₂ : State (layout16 bits inputCap workCap hi hw)}
    {d₁ d₂ j : Fin 16} {w₁ w₂ : Word bits}
    (h1 : s₁.regs = (writeReg s₀ d₁ w₁).regs)
    (h2 : s₂.regs = (writeReg s₁ d₂ w₂).regs)
    (hne1 : j ≠ d₁) (hne2 : j ≠ d₂) :
    readReg s₂ j = readReg s₀ j :=
  (stepReg_eq16 s₁ s₂ d₂ j w₂ h2 hne2).trans (stepReg_eq16 s₀ s₁ d₁ j w₁ h1 hne1)

private theorem stepReg_self16 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    (s₁ s₂ : State (layout16 bits inputCap workCap hi hw)) (d : Fin 16) (w : Word bits)
    (hregs : s₂.regs = (writeReg s₁ d w).regs) :
    readReg s₂ d = w := by
  have h : ∀ hr hd, readReg (L := layout16 bits inputCap workCap hi hw)
      ⟨s₂.regs, s₂.data, s₂.pc, hr, hd⟩ d = readReg (writeReg s₁ d w) d := by
    intro hr hd; simp only [readReg, hregs]
  exact (h s₂.regs_size s₂.data_size).trans (read_writeReg_self s₁ d w)

private theorem step_imm_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst : Fin 16} {w : Word bits}
    (hf : code[s.pc]? = some (.imm dst w)) (hfit : s.pc + 1 < code.size) :
    step code input s = some (.next { writeReg s dst w with pc := s.pc + 1 }) := by
  simp [step, hf, advance, hfit]

private theorem step_mov_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst src : Fin 16}
    (hf : code[s.pc]? = some (.mov dst src)) (hfit : s.pc + 1 < code.size) :
    step code input s = some (.next { writeReg s dst (readReg s src) with pc := s.pc + 1 }) := by
  simp [step, hf, advance, hfit]

private theorem step_add_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst x y : Fin 16}
    (hf : code[s.pc]? = some (.add dst x y)) (hfit : s.pc + 1 < code.size) :
    step code input s =
      some (.next { writeReg s dst (add (readReg s x) (readReg s y)) with pc := s.pc + 1 }) := by
  simp [step, hf, advance, hfit]

private theorem step_sub_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst x y : Fin 16}
    (hf : code[s.pc]? = some (.sub dst x y)) (hfit : s.pc + 1 < code.size) :
    step code input s =
      some (.next { writeReg s dst (sub (readReg s x) (readReg s y)) with pc := s.pc + 1 }) := by
  simp [step, hf, advance, hfit]

private theorem step_loadInput_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst addr : Fin 16} {w : Word bits}
    (hf : code[s.pc]? = some (.loadInput dst addr))
    (hread : input.words[(readReg s addr).val]? = some w)
    (hfit : s.pc + 1 < code.size) :
    step code input s = some (.next { writeReg s dst w with pc := s.pc + 1 }) := by
  simp [step, hf, hread, advance, hfit]

private theorem step_loadData_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {dst addr : Fin 16} {w : Word bits}
    (hf : code[s.pc]? = some (.loadData dst addr))
    (hread : s.data[(readReg s addr).val]? = some w)
    (hfit : s.pc + 1 < code.size) :
    step code input s = some (.next { writeReg s dst w with pc := s.pc + 1 }) := by
  simp [step, hf, hread, advance, hfit]

private theorem step_storeData_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {addr src : Fin 16}
    (hf : code[s.pc]? = some (.storeData addr src))
    (hidx : (readReg s addr).val < s.data.size)
    (hfit : s.pc + 1 < code.size) :
    step code input s = some (.next
      { s with
        pc := s.pc + 1
        data := s.data.set (readReg s addr).val (readReg s src) hidx
        data_size := by simp only [Array.size_set, s.data_size] }) := by
  simp [step, hf, dite_eq_left hidx, advance, hfit]

private theorem step_branchLt_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {x y : Fin 16} {ltPC gePC : Nat}
    (hf : code[s.pc]? = some (.branchLt x y ltPC gePC))
    (hfit : (if ltb (readReg s x) (readReg s y) then ltPC else gePC) < code.size) :
    step code input s = some (.next
      { s with pc := if ltb (readReg s x) (readReg s y) then ltPC else gePC }) := by
  simp [step, hf, advance, hfit]

private theorem step_goto_next {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {code : Program (layout16 bits inputCap workCap hi hw)}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    {tgt : Nat}
    (hf : code[s.pc]? = some (.goto tgt)) (hfit : tgt < code.size) :
    step code input s = some (.next { s with pc := tgt }) := by
  simp [step, hf, advance, hfit]

end StepHelpers

section SegmentRunners

private theorem run_segFalse {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offFalse) :
    ∃ t, Steps (v14QueryArray bits h24 owner) input 1 s t ∧
      step (v14QueryArray bits h24 owner) input t = some (.halted t) ∧
      (readReg t r0).val = 0 := by
  have hf0 : (v14QueryArray bits h24 owner)[(computeLayoutPCs bits h24 owner.codeLen).offFalse + 0]? =
      some (.imm r0 (zeroW bits)) :=
    getElem?_v14_segFalse h24 owner (by decide : 0 < segFalseSize)
  have hf1 : (v14QueryArray bits h24 owner)[(computeLayoutPCs bits h24 owner.codeLen).offFalse + 1]? =
      some .halt :=
    getElem?_v14_segFalse h24 owner (by decide : 1 < segFalseSize)
  have h0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offFalse_add_lt h24 owner (by decide))
  let s1 := { writeReg s r0 (zeroW bits) with pc := s.pc + 1 }
  have hpc1 : s1.pc = (computeLayoutPCs bits h24 owner.codeLen).offFalse + 1 := by simp [s1, hpc]
  have hhalt : step (v14QueryArray bits h24 owner) input s1 = some (.halted s1) := by
    simp [step, hpc1, hf1]
  refine ⟨s1, Steps.cons h0 (.zero _), hhalt, ?_⟩
  simp [s1, readReg_setPC, read_writeReg_self, zeroW]

private theorem run_segTrue {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offTrue) :
    ∃ t, Steps (v14QueryArray bits h24 owner) input 1 s t ∧
      step (v14QueryArray bits h24 owner) input t = some (.halted t) ∧
      (readReg t r0).val = 1 := by
  have hf0 : (v14QueryArray bits h24 owner)[(computeLayoutPCs bits h24 owner.codeLen).offTrue + 0]? =
      some (.imm r0 (oneW h24)) :=
    getElem?_v14_segTrue h24 owner (by decide : 0 < segTrueSize)
  have hf1 : (v14QueryArray bits h24 owner)[(computeLayoutPCs bits h24 owner.codeLen).offTrue + 1]? =
      some .halt :=
    getElem?_v14_segTrue h24 owner (by decide : 1 < segTrueSize)
  have h0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offTrue_add_lt h24 owner (by decide))
  let s1 := { writeReg s r0 (oneW h24) with pc := s.pc + 1 }
  have hpc1 : s1.pc = (computeLayoutPCs bits h24 owner.codeLen).offTrue + 1 := by simp [s1, hpc]
  have hhalt : step (v14QueryArray bits h24 owner) input s1 = some (.halted s1) := by
    simp [step, hpc1, hf1]
  refine ⟨s1, Steps.cons h0 (.zero _), hhalt, ?_⟩
  simp [s1, readReg_setPC, read_writeReg_self, oneW, wImm]

private theorem step_segHalt {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offHalt) :
    step (v14QueryArray bits h24 owner) input s = some (.halted s) := by
  have hf : (v14QueryArray bits h24 owner)[s.pc]? = some .halt := by
    rw [hpc]; exact getElem?_v14_segHalt h24 owner
  simp [step, hf]

private theorem run_segSingle {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle)
    (_hdataSz : s.data.size = 64)
    {xW tW entryBaseW stopBaseW exW sxW etW : Word bits}
    (hx : s.data[scX]? = some xW) (ht : s.data[scT]? = some tW)
    (hE : input.words[hdrEntryBase]? = some entryBaseW)
    (hS : input.words[hdrStopBase]? = some stopBaseW)
    (hEx : input.words[entryBaseW.val + xW.val]? = some exW)
    (hSx : input.words[stopBaseW.val + xW.val]? = some sxW)
    (hEt : input.words[entryBaseW.val + tW.val]? = some etW) :
    ∃ t k, k ≤ 18 ∧
      Steps (v14QueryArray bits h24 owner) input k s t ∧
      t.pc = (if exW.val ≤ etW.val ∧ etW.val < sxW.val then
        (computeLayoutPCs bits h24 owner.codeLen).offFalse else
        (computeLayoutPCs bits h24 owner.codeLen).offTrue) ∧
      t.data = s.data := by
  have hf0 := (getElem?_v14_segSingle h24 owner (by decide : 0 < segSingleSize)).trans rfl
  have hf1 := (getElem?_v14_segSingle h24 owner (by decide : 1 < segSingleSize)).trans rfl
  have hf2 := (getElem?_v14_segSingle h24 owner (by decide : 2 < segSingleSize)).trans rfl
  have hf3 := (getElem?_v14_segSingle h24 owner (by decide : 3 < segSingleSize)).trans rfl
  have hf4 := (getElem?_v14_segSingle h24 owner (by decide : 4 < segSingleSize)).trans rfl
  have hf5 := (getElem?_v14_segSingle h24 owner (by decide : 5 < segSingleSize)).trans rfl
  have hf6 := (getElem?_v14_segSingle h24 owner (by decide : 6 < segSingleSize)).trans rfl
  have hf7 := (getElem?_v14_segSingle h24 owner (by decide : 7 < segSingleSize)).trans rfl
  have hf8 := (getElem?_v14_segSingle h24 owner (by decide : 8 < segSingleSize)).trans rfl
  have hf9 := (getElem?_v14_segSingle h24 owner (by decide : 9 < segSingleSize)).trans rfl
  have hf10 := (getElem?_v14_segSingle h24 owner (by decide : 10 < segSingleSize)).trans rfl
  have hf11 := (getElem?_v14_segSingle h24 owner (by decide : 11 < segSingleSize)).trans rfl
  have hf12 := (getElem?_v14_segSingle h24 owner (by decide : 12 < segSingleSize)).trans rfl
  have hf13 := (getElem?_v14_segSingle h24 owner (by decide : 13 < segSingleSize)).trans rfl
  have hf14 := (getElem?_v14_segSingle h24 owner (by decide : 14 < segSingleSize)).trans rfl
  have hf15 := (getElem?_v14_segSingle h24 owner (by decide : 15 < segSingleSize)).trans rfl
  have hf16 := (getElem?_v14_segSingle h24 owner (by decide : 16 < segSingleSize)).trans rfl
  have hf17 := (getElem?_v14_segSingle h24 owner (by decide : 17 < segSingleSize)).trans rfl
  have hExLt : entryBaseW.val + xW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hEx).1 (input.size_eq ▸ hi)
  have hSxLt : stopBaseW.val + xW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hSx).1 (input.size_eq ▸ hi)
  have hEtLt : entryBaseW.val + tW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hEt).1 (input.size_eq ▸ hi)
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offSingle_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 scX) with pc := s.pc + 1 }
  have hpc1 : s1.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 1 := by simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = scX := by
    change (readReg { writeReg s r5 (wImm h24 scX) with pc := s.pc + 1 } r5).val = scX
    rw [reg_setPC_write_self]; rfl
  have st1 := step_loadData_next (input := input) (by rw [hpc1]; exact hf1)
    (by rw [show s1.data = s.data from rfl, hr5_1]; exact hx)
    (by rw [hpc1]; exact offSingle_add_lt h24 owner (by decide))
  let s2 := { writeReg s1 r7 xW with pc := s1.pc + 1 }
  have hpc2 : s2.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 2 := by simp [s2, hpc1]
  have st2 := step_imm_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offSingle_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r5 (wImm h24 scT) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 3 := by simp [s3, hpc2]
  have hr5_3 : (readReg s3 r5).val = scT := by
    change (readReg { writeReg s2 r5 (wImm h24 scT) with pc := s2.pc + 1 } r5).val = scT
    rw [reg_setPC_write_self]; rfl
  have st3 := step_loadData_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [show s3.data = s.data from rfl, hr5_3]; exact ht)
    (by rw [hpc3]; exact offSingle_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r8 tW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 4 := by simp [s4, hpc3]
  have hr7_4 : readReg s4 r7 = xW := by
    dsimp [s4, s3, s2]
    rw [reg_setPC_write_ne16 _ _ _ (by decide), reg_setPC_write_ne16 _ _ _ (by decide), reg_setPC_write_self]
  have hr8_4 : readReg s4 r8 = tW := reg_setPC_write_self s3 r8 tW _
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offSingle_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r5 (wImm h24 hdrEntryBase) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 5 := by simp [s5, hpc4]
  have hr5_5 : (readReg s5 r5).val = hdrEntryBase := by
    change (readReg { writeReg s4 r5 (wImm h24 hdrEntryBase) with pc := s4.pc + 1 } r5).val = hdrEntryBase
    rw [reg_setPC_write_self]; rfl
  have st5 := step_loadInput_next (input := input) (by rw [hpc5]; exact hf5)
    (by rw [hr5_5]; exact hE)
    (by rw [hpc5]; exact offSingle_add_lt h24 owner (by decide))
  let s6 := { writeReg s5 r9 entryBaseW with pc := s5.pc + 1 }
  have hpc6 : s6.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 6 := by simp [s6, hpc5]
  have hr7_6 : readReg s6 r7 = xW := by
    dsimp [s6, s5]
    rw [reg_setPC_write_ne16 _ _ _ (by decide), reg_setPC_write_ne16 _ _ _ (by decide)]
    exact hr7_4
  have hadd6 : (add (readReg s6 r9) (readReg s6 r7)).val = entryBaseW.val + xW.val := by
    have hr9 : readReg s6 r9 = entryBaseW := reg_setPC_write_self s5 r9 entryBaseW _
    rw [hr9, hr7_6, add_no_wrap _ _ hExLt]
  have st6 := step_add_next (input := input) (by rw [hpc6]; exact hf6)
    (by rw [hpc6]; exact offSingle_add_lt h24 owner (by decide))
  let s7 := { writeReg s6 r9 (add (readReg s6 r9) (readReg s6 r7)) with pc := s6.pc + 1 }
  have hpc7 : s7.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 7 := by simp [s7, hpc6]
  have hr9_7 : (readReg s7 r9).val = entryBaseW.val + xW.val := by
    change (readReg { writeReg s6 r9 _ with pc := s6.pc + 1 } r9).val = entryBaseW.val + xW.val
    rw [reg_setPC_write_self]; exact hadd6
  have st7 := step_loadInput_next (input := input) (by rw [hpc7]; exact hf7)
    (by rw [hr9_7]; exact hEx)
    (by rw [hpc7]; exact offSingle_add_lt h24 owner (by decide))
  let s8 := { writeReg s7 r9 exW with pc := s7.pc + 1 }
  have hpc8 : s8.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 8 := by simp [s8, hpc7]
  have st8 := step_imm_next (input := input) (by rw [hpc8]; exact hf8)
    (by rw [hpc8]; exact offSingle_add_lt h24 owner (by decide))
  let s9 := { writeReg s8 r5 (wImm h24 hdrStopBase) with pc := s8.pc + 1 }
  have hpc9 : s9.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 9 := by simp [s9, hpc8]
  have hr5_9 : (readReg s9 r5).val = hdrStopBase := by
    change (readReg { writeReg s8 r5 (wImm h24 hdrStopBase) with pc := s8.pc + 1 } r5).val = hdrStopBase
    rw [reg_setPC_write_self]; rfl
  have st9 := step_loadInput_next (input := input) (by rw [hpc9]; exact hf9)
    (by rw [hr5_9]; exact hS)
    (by rw [hpc9]; exact offSingle_add_lt h24 owner (by decide))
  let s10 := { writeReg s9 r10 stopBaseW with pc := s9.pc + 1 }
  have hpc10 : s10.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 10 := by simp [s10, hpc9]
  have hr7_10 : readReg s10 r7 = xW := by
    dsimp [s10, s9, s8, s7]
    iterate 4 (rw [reg_setPC_write_ne16]; rotate_left; decide)
    exact hr7_6
  have hadd10 : (add (readReg s10 r10) (readReg s10 r7)).val = stopBaseW.val + xW.val := by
    have hr10 : readReg s10 r10 = stopBaseW := reg_setPC_write_self s9 r10 stopBaseW _
    rw [hr10, hr7_10, add_no_wrap _ _ hSxLt]
  have st10 := step_add_next (input := input) (by rw [hpc10]; exact hf10)
    (by rw [hpc10]; exact offSingle_add_lt h24 owner (by decide))
  let s11 := { writeReg s10 r10 (add (readReg s10 r10) (readReg s10 r7)) with pc := s10.pc + 1 }
  have hpc11 : s11.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 11 := by simp [s11, hpc10]
  have hr10_11 : (readReg s11 r10).val = stopBaseW.val + xW.val := by
    change (readReg { writeReg s10 r10 _ with pc := s10.pc + 1 } r10).val = stopBaseW.val + xW.val
    rw [reg_setPC_write_self]; exact hadd10
  have st11 := step_loadInput_next (input := input) (by rw [hpc11]; exact hf11)
    (by rw [hr10_11]; exact hSx)
    (by rw [hpc11]; exact offSingle_add_lt h24 owner (by decide))
  let s12 := { writeReg s11 r10 sxW with pc := s11.pc + 1 }
  have hpc12 : s12.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 12 := by simp [s12, hpc11]
  have st12 := step_imm_next (input := input) (by rw [hpc12]; exact hf12)
    (by rw [hpc12]; exact offSingle_add_lt h24 owner (by decide))
  let s13 := { writeReg s12 r5 (wImm h24 hdrEntryBase) with pc := s12.pc + 1 }
  have hpc13 : s13.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 13 := by simp [s13, hpc12]
  have hr5_13 : (readReg s13 r5).val = hdrEntryBase := by
    change (readReg { writeReg s12 r5 (wImm h24 hdrEntryBase) with pc := s12.pc + 1 } r5).val = hdrEntryBase
    rw [reg_setPC_write_self]; rfl
  have st13 := step_loadInput_next (input := input) (by rw [hpc13]; exact hf13)
    (by rw [hr5_13]; exact hE)
    (by rw [hpc13]; exact offSingle_add_lt h24 owner (by decide))
  let s14 := { writeReg s13 r11 entryBaseW with pc := s13.pc + 1 }
  have hpc14 : s14.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 14 := by simp [s14, hpc13]
  have hr8_14 : readReg s14 r8 = tW := by
    dsimp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5]
    iterate 10 (rw [reg_setPC_write_ne16]; rotate_left; decide)
    exact hr8_4
  have hadd14 : (add (readReg s14 r11) (readReg s14 r8)).val = entryBaseW.val + tW.val := by
    have hr11 : readReg s14 r11 = entryBaseW := reg_setPC_write_self s13 r11 entryBaseW _
    rw [hr11, hr8_14, add_no_wrap _ _ hEtLt]
  have st14 := step_add_next (input := input) (by rw [hpc14]; exact hf14)
    (by rw [hpc14]; exact offSingle_add_lt h24 owner (by decide))
  let s15 := { writeReg s14 r11 (add (readReg s14 r11) (readReg s14 r8)) with pc := s14.pc + 1 }
  have hpc15 : s15.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 15 := by simp [s15, hpc14]
  have hr11_15 : (readReg s15 r11).val = entryBaseW.val + tW.val := by
    change (readReg { writeReg s14 r11 _ with pc := s14.pc + 1 } r11).val = entryBaseW.val + tW.val
    rw [reg_setPC_write_self]; exact hadd14
  have st15 := step_loadInput_next (input := input) (by rw [hpc15]; exact hf15)
    (by rw [hr11_15]; exact hEt)
    (by rw [hpc15]; exact offSingle_add_lt h24 owner (by decide))
  let s16 := { writeReg s15 r11 etW with pc := s15.pc + 1 }
  have hpc16 : s16.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 16 := by simp [s16, hpc15]
  have hr9_16 : readReg s16 r9 = exW := by
    dsimp [s16, s15, s14, s13, s12, s11, s10, s9]
    iterate 8 (rw [reg_setPC_write_ne16]; rotate_left; decide)
    exact reg_setPC_write_self s7 r9 exW _
  have hr10_16 : readReg s16 r10 = sxW := by
    dsimp [s16, s15, s14, s13]
    iterate 4 (rw [reg_setPC_write_ne16]; rotate_left; decide)
    exact reg_setPC_write_self s11 r10 sxW _
  have hr11_16 : readReg s16 r11 = etW := reg_setPC_write_self s15 r11 etW _
  have hdata16 : s16.data = s.data := rfl
  have h16 : Steps (v14QueryArray bits h24 owner) input 16 s s16 :=
    Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3
      (Steps.cons st4 (Steps.cons st5 (Steps.cons st6 (Steps.cons st7
        (Steps.cons st8 (Steps.cons st9 (Steps.cons st10 (Steps.cons st11
          (Steps.cons st12 (Steps.cons st13 (Steps.cons st14 (Steps.cons st15 (.zero _))))))))))))))))
  have st16 := step_branchLt_next (input := input) (by rw [hpc16]; exact hf16) (by
    split
    · exact offTrue_lt_size h24 owner
    · exact offSingle_add_lt h24 owner (by decide))
  by_cases hlt1 : etW.val < exW.val
  · have hltb1 : ltb (readReg s16 r11) (readReg s16 r9) = true := by
      rw [hr11_16, hr9_16, ltb]; simp [hlt1]
    rw [hltb1] at st16
    have hnot : ¬ (exW.val ≤ etW.val ∧ etW.val < sxW.val) := by omega
    refine ⟨_, 17, by omega, h16.append (Steps.cons st16 (.zero _)), ?_, hdata16⟩
    simp [hnot]
  · have hltb1 : ltb (readReg s16 r11) (readReg s16 r9) = false := by
      rw [hr11_16, hr9_16, ltb]; simp [hlt1]
    rw [hltb1] at st16
    let s17 := { s16 with pc := (computeLayoutPCs bits h24 owner.codeLen).offSingle + 17 }
    have hpc17 : s17.pc = (computeLayoutPCs bits h24 owner.codeLen).offSingle + 17 := rfl
    have st17 := step_branchLt_next (input := input) (by rw [hpc17]; exact hf17) (by
      split
      · exact offFalse_lt_size h24 owner
      · exact offTrue_lt_size h24 owner)
    have hr10_17 : readReg s17 r10 = sxW := hr10_16
    have hr11_17 : readReg s17 r11 = etW := hr11_16
    by_cases hlt2 : etW.val < sxW.val
    · have hltb2 : ltb (readReg s17 r11) (readReg s17 r10) = true := by
        rw [hr11_17, hr10_17, ltb]; simp [hlt2]
      rw [hltb2] at st17
      have hyes : exW.val ≤ etW.val ∧ etW.val < sxW.val := by omega
      refine ⟨_, 18, by omega, h16.append (Steps.cons st16 (Steps.cons st17 (.zero _))), ?_, hdata16⟩
      simp [hyes]
    · have hltb2 : ltb (readReg s17 r11) (readReg s17 r10) = false := by
        rw [hr11_17, hr10_17, ltb]; simp [hlt2]
      rw [hltb2] at st17
      have hno : ¬ (exW.val ≤ etW.val ∧ etW.val < sxW.val) := by omega
      refine ⟨_, 18, by omega, h16.append (Steps.cons st16 (Steps.cons st17 (.zero _))), ?_, hdata16⟩
      simp [hno]

private theorem run_segT {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = 0) (hdataSz : s.data.size = 64)
    {otdBaseW tSlotW : Word bits}
    (hOtd : input.words[hdrOrigToDense]? = some otdBaseW)
    (htSlot : input.words[otdBaseW.val + (readReg s r3).val]? = some tSlotW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    if tSlotW.val = 0 then
      ∃ t, Steps (v14QueryArray bits h24 owner) input 10 s t ∧ t.pc = P.offFalse
    else if (readReg s r0).val = 0 then
      ∃ t, Steps (v14QueryArray bits h24 owner) input 14 s t ∧ t.pc = P.offTrue
    else
      ∃ t, Steps (v14QueryArray bits h24 owner) input 14 s t ∧
        t.pc = P.offFail0 ∧
        t.data.size = 64 ∧
        readReg t r0 = readReg s r0 ∧
        (readReg t r7).val = tSlotW.val - 1 ∧
        readReg t r8 = readReg s r1 ∧
        readReg t r9 = readReg s r2 ∧
        readReg t r10 = oneW h24 ∧
        t.data[scTag]? = some (readReg s r0) ∧
        t.data[scT]? = some (readReg t r7) ∧
        t.data[0]? = s.data[0]? ∧
        t.data[1]? = s.data[1]? := by
  intro P
  have hf0 := (getElem?_v14_segT h24 owner (by decide : 0 < segTSize)).trans rfl
  have hf1 := (getElem?_v14_segT h24 owner (by decide : 1 < segTSize)).trans rfl
  have hf2 := (getElem?_v14_segT h24 owner (by decide : 2 < segTSize)).trans rfl
  have hf3 := (getElem?_v14_segT h24 owner (by decide : 3 < segTSize)).trans rfl
  have hf4 := (getElem?_v14_segT h24 owner (by decide : 4 < segTSize)).trans rfl
  have hf5 := (getElem?_v14_segT h24 owner (by decide : 5 < segTSize)).trans rfl
  have hf6 := (getElem?_v14_segT h24 owner (by decide : 6 < segTSize)).trans rfl
  have hf7 := (getElem?_v14_segT h24 owner (by decide : 7 < segTSize)).trans rfl
  have hf8 := (getElem?_v14_segT h24 owner (by decide : 8 < segTSize)).trans rfl
  have hf9 := (getElem?_v14_segT h24 owner (by decide : 9 < segTSize)).trans rfl
  have hf10 := (getElem?_v14_segT h24 owner (by decide : 10 < segTSize)).trans rfl
  have hf11 := (getElem?_v14_segT h24 owner (by decide : 11 < segTSize)).trans rfl
  have hf12 := (getElem?_v14_segT h24 owner (by decide : 12 < segTSize)).trans rfl
  have hf13 := (getElem?_v14_segT h24 owner (by decide : 13 < segTSize)).trans rfl
  have hP0 : P.offT = 0 := rfl
  have htLt : otdBaseW.val + (readReg s r3).val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp htSlot).1 (input.size_eq ▸ hi)
  have hpc0 : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 0 := hpc
  have st0 := step_imm_next (input := input) (by rw [hpc0]; exact hf0)
    (by rw [hpc0]; exact offT_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 scTag) with pc := s.pc + 1 }
  have hpc1 : s1.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 1 := by
    change s.pc + 1 = 0 + 1; rw [hpc]
  have hr5_1 : (readReg s1 r5).val = scTag := by
    change (readReg { writeReg s r5 (wImm h24 scTag) with pc := s.pc + 1 } r5).val = scTag
    rw [reg_setPC_write_self]; rfl
  have hidx1 : (readReg s1 r5).val < s1.data.size := by
    rw [hr5_1, show s1.data = s.data from rfl, hdataSz]; decide
  have st1 := step_storeData_next (input := input) (by rw [hpc1]; exact hf1) hidx1
    (by rw [hpc1]; exact offT_add_lt h24 owner (by decide))
  let s2 := { s1 with
    pc := s1.pc + 1
    data := s1.data.set (readReg s1 r5).val (readReg s1 r0) hidx1
    data_size := by simp only [Array.size_set, s1.data_size] }
  have hpc2 : s2.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 2 := by simp [s2, hpc1]
  have hdata2Sz : s2.data.size = 64 := by
    change (s1.data.set _ _ hidx1).size = 64; simp [show s1.data = s.data from rfl, hdataSz]
  have hr0_1 : readReg s1 r0 = readReg s r0 := stepReg_eq16 s s1 r5 r0 _ rfl (by decide)
  have hdata2_tag : s2.data[scTag]? = some (readReg s r0) := by
    change (s1.data.set _ _ hidx1)[scTag]? = some (readReg s r0)
    rw [getElem?_set_if, hr5_1, hr0_1]; simp only [↓reduceIte]
  have hdata2_0 : s2.data[0]? = s.data[0]? := by
    change (s1.data.set _ _ hidx1)[0]? = s.data[0]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  have hdata2_1 : s2.data[1]? = s.data[1]? := by
    change (s1.data.set _ _ hidx1)[1]? = s.data[1]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  have hr1_2 : readReg s2 r1 = readReg s r1 := stepReg_eq16 s s2 r5 r1 _ rfl (by decide)
  have hr2_2 : readReg s2 r2 = readReg s r2 := stepReg_eq16 s s2 r5 r2 _ rfl (by decide)
  have hr3_2 : readReg s2 r3 = readReg s r3 := stepReg_eq16 s s2 r5 r3 _ rfl (by decide)
  have st2 := step_mov_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offT_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r8 (readReg s2 r1) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 3 := by simp [s3, hpc2]
  have st3 := step_mov_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [hpc3]; exact offT_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r9 (readReg s3 r2) with pc := s3.pc + 1 }
  have hpc4 : s4.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 4 := by simp [s4, hpc3]
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offT_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r5 (wImm h24 hdrOrigToDense) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 5 := by simp [s5, hpc4]
  have hr5_5 : (readReg s5 r5).val = hdrOrigToDense := by
    rw [stepReg_self16 s4 s5 r5 _ rfl]; rfl
  have st5 := step_loadInput_next (input := input) (by rw [hpc5]; exact hf5)
    (by rw [hr5_5]; exact hOtd)
    (by rw [hpc5]; exact offT_add_lt h24 owner (by decide))
  let s6 := { writeReg s5 r6 otdBaseW with pc := s5.pc + 1 }
  have hpc6 : s6.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 6 := by simp [s6, hpc5]
  have hr3_6 : readReg s6 r3 = readReg s r3 :=
    (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans
      ((stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans hr3_2)
  have hadd6 : (add (readReg s6 r6) (readReg s6 r3)).val = otdBaseW.val + (readReg s r3).val := by
    have hr6 : readReg s6 r6 = otdBaseW := stepReg_self16 s5 s6 r6 otdBaseW rfl
    rw [hr6, hr3_6, add_no_wrap _ _ htLt]
  have st6 := step_add_next (input := input) (by rw [hpc6]; exact hf6)
    (by rw [hpc6]; exact offT_add_lt h24 owner (by decide))
  let s7 := { writeReg s6 r6 (add (readReg s6 r6) (readReg s6 r3)) with pc := s6.pc + 1 }
  have hpc7 : s7.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 7 := by simp [s7, hpc6]
  have hr6_7 : (readReg s7 r6).val = otdBaseW.val + (readReg s r3).val := by
    rw [stepReg_self16 s6 s7 r6 _ rfl]; exact hadd6
  have st7 := step_loadInput_next (input := input) (by rw [hpc7]; exact hf7)
    (by rw [hr6_7]; exact htSlot)
    (by rw [hpc7]; exact offT_add_lt h24 owner (by decide))
  let s8 := { writeReg s7 r7 tSlotW with pc := s7.pc + 1 }
  have hpc8 : s8.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 8 := by simp [s8, hpc7]
  have st8 := step_imm_next (input := input) (by rw [hpc8]; exact hf8)
    (by rw [hpc8]; exact offT_add_lt h24 owner (by decide))
  let s9 := { writeReg s8 r10 (oneW h24) with pc := s8.pc + 1 }
  have hpc9 : s9.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 9 := by simp [s9, hpc8]
  have hr7_9 : readReg s9 r7 = tSlotW :=
    (stepReg_eq16 s8 s9 r10 r7 _ rfl (by decide)).trans (stepReg_self16 s7 s8 r7 tSlotW rfl)
  have hr10_9 : readReg s9 r10 = oneW h24 := stepReg_self16 s8 s9 r10 (oneW h24) rfl
  have h9 : Steps (v14QueryArray bits h24 owner) input 9 s s9 :=
    Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3 (Steps.cons st4
      (Steps.cons st5 (Steps.cons st6 (Steps.cons st7 (Steps.cons st8 (.zero _)))))))))
  have st9 := step_branchLt_next (input := input) (by rw [hpc9]; exact hf9) (by
    split
    · exact offFalse_lt_size h24 owner
    · exact offT_add_lt h24 owner (by decide))
  by_cases hz : tSlotW.val = 0
  · have hltb9 : ltb (readReg s9 r7) (readReg s9 r10) = true := by
      rw [hr7_9, hr10_9, ltb, hz]; simp [oneW, wImm]
    rw [hltb9] at st9
    simp only [hz, ↓reduceIte]
    exact ⟨_, h9.append (Steps.cons st9 (.zero _)), rfl⟩
  · have hge : 1 ≤ tSlotW.val := Nat.pos_of_ne_zero hz
    have hltb9 : ltb (readReg s9 r7) (readReg s9 r10) = false := by
      rw [hr7_9, hr10_9, ltb, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
    rw [hltb9] at st9
    let s10 := { s9 with pc := (computeLayoutPCs bits h24 owner.codeLen).offT + 10 }
    have hpc10 : s10.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 10 := rfl
    have st10 := step_sub_next (input := input) (by rw [hpc10]; exact hf10)
      (by rw [hpc10]; exact offT_add_lt h24 owner (by decide))
    let tDW := sub tSlotW (oneW h24)
    have htDW : tDW.val = tSlotW.val - 1 := by
      dsimp [tDW]; rw [sub_val_exact _ _ (by simp [oneW, wImm]; exact hge)]; simp [oneW, wImm]
    have hsubEq10 : sub (readReg s10 r7) (readReg s10 r10) = tDW := by
      change sub (readReg s9 r7) (readReg s9 r10) = tDW
      rw [hr7_9, hr10_9]
    rw [hsubEq10] at st10
    let s11 := { writeReg s10 r7 tDW with pc := s10.pc + 1 }
    have hpc11 : s11.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 11 := by simp [s11, hpc10]
    have st11 := step_imm_next (input := input) (by rw [hpc11]; exact hf11)
      (by rw [hpc11]; exact offT_add_lt h24 owner (by decide))
    let s12 := { writeReg s11 r5 (wImm h24 scT) with pc := s11.pc + 1 }
    have hpc12 : s12.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 12 := by simp [s12, hpc11]
    have hr5_12 : (readReg s12 r5).val = scT := by
      rw [stepReg_self16 s11 s12 r5 _ rfl]; rfl
    have hidx12 : (readReg s12 r5).val < s12.data.size := by
      rw [hr5_12, show s12.data = s2.data from rfl, hdata2Sz]; decide
    have st12 := step_storeData_next (input := input) (by rw [hpc12]; exact hf12) hidx12
      (by rw [hpc12]; exact offT_add_lt h24 owner (by decide))
    let s13 := { s12 with
      pc := s12.pc + 1
      data := s12.data.set (readReg s12 r5).val (readReg s12 r7) hidx12
      data_size := by simp only [Array.size_set, s12.data_size] }
    have hpc13 : s13.pc = (computeLayoutPCs bits h24 owner.codeLen).offT + 13 := by simp [s13, hpc12]
    have hr0_9 : readReg s9 r0 = readReg s r0 :=
      (stepReg_eq16_pair (s₀ := s7) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s5) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s3) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16 s2 s3 r8 r0 _ rfl (by decide)).trans hr0_1
    have hr0_13 : readReg s13 r0 = readReg s r0 :=
      (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr0_9
    have hr10_13 : readReg s13 r10 = oneW h24 :=
      (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr10_9
    have h13 : Steps (v14QueryArray bits h24 owner) input 13 s s13 :=
      h9.append (Steps.cons st9 (Steps.cons st10 (Steps.cons st11 (Steps.cons st12 (.zero _)))))
    have st13 := step_branchLt_next (input := input) (by rw [hpc13]; exact hf13) (by
      split
      · exact offTrue_lt_size h24 owner
      · exact offT_add_lt h24 owner (by decide))
    simp only [hz, ↓reduceIte]
    by_cases htag0 : (readReg s r0).val = 0
    · have hltb13 : ltb (readReg s13 r0) (readReg s13 r10) = true := by
        rw [hr0_13, hr10_13, ltb, htag0]; simp [oneW, wImm]
      rw [hltb13] at st13
      simp only [htag0, ↓reduceIte]
      exact ⟨_, h13.append (Steps.cons st13 (.zero _)), rfl⟩
    · have hltb13 : ltb (readReg s13 r0) (readReg s13 r10) = false := by
        rw [hr0_13, hr10_13, ltb, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
      rw [hltb13] at st13
      simp only [Bool.false_eq_true, ↓reduceIte] at st13
      simp only [htag0, ↓reduceIte]
      have hpcFail0 : P.offT + 14 = P.offFail0 := rfl
      have hr7_12 : readReg s12 r7 = tDW :=
        (stepReg_eq16 s11 s12 r5 r7 _ rfl (by decide)).trans (stepReg_self16 s10 s11 r7 tDW rfl)
      have hr1_out : readReg { s13 with pc := (computeLayoutPCs bits h24 owner.codeLen).offT + 14 } r8 = readReg s r1 :=
        (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
        (stepReg_eq16_pair (s₀ := s7) rfl rfl (by decide) (by decide)).trans <|
        (stepReg_eq16_pair (s₀ := s5) rfl rfl (by decide) (by decide)).trans <|
        (stepReg_eq16_pair (s₀ := s3) rfl rfl (by decide) (by decide)).trans <|
        (stepReg_self16 s2 s3 r8 _ rfl).trans hr1_2
      have hr2_out : readReg { s13 with pc := (computeLayoutPCs bits h24 owner.codeLen).offT + 14 } r9 = readReg s r2 :=
        (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
        (stepReg_eq16_pair (s₀ := s7) rfl rfl (by decide) (by decide)).trans <|
        (stepReg_eq16_pair (s₀ := s5) rfl rfl (by decide) (by decide)).trans <|
        (stepReg_eq16 s4 s5 r5 r9 _ rfl (by decide)).trans <|
        (stepReg_self16 s3 s4 r9 _ rfl).trans <|
        (stepReg_eq16 s2 s3 r8 r2 _ rfl (by decide)).trans hr2_2
      have hr7_out : readReg { s13 with pc := (computeLayoutPCs bits h24 owner.codeLen).offT + 14 } r7 = tDW := hr7_12
      refine ⟨_, h13.append (Steps.cons st13 (.zero _)), hpcFail0, ?_, hr0_13, ?_, hr1_out, hr2_out, hr10_13, ?_, ?_, ?_, ?_⟩
      · change (s12.data.set _ _ hidx12).size = 64
        rw [Array.size_set, show s12.data = s2.data from rfl, hdata2Sz]
      · rw [hr7_out]; exact htDW
      · change (s12.data.set _ _ hidx12)[scTag]? = some (readReg s r0)
        rw [getElem?_set_ne (by rw [hr5_12]; decide)]
        exact hdata2_tag
      · rw [hr7_out]
        change (s12.data.set _ _ hidx12)[scT]? = some tDW
        rw [getElem?_set_if, hr5_12, hr7_12]; simp only [↓reduceIte]
      · change (s12.data.set _ _ hidx12)[0]? = s.data[0]?
        rw [getElem?_set_ne (by rw [hr5_12]; decide)]
        exact hdata2_0
      · change (s12.data.set _ _ hidx12)[1]? = s.data[1]?
        rw [getElem?_set_ne (by rw [hr5_12]; decide)]
        exact hdata2_1

private theorem run_segFail0 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0)
    (hdataSz : s.data.size = 64)
    (hr10 : readReg s r10 = oneW h24)
    {otdBaseW aSlotW : Word bits}
    (hOtd : input.words[hdrOrigToDense]? = some otdBaseW)
    (haSlot : input.words[otdBaseW.val + (readReg s r8).val]? = some aSlotW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    if aSlotW.val = 0 then
      if (readReg s r0).val < 2 then
        ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
      else
        ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
          t.pc = P.offFail1 ∧ t.data.size = 64 ∧
          readReg t r7 = readReg s r7 ∧ readReg t r9 = readReg s r9 ∧ readReg t r10 = oneW h24 ∧
          t.data[scHasA]? = some (zeroW bits) ∧
          t.data[scT]? = s.data[scT]? ∧ t.data[0]? = s.data[0]? ∧ t.data[1]? = s.data[1]?
    else if aSlotW.val - 1 = 0 ∨ aSlotW.val - 1 = (readReg s r7).val then
      ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offFalse
    else if (readReg s r0).val < 2 then
      ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offSingle ∧ t.data.size = 64 ∧
        (t.data[scX]? = some (sub aSlotW (oneW h24))) ∧
        t.data[scT]? = s.data[scT]?
    else
      ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offFail1 ∧ t.data.size = 64 ∧
        readReg t r7 = readReg s r7 ∧ readReg t r9 = readReg s r9 ∧ readReg t r10 = oneW h24 ∧
        t.data[scA]? = some (sub aSlotW (oneW h24)) ∧
        t.data[scHasA]? = some (oneW h24) ∧
        t.data[scT]? = s.data[scT]? ∧ t.data[0]? = s.data[0]? ∧ t.data[1]? = s.data[1]? := by
  intro P
  have hf0 := (getElem?_v14_segFail0 h24 owner (by decide : 0 < segFail0Size)).trans rfl
  have hf1 := (getElem?_v14_segFail0 h24 owner (by decide : 1 < segFail0Size)).trans rfl
  have hf2 := (getElem?_v14_segFail0 h24 owner (by decide : 2 < segFail0Size)).trans rfl
  have hf3 := (getElem?_v14_segFail0 h24 owner (by decide : 3 < segFail0Size)).trans rfl
  have hf4 := (getElem?_v14_segFail0 h24 owner (by decide : 4 < segFail0Size)).trans rfl
  have hf5 := (getElem?_v14_segFail0 h24 owner (by decide : 5 < segFail0Size)).trans rfl
  have hf6 := (getElem?_v14_segFail0 h24 owner (by decide : 6 < segFail0Size)).trans rfl
  have hf7 := (getElem?_v14_segFail0 h24 owner (by decide : 7 < segFail0Size)).trans rfl
  have hf8 := (getElem?_v14_segFail0 h24 owner (by decide : 8 < segFail0Size)).trans rfl
  have hf9 := (getElem?_v14_segFail0 h24 owner (by decide : 9 < segFail0Size)).trans rfl
  have hf10 := (getElem?_v14_segFail0 h24 owner (by decide : 10 < segFail0Size)).trans rfl
  have hf11 := (getElem?_v14_segFail0 h24 owner (by decide : 11 < segFail0Size)).trans rfl
  have hf12 := (getElem?_v14_segFail0 h24 owner (by decide : 12 < segFail0Size)).trans rfl
  have hf13 := (getElem?_v14_segFail0 h24 owner (by decide : 13 < segFail0Size)).trans rfl
  have hf14 := (getElem?_v14_segFail0 h24 owner (by decide : 14 < segFail0Size)).trans rfl
  have hf15 := (getElem?_v14_segFail0 h24 owner (by decide : 15 < segFail0Size)).trans rfl
  have hf16 := (getElem?_v14_segFail0 h24 owner (by decide : 16 < segFail0Size)).trans rfl
  have hf17 := (getElem?_v14_segFail0 h24 owner (by decide : 17 < segFail0Size)).trans rfl
  have hf18 := (getElem?_v14_segFail0 h24 owner (by decide : 18 < segFail0Size)).trans rfl
  have hf19 := (getElem?_v14_segFail0 h24 owner (by decide : 19 < segFail0Size)).trans rfl
  have hf20 := (getElem?_v14_segFail0 h24 owner (by decide : 20 < segFail0Size)).trans rfl
  have haLt : otdBaseW.val + (readReg s r8).val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp haSlot).1 (input.size_eq ▸ hi)
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offFail0_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 hdrOrigToDense) with pc := s.pc + 1 }
  have hpc1 : s1.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 1 := by simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = hdrOrigToDense := by
    change (readReg { writeReg s r5 (wImm h24 hdrOrigToDense) with pc := s.pc + 1 } r5).val = hdrOrigToDense
    rw [reg_setPC_write_self]; rfl
  have st1 := step_loadInput_next (input := input) (by rw [hpc1]; exact hf1)
    (by rw [hr5_1]; exact hOtd)
    (by rw [hpc1]; exact offFail0_add_lt h24 owner (by decide))
  let s2 := { writeReg s1 r6 otdBaseW with pc := s1.pc + 1 }
  have hpc2 : s2.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 2 := by simp [s2, hpc1]
  have hr8_2 : readReg s2 r8 = readReg s r8 :=
    stepReg_eq16_pair (s₀ := s) rfl rfl (by decide) (by decide)
  have hadd2 : (add (readReg s2 r6) (readReg s2 r8)).val = otdBaseW.val + (readReg s r8).val := by
    have hr6 : readReg s2 r6 = otdBaseW := stepReg_self16 s1 s2 r6 otdBaseW rfl
    rw [hr6, hr8_2, add_no_wrap _ _ haLt]
  have st2 := step_add_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offFail0_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r6 (add (readReg s2 r6) (readReg s2 r8)) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 3 := by simp [s3, hpc2]
  have hr6_3 : (readReg s3 r6).val = otdBaseW.val + (readReg s r8).val := by
    rw [stepReg_self16 s2 s3 r6 _ rfl]; exact hadd2
  have st3 := step_loadInput_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [hr6_3]; exact haSlot)
    (by rw [hpc3]; exact offFail0_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r11 aSlotW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 4 := by simp [s4, hpc3]
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offFail0_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r12 (zeroW bits) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 5 := by simp [s5, hpc4]
  have hr11_5 : readReg s5 r11 = aSlotW :=
    (stepReg_eq16 s4 s5 r12 r11 _ rfl (by decide)).trans (stepReg_self16 s3 s4 r11 aSlotW rfl)
  have hr10_5 : readReg s5 r10 = oneW h24 :=
    (stepReg_eq16_pair (s₀ := s3) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s1) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16 s s1 r5 r10 _ rfl (by decide)).trans hr10
  have hr12_5 : readReg s5 r12 = zeroW bits := stepReg_self16 s4 s5 r12 (zeroW bits) rfl
  have hr0_5 : readReg s5 r0 = readReg s r0 :=
    (stepReg_eq16_pair (s₀ := s3) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s1) rfl rfl (by decide) (by decide)).trans <|
    stepReg_eq16 s s1 r5 r0 _ rfl (by decide)
  have hr7_5 : readReg s5 r7 = readReg s r7 :=
    (stepReg_eq16_pair (s₀ := s3) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s1) rfl rfl (by decide) (by decide)).trans <|
    stepReg_eq16 s s1 r5 r7 _ rfl (by decide)
  have hr9_5 : readReg s5 r9 = readReg s r9 :=
    (stepReg_eq16_pair (s₀ := s3) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s1) rfl rfl (by decide) (by decide)).trans <|
    stepReg_eq16 s s1 r5 r9 _ rfl (by decide)
  have h5 : Steps (v14QueryArray bits h24 owner) input 5 s s5 :=
    Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3 (Steps.cons st4 (.zero _)))))
  have st5 := step_branchLt_next (input := input) (by rw [hpc5]; exact hf5) (by
    split <;> exact offFail0_add_lt h24 owner (by decide))
  have tail13 (stMid : State (layout16 bits inputCap workCap hi hw)) (kMid : Nat)
      (hMid : Steps (v14QueryArray bits h24 owner) input kMid s stMid) (hkLe : kMid ≤ 13)
      (hpcMid : stMid.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 13)
      (hszMid : stMid.data.size = 64)
      (hr0M : readReg stMid r0 = readReg s r0)
      (hr7M : readReg stMid r7 = readReg s r7)
      (hr9M : readReg stMid r9 = readReg s r9)
      (hr10M : readReg stMid r10 = oneW h24)
      (r11v r12v : Word bits) (hr11M : readReg stMid r11 = r11v) (hr12M : readReg stMid r12 = r12v) :
      if (readReg s r0).val < 2 then
        if r12v.val = 0 then
          ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
        else
          ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
            t.pc = P.offSingle ∧ t.data.size = 64 ∧
            t.data[scX]? = some r11v ∧ t.data[scT]? = stMid.data[scT]?
      else
        ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
          t.pc = P.offFail1 ∧ t.data.size = 64 ∧
          readReg t r7 = readReg s r7 ∧ readReg t r9 = readReg s r9 ∧ readReg t r10 = oneW h24 ∧
          t.data[scA]? = stMid.data[scA]? ∧
          t.data[scHasA]? = some r12v ∧
          t.data[scT]? = stMid.data[scT]? ∧
          t.data[0]? = stMid.data[0]? ∧ t.data[1]? = stMid.data[1]? := by
    have st13 := step_imm_next (input := input) (by rw [hpcMid]; exact hf13)
      (by rw [hpcMid]; exact offFail0_add_lt h24 owner (by decide))
    let t14 := { writeReg stMid r5 (wImm h24 scHasA) with pc := stMid.pc + 1 }
    have hpc14 : t14.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 14 := by simp [t14, hpcMid]
    have hr5_14 : (readReg t14 r5).val = scHasA := by
      rw [stepReg_self16 stMid t14 r5 _ rfl]; rfl
    have hidx14 : (readReg t14 r5).val < t14.data.size := by
      rw [hr5_14, show t14.data = stMid.data from rfl, hszMid]; decide
    have st14 := step_storeData_next (input := input) (by rw [hpc14]; exact hf14) hidx14
      (by rw [hpc14]; exact offFail0_add_lt h24 owner (by decide))
    let t15 := { t14 with
      pc := t14.pc + 1
      data := t14.data.set (readReg t14 r5).val (readReg t14 r12) hidx14
      data_size := by simp only [Array.size_set, t14.data_size] }
    have hpc15 : t15.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 15 := by simp [t15, hpc14]
    have hr12_14 : readReg t14 r12 = r12v :=
      (stepReg_eq16 stMid t14 r5 r12 _ rfl (by decide)).trans hr12M
    have st15 := step_imm_next (input := input) (by rw [hpc15]; exact hf15)
      (by rw [hpc15]; exact offFail0_add_lt h24 owner (by decide))
    let t16 := { writeReg t15 r13 (wImm h24 2) with pc := t15.pc + 1 }
    have hpc16 : t16.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 16 := by simp [t16, hpc15]
    have h16 : Steps (v14QueryArray bits h24 owner) input (kMid + 3) s t16 :=
      hMid.append (Steps.cons st13 (Steps.cons st14 (Steps.cons st15 (.zero _))))
    have hr0_16 : readReg t16 r0 = readReg s r0 :=
      (stepReg_eq16 t15 t16 r13 r0 _ rfl (by decide)).trans <|
      (stepReg_eq16 stMid t14 r5 r0 _ rfl (by decide)).trans hr0M
    have hr13_16 : readReg t16 r13 = wImm h24 2 := stepReg_self16 t15 t16 r13 (wImm h24 2) rfl
    have st16 := step_branchLt_next (input := input) (by rw [hpc16]; exact hf16) (by
      split <;> exact offFail0_add_lt h24 owner (by decide))
    by_cases htag2 : (readReg s r0).val < 2
    · simp only [htag2, ↓reduceIte]
      have hltb16 : ltb (readReg t16 r0) (readReg t16 r13) = true := by
        rw [hr0_16, hr13_16, ltb]; simp [wImm]; exact decide_eq_true htag2
      rw [hltb16] at st16
      let t17 := { t16 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 17 }
      have hpc17 : t17.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 17 := rfl
      have hr12_17 : readReg t17 r12 = r12v :=
        (stepReg_eq16 t15 t16 r13 r12 _ rfl (by decide)).trans hr12_14
      have hr10_17 : readReg t17 r10 = oneW h24 :=
        (stepReg_eq16 t15 t16 r13 r10 _ rfl (by decide)).trans <|
        (stepReg_eq16 stMid t14 r5 r10 _ rfl (by decide)).trans hr10M
      have st17 := step_branchLt_next (input := input) (by rw [hpc17]; exact hf17) (by
        split
        · exact offTrue_lt_size h24 owner
        · exact offFail0_add_lt h24 owner (by decide))
      by_cases hr12z : r12v.val = 0
      · simp only [hr12z, ↓reduceIte]
        have hltb17 : ltb (readReg t17 r12) (readReg t17 r10) = true := by
          rw [hr12_17, hr10_17, ltb, hr12z]; simp [oneW, wImm]
        rw [hltb17] at st17
        exact ⟨_, kMid + 5, by omega, h16.append (Steps.cons st16 (Steps.cons st17 (.zero _))), rfl⟩
      · simp only [hr12z, ↓reduceIte]
        have hltb17 : ltb (readReg t17 r12) (readReg t17 r10) = false := by
          rw [hr12_17, hr10_17, ltb, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
        rw [hltb17] at st17
        let t18 := { t17 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 18 }
        have hpc18 : t18.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 18 := rfl
        have st18 := step_imm_next (input := input) (by rw [hpc18]; exact hf18)
          (by rw [hpc18]; exact offFail0_add_lt h24 owner (by decide))
        let t19 := { writeReg t18 r5 (wImm h24 scX) with pc := t18.pc + 1 }
        have hpc19 : t19.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 19 := by simp [t19, hpc18]
        have hr5_19 : (readReg t19 r5).val = scX := by
          rw [stepReg_self16 t18 t19 r5 _ rfl]; rfl
        have hidx19 : (readReg t19 r5).val < t19.data.size := by
          rw [hr5_19]
          change scX < (t14.data.set _ _ hidx14).size
          rw [Array.size_set, show t14.data = stMid.data from rfl, hszMid]; decide
        have st19 := step_storeData_next (input := input) (by rw [hpc19]; exact hf19) hidx19
          (by rw [hpc19]; exact offFail0_add_lt h24 owner (by decide))
        let t20 := { t19 with
          pc := t19.pc + 1
          data := t19.data.set (readReg t19 r5).val (readReg t19 r11) hidx19
          data_size := by simp only [Array.size_set, t19.data_size] }
        have hpc20 : t20.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 20 := by simp [t20, hpc19]
        have st20 := step_goto_next (input := input) (by rw [hpc20]; exact hf20) (offSingle_lt_size h24 owner)
        have hr11_19 : readReg t19 r11 = r11v :=
          (stepReg_eq16 t18 t19 r5 r11 _ rfl (by decide)).trans <|
          (stepReg_eq16 t15 t16 r13 r11 _ rfl (by decide)).trans <|
          (stepReg_eq16 stMid t14 r5 r11 _ rfl (by decide)).trans hr11M
        refine ⟨_, kMid + 8, by omega,
          h16.append (Steps.cons st16 (Steps.cons st17 (Steps.cons st18 (Steps.cons st19 (Steps.cons st20 (.zero _)))))),
          rfl, ?_, ?_, ?_⟩
        · change (t19.data.set _ _ hidx19).size = 64
          rw [Array.size_set]; change (t14.data.set _ _ hidx14).size = 64
          rw [Array.size_set, show t14.data = stMid.data from rfl, hszMid]
        · change (t19.data.set _ _ hidx19)[scX]? = some r11v
          rw [getElem?_set_if, hr5_19, hr11_19]; simp only [↓reduceIte]
        · change (t19.data.set _ _ hidx19)[scT]? = stMid.data[scT]?
          rw [getElem?_set_ne (by rw [hr5_19]; decide)]
          change (t14.data.set _ _ hidx14)[scT]? = stMid.data[scT]?
          rw [getElem?_set_ne (by rw [hr5_14]; decide)]; rfl
    · simp only [htag2, ↓reduceIte]
      have hltb16 : ltb (readReg t16 r0) (readReg t16 r13) = false := by
        rw [hr0_16, hr13_16, ltb]; simp [wImm]; exact decide_eq_false htag2
      rw [hltb16] at st16
      have hpcFail1 : P.offFail0 + 21 = P.offFail1 := rfl
      refine ⟨_, kMid + 4, by omega, h16.append (Steps.cons st16 (.zero _)), hpcFail1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (t14.data.set _ _ hidx14).size = 64
        rw [Array.size_set, show t14.data = stMid.data from rfl, hszMid]
      · exact (stepReg_eq16 t15 t16 r13 r7 _ rfl (by decide)).trans <|
          (stepReg_eq16 stMid t14 r5 r7 _ rfl (by decide)).trans hr7M
      · exact (stepReg_eq16 t15 t16 r13 r9 _ rfl (by decide)).trans <|
          (stepReg_eq16 stMid t14 r5 r9 _ rfl (by decide)).trans hr9M
      · exact (stepReg_eq16 t15 t16 r13 r10 _ rfl (by decide)).trans <|
          (stepReg_eq16 stMid t14 r5 r10 _ rfl (by decide)).trans hr10M
      · change (t14.data.set _ _ hidx14)[scA]? = stMid.data[scA]?
        rw [getElem?_set_ne (by rw [hr5_14]; decide)]; rfl
      · change (t14.data.set _ _ hidx14)[scHasA]? = some r12v
        rw [getElem?_set_if, hr5_14, hr12_14]; simp only [↓reduceIte]
      · change (t14.data.set _ _ hidx14)[scT]? = stMid.data[scT]?
        rw [getElem?_set_ne (by rw [hr5_14]; decide)]; rfl
      · change (t14.data.set _ _ hidx14)[0]? = stMid.data[0]?
        rw [getElem?_set_ne (by rw [hr5_14]; decide)]; rfl
      · change (t14.data.set _ _ hidx14)[1]? = stMid.data[1]?
        rw [getElem?_set_ne (by rw [hr5_14]; decide)]; rfl
  by_cases ha0 : aSlotW.val = 0
  · simp only [ha0, ↓reduceIte]
    have hltb5 : ltb (readReg s5 r11) (readReg s5 r10) = true := by
      rw [hr11_5, hr10_5, ltb, ha0]; simp [oneW, wImm]
    rw [hltb5] at st5
    have hres := tail13 { s5 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 13 } 6
      (h5.append (Steps.cons st5 (.zero _)))
      (by omega) rfl hdataSz hr0_5 hr7_5 hr9_5 hr10_5 aSlotW (zeroW bits) hr11_5 hr12_5
    have h0z : (zeroW bits).val = 0 := rfl
    by_cases htag2 : (readReg s r0).val < 2
    · simp only [htag2, h0z, ↓reduceIte] at hres; simp only [htag2, ↓reduceIte]; exact hres
    · simp only [htag2, ↓reduceIte] at hres ⊢
      obtain ⟨t, k, hk, hst, hpcT, hszT, hr7T, hr9T, hr10T, _, hHasAT, hTT, h0T, h1T⟩ := hres
      exact ⟨t, k, hk, hst, hpcT, hszT, hr7T, hr9T, hr10T, hHasAT, hTT, h0T, h1T⟩
  · simp only [ha0, ↓reduceIte]
    have haGe : 1 ≤ aSlotW.val := Nat.pos_of_ne_zero ha0
    have hltb5 : ltb (readReg s5 r11) (readReg s5 r10) = false := by
      rw [hr11_5, hr10_5, ltb, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
    rw [hltb5] at st5
    let s6 := { s5 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 6 }
    have hpc6 : s6.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 6 := rfl
    have st6 := step_sub_next (input := input) (by rw [hpc6]; exact hf6)
      (by rw [hpc6]; exact offFail0_add_lt h24 owner (by decide))
    let aDW := sub aSlotW (oneW h24)
    have haDW : aDW.val = aSlotW.val - 1 := by
      dsimp [aDW]; rw [sub_val_exact _ _ (by simp [oneW, wImm]; exact haGe)]; simp [oneW, wImm]
    have hsub6 : sub (readReg s6 r11) (readReg s6 r10) = aDW := by
      change sub (readReg s5 r11) (readReg s5 r10) = aDW; rw [hr11_5, hr10_5]
    rw [hsub6] at st6
    let s7 := { writeReg s6 r11 aDW with pc := s6.pc + 1 }
    have hpc7 : s7.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 7 := by simp [s7, hpc6]
    have hr11_7 : readReg s7 r11 = aDW := stepReg_self16 s6 s7 r11 aDW rfl
    have hr10_7 : readReg s7 r10 = oneW h24 :=
      (stepReg_eq16 s6 s7 r11 r10 _ rfl (by decide)).trans hr10_5
    have hr7_7 : readReg s7 r7 = readReg s r7 :=
      (stepReg_eq16 s6 s7 r11 r7 _ rfl (by decide)).trans hr7_5
    have hr0_7 : readReg s7 r0 = readReg s r0 :=
      (stepReg_eq16 s6 s7 r11 r0 _ rfl (by decide)).trans hr0_5
    have hr9_7 : readReg s7 r9 = readReg s r9 :=
      (stepReg_eq16 s6 s7 r11 r9 _ rfl (by decide)).trans hr9_5
    have h7 : Steps (v14QueryArray bits h24 owner) input 7 s s7 :=
      h5.append (Steps.cons st5 (Steps.cons st6 (.zero _)))
    have st7 := step_branchLt_next (input := input) (by rw [hpc7]; exact hf7) (by
      split
      · exact offFalse_lt_size h24 owner
      · exact offFail0_add_lt h24 owner (by decide))
    by_cases haRoot : aSlotW.val - 1 = 0
    · have hcond : aSlotW.val - 1 = 0 ∨ aSlotW.val - 1 = (readReg s r7).val := Or.inl haRoot
      simp only [hcond, ↓reduceIte]
      have hltb7 : ltb (readReg s7 r11) (readReg s7 r10) = true := by
        rw [hr11_7, hr10_7, ltb, haDW, haRoot]; simp [oneW, wImm]
      rw [hltb7] at st7
      exact ⟨_, 8, by omega, h7.append (Steps.cons st7 (.zero _)), rfl⟩
    · have hltb7 : ltb (readReg s7 r11) (readReg s7 r10) = false := by
        rw [hr11_7, hr10_7, ltb, haDW, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
      rw [hltb7] at st7
      let s8 := { s7 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 8 }
      have hpc8 : s8.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 8 := rfl
      have st8 := step_branchLt_next (input := input) (by rw [hpc8]; exact hf8) (by
        split <;> exact offFail0_add_lt h24 owner (by decide))
      by_cases haT : aSlotW.val - 1 = (readReg s r7).val
      · have hcond : aSlotW.val - 1 = 0 ∨ aSlotW.val - 1 = (readReg s r7).val := Or.inr haT
        simp only [hcond, ↓reduceIte]
        have hltb8 : ltb (readReg s8 r11) (readReg s8 r7) = false := by
          change ltb (readReg s7 r11) (readReg s7 r7) = false
          rw [hr11_7, hr7_7, ltb, haDW, haT]; exact decide_eq_false (Nat.lt_irrefl _)
        rw [hltb8] at st8
        let s9 := { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 9 }
        have hpc9 : s9.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 9 := rfl
        have st9 := step_branchLt_next (input := input) (by rw [hpc9]; exact hf9) (by
          split
          · exact offFail0_add_lt h24 owner (by decide)
          · exact offFalse_lt_size h24 owner)
        have hltb9 : ltb (readReg s9 r7) (readReg s9 r11) = false := by
          change ltb (readReg s7 r7) (readReg s7 r11) = false
          rw [hr7_7, hr11_7, ltb, haDW, haT]; exact decide_eq_false (Nat.lt_irrefl _)
        rw [hltb9] at st9
        exact ⟨_, 10, by omega, h7.append (Steps.cons st7 (Steps.cons st8 (Steps.cons st9 (.zero _)))), rfl⟩
      · have hcond : ¬ (aSlotW.val - 1 = 0 ∨ aSlotW.val - 1 = (readReg s r7).val) := by
          intro h; rcases h with h | h
          · exact haRoot h
          · exact haT h
        simp only [hcond, ↓reduceIte]
        have h9 : Steps (v14QueryArray bits h24 owner) input 9 s
              { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 10 } ∨
            Steps (v14QueryArray bits h24 owner) input 10 s
              { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 10 } := by
          by_cases hlt8 : aDW.val < (readReg s r7).val
          · have hltb8 : ltb (readReg s8 r11) (readReg s8 r7) = true := by
              change ltb (readReg s7 r11) (readReg s7 r7) = true
              rw [hr11_7, hr7_7, ltb]; exact decide_eq_true hlt8
            rw [hltb8] at st8
            exact Or.inl (h7.append (Steps.cons st7 (Steps.cons st8 (.zero _))))
          · have hltb8 : ltb (readReg s8 r11) (readReg s8 r7) = false := by
              change ltb (readReg s7 r11) (readReg s7 r7) = false
              rw [hr11_7, hr7_7, ltb]; exact decide_eq_false hlt8
            rw [hltb8] at st8
            let s9 := { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 9 }
            have hpc9 : s9.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 9 := rfl
            have st9 := step_branchLt_next (input := input) (by rw [hpc9]; exact hf9) (by
              split
              · exact offFail0_add_lt h24 owner (by decide)
              · exact offFalse_lt_size h24 owner)
            have hltb9 : ltb (readReg s9 r7) (readReg s9 r11) = true := by
              change ltb (readReg s7 r7) (readReg s7 r11) = true
              rw [hr7_7, hr11_7, ltb, haDW, decide_eq_true]; omega
            rw [hltb9] at st9
            exact Or.inr (h7.append (Steps.cons st7 (Steps.cons st8 (Steps.cons st9 (.zero _)))))
        have finishFrom10 {k0 : Nat} (hk0 : k0 ≤ 10)
            (h10 : Steps (v14QueryArray bits h24 owner) input k0 s
              { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 10 }) :
            if (readReg s r0).val < 2 then
              ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
                t.pc = P.offSingle ∧ t.data.size = 64 ∧
                t.data[scX]? = some aDW ∧ t.data[scT]? = s.data[scT]?
            else
              ∃ t k, k ≤ 21 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
                t.pc = P.offFail1 ∧ t.data.size = 64 ∧
                readReg t r7 = readReg s r7 ∧ readReg t r9 = readReg s r9 ∧ readReg t r10 = oneW h24 ∧
                t.data[scA]? = some aDW ∧ t.data[scHasA]? = some (oneW h24) ∧
                t.data[scT]? = s.data[scT]? ∧ t.data[0]? = s.data[0]? ∧ t.data[1]? = s.data[1]? := by
          let s10 := { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 10 }
          have hpc10 : s10.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 10 := rfl
          have st10 := step_imm_next (input := input) (by rw [hpc10]; exact hf10)
            (by rw [hpc10]; exact offFail0_add_lt h24 owner (by decide))
          let s11 := { writeReg s10 r12 (oneW h24) with pc := s10.pc + 1 }
          have hpc11 : s11.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 11 := by simp [s11, hpc10]
          have st11 := step_imm_next (input := input) (by rw [hpc11]; exact hf11)
            (by rw [hpc11]; exact offFail0_add_lt h24 owner (by decide))
          let s12 := { writeReg s11 r5 (wImm h24 scA) with pc := s11.pc + 1 }
          have hpc12 : s12.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 12 := by simp [s12, hpc11]
          have hr5_12 : (readReg s12 r5).val = scA := by
            rw [stepReg_self16 s11 s12 r5 _ rfl]; rfl
          have hidx12 : (readReg s12 r5).val < s12.data.size := by
            rw [hr5_12, show s12.data = s.data from rfl, hdataSz]; decide
          have st12 := step_storeData_next (input := input) (by rw [hpc12]; exact hf12) hidx12
            (by rw [hpc12]; exact offFail0_add_lt h24 owner (by decide))
          let s13 := { s12 with
            pc := s12.pc + 1
            data := s12.data.set (readReg s12 r5).val (readReg s12 r11) hidx12
            data_size := by simp only [Array.size_set, s12.data_size] }
          have hpc13 : s13.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail0 + 13 := by simp [s13, hpc12]
          have hr11_12 : readReg s12 r11 = aDW :=
            (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr11_7
          have hr12_13 : readReg s13 r12 = oneW h24 :=
            (stepReg_eq16 s11 s12 r5 r12 _ rfl (by decide)).trans (stepReg_self16 s10 s11 r12 (oneW h24) rfl)
          have hr11_13 : readReg s13 r11 = aDW := hr11_12
          have hr0_13 : readReg s13 r0 = readReg s r0 :=
            (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr0_7
          have hr7_13 : readReg s13 r7 = readReg s r7 :=
            (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr7_7
          have hr9_13 : readReg s13 r9 = readReg s r9 :=
            (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr9_7
          have hr10_13 : readReg s13 r10 = oneW h24 :=
            (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr10_7
          have hres := tail13 s13 (k0 + 3)
            (h10.append (Steps.cons st10 (Steps.cons st11 (Steps.cons st12 (.zero _)))))
            (by omega) hpc13
            (by change (s12.data.set _ _ hidx12).size = 64
                rw [Array.size_set, show s12.data = s.data from rfl, hdataSz])
            hr0_13 hr7_13 hr9_13 hr10_13 aDW (oneW h24) hr11_13 hr12_13
          have h1nz : (oneW h24).val ≠ 0 := by simp [oneW, wImm]
          by_cases htag2 : (readReg s r0).val < 2
          · simp only [htag2, h1nz, ↓reduceIte] at hres ⊢
            obtain ⟨t, k, hk, hst, hpcT, hszT, hxT, htT⟩ := hres
            refine ⟨t, k, hk, hst, hpcT, hszT, hxT, ?_⟩
            rw [htT]; change (s12.data.set _ _ hidx12)[scT]? = s.data[scT]?
            rw [getElem?_set_ne (by rw [hr5_12]; decide)]; rfl
          · simp only [htag2, ↓reduceIte] at hres ⊢
            obtain ⟨t, k, hk, hst, hpcT, hszT, hr7T, hr9T, hr10T, haT', hHasAT, hTT, h0T, h1T⟩ := hres
            refine ⟨t, k, hk, hst, hpcT, hszT, hr7T, hr9T, hr10T, ?_, hHasAT, ?_, ?_, ?_⟩
            · rw [haT']; change (s12.data.set _ _ hidx12)[scA]? = some aDW
              rw [getElem?_set_if, hr5_12, hr11_12]; simp only [↓reduceIte]
            · rw [hTT]; change (s12.data.set _ _ hidx12)[scT]? = s.data[scT]?
              rw [getElem?_set_ne (by rw [hr5_12]; decide)]; rfl
            · rw [h0T]; change (s12.data.set _ _ hidx12)[0]? = s.data[0]?
              rw [getElem?_set_ne (by rw [hr5_12]; decide)]; rfl
            · rw [h1T]; change (s12.data.set _ _ hidx12)[1]? = s.data[1]?
              rw [getElem?_set_ne (by rw [hr5_12]; decide)]; rfl
        rcases h9 with h9a | h9b
        · exact finishFrom10 (by omega) h9a
        · exact finishFrom10 (by omega) h9b

private theorem run_segFail1 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1)
    (hdataSz : s.data.size = 64)
    (hr10 : readReg s r10 = oneW h24)
    {otdBaseW bSlotW aDW hasAW : Word bits}
    (hOtd : input.words[hdrOrigToDense]? = some otdBaseW)
    (hbSlot : input.words[otdBaseW.val + (readReg s r9).val]? = some bSlotW)
    (hA : s.data[scA]? = some aDW)
    (hHasA : s.data[scHasA]? = some hasAW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    if bSlotW.val = 0 then
      if hasAW.val = 0 then
        ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
      else
        ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
          t.pc = P.offSingle ∧ t.data.size = 64 ∧
          t.data[scX]? = some aDW ∧ t.data[scT]? = s.data[scT]?
    else if bSlotW.val - 1 = 0 ∨ bSlotW.val - 1 = (readReg s r7).val then
      ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offFalse
    else if hasAW.val = 0 then
      ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offSingle ∧ t.data.size = 64 ∧
        t.data[scX]? = some (sub bSlotW (oneW h24)) ∧ t.data[scT]? = s.data[scT]?
    else
      ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offComp ∧ t.data.size = 64 ∧
        t.data[scA]? = some aDW ∧
        t.data[scB]? = some (sub bSlotW (oneW h24)) ∧
        t.data[scT]? = s.data[scT]? ∧
        t.data[0]? = s.data[0]? ∧ t.data[1]? = s.data[1]? := by
  intro P
  have hf0 := (getElem?_v14_segFail1 h24 owner (by decide : 0 < segFail1Size)).trans rfl
  have hf1 := (getElem?_v14_segFail1 h24 owner (by decide : 1 < segFail1Size)).trans rfl
  have hf2 := (getElem?_v14_segFail1 h24 owner (by decide : 2 < segFail1Size)).trans rfl
  have hf3 := (getElem?_v14_segFail1 h24 owner (by decide : 3 < segFail1Size)).trans rfl
  have hf4 := (getElem?_v14_segFail1 h24 owner (by decide : 4 < segFail1Size)).trans rfl
  have hf5 := (getElem?_v14_segFail1 h24 owner (by decide : 5 < segFail1Size)).trans rfl
  have hf6 := (getElem?_v14_segFail1 h24 owner (by decide : 6 < segFail1Size)).trans rfl
  have hf7 := (getElem?_v14_segFail1 h24 owner (by decide : 7 < segFail1Size)).trans rfl
  have hf8 := (getElem?_v14_segFail1 h24 owner (by decide : 8 < segFail1Size)).trans rfl
  have hf9 := (getElem?_v14_segFail1 h24 owner (by decide : 9 < segFail1Size)).trans rfl
  have hf10 := (getElem?_v14_segFail1 h24 owner (by decide : 10 < segFail1Size)).trans rfl
  have hf11 := (getElem?_v14_segFail1 h24 owner (by decide : 11 < segFail1Size)).trans rfl
  have hf12 := (getElem?_v14_segFail1 h24 owner (by decide : 12 < segFail1Size)).trans rfl
  have hf13 := (getElem?_v14_segFail1 h24 owner (by decide : 13 < segFail1Size)).trans rfl
  have hf14 := (getElem?_v14_segFail1 h24 owner (by decide : 14 < segFail1Size)).trans rfl
  have hf15 := (getElem?_v14_segFail1 h24 owner (by decide : 15 < segFail1Size)).trans rfl
  have hf16 := (getElem?_v14_segFail1 h24 owner (by decide : 16 < segFail1Size)).trans rfl
  have hf17 := (getElem?_v14_segFail1 h24 owner (by decide : 17 < segFail1Size)).trans rfl
  have hf18 := (getElem?_v14_segFail1 h24 owner (by decide : 18 < segFail1Size)).trans rfl
  have hf19 := (getElem?_v14_segFail1 h24 owner (by decide : 19 < segFail1Size)).trans rfl
  have hf20 := (getElem?_v14_segFail1 h24 owner (by decide : 20 < segFail1Size)).trans rfl
  have hf21 := (getElem?_v14_segFail1 h24 owner (by decide : 21 < segFail1Size)).trans rfl
  have hf22 := (getElem?_v14_segFail1 h24 owner (by decide : 22 < segFail1Size)).trans rfl
  have hf23 := (getElem?_v14_segFail1 h24 owner (by decide : 23 < segFail1Size)).trans rfl
  have hf24 := (getElem?_v14_segFail1 h24 owner (by decide : 24 < segFail1Size)).trans rfl
  have hf25 := (getElem?_v14_segFail1 h24 owner (by decide : 25 < segFail1Size)).trans rfl
  have hbLt : otdBaseW.val + (readReg s r9).val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hbSlot).1 (input.size_eq ▸ hi)
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offFail1_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 hdrOrigToDense) with pc := s.pc + 1 }
  have hpc1 : s1.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 1 := by simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = hdrOrigToDense := by
    change (readReg { writeReg s r5 (wImm h24 hdrOrigToDense) with pc := s.pc + 1 } r5).val = hdrOrigToDense
    rw [reg_setPC_write_self]; rfl
  have st1 := step_loadInput_next (input := input) (by rw [hpc1]; exact hf1)
    (by rw [hr5_1]; exact hOtd)
    (by rw [hpc1]; exact offFail1_add_lt h24 owner (by decide))
  let s2 := { writeReg s1 r6 otdBaseW with pc := s1.pc + 1 }
  have hpc2 : s2.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 2 := by simp [s2, hpc1]
  have hr9_2 : readReg s2 r9 = readReg s r9 :=
    stepReg_eq16_pair (s₀ := s) rfl rfl (by decide) (by decide)
  have hadd2 : (add (readReg s2 r6) (readReg s2 r9)).val = otdBaseW.val + (readReg s r9).val := by
    have hr6 : readReg s2 r6 = otdBaseW := stepReg_self16 s1 s2 r6 otdBaseW rfl
    rw [hr6, hr9_2, add_no_wrap _ _ hbLt]
  have st2 := step_add_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offFail1_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r6 (add (readReg s2 r6) (readReg s2 r9)) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 3 := by simp [s3, hpc2]
  have hr6_3 : (readReg s3 r6).val = otdBaseW.val + (readReg s r9).val := by
    rw [stepReg_self16 s2 s3 r6 _ rfl]; exact hadd2
  have st3 := step_loadInput_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [hr6_3]; exact hbSlot)
    (by rw [hpc3]; exact offFail1_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r11 bSlotW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 4 := by simp [s4, hpc3]
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offFail1_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r12 (zeroW bits) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 5 := by simp [s5, hpc4]
  have hr11_5 : readReg s5 r11 = bSlotW :=
    (stepReg_eq16 s4 s5 r12 r11 _ rfl (by decide)).trans (stepReg_self16 s3 s4 r11 bSlotW rfl)
  have hr10_5 : readReg s5 r10 = oneW h24 :=
    (stepReg_eq16_pair (s₀ := s3) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s1) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16 s s1 r5 r10 _ rfl (by decide)).trans hr10
  have hr12_5 : readReg s5 r12 = zeroW bits := stepReg_self16 s4 s5 r12 (zeroW bits) rfl
  have hr7_5 : readReg s5 r7 = readReg s r7 :=
    (stepReg_eq16_pair (s₀ := s3) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s1) rfl rfl (by decide) (by decide)).trans <|
    stepReg_eq16 s s1 r5 r7 _ rfl (by decide)
  have h5 : Steps (v14QueryArray bits h24 owner) input 5 s s5 :=
    Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3 (Steps.cons st4 (.zero _)))))
  have st5 := step_branchLt_next (input := input) (by rw [hpc5]; exact hf5) (by
    split <;> exact offFail1_add_lt h24 owner (by decide))
  have tail13 (stMid : State (layout16 bits inputCap workCap hi hw)) (kMid : Nat)
      (hMid : Steps (v14QueryArray bits h24 owner) input kMid s stMid) (hkLe : kMid ≤ 13)
      (hpcMid : stMid.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 13)
      (hszMid : stMid.data.size = 64)
      (hr10M : readReg stMid r10 = oneW h24)
      (r11v r12v : Word bits) (hr11M : readReg stMid r11 = r11v) (hr12M : readReg stMid r12 = r12v)
      (hHasAM : stMid.data[scHasA]? = some hasAW) (hAM : stMid.data[scA]? = some aDW) :
      if hasAW.val = 0 then
        if r12v.val = 0 then
          ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
        else
          ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
            t.pc = P.offSingle ∧ t.data.size = 64 ∧
            t.data[scX]? = some r11v ∧ t.data[scT]? = stMid.data[scT]?
      else
        if r12v.val = 0 then
          ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
            t.pc = P.offSingle ∧ t.data.size = 64 ∧
            t.data[scX]? = some aDW ∧ t.data[scT]? = stMid.data[scT]?
        else
          ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
            t.pc = P.offComp ∧ t.data.size = 64 ∧
            t.data[scA]? = some aDW ∧ t.data[scB]? = stMid.data[scB]? ∧
            t.data[scT]? = stMid.data[scT]? ∧
            t.data[0]? = stMid.data[0]? ∧ t.data[1]? = stMid.data[1]? := by
    have st13 := step_imm_next (input := input) (by rw [hpcMid]; exact hf13)
      (by rw [hpcMid]; exact offFail1_add_lt h24 owner (by decide))
    let t14 := { writeReg stMid r5 (wImm h24 scHasA) with pc := stMid.pc + 1 }
    have hpc14 : t14.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 14 := by simp [t14, hpcMid]
    have hr5_14 : (readReg t14 r5).val = scHasA := by
      rw [stepReg_self16 stMid t14 r5 _ rfl]; rfl
    have st14 := step_loadData_next (input := input) (by rw [hpc14]; exact hf14)
      (by rw [show t14.data = stMid.data from rfl, hr5_14]; exact hHasAM)
      (by rw [hpc14]; exact offFail1_add_lt h24 owner (by decide))
    let t15 := { writeReg t14 r13 hasAW with pc := t14.pc + 1 }
    have hpc15 : t15.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 15 := by simp [t15, hpc14]
    have hr13_15 : readReg t15 r13 = hasAW := stepReg_self16 t14 t15 r13 hasAW rfl
    have hr10_15 : readReg t15 r10 = oneW h24 :=
      (stepReg_eq16_pair (s₀ := stMid) rfl rfl (by decide) (by decide)).trans hr10M
    have hr12_15 : readReg t15 r12 = r12v :=
      (stepReg_eq16_pair (s₀ := stMid) rfl rfl (by decide) (by decide)).trans hr12M
    have hr11_15 : readReg t15 r11 = r11v :=
      (stepReg_eq16_pair (s₀ := stMid) rfl rfl (by decide) (by decide)).trans hr11M
    have h15 : Steps (v14QueryArray bits h24 owner) input (kMid + 2) s t15 :=
      hMid.append (Steps.cons st13 (Steps.cons st14 (.zero _)))
    have st15 := step_branchLt_next (input := input) (by rw [hpc15]; exact hf15) (by
      split <;> exact offFail1_add_lt h24 owner (by decide))
    by_cases hha0 : hasAW.val = 0
    · simp only [hha0, ↓reduceIte]
      have hltb15 : ltb (readReg t15 r13) (readReg t15 r10) = true := by
        rw [hr13_15, hr10_15, ltb, hha0]; simp [oneW, wImm]
      rw [hltb15] at st15
      let t16 := { t15 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 16 }
      have hpc16 : t16.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 16 := rfl
      have st16 := step_branchLt_next (input := input) (by rw [hpc16]; exact hf16) (by
        split
        · exact offTrue_lt_size h24 owner
        · exact offFail1_add_lt h24 owner (by decide))
      by_cases h12z : r12v.val = 0
      · simp only [h12z, ↓reduceIte]
        have hltb16 : ltb (readReg t16 r12) (readReg t16 r10) = true := by
          change ltb (readReg t15 r12) (readReg t15 r10) = true
          rw [hr12_15, hr10_15, ltb, h12z]; simp [oneW, wImm]
        rw [hltb16] at st16
        exact ⟨_, kMid + 4, by omega, h15.append (Steps.cons st15 (Steps.cons st16 (.zero _))), rfl⟩
      · simp only [h12z, ↓reduceIte]
        have hltb16 : ltb (readReg t16 r12) (readReg t16 r10) = false := by
          change ltb (readReg t15 r12) (readReg t15 r10) = false
          rw [hr12_15, hr10_15, ltb, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
        rw [hltb16] at st16
        let t17 := { t16 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 17 }
        have hpc17 : t17.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 17 := rfl
        have st17 := step_imm_next (input := input) (by rw [hpc17]; exact hf17)
          (by rw [hpc17]; exact offFail1_add_lt h24 owner (by decide))
        let t18 := { writeReg t17 r5 (wImm h24 scX) with pc := t17.pc + 1 }
        have hpc18 : t18.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 18 := by simp [t18, hpc17]
        have hr5_18 : (readReg t18 r5).val = scX := by
          rw [stepReg_self16 t17 t18 r5 _ rfl]; rfl
        have hidx18 : (readReg t18 r5).val < t18.data.size := by
          rw [hr5_18, show t18.data = stMid.data from rfl, hszMid]; decide
        have st18 := step_storeData_next (input := input) (by rw [hpc18]; exact hf18) hidx18
          (by rw [hpc18]; exact offFail1_add_lt h24 owner (by decide))
        let t19 := { t18 with
          pc := t18.pc + 1
          data := t18.data.set (readReg t18 r5).val (readReg t18 r11) hidx18
          data_size := by simp only [Array.size_set, t18.data_size] }
        have hpc19 : t19.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 19 := by simp [t19, hpc18]
        have st19 := step_goto_next (input := input) (by rw [hpc19]; exact hf19) (offSingle_lt_size h24 owner)
        have hr11_18 : readReg t18 r11 = r11v :=
          (stepReg_eq16 t17 t18 r5 r11 _ rfl (by decide)).trans hr11_15
        refine ⟨_, kMid + 7, by omega,
          h15.append (Steps.cons st15 (Steps.cons st16 (Steps.cons st17 (Steps.cons st18 (Steps.cons st19 (.zero _)))))),
          rfl, ?_, ?_, ?_⟩
        · change (t18.data.set _ _ hidx18).size = 64
          rw [Array.size_set, show t18.data = stMid.data from rfl, hszMid]
        · change (t18.data.set _ _ hidx18)[scX]? = some r11v
          rw [getElem?_set_if, hr5_18, hr11_18]; simp only [↓reduceIte]
        · change (t18.data.set _ _ hidx18)[scT]? = stMid.data[scT]?
          rw [getElem?_set_ne (by rw [hr5_18]; decide)]; rfl
    · simp only [hha0, ↓reduceIte]
      have hltb15 : ltb (readReg t15 r13) (readReg t15 r10) = false := by
        rw [hr13_15, hr10_15, ltb, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
      rw [hltb15] at st15
      let t20 := { t15 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 20 }
      have hpc20 : t20.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 20 := rfl
      have st20 := step_branchLt_next (input := input) (by rw [hpc20]; exact hf20) (by
        split <;> exact offFail1_add_lt h24 owner (by decide))
      by_cases h12z : r12v.val = 0
      · simp only [h12z, ↓reduceIte]
        have hltb20 : ltb (readReg t20 r12) (readReg t20 r10) = true := by
          change ltb (readReg t15 r12) (readReg t15 r10) = true
          rw [hr12_15, hr10_15, ltb, h12z]; simp [oneW, wImm]
        rw [hltb20] at st20
        let t21 := { t20 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 21 }
        have hpc21 : t21.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 21 := rfl
        have st21 := step_imm_next (input := input) (by rw [hpc21]; exact hf21)
          (by rw [hpc21]; exact offFail1_add_lt h24 owner (by decide))
        let t22 := { writeReg t21 r5 (wImm h24 scA) with pc := t21.pc + 1 }
        have hpc22 : t22.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 22 := by simp [t22, hpc21]
        have hr5_22 : (readReg t22 r5).val = scA := by
          rw [stepReg_self16 t21 t22 r5 _ rfl]; rfl
        have st22 := step_loadData_next (input := input) (by rw [hpc22]; exact hf22)
          (by rw [show t22.data = stMid.data from rfl, hr5_22]; exact hAM)
          (by rw [hpc22]; exact offFail1_add_lt h24 owner (by decide))
        let t23 := { writeReg t22 r11 aDW with pc := t22.pc + 1 }
        have hpc23 : t23.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 23 := by simp [t23, hpc22]
        have st23 := step_imm_next (input := input) (by rw [hpc23]; exact hf23)
          (by rw [hpc23]; exact offFail1_add_lt h24 owner (by decide))
        let t24 := { writeReg t23 r5 (wImm h24 scX) with pc := t23.pc + 1 }
        have hpc24 : t24.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 24 := by simp [t24, hpc23]
        have hr5_24 : (readReg t24 r5).val = scX := by
          rw [stepReg_self16 t23 t24 r5 _ rfl]; rfl
        have hidx24 : (readReg t24 r5).val < t24.data.size := by
          rw [hr5_24, show t24.data = stMid.data from rfl, hszMid]; decide
        have st24 := step_storeData_next (input := input) (by rw [hpc24]; exact hf24) hidx24
          (by rw [hpc24]; exact offFail1_add_lt h24 owner (by decide))
        let t25 := { t24 with
          pc := t24.pc + 1
          data := t24.data.set (readReg t24 r5).val (readReg t24 r11) hidx24
          data_size := by simp only [Array.size_set, t24.data_size] }
        have hpc25 : t25.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 25 := by simp [t25, hpc24]
        have st25 := step_goto_next (input := input) (by rw [hpc25]; exact hf25) (offSingle_lt_size h24 owner)
        have hr11_24 : readReg t24 r11 = aDW :=
          (stepReg_eq16 t23 t24 r5 r11 _ rfl (by decide)).trans (stepReg_self16 t22 t23 r11 aDW rfl)
        refine ⟨_, kMid + 9, by omega,
          h15.append (Steps.cons st15 (Steps.cons st20 (Steps.cons st21 (Steps.cons st22
            (Steps.cons st23 (Steps.cons st24 (Steps.cons st25 (.zero _)))))))),
          rfl, ?_, ?_, ?_⟩
        · change (t24.data.set _ _ hidx24).size = 64
          rw [Array.size_set, show t24.data = stMid.data from rfl, hszMid]
        · change (t24.data.set _ _ hidx24)[scX]? = some aDW
          rw [getElem?_set_if, hr5_24, hr11_24]; simp only [↓reduceIte]
        · change (t24.data.set _ _ hidx24)[scT]? = stMid.data[scT]?
          rw [getElem?_set_ne (by rw [hr5_24]; decide)]; rfl
      · simp only [h12z, ↓reduceIte]
        have hltb20 : ltb (readReg t20 r12) (readReg t20 r10) = false := by
          change ltb (readReg t15 r12) (readReg t15 r10) = false
          rw [hr12_15, hr10_15, ltb, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
        rw [hltb20] at st20
        have hpcComp : P.offFail1 + 26 = P.offComp := rfl
        refine ⟨_, kMid + 4, by omega, h15.append (Steps.cons st15 (Steps.cons st20 (.zero _))),
          hpcComp, hszMid, hAM, rfl, rfl, rfl, rfl⟩
  by_cases hb0 : bSlotW.val = 0
  · simp only [hb0, ↓reduceIte]
    have hltb5 : ltb (readReg s5 r11) (readReg s5 r10) = true := by
      rw [hr11_5, hr10_5, ltb, hb0]; simp [oneW, wImm]
    rw [hltb5] at st5
    have hres := tail13 { s5 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 13 } 6
      (h5.append (Steps.cons st5 (.zero _)))
      (by omega) rfl hdataSz hr10_5 bSlotW (zeroW bits) hr11_5 hr12_5 hHasA hA
    have h0z : (zeroW bits).val = 0 := rfl
    by_cases hha0 : hasAW.val = 0
    · simp only [hha0, h0z, ↓reduceIte] at hres ⊢; exact hres
    · simp only [hha0, h0z, ↓reduceIte] at hres ⊢; exact hres
  · simp only [hb0, ↓reduceIte]
    have hbGe : 1 ≤ bSlotW.val := Nat.pos_of_ne_zero hb0
    have hltb5 : ltb (readReg s5 r11) (readReg s5 r10) = false := by
      rw [hr11_5, hr10_5, ltb, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
    rw [hltb5] at st5
    let s6 := { s5 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 6 }
    have hpc6 : s6.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 6 := rfl
    have st6 := step_sub_next (input := input) (by rw [hpc6]; exact hf6)
      (by rw [hpc6]; exact offFail1_add_lt h24 owner (by decide))
    let bDW := sub bSlotW (oneW h24)
    have hbDW : bDW.val = bSlotW.val - 1 := by
      dsimp [bDW]; rw [sub_val_exact _ _ (by simp [oneW, wImm]; exact hbGe)]; simp [oneW, wImm]
    have hsub6 : sub (readReg s6 r11) (readReg s6 r10) = bDW := by
      change sub (readReg s5 r11) (readReg s5 r10) = bDW; rw [hr11_5, hr10_5]
    rw [hsub6] at st6
    let s7 := { writeReg s6 r11 bDW with pc := s6.pc + 1 }
    have hpc7 : s7.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 7 := by simp [s7, hpc6]
    have hr11_7 : readReg s7 r11 = bDW := stepReg_self16 s6 s7 r11 bDW rfl
    have hr10_7 : readReg s7 r10 = oneW h24 :=
      (stepReg_eq16 s6 s7 r11 r10 _ rfl (by decide)).trans hr10_5
    have hr7_7 : readReg s7 r7 = readReg s r7 :=
      (stepReg_eq16 s6 s7 r11 r7 _ rfl (by decide)).trans hr7_5
    have h7 : Steps (v14QueryArray bits h24 owner) input 7 s s7 :=
      h5.append (Steps.cons st5 (Steps.cons st6 (.zero _)))
    have st7 := step_branchLt_next (input := input) (by rw [hpc7]; exact hf7) (by
      split
      · exact offFalse_lt_size h24 owner
      · exact offFail1_add_lt h24 owner (by decide))
    by_cases hbRoot : bSlotW.val - 1 = 0
    · have hcond : bSlotW.val - 1 = 0 ∨ bSlotW.val - 1 = (readReg s r7).val := Or.inl hbRoot
      simp only [hcond, ↓reduceIte]
      have hltb7 : ltb (readReg s7 r11) (readReg s7 r10) = true := by
        rw [hr11_7, hr10_7, ltb, hbDW, hbRoot]; simp [oneW, wImm]
      rw [hltb7] at st7
      exact ⟨_, 8, by omega, h7.append (Steps.cons st7 (.zero _)), rfl⟩
    · have hltb7 : ltb (readReg s7 r11) (readReg s7 r10) = false := by
        rw [hr11_7, hr10_7, ltb, hbDW, show (oneW h24).val = 1 from rfl]; exact decide_eq_false (by omega)
      rw [hltb7] at st7
      let s8 := { s7 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 8 }
      have hpc8 : s8.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 8 := rfl
      have st8 := step_branchLt_next (input := input) (by rw [hpc8]; exact hf8) (by
        split <;> exact offFail1_add_lt h24 owner (by decide))
      by_cases hbT : bSlotW.val - 1 = (readReg s r7).val
      · have hcond : bSlotW.val - 1 = 0 ∨ bSlotW.val - 1 = (readReg s r7).val := Or.inr hbT
        simp only [hcond, ↓reduceIte]
        have hltb8 : ltb (readReg s8 r11) (readReg s8 r7) = false := by
          change ltb (readReg s7 r11) (readReg s7 r7) = false
          rw [hr11_7, hr7_7, ltb, hbDW, hbT]; exact decide_eq_false (Nat.lt_irrefl _)
        rw [hltb8] at st8
        let s9 := { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 9 }
        have hpc9 : s9.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 9 := rfl
        have st9 := step_branchLt_next (input := input) (by rw [hpc9]; exact hf9) (by
          split
          · exact offFail1_add_lt h24 owner (by decide)
          · exact offFalse_lt_size h24 owner)
        have hltb9 : ltb (readReg s9 r7) (readReg s9 r11) = false := by
          change ltb (readReg s7 r7) (readReg s7 r11) = false
          rw [hr7_7, hr11_7, ltb, hbDW, hbT]; exact decide_eq_false (Nat.lt_irrefl _)
        rw [hltb9] at st9
        exact ⟨_, 10, by omega, h7.append (Steps.cons st7 (Steps.cons st8 (Steps.cons st9 (.zero _)))), rfl⟩
      · have hcond : ¬ (bSlotW.val - 1 = 0 ∨ bSlotW.val - 1 = (readReg s r7).val) := by
          intro h; rcases h with h | h
          · exact hbRoot h
          · exact hbT h
        simp only [hcond, ↓reduceIte]
        have h9 : Steps (v14QueryArray bits h24 owner) input 9 s
              { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 10 } ∨
            Steps (v14QueryArray bits h24 owner) input 10 s
              { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 10 } := by
          by_cases hlt8 : bDW.val < (readReg s r7).val
          · have hltb8 : ltb (readReg s8 r11) (readReg s8 r7) = true := by
              change ltb (readReg s7 r11) (readReg s7 r7) = true
              rw [hr11_7, hr7_7, ltb]; exact decide_eq_true hlt8
            rw [hltb8] at st8
            exact Or.inl (h7.append (Steps.cons st7 (Steps.cons st8 (.zero _))))
          · have hltb8 : ltb (readReg s8 r11) (readReg s8 r7) = false := by
              change ltb (readReg s7 r11) (readReg s7 r7) = false
              rw [hr11_7, hr7_7, ltb]; exact decide_eq_false hlt8
            rw [hltb8] at st8
            let s9 := { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 9 }
            have hpc9 : s9.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 9 := rfl
            have st9 := step_branchLt_next (input := input) (by rw [hpc9]; exact hf9) (by
              split
              · exact offFail1_add_lt h24 owner (by decide)
              · exact offFalse_lt_size h24 owner)
            have hltb9 : ltb (readReg s9 r7) (readReg s9 r11) = true := by
              change ltb (readReg s7 r7) (readReg s7 r11) = true
              rw [hr7_7, hr11_7, ltb, hbDW, decide_eq_true]; omega
            rw [hltb9] at st9
            exact Or.inr (h7.append (Steps.cons st7 (Steps.cons st8 (Steps.cons st9 (.zero _)))))
        have finishFrom10 {k0 : Nat} (hk0 : k0 ≤ 10)
            (h10 : Steps (v14QueryArray bits h24 owner) input k0 s
              { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 10 }) :
            if hasAW.val = 0 then
              ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
                t.pc = P.offSingle ∧ t.data.size = 64 ∧
                t.data[scX]? = some bDW ∧ t.data[scT]? = s.data[scT]?
            else
              ∃ t k, k ≤ 22 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
                t.pc = P.offComp ∧ t.data.size = 64 ∧
                t.data[scA]? = some aDW ∧ t.data[scB]? = some bDW ∧
                t.data[scT]? = s.data[scT]? ∧ t.data[0]? = s.data[0]? ∧ t.data[1]? = s.data[1]? := by
          let s10 := { s8 with pc := (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 10 }
          have hpc10 : s10.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 10 := rfl
          have st10 := step_imm_next (input := input) (by rw [hpc10]; exact hf10)
            (by rw [hpc10]; exact offFail1_add_lt h24 owner (by decide))
          let s11 := { writeReg s10 r12 (oneW h24) with pc := s10.pc + 1 }
          have hpc11 : s11.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 11 := by simp [s11, hpc10]
          have st11 := step_imm_next (input := input) (by rw [hpc11]; exact hf11)
            (by rw [hpc11]; exact offFail1_add_lt h24 owner (by decide))
          let s12 := { writeReg s11 r5 (wImm h24 scB) with pc := s11.pc + 1 }
          have hpc12 : s12.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 12 := by simp [s12, hpc11]
          have hr5_12 : (readReg s12 r5).val = scB := by
            rw [stepReg_self16 s11 s12 r5 _ rfl]; rfl
          have hidx12 : (readReg s12 r5).val < s12.data.size := by
            rw [hr5_12, show s12.data = s.data from rfl, hdataSz]; decide
          have st12 := step_storeData_next (input := input) (by rw [hpc12]; exact hf12) hidx12
            (by rw [hpc12]; exact offFail1_add_lt h24 owner (by decide))
          let s13 := { s12 with
            pc := s12.pc + 1
            data := s12.data.set (readReg s12 r5).val (readReg s12 r11) hidx12
            data_size := by simp only [Array.size_set, s12.data_size] }
          have hpc13 : s13.pc = (computeLayoutPCs bits h24 owner.codeLen).offFail1 + 13 := by simp [s13, hpc12]
          have hr11_12 : readReg s12 r11 = bDW :=
            (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr11_7
          have hr12_13 : readReg s13 r12 = oneW h24 :=
            (stepReg_eq16 s11 s12 r5 r12 _ rfl (by decide)).trans (stepReg_self16 s10 s11 r12 (oneW h24) rfl)
          have hr11_13 : readReg s13 r11 = bDW := hr11_12
          have hr10_13 : readReg s13 r10 = oneW h24 :=
            (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr10_7
          have hHasA13 : s13.data[scHasA]? = some hasAW := by
            change (s12.data.set _ _ hidx12)[scHasA]? = some hasAW
            rw [getElem?_set_ne (by rw [hr5_12]; decide)]
            exact hHasA
          have hA13 : s13.data[scA]? = some aDW := by
            change (s12.data.set _ _ hidx12)[scA]? = some aDW
            rw [getElem?_set_ne (by rw [hr5_12]; decide)]
            exact hA
          have hres := tail13 s13 (k0 + 3)
            (h10.append (Steps.cons st10 (Steps.cons st11 (Steps.cons st12 (.zero _)))))
            (by omega) hpc13
            (by change (s12.data.set _ _ hidx12).size = 64
                rw [Array.size_set, show s12.data = s.data from rfl, hdataSz])
            hr10_13 bDW (oneW h24) hr11_13 hr12_13 hHasA13 hA13
          have h1nz : (oneW h24).val ≠ 0 := by simp [oneW, wImm]
          by_cases hha0 : hasAW.val = 0
          · simp only [hha0, h1nz, ↓reduceIte] at hres ⊢
            obtain ⟨t, k, hk, hst, hpcT, hszT, hxT, htT⟩ := hres
            refine ⟨t, k, hk, hst, hpcT, hszT, hxT, ?_⟩
            rw [htT]; change (s12.data.set _ _ hidx12)[scT]? = s.data[scT]?
            rw [getElem?_set_ne (by rw [hr5_12]; decide)]; rfl
          · simp only [hha0, h1nz, ↓reduceIte] at hres ⊢
            obtain ⟨t, k, hk, hst, hpcT, hszT, haT', hbT', hTT, h0T, h1T⟩ := hres
            refine ⟨t, k, hk, hst, hpcT, hszT, haT', ?_, ?_, ?_, ?_⟩
            · rw [hbT']; change (s12.data.set _ _ hidx12)[scB]? = some bDW
              rw [getElem?_set_if, hr5_12, hr11_12]; simp only [↓reduceIte]
            · rw [hTT]; change (s12.data.set _ _ hidx12)[scT]? = s.data[scT]?
              rw [getElem?_set_ne (by rw [hr5_12]; decide)]; rfl
            · rw [h0T]; change (s12.data.set _ _ hidx12)[0]? = s.data[0]?
              rw [getElem?_set_ne (by rw [hr5_12]; decide)]; rfl
            · rw [h1T]; change (s12.data.set _ _ hidx12)[1]? = s.data[1]?
              rw [getElem?_set_ne (by rw [hr5_12]; decide)]; rfl
        rcases h9 with h9a | h9b
        · exact finishFrom10 (by omega) h9a
        · exact finishFrom10 (by omega) h9b

private theorem run_segComp {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp)
    {aW bW entryBaseW stopBaseW eaW saW ebW sbW : Word bits}
    (hA : s.data[scA]? = some aW) (hB : s.data[scB]? = some bW)
    (hE : input.words[hdrEntryBase]? = some entryBaseW)
    (hS : input.words[hdrStopBase]? = some stopBaseW)
    (hEa : input.words[entryBaseW.val + aW.val]? = some eaW)
    (hSa : input.words[stopBaseW.val + aW.val]? = some saW)
    (hEb : input.words[entryBaseW.val + bW.val]? = some ebW)
    (hSb : input.words[stopBaseW.val + bW.val]? = some sbW)
    (hdataSz : s.data.size = 64) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    if eaW.val ≤ ebW.val ∧ ebW.val < saW.val then
      ∃ t k, k ≤ 26 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offSingle ∧ t.data.size = 64 ∧ t.data[scX]? = some aW ∧ t.data[scT]? = s.data[scT]?
    else if ebW.val ≤ eaW.val ∧ eaW.val < sbW.val then
      ∃ t k, k ≤ 26 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offSingle ∧ t.data.size = 64 ∧ t.data[scX]? = some bW ∧ t.data[scT]? = s.data[scT]?
    else
      ∃ t k, k ≤ 26 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offLCAPrep ∧ t.data = s.data := by
  intro P
  have hf0 := (getElem?_v14_segComp h24 owner (by decide : 0 < segCompSize)).trans rfl
  have hf1 := (getElem?_v14_segComp h24 owner (by decide : 1 < segCompSize)).trans rfl
  have hf2 := (getElem?_v14_segComp h24 owner (by decide : 2 < segCompSize)).trans rfl
  have hf3 := (getElem?_v14_segComp h24 owner (by decide : 3 < segCompSize)).trans rfl
  have hf4 := (getElem?_v14_segComp h24 owner (by decide : 4 < segCompSize)).trans rfl
  have hf5 := (getElem?_v14_segComp h24 owner (by decide : 5 < segCompSize)).trans rfl
  have hf6 := (getElem?_v14_segComp h24 owner (by decide : 6 < segCompSize)).trans rfl
  have hf7 := (getElem?_v14_segComp h24 owner (by decide : 7 < segCompSize)).trans rfl
  have hf8 := (getElem?_v14_segComp h24 owner (by decide : 8 < segCompSize)).trans rfl
  have hf9 := (getElem?_v14_segComp h24 owner (by decide : 9 < segCompSize)).trans rfl
  have hf10 := (getElem?_v14_segComp h24 owner (by decide : 10 < segCompSize)).trans rfl
  have hf11 := (getElem?_v14_segComp h24 owner (by decide : 11 < segCompSize)).trans rfl
  have hf12 := (getElem?_v14_segComp h24 owner (by decide : 12 < segCompSize)).trans rfl
  have hf13 := (getElem?_v14_segComp h24 owner (by decide : 13 < segCompSize)).trans rfl
  have hf14 := (getElem?_v14_segComp h24 owner (by decide : 14 < segCompSize)).trans rfl
  have hf15 := (getElem?_v14_segComp h24 owner (by decide : 15 < segCompSize)).trans rfl
  have hf16 := (getElem?_v14_segComp h24 owner (by decide : 16 < segCompSize)).trans rfl
  have hf17 := (getElem?_v14_segComp h24 owner (by decide : 17 < segCompSize)).trans rfl
  have hf18 := (getElem?_v14_segComp h24 owner (by decide : 18 < segCompSize)).trans rfl
  have hf19 := (getElem?_v14_segComp h24 owner (by decide : 19 < segCompSize)).trans rfl
  have hf20 := (getElem?_v14_segComp h24 owner (by decide : 20 < segCompSize)).trans rfl
  have hf21 := (getElem?_v14_segComp h24 owner (by decide : 21 < segCompSize)).trans rfl
  have hf22 := (getElem?_v14_segComp h24 owner (by decide : 22 < segCompSize)).trans rfl
  have hf23 := (getElem?_v14_segComp h24 owner (by decide : 23 < segCompSize)).trans rfl
  have hf24 := (getElem?_v14_segComp h24 owner (by decide : 24 < segCompSize)).trans rfl
  have hf25 := (getElem?_v14_segComp h24 owner (by decide : 25 < segCompSize)).trans rfl
  have hEaLt : entryBaseW.val + aW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hEa).1 (input.size_eq ▸ hi)
  have hSaLt : stopBaseW.val + aW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hSa).1 (input.size_eq ▸ hi)
  have hEbLt : entryBaseW.val + bW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hEb).1 (input.size_eq ▸ hi)
  have hSbLt : stopBaseW.val + bW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hSb).1 (input.size_eq ▸ hi)
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offComp_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 scA) with pc := s.pc + 1 }
  have hpc1 : s1.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 1 := by simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = scA := by
    change (readReg { writeReg s r5 (wImm h24 scA) with pc := s.pc + 1 } r5).val = scA
    rw [reg_setPC_write_self]; rfl
  have st1 := step_loadData_next (input := input) (by rw [hpc1]; exact hf1)
    (by rw [show s1.data = s.data from rfl, hr5_1]; exact hA)
    (by rw [hpc1]; exact offComp_add_lt h24 owner (by decide))
  let s2 := { writeReg s1 r7 aW with pc := s1.pc + 1 }
  have hpc2 : s2.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 2 := by simp [s2, hpc1]
  have st2 := step_imm_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offComp_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r5 (wImm h24 scB) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 3 := by simp [s3, hpc2]
  have hr5_3 : (readReg s3 r5).val = scB := by
    change (readReg { writeReg s2 r5 (wImm h24 scB) with pc := s2.pc + 1 } r5).val = scB
    rw [reg_setPC_write_self]; rfl
  have st3 := step_loadData_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [show s3.data = s.data from rfl, hr5_3]; exact hB)
    (by rw [hpc3]; exact offComp_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r8 bW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 4 := by simp [s4, hpc3]
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offComp_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r5 (wImm h24 hdrEntryBase) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 5 := by simp [s5, hpc4]
  have hr5_5 : (readReg s5 r5).val = hdrEntryBase := by
    change (readReg { writeReg s4 r5 (wImm h24 hdrEntryBase) with pc := s4.pc + 1 } r5).val = hdrEntryBase
    rw [reg_setPC_write_self]; rfl
  have st5 := step_loadInput_next (input := input) (by rw [hpc5]; exact hf5)
    (by rw [hr5_5]; exact hE)
    (by rw [hpc5]; exact offComp_add_lt h24 owner (by decide))
  let s6 := { writeReg s5 r9 entryBaseW with pc := s5.pc + 1 }
  have hpc6 : s6.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 6 := by simp [s6, hpc5]
  have st6 := step_imm_next (input := input) (by rw [hpc6]; exact hf6)
    (by rw [hpc6]; exact offComp_add_lt h24 owner (by decide))
  let s7 := { writeReg s6 r5 (wImm h24 hdrStopBase) with pc := s6.pc + 1 }
  have hpc7 : s7.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 7 := by simp [s7, hpc6]
  have hr5_7 : (readReg s7 r5).val = hdrStopBase := by
    change (readReg { writeReg s6 r5 (wImm h24 hdrStopBase) with pc := s6.pc + 1 } r5).val = hdrStopBase
    rw [reg_setPC_write_self]; rfl
  have st7 := step_loadInput_next (input := input) (by rw [hpc7]; exact hf7)
    (by rw [hr5_7]; exact hS)
    (by rw [hpc7]; exact offComp_add_lt h24 owner (by decide))
  let s8 := { writeReg s7 r10 stopBaseW with pc := s7.pc + 1 }
  have hpc8 : s8.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 8 := by simp [s8, hpc7]
  have hr7_8 : readReg s8 r7 = aW :=
    (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans (stepReg_self16 s1 s2 r7 aW rfl)
  have hr8_8 : readReg s8 r8 = bW :=
    (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans (stepReg_self16 s3 s4 r8 bW rfl)
  have hr9_8 : readReg s8 r9 = entryBaseW :=
    (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans (stepReg_self16 s5 s6 r9 entryBaseW rfl)
  have hr10_8 : readReg s8 r10 = stopBaseW := stepReg_self16 s7 s8 r10 stopBaseW rfl
  have hadd8 : (add (readReg s8 r9) (readReg s8 r7)).val = entryBaseW.val + aW.val := by
    rw [hr9_8, hr7_8, add_no_wrap _ _ hEaLt]
  have st8 := step_add_next (input := input) (by rw [hpc8]; exact hf8)
    (by rw [hpc8]; exact offComp_add_lt h24 owner (by decide))
  let s9 := { writeReg s8 r11 (add (readReg s8 r9) (readReg s8 r7)) with pc := s8.pc + 1 }
  have hpc9 : s9.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 9 := by simp [s9, hpc8]
  have hr11_9 : (readReg s9 r11).val = entryBaseW.val + aW.val := by
    rw [stepReg_self16 s8 s9 r11 _ rfl]; exact hadd8
  have st9 := step_loadInput_next (input := input) (by rw [hpc9]; exact hf9)
    (by rw [hr11_9]; exact hEa)
    (by rw [hpc9]; exact offComp_add_lt h24 owner (by decide))
  let s10 := { writeReg s9 r11 eaW with pc := s9.pc + 1 }
  have hpc10 : s10.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 10 := by simp [s10, hpc9]
  have hr7_10 : readReg s10 r7 = aW :=
    (stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)).trans hr7_8
  have hr10_10 : readReg s10 r10 = stopBaseW :=
    (stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)).trans hr10_8
  have hadd10 : (add (readReg s10 r10) (readReg s10 r7)).val = stopBaseW.val + aW.val := by
    rw [hr10_10, hr7_10, add_no_wrap _ _ hSaLt]
  have st10 := step_add_next (input := input) (by rw [hpc10]; exact hf10)
    (by rw [hpc10]; exact offComp_add_lt h24 owner (by decide))
  let s11 := { writeReg s10 r12 (add (readReg s10 r10) (readReg s10 r7)) with pc := s10.pc + 1 }
  have hpc11 : s11.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 11 := by simp [s11, hpc10]
  have hr12_11 : (readReg s11 r12).val = stopBaseW.val + aW.val := by
    rw [stepReg_self16 s10 s11 r12 _ rfl]; exact hadd10
  have st11 := step_loadInput_next (input := input) (by rw [hpc11]; exact hf11)
    (by rw [hr12_11]; exact hSa)
    (by rw [hpc11]; exact offComp_add_lt h24 owner (by decide))
  let s12 := { writeReg s11 r12 saW with pc := s11.pc + 1 }
  have hpc12 : s12.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 12 := by simp [s12, hpc11]
  have hr8_12 : readReg s12 r8 = bW :=
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)).trans hr8_8
  have hr9_12 : readReg s12 r9 = entryBaseW :=
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)).trans hr9_8
  have hadd12 : (add (readReg s12 r9) (readReg s12 r8)).val = entryBaseW.val + bW.val := by
    rw [hr9_12, hr8_12, add_no_wrap _ _ hEbLt]
  have st12 := step_add_next (input := input) (by rw [hpc12]; exact hf12)
    (by rw [hpc12]; exact offComp_add_lt h24 owner (by decide))
  let s13 := { writeReg s12 r13 (add (readReg s12 r9) (readReg s12 r8)) with pc := s12.pc + 1 }
  have hpc13 : s13.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 13 := by simp [s13, hpc12]
  have hr13_13 : (readReg s13 r13).val = entryBaseW.val + bW.val := by
    rw [stepReg_self16 s12 s13 r13 _ rfl]; exact hadd12
  have st13 := step_loadInput_next (input := input) (by rw [hpc13]; exact hf13)
    (by rw [hr13_13]; exact hEb)
    (by rw [hpc13]; exact offComp_add_lt h24 owner (by decide))
  let s14 := { writeReg s13 r13 ebW with pc := s13.pc + 1 }
  have hpc14 : s14.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 14 := by simp [s14, hpc13]
  have hr8_14 : readReg s14 r8 = bW :=
    (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans hr8_12
  have hr10_14 : readReg s14 r10 = stopBaseW :=
    (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr10_10
  have hadd14 : (add (readReg s14 r10) (readReg s14 r8)).val = stopBaseW.val + bW.val := by
    rw [hr10_14, hr8_14, add_no_wrap _ _ hSbLt]
  have st14 := step_add_next (input := input) (by rw [hpc14]; exact hf14)
    (by rw [hpc14]; exact offComp_add_lt h24 owner (by decide))
  let s15 := { writeReg s14 r14 (add (readReg s14 r10) (readReg s14 r8)) with pc := s14.pc + 1 }
  have hpc15 : s15.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 15 := by simp [s15, hpc14]
  have hr14_15 : (readReg s15 r14).val = stopBaseW.val + bW.val := by
    rw [stepReg_self16 s14 s15 r14 _ rfl]; exact hadd14
  have st15 := step_loadInput_next (input := input) (by rw [hpc15]; exact hf15)
    (by rw [hr14_15]; exact hSb)
    (by rw [hpc15]; exact offComp_add_lt h24 owner (by decide))
  let s16 := { writeReg s15 r14 sbW with pc := s15.pc + 1 }
  have hpc16 : s16.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 16 := by simp [s16, hpc15]
  have hr7_16 : readReg s16 r7 = aW :=
    (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr7_10
  have hr8_16 : readReg s16 r8 = bW :=
    (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans hr8_14
  have hr11_16 : readReg s16 r11 = eaW :=
    (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans (stepReg_self16 s9 s10 r11 eaW rfl)
  have hr12_16 : readReg s16 r12 = saW :=
    (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans (stepReg_self16 s11 s12 r12 saW rfl)
  have hr13_16 : readReg s16 r13 = ebW :=
    (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans (stepReg_self16 s13 s14 r13 ebW rfl)
  have hr14_16 : readReg s16 r14 = sbW := stepReg_self16 s15 s16 r14 sbW rfl
  have hdata16 : s16.data = s.data :=
    (data_write_setPC16 s15 _ _ _).trans <| (data_write_setPC16 s14 _ _ _).trans <|
    (data_write_setPC16 s13 _ _ _).trans <| (data_write_setPC16 s12 _ _ _).trans <|
    (data_write_setPC16 s11 _ _ _).trans <| (data_write_setPC16 s10 _ _ _).trans <|
    (data_write_setPC16 s9 _ _ _).trans <| (data_write_setPC16 s8 _ _ _).trans <|
    (data_write_setPC16 s7 _ _ _).trans <| (data_write_setPC16 s6 _ _ _).trans <|
    (data_write_setPC16 s5 _ _ _).trans <| (data_write_setPC16 s4 _ _ _).trans <|
    (data_write_setPC16 s3 _ _ _).trans <| (data_write_setPC16 s2 _ _ _).trans <|
    (data_write_setPC16 s1 _ _ _).trans (data_write_setPC16 s _ _ _)
  have h16 : Steps (v14QueryArray bits h24 owner) input 16 s s16 :=
    Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3
      (Steps.cons st4 (Steps.cons st5 (Steps.cons st6 (Steps.cons st7
        (Steps.cons st8 (Steps.cons st9 (Steps.cons st10 (Steps.cons st11
          (Steps.cons st12 (Steps.cons st13 (Steps.cons st14 (Steps.cons st15 (.zero _))))))))))))))))
  have st16 := step_branchLt_next (input := input) (by rw [hpc16]; exact hf16) (by
    split <;> exact offComp_add_lt h24 owner (by decide))
  have after21 {k21 : Nat} (hk21 : k21 ≤ 21)
      (h21 : Steps (v14QueryArray bits h24 owner) input k21 s
        { s16 with pc := (computeLayoutPCs bits h24 owner.codeLen).offComp + 21 }) :
      if ebW.val ≤ eaW.val ∧ eaW.val < sbW.val then
        ∃ t k, k ≤ 26 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
          t.pc = P.offSingle ∧ t.data.size = 64 ∧ t.data[scX]? = some bW ∧ t.data[scT]? = s.data[scT]?
      else
        ∃ t k, k ≤ 26 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
          t.pc = P.offLCAPrep ∧ t.data = s.data := by
    let s21 := { s16 with pc := (computeLayoutPCs bits h24 owner.codeLen).offComp + 21 }
    have hpc21 : s21.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 21 := rfl
    have st21 := step_branchLt_next (input := input) (by rw [hpc21]; exact hf21) (by
      split <;> exact offComp_add_lt h24 owner (by decide))
    by_cases hlt21 : eaW.val < ebW.val
    · have hno : ¬ (ebW.val ≤ eaW.val ∧ eaW.val < sbW.val) := by omega
      simp only [hno, ↓reduceIte]
      have hltb21 : ltb (readReg s21 r11) (readReg s21 r13) = true := by
        change ltb (readReg s16 r11) (readReg s16 r13) = true
        rw [hr11_16, hr13_16, ltb]; exact decide_eq_true hlt21
      rw [hltb21] at st21
      have hpcLCA : P.offComp + 26 = P.offLCAPrep := rfl
      exact ⟨_, k21 + 1, by omega, h21.append (Steps.cons st21 (.zero _)), hpcLCA, hdata16⟩
    · have hltb21 : ltb (readReg s21 r11) (readReg s21 r13) = false := by
        change ltb (readReg s16 r11) (readReg s16 r13) = false
        rw [hr11_16, hr13_16, ltb]; exact decide_eq_false hlt21
      rw [hltb21] at st21
      let s22 := { s21 with pc := (computeLayoutPCs bits h24 owner.codeLen).offComp + 22 }
      have hpc22 : s22.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 22 := rfl
      have st22 := step_branchLt_next (input := input) (by rw [hpc22]; exact hf22) (by
        split <;> exact offComp_add_lt h24 owner (by decide))
      by_cases hlt22 : eaW.val < sbW.val
      · have hyes : ebW.val ≤ eaW.val ∧ eaW.val < sbW.val := by omega
        split
        case isFalse hno => exact absurd hyes hno
        case isTrue _ =>
        have hltb22 : ltb (readReg s22 r11) (readReg s22 r14) = true := by
          change ltb (readReg s16 r11) (readReg s16 r14) = true
          rw [hr11_16, hr14_16, ltb]; exact decide_eq_true hlt22
        rw [hltb22] at st22
        let s23 := { s22 with pc := (computeLayoutPCs bits h24 owner.codeLen).offComp + 23 }
        have hpc23 : s23.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 23 := rfl
        have st23 := step_imm_next (input := input) (by rw [hpc23]; exact hf23)
          (by rw [hpc23]; exact offComp_add_lt h24 owner (by decide))
        let s24 := { writeReg s23 r5 (wImm h24 scX) with pc := s23.pc + 1 }
        have hpc24 : s24.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 24 := by simp [s24, hpc23]
        have hr5_24 : (readReg s24 r5).val = scX := by
          rw [stepReg_self16 s23 s24 r5 _ rfl]; rfl
        have hdata24 : s24.data = s.data :=
          (data_write_setPC16 s23 _ _ _).trans <| (data_setPC16 s22 _).trans <|
          (data_setPC16 s21 _).trans <| (data_setPC16 s16 _).trans hdata16
        have hidx24 : (readReg s24 r5).val < s24.data.size := by
          rw [hr5_24, hdata24, hdataSz]; decide
        have st24 := step_storeData_next (input := input) (by rw [hpc24]; exact hf24) hidx24
          (by rw [hpc24]; exact offComp_add_lt h24 owner (by decide))
        let s25 := { s24 with
          pc := s24.pc + 1
          data := s24.data.set (readReg s24 r5).val (readReg s24 r8) hidx24
          data_size := by simp only [Array.size_set, s24.data_size] }
        have hpc25 : s25.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 25 := by simp [s25, hpc24]
        have st25 := step_goto_next (input := input) (by rw [hpc25]; exact hf25) (offSingle_lt_size h24 owner)
        have hr8_24 : readReg s24 r8 = bW :=
          (stepReg_eq16 s23 s24 r5 r8 _ rfl (by decide)).trans <|
          (stepReg_same16 s22 s23 r8 rfl).trans <|
          (stepReg_same16 s21 s22 r8 rfl).trans <|
          (stepReg_same16 s16 s21 r8 rfl).trans hr8_16
        refine ⟨_, k21 + 5, by omega,
          h21.append (Steps.cons st21 (Steps.cons st22 (Steps.cons st23 (Steps.cons st24 (Steps.cons st25 (.zero _)))))),
          rfl, ?_, ?_, ?_⟩
        · change (s24.data.set _ _ hidx24).size = 64
          rw [Array.size_set, hdata24, hdataSz]
        · change (s24.data.set _ _ hidx24)[scX]? = some bW
          rw [getElem?_set_if, hr5_24, hr8_24]; simp only [↓reduceIte]
        · change (s24.data.set _ _ hidx24)[scT]? = s.data[scT]?
          rw [getElem?_set_ne (by rw [hr5_24]; decide), hdata24]
      · have hno : ¬ (ebW.val ≤ eaW.val ∧ eaW.val < sbW.val) := by omega
        simp only [hno, ↓reduceIte]
        have hltb22 : ltb (readReg s22 r11) (readReg s22 r14) = false := by
          change ltb (readReg s16 r11) (readReg s16 r14) = false
          rw [hr11_16, hr14_16, ltb]; exact decide_eq_false hlt22
        rw [hltb22] at st22
        have hpcLCA : P.offComp + 26 = P.offLCAPrep := rfl
        exact ⟨_, k21 + 2, by omega, h21.append (Steps.cons st21 (Steps.cons st22 (.zero _))), hpcLCA, hdata16⟩
  by_cases hlt16 : ebW.val < eaW.val
  · have hno : ¬ (eaW.val ≤ ebW.val ∧ ebW.val < saW.val) := by omega
    simp only [hno, ↓reduceIte]
    have hltb16 : ltb (readReg s16 r13) (readReg s16 r11) = true := by
      rw [hr13_16, hr11_16, ltb]; exact decide_eq_true hlt16
    rw [hltb16] at st16
    exact after21 (by omega) (h16.append (Steps.cons st16 (.zero _)))
  · have hltb16 : ltb (readReg s16 r13) (readReg s16 r11) = false := by
      rw [hr13_16, hr11_16, ltb]; exact decide_eq_false hlt16
    rw [hltb16] at st16
    let s17 := { s16 with pc := (computeLayoutPCs bits h24 owner.codeLen).offComp + 17 }
    have hpc17 : s17.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 17 := rfl
    have st17 := step_branchLt_next (input := input) (by rw [hpc17]; exact hf17) (by
      split <;> exact offComp_add_lt h24 owner (by decide))
    by_cases hlt17 : ebW.val < saW.val
    · have hyes : eaW.val ≤ ebW.val ∧ ebW.val < saW.val := by omega
      split
      case isFalse hno => exact absurd hyes hno
      case isTrue _ =>
      have hltb17 : ltb (readReg s17 r13) (readReg s17 r12) = true := by
        change ltb (readReg s16 r13) (readReg s16 r12) = true
        rw [hr13_16, hr12_16, ltb]; exact decide_eq_true hlt17
      rw [hltb17] at st17
      let s18 := { s17 with pc := (computeLayoutPCs bits h24 owner.codeLen).offComp + 18 }
      have hpc18 : s18.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 18 := rfl
      have st18 := step_imm_next (input := input) (by rw [hpc18]; exact hf18)
        (by rw [hpc18]; exact offComp_add_lt h24 owner (by decide))
      let s19 := { writeReg s18 r5 (wImm h24 scX) with pc := s18.pc + 1 }
      have hpc19 : s19.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 19 := by simp [s19, hpc18]
      have hr5_19 : (readReg s19 r5).val = scX := by
        rw [stepReg_self16 s18 s19 r5 _ rfl]; rfl
      have hdata19 : s19.data = s.data :=
        (data_write_setPC16 s18 _ _ _).trans <| (data_setPC16 s17 _).trans <|
        (data_setPC16 s16 _).trans hdata16
      have hidx19 : (readReg s19 r5).val < s19.data.size := by
        rw [hr5_19, hdata19, hdataSz]; decide
      have st19 := step_storeData_next (input := input) (by rw [hpc19]; exact hf19) hidx19
        (by rw [hpc19]; exact offComp_add_lt h24 owner (by decide))
      let s20 := { s19 with
        pc := s19.pc + 1
        data := s19.data.set (readReg s19 r5).val (readReg s19 r7) hidx19
        data_size := by simp only [Array.size_set, s19.data_size] }
      have hpc20 : s20.pc = (computeLayoutPCs bits h24 owner.codeLen).offComp + 20 := by simp [s20, hpc19]
      have st20 := step_goto_next (input := input) (by rw [hpc20]; exact hf20) (offSingle_lt_size h24 owner)
      have hr7_19 : readReg s19 r7 = aW :=
        (stepReg_eq16 s18 s19 r5 r7 _ rfl (by decide)).trans <|
        (stepReg_same16 s17 s18 r7 rfl).trans <|
        (stepReg_same16 s16 s17 r7 rfl).trans hr7_16
      refine ⟨_, 21, by omega,
        h16.append (Steps.cons st16 (Steps.cons st17 (Steps.cons st18 (Steps.cons st19 (Steps.cons st20 (.zero _)))))),
        rfl, ?_, ?_, ?_⟩
      · change (s19.data.set _ _ hidx19).size = 64
        rw [Array.size_set, hdata19, hdataSz]
      · change (s19.data.set _ _ hidx19)[scX]? = some aW
        rw [getElem?_set_if, hr5_19, hr7_19]; simp only [↓reduceIte]
      · change (s19.data.set _ _ hidx19)[scT]? = s.data[scT]?
        rw [getElem?_set_ne (by rw [hr5_19]; decide), hdata19]
    · have hno : ¬ (eaW.val ≤ ebW.val ∧ ebW.val < saW.val) := by omega
      simp only [hno, ↓reduceIte]
      have hltb17 : ltb (readReg s17 r13) (readReg s17 r12) = false := by
        change ltb (readReg s16 r13) (readReg s16 r12) = false
        rw [hr13_16, hr12_16, ltb]; exact decide_eq_false hlt17
      rw [hltb17] at st17
      exact after21 (by omega) (h16.append (Steps.cons st16 (Steps.cons st17 (.zero _))))

private theorem run_segLCAPrep_1 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offLCAPrep)
    {aW bW gtW fW : Word bits}
    (hA : s.data[scA]? = some aW) (hB : s.data[scB]? = some bW)
    (hGT : input.words[hdrGlobalTreeBase]? = some gtW)
    (hF : input.words[hdrFirstBase]? = some fW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ s8, Steps (v14QueryArray bits h24 owner) input 8 s s8 ∧
      s8.pc = P.offLCAPrep + 8 ∧ s8.data = s.data ∧
      readReg s8 r15 = gtW ∧ readReg s8 r10 = aW ∧
      readReg s8 r11 = bW ∧ readReg s8 r2 = fW := by
  intro P
  have hf0 := (getElem?_v14_segLCAPrep h24 owner (by decide : 0 < segLCAPrepSize)).trans rfl
  have hf1 := (getElem?_v14_segLCAPrep h24 owner (by decide : 1 < segLCAPrepSize)).trans rfl
  have hf2 := (getElem?_v14_segLCAPrep h24 owner (by decide : 2 < segLCAPrepSize)).trans rfl
  have hf3 := (getElem?_v14_segLCAPrep h24 owner (by decide : 3 < segLCAPrepSize)).trans rfl
  have hf4 := (getElem?_v14_segLCAPrep h24 owner (by decide : 4 < segLCAPrepSize)).trans rfl
  have hf5 := (getElem?_v14_segLCAPrep h24 owner (by decide : 5 < segLCAPrepSize)).trans rfl
  have hf6 := (getElem?_v14_segLCAPrep h24 owner (by decide : 6 < segLCAPrepSize)).trans rfl
  have hf7 := (getElem?_v14_segLCAPrep h24 owner (by decide : 7 < segLCAPrepSize)).trans rfl
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 hdrGlobalTreeBase) with pc := s.pc + 1 }
  have hpc1 : s1.pc = P.offLCAPrep + 1 := by dsimp [P]; simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = hdrGlobalTreeBase := by
    rw [stepReg_self16 s s1 r5 _ rfl]; rfl
  have st1 := step_loadInput_next (input := input) (by rw [hpc1]; exact hf1)
    (by rw [hr5_1]; exact hGT) (by rw [hpc1]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s2 := { writeReg s1 r15 gtW with pc := s1.pc + 1 }
  have hpc2 : s2.pc = P.offLCAPrep + 2 := by simp [s2, hpc1]
  have hr15_2 : readReg s2 r15 = gtW := stepReg_self16 s1 s2 r15 gtW rfl
  have st2 := step_imm_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r5 (wImm h24 scA) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = P.offLCAPrep + 3 := by simp [s3, hpc2]
  have hr5_3 : (readReg s3 r5).val = scA := by
    rw [stepReg_self16 s2 s3 r5 _ rfl]; rfl
  have st3 := step_loadData_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [show s3.data = s.data from rfl, hr5_3]; exact hA)
    (by rw [hpc3]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r10 aW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = P.offLCAPrep + 4 := by simp [s4, hpc3]
  have hr10_4 : readReg s4 r10 = aW := stepReg_self16 s3 s4 r10 aW rfl
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r5 (wImm h24 scB) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = P.offLCAPrep + 5 := by simp [s5, hpc4]
  have hr5_5 : (readReg s5 r5).val = scB := by
    rw [stepReg_self16 s4 s5 r5 _ rfl]; rfl
  have st5 := step_loadData_next (input := input) (by rw [hpc5]; exact hf5)
    (by rw [show s5.data = s.data from rfl, hr5_5]; exact hB)
    (by rw [hpc5]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s6 := { writeReg s5 r11 bW with pc := s5.pc + 1 }
  have hpc6 : s6.pc = P.offLCAPrep + 6 := by simp [s6, hpc5]
  have hr11_6 : readReg s6 r11 = bW := stepReg_self16 s5 s6 r11 bW rfl
  have st6 := step_imm_next (input := input) (by rw [hpc6]; exact hf6)
    (by rw [hpc6]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s7 := { writeReg s6 r5 (wImm h24 hdrFirstBase) with pc := s6.pc + 1 }
  have hpc7 : s7.pc = P.offLCAPrep + 7 := by simp [s7, hpc6]
  have hr5_7 : (readReg s7 r5).val = hdrFirstBase := by
    rw [stepReg_self16 s6 s7 r5 _ rfl]; rfl
  have st7 := step_loadInput_next (input := input) (by rw [hpc7]; exact hf7)
    (by rw [hr5_7]; exact hF) (by rw [hpc7]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s8 := { writeReg s7 r2 fW with pc := s7.pc + 1 }
  have hpc8 : s8.pc = P.offLCAPrep + 8 := by simp [s8, hpc7]
  refine ⟨s8, Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3
    (Steps.cons st4 (Steps.cons st5 (Steps.cons st6 (Steps.cons st7 (.zero _)))))))),
    hpc8, rfl, ?_, ?_, ?_, ?_⟩
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans hr15_2
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans hr10_4
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans hr11_6
  · exact stepReg_self16 s7 s8 r2 fW rfl

private theorem run_segLCAPrep_2 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s8 : State (layout16 bits inputCap workCap hi hw)}
    (hpc8 : s8.pc = (computeLayoutPCs bits h24 owner.codeLen).offLCAPrep + 8)
    {vW oW mW cW tdW : Word bits}
    (hV : input.words[hdrVisitBase]? = some vW)
    (hO : input.words[hdrEulerOwner]? = some oW)
    (hM : input.words[hdrMicroBase]? = some mW)
    (hC : input.words[hdrEulerControl]? = some cW)
    (hTD : input.words[hdrTourDepth]? = some tdW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ t, Steps (v14QueryArray bits h24 owner) input 10 s8 t ∧
      t.pc = P.offLCA ∧ t.data = s8.data ∧
      readReg t r15 = readReg s8 r15 ∧ readReg t r10 = readReg s8 r10 ∧
      readReg t r11 = readReg s8 r11 ∧ readReg t r2 = readReg s8 r2 ∧
      readReg t r3 = vW ∧ readReg t r0 = oW ∧
      readReg t r12 = mW ∧ readReg t r13 = cW ∧ readReg t r14 = tdW := by
  intro P
  have hf8 := (getElem?_v14_segLCAPrep h24 owner (by decide : 8 < segLCAPrepSize)).trans rfl
  have hf9 := (getElem?_v14_segLCAPrep h24 owner (by decide : 9 < segLCAPrepSize)).trans rfl
  have hf10 := (getElem?_v14_segLCAPrep h24 owner (by decide : 10 < segLCAPrepSize)).trans rfl
  have hf11 := (getElem?_v14_segLCAPrep h24 owner (by decide : 11 < segLCAPrepSize)).trans rfl
  have hf12 := (getElem?_v14_segLCAPrep h24 owner (by decide : 12 < segLCAPrepSize)).trans rfl
  have hf13 := (getElem?_v14_segLCAPrep h24 owner (by decide : 13 < segLCAPrepSize)).trans rfl
  have hf14 := (getElem?_v14_segLCAPrep h24 owner (by decide : 14 < segLCAPrepSize)).trans rfl
  have hf15 := (getElem?_v14_segLCAPrep h24 owner (by decide : 15 < segLCAPrepSize)).trans rfl
  have hf16 := (getElem?_v14_segLCAPrep h24 owner (by decide : 16 < segLCAPrepSize)).trans rfl
  have hf17 := (getElem?_v14_segLCAPrep h24 owner (by decide : 17 < segLCAPrepSize)).trans rfl
  have st8 := step_imm_next (input := input) (by rw [hpc8]; exact hf8)
    (by rw [hpc8]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s9 := { writeReg s8 r5 (wImm h24 hdrVisitBase) with pc := s8.pc + 1 }
  have hpc9 : s9.pc = P.offLCAPrep + 9 := by dsimp [P]; simp [s9, hpc8]
  have hr5_9 : (readReg s9 r5).val = hdrVisitBase := by
    rw [stepReg_self16 s8 s9 r5 _ rfl]; rfl
  have st9 := step_loadInput_next (input := input) (by rw [hpc9]; exact hf9)
    (by rw [hr5_9]; exact hV) (by rw [hpc9]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s10 := { writeReg s9 r3 vW with pc := s9.pc + 1 }
  have hpc10 : s10.pc = P.offLCAPrep + 10 := by simp [s10, hpc9]
  have hr3_10 : readReg s10 r3 = vW := stepReg_self16 s9 s10 r3 vW rfl
  have st10 := step_imm_next (input := input) (by rw [hpc10]; exact hf10)
    (by rw [hpc10]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s11 := { writeReg s10 r5 (wImm h24 hdrEulerOwner) with pc := s10.pc + 1 }
  have hpc11 : s11.pc = P.offLCAPrep + 11 := by simp [s11, hpc10]
  have hr5_11 : (readReg s11 r5).val = hdrEulerOwner := by
    rw [stepReg_self16 s10 s11 r5 _ rfl]; rfl
  have st11 := step_loadInput_next (input := input) (by rw [hpc11]; exact hf11)
    (by rw [hr5_11]; exact hO) (by rw [hpc11]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s12 := { writeReg s11 r0 oW with pc := s11.pc + 1 }
  have hpc12 : s12.pc = P.offLCAPrep + 12 := by simp [s12, hpc11]
  have hr0_12 : readReg s12 r0 = oW := stepReg_self16 s11 s12 r0 oW rfl
  have st12 := step_imm_next (input := input) (by rw [hpc12]; exact hf12)
    (by rw [hpc12]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s13 := { writeReg s12 r5 (wImm h24 hdrMicroBase) with pc := s12.pc + 1 }
  have hpc13 : s13.pc = P.offLCAPrep + 13 := by simp [s13, hpc12]
  have hr5_13 : (readReg s13 r5).val = hdrMicroBase := by
    rw [stepReg_self16 s12 s13 r5 _ rfl]; rfl
  have st13 := step_loadInput_next (input := input) (by rw [hpc13]; exact hf13)
    (by rw [hr5_13]; exact hM) (by rw [hpc13]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s14 := { writeReg s13 r12 mW with pc := s13.pc + 1 }
  have hpc14 : s14.pc = P.offLCAPrep + 14 := by simp [s14, hpc13]
  have hr12_14 : readReg s14 r12 = mW := stepReg_self16 s13 s14 r12 mW rfl
  have st14 := step_imm_next (input := input) (by rw [hpc14]; exact hf14)
    (by rw [hpc14]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s15 := { writeReg s14 r5 (wImm h24 hdrEulerControl) with pc := s14.pc + 1 }
  have hpc15 : s15.pc = P.offLCAPrep + 15 := by simp [s15, hpc14]
  have hr5_15 : (readReg s15 r5).val = hdrEulerControl := by
    rw [stepReg_self16 s14 s15 r5 _ rfl]; rfl
  have st15 := step_loadInput_next (input := input) (by rw [hpc15]; exact hf15)
    (by rw [hr5_15]; exact hC) (by rw [hpc15]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s16 := { writeReg s15 r13 cW with pc := s15.pc + 1 }
  have hpc16 : s16.pc = P.offLCAPrep + 16 := by simp [s16, hpc15]
  have hr13_16 : readReg s16 r13 = cW := stepReg_self16 s15 s16 r13 cW rfl
  have st16 := step_imm_next (input := input) (by rw [hpc16]; exact hf16)
    (by rw [hpc16]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s17 := { writeReg s16 r5 (wImm h24 hdrTourDepth) with pc := s16.pc + 1 }
  have hpc17 : s17.pc = P.offLCAPrep + 17 := by simp [s17, hpc16]
  have hr5_17 : (readReg s17 r5).val = hdrTourDepth := by
    rw [stepReg_self16 s16 s17 r5 _ rfl]; rfl
  have st17 := step_loadInput_next (input := input) (by rw [hpc17]; exact hf17)
    (by rw [hr5_17]; exact hTD) (by rw [hpc17]; exact offLCAPrep_add_lt h24 owner (by decide))
  let s18 := { writeReg s17 r14 tdW with pc := s17.pc + 1 }
  have hpc18 : s18.pc = P.offLCA := by change s17.pc + 1 = P.offLCA; rw [hpc17]; rfl
  refine ⟨s18, Steps.cons st8 (Steps.cons st9 (Steps.cons st10 (Steps.cons st11
    (Steps.cons st12 (Steps.cons st13 (Steps.cons st14 (Steps.cons st15
      (Steps.cons st16 (Steps.cons st17 (.zero _)))))))))),
    hpc18, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (stepReg_eq16_pair (s₀ := s16) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
      stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)
  · exact (stepReg_eq16_pair (s₀ := s16) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
      stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)
  · exact (stepReg_eq16_pair (s₀ := s16) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
      stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)
  · exact (stepReg_eq16_pair (s₀ := s16) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
      stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)
  · exact (stepReg_eq16_pair (s₀ := s16) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr3_10
  · exact (stepReg_eq16_pair (s₀ := s16) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans hr0_12
  · exact (stepReg_eq16_pair (s₀ := s16) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans hr12_14
  · exact (stepReg_eq16_pair (s₀ := s16) rfl rfl (by decide) (by decide)).trans hr13_16
  · exact stepReg_self16 s17 s18 r14 tdW rfl

private theorem run_segLCAPrep {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offLCAPrep)
    {aW bW gtW fW vW oW mW cW tdW : Word bits}
    (hA : s.data[scA]? = some aW) (hB : s.data[scB]? = some bW)
    (hGT : input.words[hdrGlobalTreeBase]? = some gtW)
    (hF : input.words[hdrFirstBase]? = some fW)
    (hV : input.words[hdrVisitBase]? = some vW)
    (hO : input.words[hdrEulerOwner]? = some oW)
    (hM : input.words[hdrMicroBase]? = some mW)
    (hC : input.words[hdrEulerControl]? = some cW)
    (hTD : input.words[hdrTourDepth]? = some tdW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ t, Steps (v14QueryArray bits h24 owner) input 18 s t ∧
      t.pc = P.offLCA ∧ t.data = s.data ∧
      readReg t r15 = gtW ∧ readReg t r10 = aW ∧ readReg t r11 = bW ∧
      readReg t r2 = fW ∧ readReg t r3 = vW ∧ readReg t r0 = oW ∧
      readReg t r12 = mW ∧ readReg t r13 = cW ∧ readReg t r14 = tdW := by
  obtain ⟨s8, h1, hpc8, hdata8, hr15, hr10, hr11, hr2⟩ :=
    run_segLCAPrep_1 h24 owner hpc hA hB hGT hF
  obtain ⟨t, h2, hpct, hdatat, hr15t, hr10t, hr11t, hr2t, hr3, hr0, hr12, hr13, hr14⟩ :=
    run_segLCAPrep_2 h24 owner hpc8 hV hO hM hC hTD
  exact ⟨t, h1.append h2, hpct, hdatat.trans hdata8, hr15t.trans hr15,
    hr10t.trans hr10, hr11t.trans hr11, hr2t.trans hr2, hr3, hr0, hr12, hr13, hr14⟩

private theorem run_segCheckD_tail23 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s23 : State (layout16 bits inputCap workCap hi hw)}
    (hpc23 : s23.pc = (computeLayoutPCs bits h24 owner.codeLen).offCheckD + 23)
    (hdataSz : s23.data.size = 64)
    {aW thW : Word bits}
    (hA : s23.data[scA]? = some aW)
    (hTh : input.words[hdrTreeHeader]? = some thW)
    (hDepSucc : (readReg s23 r14).val + 1 < 2 ^ bits)
    (hOne : readReg s23 r5 = oneW h24) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ t, Steps (v14QueryArray bits h24 owner) input 7 s23 t ∧
      t.pc = P.offLAu ∧ t.data.size = 64 ∧
      readReg t r15 = readReg s23 r15 ∧
      readReg t r3 = aW ∧
      (readReg t r14).val = (readReg s23 r14).val + 1 ∧
      readReg t r13 = thW ∧
      t.data[scD]? = s23.data[scD]? ∧
      t.data[scH]? = some (readReg t r14) ∧
      t.data[scA]? = some aW ∧
      t.data[scB]? = s23.data[scB]? ∧
      t.data[scT]? = s23.data[scT]? ∧
      t.data[scTag]? = s23.data[scTag]? := by
  intro P
  have hf23 := (getElem?_v14_segCheckD h24 owner (by decide : 23 < segCheckDSize)).trans rfl
  have hf24 := (getElem?_v14_segCheckD h24 owner (by decide : 24 < segCheckDSize)).trans rfl
  have hf25 := (getElem?_v14_segCheckD h24 owner (by decide : 25 < segCheckDSize)).trans rfl
  have hf26 := (getElem?_v14_segCheckD h24 owner (by decide : 26 < segCheckDSize)).trans rfl
  have hf27 := (getElem?_v14_segCheckD h24 owner (by decide : 27 < segCheckDSize)).trans rfl
  have hf28 := (getElem?_v14_segCheckD h24 owner (by decide : 28 < segCheckDSize)).trans rfl
  have hf29 := (getElem?_v14_segCheckD h24 owner (by decide : 29 < segCheckDSize)).trans rfl
  let hW := add (readReg s23 r14) (readReg s23 r5)
  have hhW : hW.val = (readReg s23 r14).val + 1 := by
    dsimp [hW]; rw [hOne, add_no_wrap _ _ (by simp [oneW, wImm]; exact hDepSucc)]
    simp [oneW, wImm]
  have st23 := step_add_next (input := input) (by rw [hpc23]; exact hf23)
    (by rw [hpc23]; exact offCheckD_add_lt h24 owner (by decide))
  let s24 := { writeReg s23 r14 hW with pc := s23.pc + 1 }
  have hpc24 : s24.pc = P.offCheckD + 24 := by dsimp [P]; simp [s24, hpc23]
  have st24 := step_imm_next (input := input) (by rw [hpc24]; exact hf24)
    (by rw [hpc24]; exact offCheckD_add_lt h24 owner (by decide))
  let s25 := { writeReg s24 r5 (wImm h24 scH) with pc := s24.pc + 1 }
  have hpc25 : s25.pc = P.offCheckD + 25 := by simp [s25, hpc24]
  have hr5_25 : (readReg s25 r5).val = scH := by
    rw [stepReg_self16 s24 s25 r5 _ rfl]; rfl
  have hdata25 : s25.data = s23.data := rfl
  have hidx25 : (readReg s25 r5).val < s25.data.size := by
    rw [hr5_25, hdata25, hdataSz]; decide
  have st25 := step_storeData_next (input := input) (by rw [hpc25]; exact hf25) hidx25
    (by rw [hpc25]; exact offCheckD_add_lt h24 owner (by decide))
  let s26 := { s25 with
    pc := s25.pc + 1
    data := s25.data.set (readReg s25 r5).val (readReg s25 r14) hidx25
    data_size := by simp only [Array.size_set, s25.data_size] }
  have hpc26 : s26.pc = P.offCheckD + 26 := by simp [s26, hpc25]
  have st26 := step_imm_next (input := input) (by rw [hpc26]; exact hf26)
    (by rw [hpc26]; exact offCheckD_add_lt h24 owner (by decide))
  let s27 := { writeReg s26 r5 (wImm h24 scA) with pc := s26.pc + 1 }
  have hpc27 : s27.pc = P.offCheckD + 27 := by simp [s27, hpc26]
  have hr5_27 : (readReg s27 r5).val = scA := by
    rw [stepReg_self16 s26 s27 r5 _ rfl]; rfl
  have h26_a : s27.data[scA]? = some aW := by
    change (s25.data.set _ _ hidx25)[scA]? = some aW
    rw [getElem?_set_ne (by rw [hr5_25]; decide), hdata25, hA]
  have st27 := step_loadData_next (input := input) (by rw [hpc27]; exact hf27)
    (by rw [hr5_27]; exact h26_a) (by rw [hpc27]; exact offCheckD_add_lt h24 owner (by decide))
  let s28 := { writeReg s27 r3 aW with pc := s27.pc + 1 }
  have hpc28 : s28.pc = P.offCheckD + 28 := by simp [s28, hpc27]
  have st28 := step_imm_next (input := input) (by rw [hpc28]; exact hf28)
    (by rw [hpc28]; exact offCheckD_add_lt h24 owner (by decide))
  let s29 := { writeReg s28 r5 (wImm h24 hdrTreeHeader) with pc := s28.pc + 1 }
  have hpc29 : s29.pc = P.offCheckD + 29 := by simp [s29, hpc28]
  have hr5_29 : (readReg s29 r5).val = hdrTreeHeader := by
    rw [stepReg_self16 s28 s29 r5 _ rfl]; rfl
  have st29 := step_loadInput_next (input := input) (by rw [hpc29]; exact hf29)
    (by rw [hr5_29]; exact hTh) (by rw [hpc29]; exact offCheckD_add_lt h24 owner (by decide))
  let s30 := { writeReg s29 r13 thW with pc := s29.pc + 1 }
  have hpc30 : s30.pc = P.offLAu := by change s29.pc + 1 = P.offLAu; rw [hpc29]; rfl
  have hr14_25 : readReg s25 r14 = hW :=
    (stepReg_eq16 s24 s25 r5 r14 _ rfl (by decide)).trans (stepReg_self16 s23 s24 r14 hW rfl)
  have hr14_30 : readReg s30 r14 = hW :=
    (stepReg_eq16_pair (s₀ := s28) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s26) rfl rfl (by decide) (by decide)).trans hr14_25
  refine ⟨s30, Steps.cons st23 (Steps.cons st24 (Steps.cons st25 (Steps.cons st26
    (Steps.cons st27 (Steps.cons st28 (Steps.cons st29 (.zero _))))))),
    hpc30, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (s25.data.set _ _ hidx25).size = 64
    rw [Array.size_set, hdata25, hdataSz]
  · exact (stepReg_eq16_pair (s₀ := s28) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s26) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16 s24 s25 r5 r15 _ rfl (by decide)).trans <|
      stepReg_eq16 s23 s24 r14 r15 _ rfl (by decide)
  · exact (stepReg_eq16_pair (s₀ := s28) rfl rfl (by decide) (by decide)).trans
      (stepReg_self16 s27 s28 r3 aW rfl)
  · rw [hr14_30]; exact hhW
  · exact stepReg_self16 s29 s30 r13 thW rfl
  · change (s25.data.set _ _ hidx25)[scD]? = s23.data[scD]?
    rw [getElem?_set_ne (by rw [hr5_25]; decide), hdata25]
  · rw [hr14_30]
    change (s25.data.set _ _ hidx25)[scH]? = some hW
    rw [getElem?_set_if, hr5_25, hr14_25]; simp only [↓reduceIte]
  · rw [show s30.data = s27.data from rfl, h26_a]
  · change (s25.data.set _ _ hidx25)[scB]? = s23.data[scB]?
    rw [getElem?_set_ne (by rw [hr5_25]; decide), hdata25]
  · change (s25.data.set _ _ hidx25)[scT]? = s23.data[scT]?
    rw [getElem?_set_ne (by rw [hr5_25]; decide), hdata25]
  · change (s25.data.set _ _ hidx25)[scTag]? = s23.data[scTag]?
    rw [getElem?_set_ne (by rw [hr5_25]; decide), hdata25]

private theorem run_segCheckD_tail16 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s16 : State (layout16 bits inputCap workCap hi hw)}
    (hpc16 : s16.pc = (computeLayoutPCs bits h24 owner.codeLen).offCheckD + 16)
    (hdataSz : s16.data.size = 64)
    {d0W aW edW sdW etW depthBaseW depDW thW : Word bits}
    (hr0 : readReg s16 r0 = d0W) (hr10 : readReg s16 r10 = edW)
    (hr11 : readReg s16 r11 = sdW) (hr12 : readReg s16 r12 = etW)
    (hA : s16.data[scA]? = some aW)
    (hDep : input.words[hdrDepthBase]? = some depthBaseW)
    (hDepLt : depthBaseW.val + d0W.val < 2 ^ bits)
    (hDepD : input.words[depthBaseW.val + d0W.val]? = some depDW)
    (hTh : input.words[hdrTreeHeader]? = some thW)
    (hDepSucc : depDW.val + 1 < 2 ^ bits) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    if ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val) then
      ∃ t k, k ≤ 2 ∧ Steps (v14QueryArray bits h24 owner) input k s16 t ∧ t.pc = P.offTrue
    else
      ∃ t, Steps (v14QueryArray bits h24 owner) input 14 s16 t ∧
        t.pc = P.offLAu ∧ t.data.size = 64 ∧
        readReg t r15 = readReg s16 r15 ∧
        readReg t r3 = aW ∧
        (readReg t r14).val = depDW.val + 1 ∧
        readReg t r13 = thW ∧
        t.data[scD]? = s16.data[scD]? ∧
        t.data[scH]? = some (readReg t r14) ∧
        t.data[scA]? = some aW ∧
        t.data[scB]? = s16.data[scB]? ∧
        t.data[scT]? = s16.data[scT]? ∧
        t.data[scTag]? = s16.data[scTag]? := by
  intro P
  have hf16 := (getElem?_v14_segCheckD h24 owner (by decide : 16 < segCheckDSize)).trans rfl
  have hf17 := (getElem?_v14_segCheckD h24 owner (by decide : 17 < segCheckDSize)).trans rfl
  have hf18 := (getElem?_v14_segCheckD h24 owner (by decide : 18 < segCheckDSize)).trans rfl
  have hf19 := (getElem?_v14_segCheckD h24 owner (by decide : 19 < segCheckDSize)).trans rfl
  have hf20 := (getElem?_v14_segCheckD h24 owner (by decide : 20 < segCheckDSize)).trans rfl
  have hf21 := (getElem?_v14_segCheckD h24 owner (by decide : 21 < segCheckDSize)).trans rfl
  have hf22 := (getElem?_v14_segCheckD h24 owner (by decide : 22 < segCheckDSize)).trans rfl
  have st16 := step_branchLt_next (input := input) (by rw [hpc16]; exact hf16) (by
    split
    · exact offTrue_lt_size h24 owner
    · exact offCheckD_add_lt h24 owner (by decide))
  by_cases hlt16 : etW.val < edW.val
  · have hcond : ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val) := by omega
    split
    case isFalse hn => exact absurd hcond hn
    case isTrue _ =>
    have hltb16 : ltb (readReg s16 r12) (readReg s16 r10) = true := by
      rw [hr12, hr10, ltb]; exact decide_eq_true hlt16
    rw [hltb16] at st16
    exact ⟨_, 1, by omega, Steps.cons st16 (.zero _), rfl⟩
  · have hltb16 : ltb (readReg s16 r12) (readReg s16 r10) = false := by
      rw [hr12, hr10, ltb]; exact decide_eq_false hlt16
    rw [hltb16] at st16
    let s17 := { s16 with pc := P.offCheckD + 17 }
    have hpc17 : s17.pc = P.offCheckD + 17 := rfl
    have st17 := step_branchLt_next (input := input) (by rw [hpc17]; exact hf17) (by
      split
      · exact offCheckD_add_lt h24 owner (by decide)
      · exact offTrue_lt_size h24 owner)
    by_cases hlt17 : etW.val < sdW.val
    · have hcond : edW.val ≤ etW.val ∧ etW.val < sdW.val := ⟨Nat.le_of_not_lt hlt16, hlt17⟩
      split
      case isTrue hy => exact absurd hcond hy
      case isFalse _ =>
      have hltb17 : ltb (readReg s17 r12) (readReg s17 r11) = true := by
        change ltb (readReg s16 r12) (readReg s16 r11) = true
        rw [hr12, hr11, ltb]; exact decide_eq_true hlt17
      rw [hltb17] at st17
      let s18 := { s17 with pc := P.offCheckD + 18 }
      have hpc18 : s18.pc = P.offCheckD + 18 := rfl
      have st18 := step_imm_next (input := input) (by rw [hpc18]; exact hf18)
        (by rw [hpc18]; exact offCheckD_add_lt h24 owner (by decide))
      let s19 := { writeReg s18 r5 (wImm h24 hdrDepthBase) with pc := s18.pc + 1 }
      have hpc19 : s19.pc = P.offCheckD + 19 := by dsimp [P]
      have hr5_19 : (readReg s19 r5).val = hdrDepthBase := by
        rw [stepReg_self16 s18 s19 r5 _ rfl]; rfl
      have st19 := step_loadInput_next (input := input) (by rw [hpc19]; exact hf19)
        (by rw [hr5_19]; exact hDep) (by rw [hpc19]; exact offCheckD_add_lt h24 owner (by decide))
      let s20 := { writeReg s19 r8 depthBaseW with pc := s19.pc + 1 }
      have hpc20 : s20.pc = P.offCheckD + 20 := by simp [s20, hpc19]
      have hr0_20 : readReg s20 r0 = d0W :=
        (stepReg_eq16_pair (s₀ := s18) rfl rfl (by decide) (by decide)).trans hr0
      have hadd20 : (add (readReg s20 r8) (readReg s20 r0)).val = depthBaseW.val + d0W.val := by
        have hr8 : readReg s20 r8 = depthBaseW := stepReg_self16 s19 s20 r8 depthBaseW rfl
        rw [hr8, hr0_20, add_no_wrap _ _ hDepLt]
      have st20 := step_add_next (input := input) (by rw [hpc20]; exact hf20)
        (by rw [hpc20]; exact offCheckD_add_lt h24 owner (by decide))
      let s21 := { writeReg s20 r8 (add (readReg s20 r8) (readReg s20 r0)) with pc := s20.pc + 1 }
      have hpc21 : s21.pc = P.offCheckD + 21 := by simp [s21, hpc20]
      have hr8_21 : (readReg s21 r8).val = depthBaseW.val + d0W.val := by
        rw [stepReg_self16 s20 s21 r8 _ rfl]; exact hadd20
      have st21 := step_loadInput_next (input := input) (by rw [hpc21]; exact hf21)
        (by rw [hr8_21]; exact hDepD) (by rw [hpc21]; exact offCheckD_add_lt h24 owner (by decide))
      let s22 := { writeReg s21 r14 depDW with pc := s21.pc + 1 }
      have hpc22 : s22.pc = P.offCheckD + 22 := by simp [s22, hpc21]
      have st22 := step_imm_next (input := input) (by rw [hpc22]; exact hf22)
        (by rw [hpc22]; exact offCheckD_add_lt h24 owner (by decide))
      let s23 := { writeReg s22 r5 (oneW h24) with pc := s22.pc + 1 }
      have hpc23 : s23.pc = P.offCheckD + 23 := by simp [s23, hpc22]
      have hr14_23 : readReg s23 r14 = depDW :=
        (stepReg_eq16 s22 s23 r5 r14 _ rfl (by decide)).trans (stepReg_self16 s21 s22 r14 depDW rfl)
      have hr5_23 : readReg s23 r5 = oneW h24 := stepReg_self16 s22 s23 r5 (oneW h24) rfl
      have h16_23 : Steps (v14QueryArray bits h24 owner) input 7 s16 s23 :=
        Steps.cons st16 (Steps.cons st17 (Steps.cons st18 (Steps.cons st19
          (Steps.cons st20 (Steps.cons st21 (Steps.cons st22 (.zero _)))))))
      obtain ⟨t, h23, hpcT, hszT, hr15T, hr3T, hr14T, hr13T, hDT, hHT, hAT, hBT, hTT, hTagT⟩ :=
        run_segCheckD_tail23 h24 owner hpc23 hdataSz hA hTh
          (by rw [hr14_23]; exact hDepSucc) hr5_23
      have hr15_23 : readReg s23 r15 = readReg s16 r15 :=
        (stepReg_eq16 s22 s23 r5 r15 _ rfl (by decide)).trans <|
        (stepReg_eq16 s21 s22 r14 r15 _ rfl (by decide)).trans <|
        (stepReg_eq16 s20 s21 r8 r15 _ rfl (by decide)).trans <|
        (stepReg_eq16_pair (s₀ := s18) rfl rfl (by decide) (by decide)).trans rfl
      exact ⟨t, h16_23.append h23, hpcT, hszT, hr15T.trans hr15_23, hr3T,
        by rw [hr14T, hr14_23], hr13T, hDT, hHT, hAT, hBT, hTT, hTagT⟩
    · have hcond : ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val) := by omega
      split
      case isFalse hn => exact absurd hcond hn
      case isTrue _ =>
      have hltb17 : ltb (readReg s17 r12) (readReg s17 r11) = false := by
        change ltb (readReg s16 r12) (readReg s16 r11) = false
        rw [hr12, hr11, ltb]; exact decide_eq_false hlt17
      rw [hltb17] at st17
      exact ⟨_, 2, by omega, Steps.cons st16 (Steps.cons st17 (.zero _)), rfl⟩

private theorem run_segCheckD_mid6 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s6 : State (layout16 bits inputCap workCap hi hw)}
    (hpc6 : s6.pc = (computeLayoutPCs bits h24 owner.codeLen).offCheckD + 6)
    {tW edW sdW etW entryBaseW stopBaseW : Word bits}
    (hr7 : readReg s6 r7 = tW)
    (hE : input.words[hdrEntryBase]? = some entryBaseW)
    (hS : input.words[hdrStopBase]? = some stopBaseW)
    (hEdLt : entryBaseW.val + (readReg s6 r0).val < 2 ^ bits)
    (hSdLt : stopBaseW.val + (readReg s6 r0).val < 2 ^ bits)
    (hEtLt : entryBaseW.val + tW.val < 2 ^ bits)
    (hEd : input.words[entryBaseW.val + (readReg s6 r0).val]? = some edW)
    (hSd : input.words[stopBaseW.val + (readReg s6 r0).val]? = some sdW)
    (hEt : input.words[entryBaseW.val + tW.val]? = some etW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ s16, Steps (v14QueryArray bits h24 owner) input 10 s6 s16 ∧
      s16.pc = P.offCheckD + 16 ∧ s16.data = s6.data ∧
      readReg s16 r0 = readReg s6 r0 ∧ readReg s16 r10 = edW ∧
      readReg s16 r11 = sdW ∧ readReg s16 r12 = etW ∧
      readReg s16 r15 = readReg s6 r15 := by
  intro P
  have hf6 := (getElem?_v14_segCheckD h24 owner (by decide : 6 < segCheckDSize)).trans rfl
  have hf7 := (getElem?_v14_segCheckD h24 owner (by decide : 7 < segCheckDSize)).trans rfl
  have hf8 := (getElem?_v14_segCheckD h24 owner (by decide : 8 < segCheckDSize)).trans rfl
  have hf9 := (getElem?_v14_segCheckD h24 owner (by decide : 9 < segCheckDSize)).trans rfl
  have hf10 := (getElem?_v14_segCheckD h24 owner (by decide : 10 < segCheckDSize)).trans rfl
  have hf11 := (getElem?_v14_segCheckD h24 owner (by decide : 11 < segCheckDSize)).trans rfl
  have hf12 := (getElem?_v14_segCheckD h24 owner (by decide : 12 < segCheckDSize)).trans rfl
  have hf13 := (getElem?_v14_segCheckD h24 owner (by decide : 13 < segCheckDSize)).trans rfl
  have hf14 := (getElem?_v14_segCheckD h24 owner (by decide : 14 < segCheckDSize)).trans rfl
  have hf15 := (getElem?_v14_segCheckD h24 owner (by decide : 15 < segCheckDSize)).trans rfl
  have st6 := step_imm_next (input := input) (by rw [hpc6]; exact hf6)
    (by rw [hpc6]; exact offCheckD_add_lt h24 owner (by decide))
  let s7 := { writeReg s6 r5 (wImm h24 hdrEntryBase) with pc := s6.pc + 1 }
  have hpc7 : s7.pc = P.offCheckD + 7 := by dsimp [P]; simp [s7, hpc6]
  have hr5_7 : (readReg s7 r5).val = hdrEntryBase := by
    rw [stepReg_self16 s6 s7 r5 _ rfl]; rfl
  have st7 := step_loadInput_next (input := input) (by rw [hpc7]; exact hf7)
    (by rw [hr5_7]; exact hE) (by rw [hpc7]; exact offCheckD_add_lt h24 owner (by decide))
  let s8 := { writeReg s7 r8 entryBaseW with pc := s7.pc + 1 }
  have hpc8 : s8.pc = P.offCheckD + 8 := by simp [s8, hpc7]
  have hr8_8 : readReg s8 r8 = entryBaseW := stepReg_self16 s7 s8 r8 entryBaseW rfl
  have st8 := step_imm_next (input := input) (by rw [hpc8]; exact hf8)
    (by rw [hpc8]; exact offCheckD_add_lt h24 owner (by decide))
  let s9 := { writeReg s8 r5 (wImm h24 hdrStopBase) with pc := s8.pc + 1 }
  have hpc9 : s9.pc = P.offCheckD + 9 := by simp [s9, hpc8]
  have hr5_9 : (readReg s9 r5).val = hdrStopBase := by
    rw [stepReg_self16 s8 s9 r5 _ rfl]; rfl
  have st9 := step_loadInput_next (input := input) (by rw [hpc9]; exact hf9)
    (by rw [hr5_9]; exact hS) (by rw [hpc9]; exact offCheckD_add_lt h24 owner (by decide))
  let s10 := { writeReg s9 r9 stopBaseW with pc := s9.pc + 1 }
  have hpc10 : s10.pc = P.offCheckD + 10 := by simp [s10, hpc9]
  have hr0_10 : readReg s10 r0 = readReg s6 r0 :=
    (stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)).trans <|
    stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)
  have hr8_10 : readReg s10 r8 = entryBaseW :=
    (stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)).trans hr8_8
  have hr9_10 : readReg s10 r9 = stopBaseW := stepReg_self16 s9 s10 r9 stopBaseW rfl
  have hadd10 : (add (readReg s10 r8) (readReg s10 r0)).val = entryBaseW.val + (readReg s6 r0).val := by
    rw [hr8_10, hr0_10, add_no_wrap _ _ hEdLt]
  have st10 := step_add_next (input := input) (by rw [hpc10]; exact hf10)
    (by rw [hpc10]; exact offCheckD_add_lt h24 owner (by decide))
  let s11 := { writeReg s10 r10 (add (readReg s10 r8) (readReg s10 r0)) with pc := s10.pc + 1 }
  have hpc11 : s11.pc = P.offCheckD + 11 := by simp [s11, hpc10]
  have hr10_11 : (readReg s11 r10).val = entryBaseW.val + (readReg s6 r0).val := by
    rw [stepReg_self16 s10 s11 r10 _ rfl]; exact hadd10
  have st11 := step_loadInput_next (input := input) (by rw [hpc11]; exact hf11)
    (by rw [hr10_11]; exact hEd) (by rw [hpc11]; exact offCheckD_add_lt h24 owner (by decide))
  let s12 := { writeReg s11 r10 edW with pc := s11.pc + 1 }
  have hpc12 : s12.pc = P.offCheckD + 12 := by simp [s12, hpc11]
  have hr0_12 : readReg s12 r0 = readReg s6 r0 :=
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr0_10
  have hr9_12 : readReg s12 r9 = stopBaseW :=
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr9_10
  have hr10_12 : readReg s12 r10 = edW := stepReg_self16 s11 s12 r10 edW rfl
  have hadd12 : (add (readReg s12 r9) (readReg s12 r0)).val = stopBaseW.val + (readReg s6 r0).val := by
    rw [hr9_12, hr0_12, add_no_wrap _ _ hSdLt]
  have st12 := step_add_next (input := input) (by rw [hpc12]; exact hf12)
    (by rw [hpc12]; exact offCheckD_add_lt h24 owner (by decide))
  let s13 := { writeReg s12 r11 (add (readReg s12 r9) (readReg s12 r0)) with pc := s12.pc + 1 }
  have hpc13 : s13.pc = P.offCheckD + 13 := by simp [s13, hpc12]
  have hr11_13 : (readReg s13 r11).val = stopBaseW.val + (readReg s6 r0).val := by
    rw [stepReg_self16 s12 s13 r11 _ rfl]; exact hadd12
  have st13 := step_loadInput_next (input := input) (by rw [hpc13]; exact hf13)
    (by rw [hr11_13]; exact hSd) (by rw [hpc13]; exact offCheckD_add_lt h24 owner (by decide))
  let s14 := { writeReg s13 r11 sdW with pc := s13.pc + 1 }
  have hpc14 : s14.pc = P.offCheckD + 14 := by simp [s14, hpc13]
  have hr11_14 : readReg s14 r11 = sdW := stepReg_self16 s13 s14 r11 sdW rfl
  have hr7_14 : readReg s14 r7 = tW :=
    (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans hr7
  have hr8_14 : readReg s14 r8 = entryBaseW :=
    (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans hr8_10
  have hadd14 : (add (readReg s14 r8) (readReg s14 r7)).val = entryBaseW.val + tW.val := by
    rw [hr8_14, hr7_14, add_no_wrap _ _ hEtLt]
  have st14 := step_add_next (input := input) (by rw [hpc14]; exact hf14)
    (by rw [hpc14]; exact offCheckD_add_lt h24 owner (by decide))
  let s15 := { writeReg s14 r12 (add (readReg s14 r8) (readReg s14 r7)) with pc := s14.pc + 1 }
  have hpc15 : s15.pc = P.offCheckD + 15 := by simp [s15, hpc14]
  have hr12_15 : (readReg s15 r12).val = entryBaseW.val + tW.val := by
    rw [stepReg_self16 s14 s15 r12 _ rfl]; exact hadd14
  have st15 := step_loadInput_next (input := input) (by rw [hpc15]; exact hf15)
    (by rw [hr12_15]; exact hEt) (by rw [hpc15]; exact offCheckD_add_lt h24 owner (by decide))
  let s16 := { writeReg s15 r12 etW with pc := s15.pc + 1 }
  have hpc16 : s16.pc = P.offCheckD + 16 := by simp [s16, hpc15]
  refine ⟨s16, Steps.cons st6 (Steps.cons st7 (Steps.cons st8 (Steps.cons st9
    (Steps.cons st10 (Steps.cons st11 (Steps.cons st12 (Steps.cons st13
      (Steps.cons st14 (Steps.cons st15 (.zero _)))))))))),
    hpc16, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans hr0_12
  · exact (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans hr10_12
  · exact (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans hr11_14
  · exact stepReg_self16 s15 s16 r12 etW rfl
  · exact (stepReg_eq16_pair (s₀ := s14) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s12) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s10) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s8) rfl rfl (by decide) (by decide)).trans <|
      stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)

private theorem run_segCheckD {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offCheckD)
    (hdataSz : s.data.size = 64)
    {tW aW entryBaseW stopBaseW depthBaseW edW sdW etW depDW thW : Word bits}
    (hT : s.data[scT]? = some tW) (hA : s.data[scA]? = some aW)
    (hE : input.words[hdrEntryBase]? = some entryBaseW)
    (hS : input.words[hdrStopBase]? = some stopBaseW)
    (hEd : input.words[entryBaseW.val + (readReg s r0).val]? = some edW)
    (hSd : input.words[stopBaseW.val + (readReg s r0).val]? = some sdW)
    (hEt : input.words[entryBaseW.val + tW.val]? = some etW)
    (hDep : input.words[hdrDepthBase]? = some depthBaseW)
    (hDepD : input.words[depthBaseW.val + (readReg s r0).val]? = some depDW)
    (hTh : input.words[hdrTreeHeader]? = some thW)
    (hDepSucc : depDW.val + 1 < 2 ^ bits) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    if tW.val = (readReg s r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val) then
      ∃ t k, k ≤ 30 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
    else
      ∃ t k, k ≤ 30 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offLAu ∧ t.data.size = 64 ∧
        readReg t r15 = readReg s r15 ∧
        readReg t r3 = aW ∧
        (readReg t r14).val = depDW.val + 1 ∧
        readReg t r13 = thW ∧
        t.data[scD]? = some (readReg s r0) ∧
        t.data[scH]? = some (readReg t r14) ∧
        t.data[scA]? = s.data[scA]? ∧
        t.data[scB]? = s.data[scB]? ∧
        t.data[scT]? = s.data[scT]? ∧
        t.data[scTag]? = s.data[scTag]? := by
  intro P
  have hf0 := (getElem?_v14_segCheckD h24 owner (by decide : 0 < segCheckDSize)).trans rfl
  have hf1 := (getElem?_v14_segCheckD h24 owner (by decide : 1 < segCheckDSize)).trans rfl
  have hf2 := (getElem?_v14_segCheckD h24 owner (by decide : 2 < segCheckDSize)).trans rfl
  have hf3 := (getElem?_v14_segCheckD h24 owner (by decide : 3 < segCheckDSize)).trans rfl
  have hf4 := (getElem?_v14_segCheckD h24 owner (by decide : 4 < segCheckDSize)).trans rfl
  have hf5 := (getElem?_v14_segCheckD h24 owner (by decide : 5 < segCheckDSize)).trans rfl
  have hEdLt : entryBaseW.val + (readReg s r0).val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hEd).1 (input.size_eq ▸ hi)
  have hSdLt : stopBaseW.val + (readReg s r0).val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hSd).1 (input.size_eq ▸ hi)
  have hEtLt : entryBaseW.val + tW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hEt).1 (input.size_eq ▸ hi)
  have hDepLt : depthBaseW.val + (readReg s r0).val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hDepD).1 (input.size_eq ▸ hi)
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offCheckD_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 scD) with pc := s.pc + 1 }
  have hpc1 : s1.pc = P.offCheckD + 1 := by dsimp [P]; simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = scD := by
    rw [stepReg_self16 s s1 r5 _ rfl]; rfl
  have hidx1 : (readReg s1 r5).val < s1.data.size := by
    rw [hr5_1, show s1.data = s.data from rfl, hdataSz]; decide
  have st1 := step_storeData_next (input := input) (by rw [hpc1]; exact hf1) hidx1
    (by rw [hpc1]; exact offCheckD_add_lt h24 owner (by decide))
  let s2 := { s1 with
    pc := s1.pc + 1
    data := s1.data.set (readReg s1 r5).val (readReg s1 r0) hidx1
    data_size := by simp only [Array.size_set, s1.data_size] }
  have hpc2 : s2.pc = P.offCheckD + 2 := by simp [s2, hpc1]
  have hdata2Sz : s2.data.size = 64 := by
    change (s1.data.set _ _ hidx1).size = 64; simp [show s1.data = s.data from rfl, hdataSz]
  have hr0_1 : readReg s1 r0 = readReg s r0 := stepReg_eq16 s s1 r5 r0 _ rfl (by decide)
  have hr0_2 : readReg s2 r0 = readReg s r0 := hr0_1
  have hr15_2 : readReg s2 r15 = readReg s r15 := stepReg_eq16 s s2 r5 r15 _ rfl (by decide)
  have h2_d : s2.data[scD]? = some (readReg s r0) := by
    change (s1.data.set _ _ hidx1)[scD]? = some (readReg s r0)
    rw [getElem?_set_if, hr5_1, hr0_1]; simp only [↓reduceIte]
  have h2_a : s2.data[scA]? = some aW := by
    change (s1.data.set _ _ hidx1)[scA]? = some aW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hA
  have h2_b : s2.data[scB]? = s.data[scB]? := by
    change (s1.data.set _ _ hidx1)[scB]? = s.data[scB]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  have h2_t : s2.data[scT]? = some tW := by
    change (s1.data.set _ _ hidx1)[scT]? = some tW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hT
  have h2_tag : s2.data[scTag]? = s.data[scTag]? := by
    change (s1.data.set _ _ hidx1)[scTag]? = s.data[scTag]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  have st2 := step_imm_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offCheckD_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r5 (wImm h24 scT) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = P.offCheckD + 3 := by simp [s3, hpc2]
  have hr5_3 : (readReg s3 r5).val = scT := by
    rw [stepReg_self16 s2 s3 r5 _ rfl]; rfl
  have st3 := step_loadData_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [show s3.data = s2.data from rfl, hr5_3]; exact h2_t)
    (by rw [hpc3]; exact offCheckD_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r7 tW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = P.offCheckD + 4 := by simp [s4, hpc3]
  have hr7_4 : readReg s4 r7 = tW := stepReg_self16 s3 s4 r7 tW rfl
  have hr0_4 : readReg s4 r0 = readReg s r0 :=
    (stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans hr0_2
  have hr15_4 : readReg s4 r15 = readReg s r15 :=
    (stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans hr15_2
  have h4 : Steps (v14QueryArray bits h24 owner) input 4 s s4 :=
    Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3 (.zero _))))
  have st4 := step_branchLt_next (input := input) (by rw [hpc4]; exact hf4) (by
    split <;> exact offCheckD_add_lt h24 owner (by decide))
  have after6 {k6 : Nat} (hk6 : k6 ≤ 6)
      (h6 : Steps (v14QueryArray bits h24 owner) input k6 s { s4 with pc := P.offCheckD + 6 })
      (hNe : tW.val ≠ (readReg s r0).val) :
      if tW.val = (readReg s r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val) then
        ∃ t k, k ≤ 30 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
      else
        ∃ t k, k ≤ 30 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
          t.pc = P.offLAu ∧ t.data.size = 64 ∧
          readReg t r15 = readReg s r15 ∧
          readReg t r3 = aW ∧
          (readReg t r14).val = depDW.val + 1 ∧
          readReg t r13 = thW ∧
          t.data[scD]? = some (readReg s r0) ∧
          t.data[scH]? = some (readReg t r14) ∧
          t.data[scA]? = s.data[scA]? ∧
          t.data[scB]? = s.data[scB]? ∧
          t.data[scT]? = s.data[scT]? ∧
          t.data[scTag]? = s.data[scTag]? := by
    let s6 := { s4 with pc := P.offCheckD + 6 }
    obtain ⟨s16, h6_16, hpc16, hdata16, hr0_16, hr10_16, hr11_16, hr12_16, hr15_16⟩ :=
      run_segCheckD_mid6 h24 owner (s6 := s6) rfl hr7_4 hE hS
        (by change (readReg s4 r0).val |> fun x => entryBaseW.val + x < 2 ^ bits; rw [hr0_4]; exact hEdLt)
        (by change (readReg s4 r0).val |> fun x => stopBaseW.val + x < 2 ^ bits; rw [hr0_4]; exact hSdLt)
        hEtLt
        (by change input.words[entryBaseW.val + (readReg s4 r0).val]? = some edW; rw [hr0_4]; exact hEd)
        (by change input.words[stopBaseW.val + (readReg s4 r0).val]? = some sdW; rw [hr0_4]; exact hSd)
        hEt
    have h16_sz : s16.data.size = 64 := by rw [hdata16]; exact hdata2Sz
    have h16_a : s16.data[scA]? = some aW := by rw [hdata16, show s6.data = s2.data from rfl, h2_a]
    have h16_d : s16.data[scD]? = some (readReg s r0) := by
      rw [hdata16, show s6.data = s2.data from rfl, h2_d]
    have h16_b : s16.data[scB]? = s.data[scB]? := by
      rw [hdata16, show s6.data = s2.data from rfl, h2_b]
    have h16_t : s16.data[scT]? = s.data[scT]? := by
      rw [hdata16, show s6.data = s2.data from rfl, h2_t, hT]
    have h16_tag : s16.data[scTag]? = s.data[scTag]? := by
      rw [hdata16, show s6.data = s2.data from rfl, h2_tag]
    have hr0_s16 : readReg s16 r0 = readReg s r0 := hr0_16.trans hr0_4
    have h16_tail := run_segCheckD_tail16 h24 owner hpc16 h16_sz hr0_s16 hr10_16 hr11_16 hr12_16
      h16_a hDep hDepLt hDepD hTh hDepSucc
    by_cases hInt : ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val)
    · have hcond : tW.val = (readReg s r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val) :=
        Or.inr hInt
      split
      case isFalse hn => exact absurd hcond hn
      case isTrue _ =>
      split at h16_tail
      case isFalse hn => exact absurd hInt hn
      case isTrue _ =>
      obtain ⟨t, kT, hkT, hStepsT, hpcT⟩ := h16_tail
      exact ⟨t, k6 + 10 + kT, by omega, (h6.append h6_16).append hStepsT, hpcT⟩
    · have hcond : ¬ (tW.val = (readReg s r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val)) := by
        intro h
        rcases h with h | h
        · exact hNe h
        · exact hInt h
      split
      case isTrue hy => exact absurd hy hcond
      case isFalse _ =>
      split at h16_tail
      case isTrue hy => exact absurd hy hInt
      case isFalse _ =>
      obtain ⟨t, hStepsT, hpcT, hszT, hr15T, hr3T, hr14T, hr13T, hDT, hHT, hAT, hBT, hTT, hTagT⟩ := h16_tail
      exact ⟨t, k6 + 24, by omega, (h6.append h6_16).append hStepsT, hpcT, hszT,
        hr15T.trans (hr15_16.trans hr15_4), hr3T, hr14T, hr13T,
        hDT.trans h16_d, hHT, hAT.trans hA.symm, hBT.trans h16_b, hTT.trans h16_t, hTagT.trans h16_tag⟩
  by_cases hEq : tW.val = (readReg s r0).val
  · have hcond : tW.val = (readReg s r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val) :=
      Or.inl hEq
    simp only [hcond, ↓reduceIte]
    have hltb4 : ltb (readReg s4 r7) (readReg s4 r0) = false := by
      rw [hr7_4, hr0_4, ltb, hEq]; exact decide_eq_false (Nat.lt_irrefl _)
    rw [hltb4] at st4
    let s5 := { s4 with pc := P.offCheckD + 5 }
    have hpc5 : s5.pc = P.offCheckD + 5 := rfl
    have st5 := step_branchLt_next (input := input) (by rw [hpc5]; exact hf5) (by
      split
      · exact offCheckD_add_lt h24 owner (by decide)
      · exact offTrue_lt_size h24 owner)
    have hltb5 : ltb (readReg s5 r0) (readReg s5 r7) = false := by
      change ltb (readReg s4 r0) (readReg s4 r7) = false
      rw [hr0_4, hr7_4, ltb, hEq]; exact decide_eq_false (Nat.lt_irrefl _)
    rw [hltb5] at st5
    exact ⟨_, 6, by omega, h4.append (Steps.cons st4 (Steps.cons st5 (.zero _))), rfl⟩
  · by_cases hlt4 : tW.val < (readReg s r0).val
    · have hltb4 : ltb (readReg s4 r7) (readReg s4 r0) = true := by
        rw [hr7_4, hr0_4, ltb]; exact decide_eq_true hlt4
      rw [hltb4] at st4
      exact after6 (by omega) (h4.append (Steps.cons st4 (.zero _))) hEq
    · have hltb4 : ltb (readReg s4 r7) (readReg s4 r0) = false := by
        rw [hr7_4, hr0_4, ltb]; exact decide_eq_false hlt4
      rw [hltb4] at st4
      let s5 := { s4 with pc := P.offCheckD + 5 }
      have hpc5 : s5.pc = P.offCheckD + 5 := rfl
      have st5 := step_branchLt_next (input := input) (by rw [hpc5]; exact hf5) (by
        split
        · exact offCheckD_add_lt h24 owner (by decide)
        · exact offTrue_lt_size h24 owner)
      have hltb5 : ltb (readReg s5 r0) (readReg s5 r7) = true := by
        change ltb (readReg s4 r0) (readReg s4 r7) = true
        rw [hr0_4, hr7_4, ltb, decide_eq_true]; omega
      rw [hltb5] at st5
      exact after6 (by omega) (h4.append (Steps.cons st4 (Steps.cons st5 (.zero _)))) hEq

private theorem run_segPrepV {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offPrepV)
    (hdataSz : s.data.size = 64)
    {bW hW thW : Word bits}
    (hB : s.data[scB]? = some bW)
    (hH : s.data[scH]? = some hW)
    (hTh : input.words[hdrTreeHeader]? = some thW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ t, Steps (v14QueryArray bits h24 owner) input 8 s t ∧
      t.pc = P.offLAv ∧ t.data.size = 64 ∧
      readReg t r15 = readReg s r15 ∧
      readReg t r3 = bW ∧
      readReg t r14 = hW ∧
      readReg t r13 = thW ∧
      t.data[scU]? = some (readReg s r3) ∧
      t.data[scD]? = s.data[scD]? ∧
      t.data[scA]? = s.data[scA]? ∧
      t.data[scB]? = s.data[scB]? ∧
      t.data[scT]? = s.data[scT]? ∧
      t.data[scH]? = s.data[scH]? ∧
      t.data[scTag]? = s.data[scTag]? := by
  intro P
  have hf0 := (getElem?_v14_segPrepV h24 owner (by decide : 0 < segPrepVSize)).trans rfl
  have hf1 := (getElem?_v14_segPrepV h24 owner (by decide : 1 < segPrepVSize)).trans rfl
  have hf2 := (getElem?_v14_segPrepV h24 owner (by decide : 2 < segPrepVSize)).trans rfl
  have hf3 := (getElem?_v14_segPrepV h24 owner (by decide : 3 < segPrepVSize)).trans rfl
  have hf4 := (getElem?_v14_segPrepV h24 owner (by decide : 4 < segPrepVSize)).trans rfl
  have hf5 := (getElem?_v14_segPrepV h24 owner (by decide : 5 < segPrepVSize)).trans rfl
  have hf6 := (getElem?_v14_segPrepV h24 owner (by decide : 6 < segPrepVSize)).trans rfl
  have hf7 := (getElem?_v14_segPrepV h24 owner (by decide : 7 < segPrepVSize)).trans rfl
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offPrepV_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 scU) with pc := s.pc + 1 }
  have hpc1 : s1.pc = P.offPrepV + 1 := by dsimp [P]; simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = scU := by
    rw [stepReg_self16 s s1 r5 _ rfl]; rfl
  have hidx1 : (readReg s1 r5).val < s1.data.size := by
    rw [hr5_1, show s1.data = s.data from rfl, hdataSz]; decide
  have st1 := step_storeData_next (input := input) (by rw [hpc1]; exact hf1) hidx1
    (by rw [hpc1]; exact offPrepV_add_lt h24 owner (by decide))
  let s2 := { s1 with
    pc := s1.pc + 1
    data := s1.data.set (readReg s1 r5).val (readReg s1 r3) hidx1
    data_size := by simp only [Array.size_set, s1.data_size] }
  have hpc2 : s2.pc = P.offPrepV + 2 := by simp [s2, hpc1]
  have hr3_1 : readReg s1 r3 = readReg s r3 := stepReg_eq16 s s1 r5 r3 _ rfl (by decide)
  have hr15_2 : readReg s2 r15 = readReg s r15 := stepReg_eq16 s s2 r5 r15 _ rfl (by decide)
  have h2_b : s2.data[scB]? = some bW := by
    change (s1.data.set _ _ hidx1)[scB]? = some bW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hB
  have h2_h : s2.data[scH]? = some hW := by
    change (s1.data.set _ _ hidx1)[scH]? = some hW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hH
  have st2 := step_imm_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offPrepV_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r5 (wImm h24 scB) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = P.offPrepV + 3 := by simp [s3, hpc2]
  have hr5_3 : (readReg s3 r5).val = scB := by
    rw [stepReg_self16 s2 s3 r5 _ rfl]; rfl
  have st3 := step_loadData_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [show s3.data = s2.data from rfl, hr5_3]; exact h2_b)
    (by rw [hpc3]; exact offPrepV_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r3 bW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = P.offPrepV + 4 := by simp [s4, hpc3]
  have hr3_4 : readReg s4 r3 = bW := stepReg_self16 s3 s4 r3 bW rfl
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offPrepV_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r5 (wImm h24 scH) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = P.offPrepV + 5 := by simp [s5, hpc4]
  have hr5_5 : (readReg s5 r5).val = scH := by
    rw [stepReg_self16 s4 s5 r5 _ rfl]; rfl
  have st5 := step_loadData_next (input := input) (by rw [hpc5]; exact hf5)
    (by rw [show s5.data = s2.data from rfl, hr5_5]; exact h2_h)
    (by rw [hpc5]; exact offPrepV_add_lt h24 owner (by decide))
  let s6 := { writeReg s5 r14 hW with pc := s5.pc + 1 }
  have hpc6 : s6.pc = P.offPrepV + 6 := by simp [s6, hpc5]
  have hr14_6 : readReg s6 r14 = hW := stepReg_self16 s5 s6 r14 hW rfl
  have st6 := step_imm_next (input := input) (by rw [hpc6]; exact hf6)
    (by rw [hpc6]; exact offPrepV_add_lt h24 owner (by decide))
  let s7 := { writeReg s6 r5 (wImm h24 hdrTreeHeader) with pc := s6.pc + 1 }
  have hpc7 : s7.pc = P.offPrepV + 7 := by simp [s7, hpc6]
  have hr5_7 : (readReg s7 r5).val = hdrTreeHeader := by
    rw [stepReg_self16 s6 s7 r5 _ rfl]; rfl
  have st7 := step_loadInput_next (input := input) (by rw [hpc7]; exact hf7)
    (by rw [hr5_7]; exact hTh) (by rw [hpc7]; exact offPrepV_add_lt h24 owner (by decide))
  let s8 := { writeReg s7 r13 thW with pc := s7.pc + 1 }
  have hpc8 : s8.pc = P.offLAv := by change s7.pc + 1 = P.offLAv; rw [hpc7]; rfl
  refine ⟨s8, Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3
    (Steps.cons st4 (Steps.cons st5 (Steps.cons st6 (Steps.cons st7 (.zero _)))))))),
    hpc8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (s1.data.set _ _ hidx1).size = 64
    rw [Array.size_set, show s1.data = s.data from rfl, hdataSz]
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans hr15_2
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans hr3_4
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans hr14_6
  · exact stepReg_self16 s7 s8 r13 thW rfl
  · change (s1.data.set _ _ hidx1)[scU]? = some (readReg s r3)
    rw [getElem?_set_if, hr5_1, hr3_1]; simp only [↓reduceIte]
  · change (s1.data.set _ _ hidx1)[scD]? = s.data[scD]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  · change (s1.data.set _ _ hidx1)[scA]? = s.data[scA]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  · rw [show s8.data = s2.data from rfl, h2_b, hB]
  · change (s1.data.set _ _ hidx1)[scT]? = s.data[scT]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  · rw [show s8.data = s2.data from rfl, h2_h, hH]
  · change (s1.data.set _ _ hidx1)[scTag]? = s.data[scTag]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl

private theorem run_segPrepY {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offPrepY)
    (hdataSz : s.data.size = 64)
    {tW hW thW : Word bits}
    (hT : s.data[scT]? = some tW)
    (hH : s.data[scH]? = some hW)
    (hTh : input.words[hdrTreeHeader]? = some thW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ t, Steps (v14QueryArray bits h24 owner) input 8 s t ∧
      t.pc = P.offLAy ∧ t.data.size = 64 ∧
      readReg t r15 = readReg s r15 ∧
      readReg t r3 = tW ∧
      readReg t r14 = hW ∧
      readReg t r13 = thW ∧
      t.data[scV]? = some (readReg s r3) ∧
      t.data[scU]? = s.data[scU]? ∧
      t.data[scD]? = s.data[scD]? ∧
      t.data[scA]? = s.data[scA]? ∧
      t.data[scB]? = s.data[scB]? ∧
      t.data[scT]? = s.data[scT]? ∧
      t.data[scTag]? = s.data[scTag]? := by
  intro P
  have hf0 := (getElem?_v14_segPrepY h24 owner (by decide : 0 < segPrepYSize)).trans rfl
  have hf1 := (getElem?_v14_segPrepY h24 owner (by decide : 1 < segPrepYSize)).trans rfl
  have hf2 := (getElem?_v14_segPrepY h24 owner (by decide : 2 < segPrepYSize)).trans rfl
  have hf3 := (getElem?_v14_segPrepY h24 owner (by decide : 3 < segPrepYSize)).trans rfl
  have hf4 := (getElem?_v14_segPrepY h24 owner (by decide : 4 < segPrepYSize)).trans rfl
  have hf5 := (getElem?_v14_segPrepY h24 owner (by decide : 5 < segPrepYSize)).trans rfl
  have hf6 := (getElem?_v14_segPrepY h24 owner (by decide : 6 < segPrepYSize)).trans rfl
  have hf7 := (getElem?_v14_segPrepY h24 owner (by decide : 7 < segPrepYSize)).trans rfl
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offPrepY_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 scV) with pc := s.pc + 1 }
  have hpc1 : s1.pc = P.offPrepY + 1 := by dsimp [P]; simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = scV := by
    rw [stepReg_self16 s s1 r5 _ rfl]; rfl
  have hidx1 : (readReg s1 r5).val < s1.data.size := by
    rw [hr5_1, show s1.data = s.data from rfl, hdataSz]; decide
  have st1 := step_storeData_next (input := input) (by rw [hpc1]; exact hf1) hidx1
    (by rw [hpc1]; exact offPrepY_add_lt h24 owner (by decide))
  let s2 := { s1 with
    pc := s1.pc + 1
    data := s1.data.set (readReg s1 r5).val (readReg s1 r3) hidx1
    data_size := by simp only [Array.size_set, s1.data_size] }
  have hpc2 : s2.pc = P.offPrepY + 2 := by simp [s2, hpc1]
  have hr3_1 : readReg s1 r3 = readReg s r3 := stepReg_eq16 s s1 r5 r3 _ rfl (by decide)
  have hr15_2 : readReg s2 r15 = readReg s r15 := stepReg_eq16 s s2 r5 r15 _ rfl (by decide)
  have h2_t : s2.data[scT]? = some tW := by
    change (s1.data.set _ _ hidx1)[scT]? = some tW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hT
  have h2_h : s2.data[scH]? = some hW := by
    change (s1.data.set _ _ hidx1)[scH]? = some hW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hH
  have st2 := step_imm_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offPrepY_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r5 (wImm h24 scT) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = P.offPrepY + 3 := by simp [s3, hpc2]
  have hr5_3 : (readReg s3 r5).val = scT := by
    rw [stepReg_self16 s2 s3 r5 _ rfl]; rfl
  have st3 := step_loadData_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [show s3.data = s2.data from rfl, hr5_3]; exact h2_t)
    (by rw [hpc3]; exact offPrepY_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r3 tW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = P.offPrepY + 4 := by simp [s4, hpc3]
  have hr3_4 : readReg s4 r3 = tW := stepReg_self16 s3 s4 r3 tW rfl
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offPrepY_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r5 (wImm h24 scH) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = P.offPrepY + 5 := by simp [s5, hpc4]
  have hr5_5 : (readReg s5 r5).val = scH := by
    rw [stepReg_self16 s4 s5 r5 _ rfl]; rfl
  have st5 := step_loadData_next (input := input) (by rw [hpc5]; exact hf5)
    (by rw [show s5.data = s2.data from rfl, hr5_5]; exact h2_h)
    (by rw [hpc5]; exact offPrepY_add_lt h24 owner (by decide))
  let s6 := { writeReg s5 r14 hW with pc := s5.pc + 1 }
  have hpc6 : s6.pc = P.offPrepY + 6 := by simp [s6, hpc5]
  have hr14_6 : readReg s6 r14 = hW := stepReg_self16 s5 s6 r14 hW rfl
  have st6 := step_imm_next (input := input) (by rw [hpc6]; exact hf6)
    (by rw [hpc6]; exact offPrepY_add_lt h24 owner (by decide))
  let s7 := { writeReg s6 r5 (wImm h24 hdrTreeHeader) with pc := s6.pc + 1 }
  have hpc7 : s7.pc = P.offPrepY + 7 := by simp [s7, hpc6]
  have hr5_7 : (readReg s7 r5).val = hdrTreeHeader := by
    rw [stepReg_self16 s6 s7 r5 _ rfl]; rfl
  have st7 := step_loadInput_next (input := input) (by rw [hpc7]; exact hf7)
    (by rw [hr5_7]; exact hTh) (by rw [hpc7]; exact offPrepY_add_lt h24 owner (by decide))
  let s8 := { writeReg s7 r13 thW with pc := s7.pc + 1 }
  have hpc8 : s8.pc = P.offLAy := by change s7.pc + 1 = P.offLAy; rw [hpc7]; rfl
  refine ⟨s8, Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3
    (Steps.cons st4 (Steps.cons st5 (Steps.cons st6 (Steps.cons st7 (.zero _)))))))),
    hpc8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (s1.data.set _ _ hidx1).size = 64
    rw [Array.size_set, show s1.data = s.data from rfl, hdataSz]
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans hr15_2
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans hr3_4
  · exact (stepReg_eq16_pair (s₀ := s6) rfl rfl (by decide) (by decide)).trans hr14_6
  · exact stepReg_self16 s7 s8 r13 thW rfl
  · change (s1.data.set _ _ hidx1)[scV]? = some (readReg s r3)
    rw [getElem?_set_if, hr5_1, hr3_1]; simp only [↓reduceIte]
  · change (s1.data.set _ _ hidx1)[scU]? = s.data[scU]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  · change (s1.data.set _ _ hidx1)[scD]? = s.data[scD]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  · change (s1.data.set _ _ hidx1)[scA]? = s.data[scA]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  · change (s1.data.set _ _ hidx1)[scB]? = s.data[scB]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  · rw [show s8.data = s2.data from rfl, h2_t, hT]
  · change (s1.data.set _ _ hidx1)[scTag]? = s.data[scTag]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl

private theorem run_segUVY_tail28 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s28 : State (layout16 bits inputCap workCap hi hw)}
    (hpc28 : s28.pc = (computeLayoutPCs bits h24 owner.codeLen).offUVY + 28)
    {yW uW vW dW selfBaseW uSlotW vSlotW ySlotW dirBaseW : Word bits}
    (hr0 : readReg s28 r0 = dW) (hr3 : readReg s28 r3 = yW)
    (hr7 : readReg s28 r7 = uW) (hr8 : readReg s28 r8 = vW)
    (hSS : input.words[hdrSelfSlot]? = some selfBaseW)
    (hUSLt : selfBaseW.val + uW.val < 2 ^ bits)
    (hVSLt : selfBaseW.val + vW.val < 2 ^ bits)
    (hYSLt : selfBaseW.val + yW.val < 2 ^ bits)
    (hUS : input.words[selfBaseW.val + uW.val]? = some uSlotW)
    (hVS : input.words[selfBaseW.val + vW.val]? = some vSlotW)
    (hYS : input.words[selfBaseW.val + yW.val]? = some ySlotW)
    (hDir : input.words[hdrOwnerDir]? = some dirBaseW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ t, Steps (v14QueryArray bits h24 owner) input 10 s28 t ∧
      t.pc = P.offOwner ∧ t.data = s28.data ∧
      readReg t r0 = dW ∧ readReg t r1 = uSlotW ∧ readReg t r2 = vSlotW ∧
      readReg t r3 = ySlotW ∧ readReg t r4 = dirBaseW ∧
      readReg t r15 = readReg s28 r15 := by
  intro P
  have hf28 := (getElem?_v14_segUVY h24 owner (by decide : 28 < segUVYSize)).trans rfl
  have hf29 := (getElem?_v14_segUVY h24 owner (by decide : 29 < segUVYSize)).trans rfl
  have hf30 := (getElem?_v14_segUVY h24 owner (by decide : 30 < segUVYSize)).trans rfl
  have hf31 := (getElem?_v14_segUVY h24 owner (by decide : 31 < segUVYSize)).trans rfl
  have hf32 := (getElem?_v14_segUVY h24 owner (by decide : 32 < segUVYSize)).trans rfl
  have hf33 := (getElem?_v14_segUVY h24 owner (by decide : 33 < segUVYSize)).trans rfl
  have hf34 := (getElem?_v14_segUVY h24 owner (by decide : 34 < segUVYSize)).trans rfl
  have hf35 := (getElem?_v14_segUVY h24 owner (by decide : 35 < segUVYSize)).trans rfl
  have hf36 := (getElem?_v14_segUVY h24 owner (by decide : 36 < segUVYSize)).trans rfl
  have hf37 := (getElem?_v14_segUVY h24 owner (by decide : 37 < segUVYSize)).trans rfl
  have st28 := step_imm_next (input := input) (by rw [hpc28]; exact hf28)
    (by rw [hpc28]; exact offUVY_add_lt h24 owner (by decide))
  let s29 := { writeReg s28 r5 (wImm h24 hdrSelfSlot) with pc := s28.pc + 1 }
  have hpc29 : s29.pc = P.offUVY + 29 := by dsimp [P]; simp [s29, hpc28]
  have hr5_29 : (readReg s29 r5).val = hdrSelfSlot := by
    rw [stepReg_self16 s28 s29 r5 _ rfl]; rfl
  have st29 := step_loadInput_next (input := input) (by rw [hpc29]; exact hf29)
    (by rw [hr5_29]; exact hSS) (by rw [hpc29]; exact offUVY_add_lt h24 owner (by decide))
  let s30 := { writeReg s29 r9 selfBaseW with pc := s29.pc + 1 }
  have hpc30 : s30.pc = P.offUVY + 30 := by simp [s30, hpc29]
  have hr0_30 : readReg s30 r0 = dW :=
    (stepReg_eq16_pair (s₀ := s28) rfl rfl (by decide) (by decide)).trans hr0
  have hr3_30 : readReg s30 r3 = yW :=
    (stepReg_eq16_pair (s₀ := s28) rfl rfl (by decide) (by decide)).trans hr3
  have hr7_30 : readReg s30 r7 = uW :=
    (stepReg_eq16_pair (s₀ := s28) rfl rfl (by decide) (by decide)).trans hr7
  have hr8_30 : readReg s30 r8 = vW :=
    (stepReg_eq16_pair (s₀ := s28) rfl rfl (by decide) (by decide)).trans hr8
  have hr9_30 : readReg s30 r9 = selfBaseW := stepReg_self16 s29 s30 r9 selfBaseW rfl
  have hadd30 : (add (readReg s30 r9) (readReg s30 r7)).val = selfBaseW.val + uW.val := by
    rw [hr9_30, hr7_30, add_no_wrap _ _ hUSLt]
  have st30 := step_add_next (input := input) (by rw [hpc30]; exact hf30)
    (by rw [hpc30]; exact offUVY_add_lt h24 owner (by decide))
  let s31 := { writeReg s30 r1 (add (readReg s30 r9) (readReg s30 r7)) with pc := s30.pc + 1 }
  have hpc31 : s31.pc = P.offUVY + 31 := by simp [s31, hpc30]
  have hr1_31 : (readReg s31 r1).val = selfBaseW.val + uW.val := by
    rw [stepReg_self16 s30 s31 r1 _ rfl]; exact hadd30
  have st31 := step_loadInput_next (input := input) (by rw [hpc31]; exact hf31)
    (by rw [hr1_31]; exact hUS) (by rw [hpc31]; exact offUVY_add_lt h24 owner (by decide))
  let s32 := { writeReg s31 r1 uSlotW with pc := s31.pc + 1 }
  have hpc32 : s32.pc = P.offUVY + 32 := by simp [s32, hpc31]
  have hr1_32 : readReg s32 r1 = uSlotW := stepReg_self16 s31 s32 r1 uSlotW rfl
  have hr8_32 : readReg s32 r8 = vW :=
    (stepReg_eq16_pair (s₀ := s30) rfl rfl (by decide) (by decide)).trans hr8_30
  have hr9_32 : readReg s32 r9 = selfBaseW :=
    (stepReg_eq16_pair (s₀ := s30) rfl rfl (by decide) (by decide)).trans hr9_30
  have hadd32 : (add (readReg s32 r9) (readReg s32 r8)).val = selfBaseW.val + vW.val := by
    rw [hr9_32, hr8_32, add_no_wrap _ _ hVSLt]
  have st32 := step_add_next (input := input) (by rw [hpc32]; exact hf32)
    (by rw [hpc32]; exact offUVY_add_lt h24 owner (by decide))
  let s33 := { writeReg s32 r2 (add (readReg s32 r9) (readReg s32 r8)) with pc := s32.pc + 1 }
  have hpc33 : s33.pc = P.offUVY + 33 := by simp [s33, hpc32]
  have hr2_33 : (readReg s33 r2).val = selfBaseW.val + vW.val := by
    rw [stepReg_self16 s32 s33 r2 _ rfl]; exact hadd32
  have st33 := step_loadInput_next (input := input) (by rw [hpc33]; exact hf33)
    (by rw [hr2_33]; exact hVS) (by rw [hpc33]; exact offUVY_add_lt h24 owner (by decide))
  let s34 := { writeReg s33 r2 vSlotW with pc := s33.pc + 1 }
  have hpc34 : s34.pc = P.offUVY + 34 := by simp [s34, hpc33]
  have hr2_34 : readReg s34 r2 = vSlotW := stepReg_self16 s33 s34 r2 vSlotW rfl
  have hr3_34 : readReg s34 r3 = yW :=
    (stepReg_eq16_pair (s₀ := s32) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s30) rfl rfl (by decide) (by decide)).trans hr3_30
  have hr9_34 : readReg s34 r9 = selfBaseW :=
    (stepReg_eq16_pair (s₀ := s32) rfl rfl (by decide) (by decide)).trans hr9_32
  have hadd34 : (add (readReg s34 r9) (readReg s34 r3)).val = selfBaseW.val + yW.val := by
    rw [hr9_34, hr3_34, add_no_wrap _ _ hYSLt]
  have st34 := step_add_next (input := input) (by rw [hpc34]; exact hf34)
    (by rw [hpc34]; exact offUVY_add_lt h24 owner (by decide))
  let s35 := { writeReg s34 r3 (add (readReg s34 r9) (readReg s34 r3)) with pc := s34.pc + 1 }
  have hpc35 : s35.pc = P.offUVY + 35 := by simp [s35, hpc34]
  have hr3_35 : (readReg s35 r3).val = selfBaseW.val + yW.val := by
    rw [stepReg_self16 s34 s35 r3 _ rfl]; exact hadd34
  have st35 := step_loadInput_next (input := input) (by rw [hpc35]; exact hf35)
    (by rw [hr3_35]; exact hYS) (by rw [hpc35]; exact offUVY_add_lt h24 owner (by decide))
  let s36 := { writeReg s35 r3 ySlotW with pc := s35.pc + 1 }
  have hpc36 : s36.pc = P.offUVY + 36 := by simp [s36, hpc35]
  have hr3_36 : readReg s36 r3 = ySlotW := stepReg_self16 s35 s36 r3 ySlotW rfl
  have st36 := step_imm_next (input := input) (by rw [hpc36]; exact hf36)
    (by rw [hpc36]; exact offUVY_add_lt h24 owner (by decide))
  let s37 := { writeReg s36 r5 (wImm h24 hdrOwnerDir) with pc := s36.pc + 1 }
  have hpc37 : s37.pc = P.offUVY + 37 := by simp [s37, hpc36]
  have hr5_37 : (readReg s37 r5).val = hdrOwnerDir := by
    rw [stepReg_self16 s36 s37 r5 _ rfl]; rfl
  have st37 := step_loadInput_next (input := input) (by rw [hpc37]; exact hf37)
    (by rw [hr5_37]; exact hDir) (by rw [hpc37]; exact offUVY_add_lt h24 owner (by decide))
  let s38 := { writeReg s37 r4 dirBaseW with pc := s37.pc + 1 }
  have hpcOwner : s38.pc = P.offOwner := by change s37.pc + 1 = P.offOwner; rw [hpc37]; rfl
  refine ⟨s38, Steps.cons st28 (Steps.cons st29 (Steps.cons st30 (Steps.cons st31
    (Steps.cons st32 (Steps.cons st33 (Steps.cons st34 (Steps.cons st35
      (Steps.cons st36 (Steps.cons st37 (.zero _)))))))))),
    hpcOwner, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (stepReg_eq16_pair (s₀ := s36) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s34) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s32) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s30) rfl rfl (by decide) (by decide)).trans hr0_30
  · exact (stepReg_eq16_pair (s₀ := s36) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s34) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s32) rfl rfl (by decide) (by decide)).trans hr1_32
  · exact (stepReg_eq16_pair (s₀ := s36) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s34) rfl rfl (by decide) (by decide)).trans hr2_34
  · exact (stepReg_eq16_pair (s₀ := s36) rfl rfl (by decide) (by decide)).trans hr3_36
  · exact stepReg_self16 s37 s38 r4 dirBaseW rfl
  · exact (stepReg_eq16_pair (s₀ := s36) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s34) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s32) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s30) rfl rfl (by decide) (by decide)).trans <|
      stepReg_eq16_pair (s₀ := s28) rfl rfl (by decide) (by decide)

private theorem run_segUVY_tail20 {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s20 : State (layout16 bits inputCap workCap hi hw)}
    (hpc20 : s20.pc = (computeLayoutPCs bits h24 owner.codeLen).offUVY + 20)
    (hdataSz : s20.data.size = 64)
    {yW uW vW dW ownerCountBaseW cntW selfBaseW uSlotW vSlotW ySlotW dirBaseW : Word bits}
    (hr3 : readReg s20 r3 = yW) (hr7 : readReg s20 r7 = uW) (hr8 : readReg s20 r8 = vW)
    (hD : s20.data[scD]? = some dW)
    (hOC : input.words[hdrOwnerCountBase]? = some ownerCountBaseW)
    (hCnt : input.words[ownerCountBaseW.val + dW.val]? = some cntW)
    (hSS : input.words[hdrSelfSlot]? = some selfBaseW)
    (hUS : input.words[selfBaseW.val + uW.val]? = some uSlotW)
    (hVS : input.words[selfBaseW.val + vW.val]? = some vSlotW)
    (hYS : input.words[selfBaseW.val + yW.val]? = some ySlotW)
    (hDir : input.words[hdrOwnerDir]? = some dirBaseW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    if cntW.val < 3 then
      ∃ t k, k ≤ 18 ∧ Steps (v14QueryArray bits h24 owner) input k s20 t ∧ t.pc = P.offTrue
    else
      ∃ t, Steps (v14QueryArray bits h24 owner) input 18 s20 t ∧
        t.pc = P.offOwner ∧ t.data.size = 64 ∧
        readReg t r0 = dW ∧ readReg t r1 = uSlotW ∧ readReg t r2 = vSlotW ∧
        readReg t r3 = ySlotW ∧ readReg t r4 = dirBaseW ∧
        readReg t r15 = readReg s20 r15 ∧
        t.data[scTag]? = s20.data[scTag]? ∧
        t.data = s20.data := by
  intro P
  have hf20 := (getElem?_v14_segUVY h24 owner (by decide : 20 < segUVYSize)).trans rfl
  have hf21 := (getElem?_v14_segUVY h24 owner (by decide : 21 < segUVYSize)).trans rfl
  have hf22 := (getElem?_v14_segUVY h24 owner (by decide : 22 < segUVYSize)).trans rfl
  have hf23 := (getElem?_v14_segUVY h24 owner (by decide : 23 < segUVYSize)).trans rfl
  have hf24 := (getElem?_v14_segUVY h24 owner (by decide : 24 < segUVYSize)).trans rfl
  have hf25 := (getElem?_v14_segUVY h24 owner (by decide : 25 < segUVYSize)).trans rfl
  have hf26 := (getElem?_v14_segUVY h24 owner (by decide : 26 < segUVYSize)).trans rfl
  have hf27 := (getElem?_v14_segUVY h24 owner (by decide : 27 < segUVYSize)).trans rfl
  have hCntLt : ownerCountBaseW.val + dW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hCnt).1 (input.size_eq ▸ hi)
  have hUSLt : selfBaseW.val + uW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hUS).1 (input.size_eq ▸ hi)
  have hVSLt : selfBaseW.val + vW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hVS).1 (input.size_eq ▸ hi)
  have hYSLt : selfBaseW.val + yW.val < 2 ^ bits :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hYS).1 (input.size_eq ▸ hi)
  have st20 := step_imm_next (input := input) (by rw [hpc20]; exact hf20)
    (by rw [hpc20]; exact offUVY_add_lt h24 owner (by decide))
  let s21 := { writeReg s20 r5 (wImm h24 scD) with pc := s20.pc + 1 }
  have hpc21 : s21.pc = P.offUVY + 21 := by dsimp [P]; simp [s21, hpc20]
  have hr5_21 : (readReg s21 r5).val = scD := by
    rw [stepReg_self16 s20 s21 r5 _ rfl]; rfl
  have st21 := step_loadData_next (input := input) (by rw [hpc21]; exact hf21)
    (by rw [show s21.data = s20.data from rfl, hr5_21]; exact hD)
    (by rw [hpc21]; exact offUVY_add_lt h24 owner (by decide))
  let s22 := { writeReg s21 r0 dW with pc := s21.pc + 1 }
  have hpc22 : s22.pc = P.offUVY + 22 := by simp [s22, hpc21]
  have hr0_22 : readReg s22 r0 = dW := stepReg_self16 s21 s22 r0 dW rfl
  have st22 := step_imm_next (input := input) (by rw [hpc22]; exact hf22)
    (by rw [hpc22]; exact offUVY_add_lt h24 owner (by decide))
  let s23 := { writeReg s22 r5 (wImm h24 hdrOwnerCountBase) with pc := s22.pc + 1 }
  have hpc23 : s23.pc = P.offUVY + 23 := by simp [s23, hpc22]
  have hr5_23 : (readReg s23 r5).val = hdrOwnerCountBase := by
    rw [stepReg_self16 s22 s23 r5 _ rfl]; rfl
  have st23 := step_loadInput_next (input := input) (by rw [hpc23]; exact hf23)
    (by rw [hr5_23]; exact hOC) (by rw [hpc23]; exact offUVY_add_lt h24 owner (by decide))
  let s24 := { writeReg s23 r9 ownerCountBaseW with pc := s23.pc + 1 }
  have hpc24 : s24.pc = P.offUVY + 24 := by simp [s24, hpc23]
  have hr0_24 : readReg s24 r0 = dW :=
    (stepReg_eq16_pair (s₀ := s22) rfl rfl (by decide) (by decide)).trans hr0_22
  have hadd24 : (add (readReg s24 r9) (readReg s24 r0)).val = ownerCountBaseW.val + dW.val := by
    have hr9 : readReg s24 r9 = ownerCountBaseW := stepReg_self16 s23 s24 r9 ownerCountBaseW rfl
    rw [hr9, hr0_24, add_no_wrap _ _ hCntLt]
  have st24 := step_add_next (input := input) (by rw [hpc24]; exact hf24)
    (by rw [hpc24]; exact offUVY_add_lt h24 owner (by decide))
  let s25 := { writeReg s24 r9 (add (readReg s24 r9) (readReg s24 r0)) with pc := s24.pc + 1 }
  have hpc25 : s25.pc = P.offUVY + 25 := by simp [s25, hpc24]
  have hr9_25 : (readReg s25 r9).val = ownerCountBaseW.val + dW.val := by
    rw [stepReg_self16 s24 s25 r9 _ rfl]; exact hadd24
  have st25 := step_loadInput_next (input := input) (by rw [hpc25]; exact hf25)
    (by rw [hr9_25]; exact hCnt) (by rw [hpc25]; exact offUVY_add_lt h24 owner (by decide))
  let s26 := { writeReg s25 r9 cntW with pc := s25.pc + 1 }
  have hpc26 : s26.pc = P.offUVY + 26 := by simp [s26, hpc25]
  have st26 := step_imm_next (input := input) (by rw [hpc26]; exact hf26)
    (by rw [hpc26]; exact offUVY_add_lt h24 owner (by decide))
  let s27 := { writeReg s26 r5 (wImm h24 3) with pc := s26.pc + 1 }
  have hpc27 : s27.pc = P.offUVY + 27 := by simp [s27, hpc26]
  have hr9_27 : readReg s27 r9 = cntW :=
    (stepReg_eq16 s26 s27 r5 r9 _ rfl (by decide)).trans (stepReg_self16 s25 s26 r9 cntW rfl)
  have hr5_27 : readReg s27 r5 = wImm h24 3 := stepReg_self16 s26 s27 r5 (wImm h24 3) rfl
  have h27 : Steps (v14QueryArray bits h24 owner) input 7 s20 s27 :=
    Steps.cons st20 (Steps.cons st21 (Steps.cons st22 (Steps.cons st23
      (Steps.cons st24 (Steps.cons st25 (Steps.cons st26 (.zero _)))))))
  have st27 := step_branchLt_next (input := input) (by rw [hpc27]; exact hf27) (by
    split
    · exact offTrue_lt_size h24 owner
    · exact offUVY_add_lt h24 owner (by decide))
  by_cases hCnt3 : cntW.val < 3
  · simp only [hCnt3, ↓reduceIte]
    have hltb27 : ltb (readReg s27 r9) (readReg s27 r5) = true := by
      rw [hr9_27, hr5_27, ltb]; simp [wImm]; exact decide_eq_true hCnt3
    rw [hltb27] at st27
    exact ⟨_, 8, by omega, h27.append (Steps.cons st27 (.zero _)), rfl⟩
  · simp only [hCnt3, ↓reduceIte]
    have hltb27 : ltb (readReg s27 r9) (readReg s27 r5) = false := by
      rw [hr9_27, hr5_27, ltb]; simp [wImm]; exact decide_eq_false hCnt3
    rw [hltb27] at st27
    let s28 := { s27 with pc := P.offUVY + 28 }
    have hr0_28 : readReg s28 r0 = dW :=
      (stepReg_eq16 s26 s27 r5 r0 _ rfl (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s24) rfl rfl (by decide) (by decide)).trans hr0_24
    have hr3_28 : readReg s28 r3 = yW :=
      (stepReg_eq16 s26 s27 r5 r3 _ rfl (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s24) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s22) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s20) rfl rfl (by decide) (by decide)).trans hr3
    have hr7_28 : readReg s28 r7 = uW :=
      (stepReg_eq16 s26 s27 r5 r7 _ rfl (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s24) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s22) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s20) rfl rfl (by decide) (by decide)).trans hr7
    have hr8_28 : readReg s28 r8 = vW :=
      (stepReg_eq16 s26 s27 r5 r8 _ rfl (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s24) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s22) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s20) rfl rfl (by decide) (by decide)).trans hr8
    have hr15_28 : readReg s28 r15 = readReg s20 r15 :=
      (stepReg_eq16 s26 s27 r5 r15 _ rfl (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s24) rfl rfl (by decide) (by decide)).trans <|
      (stepReg_eq16_pair (s₀ := s22) rfl rfl (by decide) (by decide)).trans <|
      stepReg_eq16_pair (s₀ := s20) rfl rfl (by decide) (by decide)
    have hdata28 : s28.data = s20.data := rfl
    obtain ⟨t, h28, hpcT, hdataT, hr0T, hr1T, hr2T, hr3T, hr4T, hr15T⟩ :=
      run_segUVY_tail28 h24 owner rfl hr0_28 hr3_28 hr7_28 hr8_28
        hSS hUSLt hVSLt hYSLt hUS hVS hYS hDir
    exact ⟨t, (h27.append (Steps.cons st27 (.zero _))).append h28,
      hpcT, by rw [hdataT, hdata28, hdataSz],
      hr0T, hr1T, hr2T, hr3T, hr4T, hr15T.trans hr15_28, by rw [hdataT, hdata28],
      hdataT.trans hdata28⟩

private theorem run_segUVY {inputCap workCap : Nat}
    {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap workCap hi hw)}
    {s : State (layout16 bits inputCap workCap hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offUVY)
    (hdataSz : s.data.size = 64)
    {uW vW aW bW dW ownerCountBaseW cntW selfBaseW uSlotW vSlotW ySlotW dirBaseW : Word bits}
    (hU : s.data[scU]? = some uW) (hV : s.data[scV]? = some vW)
    (hA : s.data[scA]? = some aW) (hB : s.data[scB]? = some bW)
    (hD : s.data[scD]? = some dW)
    (hOC : input.words[hdrOwnerCountBase]? = some ownerCountBaseW)
    (hCnt : input.words[ownerCountBaseW.val + dW.val]? = some cntW)
    (hSS : input.words[hdrSelfSlot]? = some selfBaseW)
    (hUS : input.words[selfBaseW.val + uW.val]? = some uSlotW)
    (hVS : input.words[selfBaseW.val + vW.val]? = some vSlotW)
    (hYS : input.words[selfBaseW.val + (readReg s r3).val]? = some ySlotW)
    (hDir : input.words[hdrOwnerDir]? = some dirBaseW) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    if (readReg s r3).val = uW.val then
      ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offSingle ∧ t.data.size = 64 ∧ t.data[scX]? = some aW ∧ t.data[scT]? = s.data[scT]?
    else if (readReg s r3).val = vW.val then
      ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offSingle ∧ t.data.size = 64 ∧ t.data[scX]? = some bW ∧ t.data[scT]? = s.data[scT]?
    else if cntW.val < 3 then
      ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
    else
      ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
        t.pc = P.offOwner ∧ t.data.size = 64 ∧
        readReg t r0 = dW ∧ readReg t r1 = uSlotW ∧ readReg t r2 = vSlotW ∧
        readReg t r3 = ySlotW ∧ readReg t r4 = dirBaseW ∧
        readReg t r15 = readReg s r15 ∧
        t.data[scTag]? = s.data[scTag]? ∧
        t.data[scA]? = s.data[scA]? ∧
        t.data[scB]? = s.data[scB]? := by
  intro P
  have hf0 := (getElem?_v14_segUVY h24 owner (by decide : 0 < segUVYSize)).trans rfl
  have hf1 := (getElem?_v14_segUVY h24 owner (by decide : 1 < segUVYSize)).trans rfl
  have hf2 := (getElem?_v14_segUVY h24 owner (by decide : 2 < segUVYSize)).trans rfl
  have hf3 := (getElem?_v14_segUVY h24 owner (by decide : 3 < segUVYSize)).trans rfl
  have hf4 := (getElem?_v14_segUVY h24 owner (by decide : 4 < segUVYSize)).trans rfl
  have hf5 := (getElem?_v14_segUVY h24 owner (by decide : 5 < segUVYSize)).trans rfl
  have hf6 := (getElem?_v14_segUVY h24 owner (by decide : 6 < segUVYSize)).trans rfl
  have hf7 := (getElem?_v14_segUVY h24 owner (by decide : 7 < segUVYSize)).trans rfl
  have hf8 := (getElem?_v14_segUVY h24 owner (by decide : 8 < segUVYSize)).trans rfl
  have hf9 := (getElem?_v14_segUVY h24 owner (by decide : 9 < segUVYSize)).trans rfl
  have hf10 := (getElem?_v14_segUVY h24 owner (by decide : 10 < segUVYSize)).trans rfl
  have hf11 := (getElem?_v14_segUVY h24 owner (by decide : 11 < segUVYSize)).trans rfl
  have hf12 := (getElem?_v14_segUVY h24 owner (by decide : 12 < segUVYSize)).trans rfl
  have hf13 := (getElem?_v14_segUVY h24 owner (by decide : 13 < segUVYSize)).trans rfl
  have hf14 := (getElem?_v14_segUVY h24 owner (by decide : 14 < segUVYSize)).trans rfl
  have hf15 := (getElem?_v14_segUVY h24 owner (by decide : 15 < segUVYSize)).trans rfl
  have hf16 := (getElem?_v14_segUVY h24 owner (by decide : 16 < segUVYSize)).trans rfl
  have hf17 := (getElem?_v14_segUVY h24 owner (by decide : 17 < segUVYSize)).trans rfl
  have hf18 := (getElem?_v14_segUVY h24 owner (by decide : 18 < segUVYSize)).trans rfl
  have hf19 := (getElem?_v14_segUVY h24 owner (by decide : 19 < segUVYSize)).trans rfl
  have st0 := step_imm_next (input := input) (by rw [hpc]; exact hf0)
    (by rw [hpc]; exact offUVY_add_lt h24 owner (by decide))
  let s1 := { writeReg s r5 (wImm h24 scY) with pc := s.pc + 1 }
  have hpc1 : s1.pc = P.offUVY + 1 := by dsimp [P]; simp [s1, hpc]
  have hr5_1 : (readReg s1 r5).val = scY := by
    rw [stepReg_self16 s s1 r5 _ rfl]; rfl
  have hidx1 : (readReg s1 r5).val < s1.data.size := by
    rw [hr5_1, show s1.data = s.data from rfl, hdataSz]; decide
  have st1 := step_storeData_next (input := input) (by rw [hpc1]; exact hf1) hidx1
    (by rw [hpc1]; exact offUVY_add_lt h24 owner (by decide))
  let s2 := { s1 with
    pc := s1.pc + 1
    data := s1.data.set (readReg s1 r5).val (readReg s1 r3) hidx1
    data_size := by simp only [Array.size_set, s1.data_size] }
  have hpc2 : s2.pc = P.offUVY + 2 := by simp [s2, hpc1]
  have hdata2Sz : s2.data.size = 64 := by
    change (s1.data.set _ _ hidx1).size = 64; simp [show s1.data = s.data from rfl, hdataSz]
  have hr3_2 : readReg s2 r3 = readReg s r3 := stepReg_eq16 s s2 r5 r3 _ rfl (by decide)
  have hr15_2 : readReg s2 r15 = readReg s r15 := stepReg_eq16 s s2 r5 r15 _ rfl (by decide)
  have h2_u : s2.data[scU]? = some uW := by
    change (s1.data.set _ _ hidx1)[scU]? = some uW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hU
  have h2_v : s2.data[scV]? = some vW := by
    change (s1.data.set _ _ hidx1)[scV]? = some vW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hV
  have h2_a : s2.data[scA]? = some aW := by
    change (s1.data.set _ _ hidx1)[scA]? = some aW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hA
  have h2_b : s2.data[scB]? = some bW := by
    change (s1.data.set _ _ hidx1)[scB]? = some bW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hB
  have h2_d : s2.data[scD]? = some dW := by
    change (s1.data.set _ _ hidx1)[scD]? = some dW
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; exact hD
  have h2_t : s2.data[scT]? = s.data[scT]? := by
    change (s1.data.set _ _ hidx1)[scT]? = s.data[scT]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  have h2_tag : s2.data[scTag]? = s.data[scTag]? := by
    change (s1.data.set _ _ hidx1)[scTag]? = s.data[scTag]?
    rw [getElem?_set_ne (by rw [hr5_1]; decide)]; rfl
  have st2 := step_imm_next (input := input) (by rw [hpc2]; exact hf2)
    (by rw [hpc2]; exact offUVY_add_lt h24 owner (by decide))
  let s3 := { writeReg s2 r5 (wImm h24 scU) with pc := s2.pc + 1 }
  have hpc3 : s3.pc = P.offUVY + 3 := by simp [s3, hpc2]
  have hr5_3 : (readReg s3 r5).val = scU := by
    rw [stepReg_self16 s2 s3 r5 _ rfl]; rfl
  have st3 := step_loadData_next (input := input) (by rw [hpc3]; exact hf3)
    (by rw [show s3.data = s2.data from rfl, hr5_3]; exact h2_u)
    (by rw [hpc3]; exact offUVY_add_lt h24 owner (by decide))
  let s4 := { writeReg s3 r7 uW with pc := s3.pc + 1 }
  have hpc4 : s4.pc = P.offUVY + 4 := by simp [s4, hpc3]
  have st4 := step_imm_next (input := input) (by rw [hpc4]; exact hf4)
    (by rw [hpc4]; exact offUVY_add_lt h24 owner (by decide))
  let s5 := { writeReg s4 r5 (wImm h24 scV) with pc := s4.pc + 1 }
  have hpc5 : s5.pc = P.offUVY + 5 := by simp [s5, hpc4]
  have hr5_5 : (readReg s5 r5).val = scV := by
    rw [stepReg_self16 s4 s5 r5 _ rfl]; rfl
  have st5 := step_loadData_next (input := input) (by rw [hpc5]; exact hf5)
    (by rw [show s5.data = s2.data from rfl, hr5_5]; exact h2_v)
    (by rw [hpc5]; exact offUVY_add_lt h24 owner (by decide))
  let s6 := { writeReg s5 r8 vW with pc := s5.pc + 1 }
  have hpc6 : s6.pc = P.offUVY + 6 := by simp [s6, hpc5]
  have hr3_6 : readReg s6 r3 = readReg s r3 :=
    (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans hr3_2
  have hr7_6 : readReg s6 r7 = uW :=
    (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans (stepReg_self16 s3 s4 r7 uW rfl)
  have hr8_6 : readReg s6 r8 = vW := stepReg_self16 s5 s6 r8 vW rfl
  have hr15_6 : readReg s6 r15 = readReg s r15 :=
    (stepReg_eq16_pair (s₀ := s4) rfl rfl (by decide) (by decide)).trans <|
    (stepReg_eq16_pair (s₀ := s2) rfl rfl (by decide) (by decide)).trans hr15_2
  have h6 : Steps (v14QueryArray bits h24 owner) input 6 s s6 :=
    Steps.cons st0 (Steps.cons st1 (Steps.cons st2 (Steps.cons st3 (Steps.cons st4 (Steps.cons st5 (.zero _))))))
  have st6 := step_branchLt_next (input := input) (by rw [hpc6]; exact hf6) (by
    split <;> exact offUVY_add_lt h24 owner (by decide))
  have after13 {k13 : Nat} (hk13 : k13 ≤ 8)
      (h13 : Steps (v14QueryArray bits h24 owner) input k13 s { s6 with pc := P.offUVY + 13 }) :
      if (readReg s r3).val = vW.val then
        ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
          t.pc = P.offSingle ∧ t.data.size = 64 ∧ t.data[scX]? = some bW ∧ t.data[scT]? = s.data[scT]?
      else if cntW.val < 3 then
        ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
      else
        ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
          t.pc = P.offOwner ∧ t.data.size = 64 ∧
          readReg t r0 = dW ∧ readReg t r1 = uSlotW ∧ readReg t r2 = vSlotW ∧
          readReg t r3 = ySlotW ∧ readReg t r4 = dirBaseW ∧
          readReg t r15 = readReg s r15 ∧
          t.data[scTag]? = s.data[scTag]? ∧
          t.data[scA]? = s.data[scA]? ∧
          t.data[scB]? = s.data[scB]? := by
    let s13 := { s6 with pc := P.offUVY + 13 }
    have hpc13 : s13.pc = P.offUVY + 13 := rfl
    have st13 := step_branchLt_next (input := input) (by rw [hpc13]; exact hf13) (by
      split <;> exact offUVY_add_lt h24 owner (by decide))
    have after20 {k20 : Nat} (hk20 : k20 ≤ 10)
        (h20 : Steps (v14QueryArray bits h24 owner) input k20 s { s6 with pc := P.offUVY + 20 }) :
        if cntW.val < 3 then
          ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧ t.pc = P.offTrue
        else
          ∃ t k, k ≤ 38 ∧ Steps (v14QueryArray bits h24 owner) input k s t ∧
            t.pc = P.offOwner ∧ t.data.size = 64 ∧
            readReg t r0 = dW ∧ readReg t r1 = uSlotW ∧ readReg t r2 = vSlotW ∧
            readReg t r3 = ySlotW ∧ readReg t r4 = dirBaseW ∧
            readReg t r15 = readReg s r15 ∧
            t.data[scTag]? = s.data[scTag]? ∧
            t.data[scA]? = s.data[scA]? ∧
            t.data[scB]? = s.data[scB]? := by
      let s20 := { s6 with pc := P.offUVY + 20 }
      have hYS20 : input.words[selfBaseW.val + (readReg s r3).val]? = some ySlotW := hYS
      have htail := run_segUVY_tail20 h24 owner (s20 := s20) rfl hdata2Sz hr3_6 hr7_6 hr8_6
        h2_d hOC hCnt hSS hUS hVS hYS20 hDir
      by_cases hCnt3 : cntW.val < 3
      · simp only [hCnt3, ↓reduceIte] at htail ⊢
        obtain ⟨t, kT, hkT, hT, hpcT⟩ := htail
        exact ⟨t, k20 + kT, by omega, h20.append hT, hpcT⟩
      · simp only [hCnt3, ↓reduceIte] at htail ⊢
        obtain ⟨t, hT, hpcT, hszT, hr0T, hr1T, hr2T, hr3T, hr4T, hr15T, htagT, hdataT⟩ := htail
        exact ⟨t, k20 + 18, by omega, h20.append hT, hpcT, hszT, hr0T, hr1T, hr2T, hr3T, hr4T,
          hr15T.trans hr15_6, by rw [htagT]; exact h2_tag,
          by rw [hdataT]; exact h2_a.trans hA.symm, by rw [hdataT]; exact h2_b.trans hB.symm⟩
    by_cases hYV : (readReg s r3).val = vW.val
    · simp only [hYV, ↓reduceIte]
      have hltb13 : ltb (readReg s13 r3) (readReg s13 r8) = false := by
        change ltb (readReg s6 r3) (readReg s6 r8) = false
        rw [hr3_6, hr8_6, ltb, hYV]; exact decide_eq_false (Nat.lt_irrefl _)
      rw [hltb13] at st13
      let s14 := { s13 with pc := P.offUVY + 14 }
      have hpc14 : s14.pc = P.offUVY + 14 := rfl
      have st14 := step_branchLt_next (input := input) (by rw [hpc14]; exact hf14) (by
        split <;> exact offUVY_add_lt h24 owner (by decide))
      have hltb14 : ltb (readReg s14 r8) (readReg s14 r3) = false := by
        change ltb (readReg s6 r8) (readReg s6 r3) = false
        rw [hr8_6, hr3_6, ltb, hYV]; exact decide_eq_false (Nat.lt_irrefl _)
      rw [hltb14] at st14
      let s15 := { s14 with pc := P.offUVY + 15 }
      have hpc15 : s15.pc = P.offUVY + 15 := rfl
      have st15 := step_imm_next (input := input) (by rw [hpc15]; exact hf15)
        (by rw [hpc15]; exact offUVY_add_lt h24 owner (by decide))
      let s16 := { writeReg s15 r5 (wImm h24 scB) with pc := s15.pc + 1 }
      have hpc16 : s16.pc = P.offUVY + 16 := by simp [s16, hpc15]
      have hr5_16 : (readReg s16 r5).val = scB := by
        rw [stepReg_self16 s15 s16 r5 _ rfl]; rfl
      have st16 := step_loadData_next (input := input) (by rw [hpc16]; exact hf16)
        (by rw [show s16.data = s2.data from rfl, hr5_16]; exact h2_b)
        (by rw [hpc16]; exact offUVY_add_lt h24 owner (by decide))
      let s17 := { writeReg s16 r9 bW with pc := s16.pc + 1 }
      have hpc17 : s17.pc = P.offUVY + 17 := by simp [s17, hpc16]
      have st17 := step_imm_next (input := input) (by rw [hpc17]; exact hf17)
        (by rw [hpc17]; exact offUVY_add_lt h24 owner (by decide))
      let s18 := { writeReg s17 r5 (wImm h24 scX) with pc := s17.pc + 1 }
      have hpc18 : s18.pc = P.offUVY + 18 := by simp [s18, hpc17]
      have hr5_18 : (readReg s18 r5).val = scX := by
        rw [stepReg_self16 s17 s18 r5 _ rfl]; rfl
      have hidx18 : (readReg s18 r5).val < s18.data.size := by
        rw [hr5_18, show s18.data = s2.data from rfl, hdata2Sz]; decide
      have st18 := step_storeData_next (input := input) (by rw [hpc18]; exact hf18) hidx18
        (by rw [hpc18]; exact offUVY_add_lt h24 owner (by decide))
      let s19 := { s18 with
        pc := s18.pc + 1
        data := s18.data.set (readReg s18 r5).val (readReg s18 r9) hidx18
        data_size := by simp only [Array.size_set, s18.data_size] }
      have hpc19 : s19.pc = P.offUVY + 19 := by simp [s19, hpc18]
      have st19 := step_goto_next (input := input) (by rw [hpc19]; exact hf19) (offSingle_lt_size h24 owner)
      have hr9_18 : readReg s18 r9 = bW :=
        (stepReg_eq16 s17 s18 r5 r9 _ rfl (by decide)).trans (stepReg_self16 s16 s17 r9 bW rfl)
      refine ⟨_, k13 + 7, by omega,
        h13.append (Steps.cons st13 (Steps.cons st14 (Steps.cons st15
          (Steps.cons st16 (Steps.cons st17 (Steps.cons st18 (Steps.cons st19 (.zero _)))))))),
        rfl, ?_, ?_, ?_⟩
      · change (s18.data.set _ _ hidx18).size = 64
        rw [Array.size_set, show s18.data = s2.data from rfl, hdata2Sz]
      · change (s18.data.set _ _ hidx18)[scX]? = some bW
        rw [getElem?_set_if, hr5_18, hr9_18]; simp only [↓reduceIte]
      · change (s18.data.set _ _ hidx18)[scT]? = s.data[scT]?
        rw [getElem?_set_ne (by rw [hr5_18]; decide), show s18.data = s2.data from rfl, h2_t]
    · simp only [hYV, ↓reduceIte]
      by_cases hlt13 : (readReg s r3).val < vW.val
      · have hltb13 : ltb (readReg s13 r3) (readReg s13 r8) = true := by
          change ltb (readReg s6 r3) (readReg s6 r8) = true
          rw [hr3_6, hr8_6, ltb]; exact decide_eq_true hlt13
        rw [hltb13] at st13
        exact after20 (by omega) (h13.append (Steps.cons st13 (.zero _)))
      · have hltb13 : ltb (readReg s13 r3) (readReg s13 r8) = false := by
          change ltb (readReg s6 r3) (readReg s6 r8) = false
          rw [hr3_6, hr8_6, ltb]; exact decide_eq_false hlt13
        rw [hltb13] at st13
        let s14 := { s13 with pc := P.offUVY + 14 }
        have hpc14 : s14.pc = P.offUVY + 14 := rfl
        have st14 := step_branchLt_next (input := input) (by rw [hpc14]; exact hf14) (by
          split <;> exact offUVY_add_lt h24 owner (by decide))
        have hltb14 : ltb (readReg s14 r8) (readReg s14 r3) = true := by
          change ltb (readReg s6 r8) (readReg s6 r3) = true
          rw [hr8_6, hr3_6, ltb, decide_eq_true]; omega
        rw [hltb14] at st14
        exact after20 (by omega) (h13.append (Steps.cons st13 (Steps.cons st14 (.zero _))))
  by_cases hYU : (readReg s r3).val = uW.val
  · simp only [hYU, ↓reduceIte]
    have hltb6 : ltb (readReg s6 r3) (readReg s6 r7) = false := by
      rw [hr3_6, hr7_6, ltb, hYU]; exact decide_eq_false (Nat.lt_irrefl _)
    rw [hltb6] at st6
    let s7 := { s6 with pc := P.offUVY + 7 }
    have hpc7 : s7.pc = P.offUVY + 7 := rfl
    have st7 := step_branchLt_next (input := input) (by rw [hpc7]; exact hf7) (by
      split <;> exact offUVY_add_lt h24 owner (by decide))
    have hltb7 : ltb (readReg s7 r7) (readReg s7 r3) = false := by
      change ltb (readReg s6 r7) (readReg s6 r3) = false
      rw [hr7_6, hr3_6, ltb, hYU]; exact decide_eq_false (Nat.lt_irrefl _)
    rw [hltb7] at st7
    let s8 := { s7 with pc := P.offUVY + 8 }
    have hpc8 : s8.pc = P.offUVY + 8 := rfl
    have st8 := step_imm_next (input := input) (by rw [hpc8]; exact hf8)
      (by rw [hpc8]; exact offUVY_add_lt h24 owner (by decide))
    let s9 := { writeReg s8 r5 (wImm h24 scA) with pc := s8.pc + 1 }
    have hpc9 : s9.pc = P.offUVY + 9 := by simp [s9, hpc8]
    have hr5_9 : (readReg s9 r5).val = scA := by
      rw [stepReg_self16 s8 s9 r5 _ rfl]; rfl
    have st9 := step_loadData_next (input := input) (by rw [hpc9]; exact hf9)
      (by rw [show s9.data = s2.data from rfl, hr5_9]; exact h2_a)
      (by rw [hpc9]; exact offUVY_add_lt h24 owner (by decide))
    let s10 := { writeReg s9 r9 aW with pc := s9.pc + 1 }
    have hpc10 : s10.pc = P.offUVY + 10 := by simp [s10, hpc9]
    have st10 := step_imm_next (input := input) (by rw [hpc10]; exact hf10)
      (by rw [hpc10]; exact offUVY_add_lt h24 owner (by decide))
    let s11 := { writeReg s10 r5 (wImm h24 scX) with pc := s10.pc + 1 }
    have hpc11 : s11.pc = P.offUVY + 11 := by simp [s11, hpc10]
    have hr5_11 : (readReg s11 r5).val = scX := by
      rw [stepReg_self16 s10 s11 r5 _ rfl]; rfl
    have hidx11 : (readReg s11 r5).val < s11.data.size := by
      rw [hr5_11, show s11.data = s2.data from rfl, hdata2Sz]; decide
    have st11 := step_storeData_next (input := input) (by rw [hpc11]; exact hf11) hidx11
      (by rw [hpc11]; exact offUVY_add_lt h24 owner (by decide))
    let s12 := { s11 with
      pc := s11.pc + 1
      data := s11.data.set (readReg s11 r5).val (readReg s11 r9) hidx11
      data_size := by simp only [Array.size_set, s11.data_size] }
    have hpc12 : s12.pc = P.offUVY + 12 := by simp [s12, hpc11]
    have st12 := step_goto_next (input := input) (by rw [hpc12]; exact hf12) (offSingle_lt_size h24 owner)
    have hr9_11 : readReg s11 r9 = aW :=
      (stepReg_eq16 s10 s11 r5 r9 _ rfl (by decide)).trans (stepReg_self16 s9 s10 r9 aW rfl)
    refine ⟨_, 13, by omega,
      h6.append (Steps.cons st6 (Steps.cons st7 (Steps.cons st8 (Steps.cons st9
        (Steps.cons st10 (Steps.cons st11 (Steps.cons st12 (.zero _)))))))),
      rfl, ?_, ?_, ?_⟩
    · change (s11.data.set _ _ hidx11).size = 64
      rw [Array.size_set, show s11.data = s2.data from rfl, hdata2Sz]
    · change (s11.data.set _ _ hidx11)[scX]? = some aW
      rw [getElem?_set_if, hr5_11, hr9_11]; simp only [↓reduceIte]
    · change (s11.data.set _ _ hidx11)[scT]? = s.data[scT]?
      rw [getElem?_set_ne (by rw [hr5_11]; decide), show s11.data = s2.data from rfl, h2_t]
  · simp only [hYU, ↓reduceIte]
    by_cases hlt6 : (readReg s r3).val < uW.val
    · have hltb6 : ltb (readReg s6 r3) (readReg s6 r7) = true := by
        rw [hr3_6, hr7_6, ltb]; exact decide_eq_true hlt6
      rw [hltb6] at st6
      exact after13 (by omega) (h6.append (Steps.cons st6 (.zero _)))
    · have hltb6 : ltb (readReg s6 r3) (readReg s6 r7) = false := by
        rw [hr3_6, hr7_6, ltb]; exact decide_eq_false hlt6
      rw [hltb6] at st6
      let s7 := { s6 with pc := P.offUVY + 7 }
      have hpc7 : s7.pc = P.offUVY + 7 := rfl
      have st7 := step_branchLt_next (input := input) (by rw [hpc7]; exact hf7) (by
        split <;> exact offUVY_add_lt h24 owner (by decide))
      have hltb7 : ltb (readReg s7 r7) (readReg s7 r3) = true := by
        change ltb (readReg s6 r7) (readReg s6 r3) = true
        rw [hr7_6, hr3_6, ltb, decide_eq_true]; omega
      rw [hltb7] at st7
      exact after13 (by omega) (h6.append (Steps.cons st6 (Steps.cons st7 (.zero _))))

end SegmentRunners

end Execution

/-! ### 5. Owner Placement, Graph Reduction & Global Index Certificate -/

section IndexAndCorrectness

open PaperB.OracleContract (WordIndex)
open PaperB.StaticLookup.RamEulerLCA
open PaperB.StaticLookup.RamLevelQuery
open PaperB.StaticLookup.LadderHeights (Order)
open PaperB.LabelledQuotient

private theorem run_of_steps_halt_exact {bits : Nat} {L : Layout bits}
    {code : Program L} {input : Input L} {t : State L}
    (hhalt : step code input t = some (.halted t)) :
    ∀ {m : Nat} {u : State L}, Steps code input m u t →
      run code input (m + 1) u = some ⟨t, m + 1⟩ := by
  intro m u hs
  induction hs with
  | zero _ => simp [run, hhalt]
  | cons hst _ ih =>
    rw [run, hst]
    simp only
    rw [ih hhalt]

theorem run_of_steps_halt {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L}
    {k fuel : Nat} {s t : State L}
    (hsteps : Steps code input k s t)
    (hhalt : step code input t = some (.halted t))
    (hfuel : k + 1 ≤ fuel) :
    run code input fuel s = some ⟨t, k + 1⟩ :=
  run_mono (run_of_steps_halt_exact hhalt hsteps) hfuel

private theorem isForestAncestor_iff_ancestor {N : Nat} (parent : Fin N → Fin N)
    (a u : Fin N) :
    IsForestAncestor parent a u ↔ Digraph.Ancestor parent a u := by
  constructor
  · intro h
    induction h with
    | refl => exact Digraph.Ancestor.refl
    | step v _ ih => exact Digraph.Ancestor.step v ih
  · intro h
    induction h with
    | refl => exact IsForestAncestor.refl
    | step v _ ih => exact IsForestAncestor.step v ih

private theorem rank_injective_of_acyclic {g : Digraph} (hAcyc : g.IsAcyclic) :
    ∃ rank : Fin g.vertexCount → Nat,
      (∀ u v, g.HasArc u v → rank u < rank v) ∧
      (∀ ⦃u v⦄, rank u = rank v → u = v) := by
  obtain ⟨r0, hr0⟩ := hAcyc
  let N := g.vertexCount
  let rank : Fin N → Nat := fun v => r0 v * N + v.val
  refine ⟨rank, fun u v arc => ?_, fun u v eq => ?_⟩
  · have hlt := hr0 u v arc
    have h1 : r0 u * N + u.val < r0 u * N + N := Nat.add_lt_add_left u.isLt _
    have h2 : r0 u * N + N = (r0 u + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (r0 u + 1) * N ≤ r0 v * N := Nat.mul_le_mul_right N hlt
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.le_trans h3 (Nat.le_add_right _ _))
  · dsimp [rank] at eq
    by_cases hlt1 : r0 u < r0 v
    · have : r0 u * N + u.val < r0 v * N + v.val := by
        have h1 : r0 u * N + u.val < (r0 u + 1) * N := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left u.isLt _
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right N hlt1) (Nat.le_add_right _ _))
      omega
    · by_cases hlt2 : r0 v < r0 u
      · have : r0 v * N + v.val < r0 u * N + u.val := by
          have h1 : r0 v * N + v.val < (r0 v + 1) * N := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left v.isLt _
          exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right N hlt2) (Nat.le_add_right _ _))
        omega
      · have hr : r0 u = r0 v := by omega
        rw [hr] at eq
        exact Fin.ext (by omega)

private theorem avoidPath_drop_unreachable_right {g : Digraph} {r a b t : Fin g.vertexCount}
    (hb : ¬ g.InitiallyReachable r b) :
    g.SurvivingPath (fun x => x = a ∨ x = b) r t ↔ g.SurvivingPath (· = a) r t := by
  constructor
  · intro p
    exact p.mono (fun _ h => Or.inl h)
  · intro p
    have lift : ∀ {s u : Fin g.vertexCount}, AvoidPath g.HasArc (· = a) s u →
        g.InitiallyReachable r s → AvoidPath g.HasArc (fun x => x = a ∨ x = b) s u := by
      intro s u q hs
      induction q with
      | refl w alive => exact .refl w (fun h => h.elim alive (fun hwb => hb (hwb ▸ hs)))
      | step w z v alive arc _ ih =>
        have hz : g.InitiallyReachable r z := hs.trans (.step w z z (fun h => h) arc (.refl z (fun h => h)))
        exact .step w z v (fun h => h.elim alive (fun hwb => hb (hwb ▸ hs))) arc (ih hz)
    exact lift p (.refl r (fun h => h))

private theorem avoidPath_drop_unreachable_one {g : Digraph} {r a t : Fin g.vertexCount}
    (ha : ¬ g.InitiallyReachable r a) :
    g.SurvivingPath (· = a) r t ↔ g.InitiallyReachable r t := by
  constructor
  · intro p
    exact p.mono (fun _ h => False.elim h)
  · intro p
    have lift : ∀ {s u : Fin g.vertexCount}, AvoidPath g.HasArc (fun _ => False) s u →
        g.InitiallyReachable r s → AvoidPath g.HasArc (· = a) s u := by
      intro s u q hs
      induction q with
      | refl w _ => exact .refl w (fun hwa => ha (hwa ▸ hs))
      | step w z v _ arc _ ih =>
        have hz : g.InitiallyReachable r z := hs.trans (.step w z z (fun h => h) arc (.refl z (fun h => h)))
        exact .step w z v (fun hwa => ha (hwa ▸ hs)) arc (ih hz)
    exact lift p (.refl r (fun h => h))

private theorem avoidPath_comparable_dom {g : Digraph} {r a b t : Fin g.vertexCount}
    (hdom : g.Dominates r a b) :
    g.SurvivingPath (fun x => x = a ∨ x = b) r t ↔ g.SurvivingPath (· = a) r t := by
  constructor
  · intro p
    exact p.mono (fun _ h => Or.inl h)
  · intro p
    have lift : ∀ {s u : Fin g.vertexCount}, AvoidPath g.HasArc (· = a) s u →
        AvoidPath g.HasArc (· = a) r s →
        AvoidPath g.HasArc (fun x => x = a ∨ x = b) s u := by
      intro s u q pref
      induction q with
      | refl w alive =>
        exact .refl w (fun h => h.elim alive (fun hwb => hdom (hwb ▸ pref)))
      | step w z v alive arc rest ih =>
        have pz : AvoidPath g.HasArc (· = a) r z :=
          pref.trans (.step w z z alive arc (.refl z rest.source_alive))
        exact .step w z v (fun h => h.elim alive (fun hwb => hdom (hwb ▸ pref))) arc (ih pz)
    exact lift p (.refl r p.source_alive)

private theorem exec_relocated_lca {bits inputCap : Nat}
    (h24 : 24 < 2 ^ bits) (owner : OwnerCodeFactory)
    {hi : inputCap ≤ 2 ^ bits} {hw : queryWorkCapV14 ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap queryWorkCapV14 hi hw)}
    {s : State (layout16 bits inputCap queryWorkCapV14 hi hw)}
    (hpc : s.pc = (computeLayoutPCs bits h24 owner.codeLen).offLCA)
    {N length width extra arenaCap gtBase : Nat}
    {gtSlice : Array (Word bits)} (hGtFits : gtSlice.size ≤ 2 ^ bits)
    (hiFit : gtBase + gtSlice.size ≤ input.words.size)
    (hiSlice : ∀ j < gtSlice.size, input.words[gtBase + j]? = gtSlice[j]?)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth)
    (tour : EulerColumns root parent length)
    (B : RamStaticEulerTables.Banks length width (extra + 1) arenaCap)
    (positive : 0 < width) (fitsWord : length ≤ 2 ^ bits)
    (sealed : RamStaticEulerTables.QueryPayload B
      (⟨gtSlice, rfl⟩ : Input (RamForestProgram.layout bits gtSlice.size 2 hGtFits
        (Nat.le_trans (by decide : 2 ≤ queryWorkCapV14) hw)))
      (fun i => depth (tour.vertex i)) positive (Fin.pos (tour.first root)))
    {firstBase visitBase : Nat}
    (columns : Columns tour firstBase visitBase gtSlice)
    (x y : Fin N)
    (hr15 : (readReg s r15).val = gtBase)
    (hFirst : (readReg s r2).val = firstBase)
    (hVisit : (readReg s r3).val = visitBase)
    (hX : (readReg s r10).val = x.val)
    (hY : (readReg s r11).val = y.val)
    (hOwner : (readReg s r0).val = B.euler.metadata.source + length)
    (hMicro : (readReg s r12).val = B.micro.base)
    (hCtrl : (readReg s r13).val = B.euler.control)
    (hDepth : (readReg s r14).val = B.euler.metadata.source) :
    ∃ t steps, ∃ d : Fin N, steps ≤ 298 ∧
      Steps (v14QueryArray bits h24 owner) input steps s t ∧
      t.pc = (computeLayoutPCs bits h24 owner.codeLen).offCheckD ∧
      t.data.size = 64 ∧
      (readReg t r0).val = d.val ∧
      IsForestAncestor parent d x ∧
      IsForestAncestor parent d y ∧
      (∀ z, IsForestAncestor parent z x → IsForestAncestor parent z y → IsForestAncestor parent z d) ∧
      readReg t r15 = readReg s r15 ∧
      (∀ j, 2 ≤ j → t.data[j]? = s.data[j]?) := by
  have wide : 1 < 2 ^ bits := Nat.lt_trans (by decide : 1 < 24) h24
  have h2Le : 2 ≤ queryWorkCapV14 := by decide
  have hw0 : 2 ≤ 2 ^ bits := Nat.le_trans h2Le hw
  let gtInput : Input (RamForestProgram.layout bits gtSlice.size 2 hGtFits hw0) := ⟨gtSlice, rfl⟩
  have hs0 : 0 < s.data.size := Nat.lt_of_lt_of_le (by decide : 0 < 64) (Nat.le_of_eq s.data_size.symm)
  have hs1 : 1 < s.data.size := Nat.lt_of_lt_of_le (by decide : 1 < 64) (Nat.le_of_eq s.data_size.symm)
  let s0 : State (RamForestProgram.layout bits gtSlice.size 2 hGtFits hw0) :=
    { regs := Array.ofFn (fun i : Fin 15 => readReg s (ρ15 i))
      data := #[s.data[0]'hs0, s.data[1]'hs1]
      pc := 0
      regs_size := Array.size_ofFn
      data_size := rfl }
  have hReg0 : ∀ i : Fin 15, readReg s0 i = readReg s (ρ15 i) := by
    intro i; simp [s0, readReg]
  obtain ⟨res₀, _, work, d, hwork, hrun, _, _, hdVal, hAncX, hAncY, hGreatest, _⟩ :=
    RamEulerLCA.run_queryPhase wide gtInput tree tour B positive fitsWord sealed
      firstBase visitBase columns x y s0 (by decide : 1 < 2)
      (by change (readReg s0 2).val = firstBase; rw [hReg0]; exact hFirst)
      (by change (readReg s0 3).val = visitBase; rw [hReg0]; exact hVisit)
      (by change (readReg s0 10).val = x.val; rw [hReg0]; exact hX)
      (by change (readReg s0 11).val = y.val; rw [hReg0]; exact hY)
      (by change (readReg s0 0).val = B.euler.metadata.source + length; rw [hReg0]; exact hOwner)
      (by change (readReg s0 12).val = B.micro.base; rw [hReg0]; exact hMicro)
      (by change (readReg s0 13).val = B.euler.control; rw [hReg0]; exact hCtrl)
      (by change (readReg s0 14).val = B.euler.metadata.source; rw [hReg0]; exact hDepth)
  have ha : OffsetAgreement (computeLayoutPCs bits h24 owner.codeLen).offLCA
      (lcaRawCode bits h24) (RamProgram.FixedROM.Phase.initial s0) s := by
    refine ⟨by simp [RamProgram.FixedROM.Phase.initial, pcOffset, hpc],
      fun i => (hReg0 i).symm, fun j hj => ?_⟩
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · simp [RamProgram.FixedROM.Phase.initial, s0, getElem?_pos s.data 0 hs0]
    · simp [RamProgram.FixedROM.Phase.initial, s0, getElem?_pos s.data 1 hs1]
  have rel := relocated_lca (bits := bits) h24 owner gtSlice.size inputCap queryWorkCapV14
    (hi₀ := hGtFits) (hw₀ := hw0) (hi := hi) (hw := hw) h2Le
  obtain ⟨t, steps, hstepsLe, hSteps, hpcT, hRegsT, hr15T, _, hDataT⟩ :=
    run_relocatedInputOffset (i := input) (i₀ := gtInput) rel hiFit hiSlice hrun ha hr15
  have hSteps' : Steps (v14QueryArray bits h24 owner) input steps s t :=
    hSteps
  refine ⟨t, steps, d, by dsimp only at hstepsLe; omega, hSteps', hpcT, t.data_size, ?_, hAncX, hAncY, hGreatest, hr15T, hDataT⟩
  have h0eq := hRegsT 0
  change readReg t r0 = readReg res₀ 0 at h0eq
  rw [h0eq]
  exact hdVal

private theorem exec_relocated_la {bits inputCap : Nat}
    (h24 : 24 < 2 ^ bits) (owner : OwnerCodeFactory)
    {hi : inputCap ≤ 2 ^ bits} {hw : queryWorkCapV14 ≤ 2 ^ bits}
    {input : Input (layout16 bits inputCap queryWorkCapV14 hi hw)}
    {s : State (layout16 bits inputCap queryWorkCapV14 hi hw)}
    (which : Fin 3)
    (hpc : s.pc =
      if which.val = 0 then (computeLayoutPCs bits h24 owner.codeLen).offLAu
      else if which.val = 1 then (computeLayoutPCs bits h24 owner.codeLen).offLAv
      else (computeLayoutPCs bits h24 owner.codeLen).offLAy)
    {N length width gtBase header : Nat}
    {gtSlice : Array (Word bits)} (hGtFits : gtSlice.size ≤ 2 ^ bits)
    (hiFit : gtBase + gtSlice.size ≤ input.words.size)
    (hiSlice : ∀ j < gtSlice.size, input.words[gtBase + j]? = gtSlice[j]?)
    {root : Fin N} {parent : Fin N → Fin N} {depth : Fin N → Nat}
    {order : Order root parent} {tour : EulerColumns root parent length}
    {positive : 0 < width} {nonempty : 0 < length}
    (tree : ValidDepthTree root parent depth)
    (T : Payload (depth := depth)
      (⟨gtSlice, rfl⟩ : Input (RamForestProgram.layout bits gtSlice.size 0 hGtFits (Nat.zero_le _)))
      header tour order positive nonempty)
    (x : Fin N) (h : Nat) (above : h ≤ depth x)
    (hFit : h + width < 2 ^ bits) (bFit : width + width < 2 ^ bits)
    (hr15 : (readReg s r15).val = gtBase)
    (hVert : (readReg s r3).val = x.val)
    (hLevel : (readReg s r14).val = h)
    (hDesc : (readReg s r13).val = header) :
    let P := computeLayoutPCs bits h24 owner.codeLen
    ∃ (t : State (layout16 bits inputCap queryWorkCapV14 hi hw)) (steps : Nat), ∃ y : Fin N, steps ≤ 206 ∧
      Steps (v14QueryArray bits h24 owner) input steps s t ∧
      t.pc = (if which.val = 0 then P.offPrepV else if which.val = 1 then P.offPrepY else P.offUVY) ∧
      t.data.size = 64 ∧
      (readReg t r3).val = y.val ∧
      IsForestAncestor parent y x ∧
      depth y = h ∧
      readReg t r15 = readReg s r15 ∧
      (∀ j : Nat, t.data[j]? = s.data[j]?) := by
  intro P
  have wide : 11 < 2 ^ bits := Nat.lt_trans (by decide : 11 < 24) h24
  have hw0 : 0 ≤ 2 ^ bits := Nat.zero_le _
  let gtInput : Input (RamForestProgram.layout bits gtSlice.size 0 hGtFits hw0) := ⟨gtSlice, rfl⟩
  let s0 : State (RamForestProgram.layout bits gtSlice.size 0 hGtFits hw0) :=
    { regs := Array.ofFn (fun i : Fin 15 => readReg s (ρ15 i))
      data := #[]
      pc := 0
      regs_size := Array.size_ofFn
      data_size := rfl }
  have hReg0 : ∀ i : Fin 15, readReg s0 i = readReg s (ρ15 i) := by
    intro i; simp [s0, readReg]
  obtain ⟨res₀, y, work, _, hwork, hrun, _, _, hyVal, hAnc, hDep, _⟩ :=
    RamLevelQuery.run_levelAncestor wide gtInput tree T x h above hFit bFit s0
      (by change (readReg s0 3).val = x.val; rw [hReg0]; exact hVert)
      (by change (readReg s0 14).val = h; rw [hReg0]; exact hLevel)
      (by change (readReg s0 13).val = header; rw [hReg0]; exact hDesc)
  let base := match which with | 0 => P.offLAu | 1 => P.offLAv | 2 => P.offLAy
  have hpcBase : s.pc = base := by
    rcases which with ⟨_ | _ | _ | _, hw⟩
    · exact hpc
    · exact hpc
    · exact hpc
    · exact absurd hw (by omega)
  have ha : OffsetAgreement base (laRawCode bits h24) (RamProgram.FixedROM.Phase.initial s0) s :=
    ⟨by simp [RamProgram.FixedROM.Phase.initial, pcOffset, hpcBase],
     fun i => (hReg0 i).symm, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  have rel := relocated_la (bits := bits) h24 owner gtSlice.size inputCap queryWorkCapV14
    (hi₀ := hGtFits) (hw₀ := hw0) (hi := hi) (hw := hw) which
  obtain ⟨t, steps, hstepsLe, hSteps, hpcT, hRegsT, hr15T, _, hDataT⟩ :=
    run_relocatedInputOffset (i := input) (i₀ := gtInput) rel hiFit hiSlice hrun ha hr15
  have hSteps' : Steps (v14QueryArray bits h24 owner) input steps s t :=
    hSteps
  have hpcT' : t.pc =
      (if which.val = 0 then P.offPrepV else if which.val = 1 then P.offPrepY else P.offUVY) := by
    rcases which with ⟨_ | _ | _ | _, hw⟩
    · exact hpcT
    · exact hpcT
    · exact hpcT
    · exact absurd hw (by omega)
  refine ⟨t, steps, y, by dsimp only at hstepsLe; omega, hSteps', hpcT', t.data_size, ?_, hAnc, hDep, hr15T, fun j => hDataT j (Nat.zero_le _)⟩
  have h3eq := hRegsT 3
  change readReg t r3 = readReg res₀ 3 at h3eq
  rw [h3eq]
  exact hyVal

private theorem child_of_depth_succ {N : Nat} {root : Fin N}
    {parent : Fin N → Fin N} {depth : Fin N → Nat}
    (tree : ValidDepthTree root parent depth) {d c x : Fin N}
    (hdc : depth c = depth d + 1)
    (hdx : IsForestAncestor parent d x)
    (hcx : IsForestAncestor parent c x) :
    parent c = d ∧ c ≠ d := by
  have hcNeRoot : c ≠ root := by
    intro h
    rw [h, tree.depth_root] at hdc
    omega
  have hpcAnc : IsForestAncestor parent (parent c) x :=
    IsForestAncestor.trans (IsForestAncestor.step c IsForestAncestor.refl) hcx
  have hpcDep : depth (parent c) = depth d := by
    have hs := tree.depth_step c hcNeRoot
    omega
  refine ⟨tree.eq_of_ancestors_same_depth hpcAnc hdx hpcDep, fun h => by rw [h] at hdc; omega⟩

/-- Full Paper B v1.4 `Theorem 1.1` sealed index certificate linking the dense global
dominator/Euler/level-ancestor tables (`RamGlobalStaticTree`) with the retained
third-block owner-directory oracle (`OwnerCodeFactory`). -/
structure ValidGlobalQueryIndexV14 (owner : OwnerCodeFactory)
    (g : Digraph) (r : Fin g.vertexCount) (I : WordIndex) : Type where
  h24 : 24 < 2 ^ I.bits
  hI : I.words.size ≤ 2 ^ I.bits
  hWork : queryWorkCapV14 ≤ 2 ^ I.bits
  hV : g.vertexCount ≤ 2 ^ I.bits
  hVerts : I.vertices = g.vertexCount
  hHdrFit : hdrV14Size ≤ I.words.size
  Q : Nat
  qPos : 0 < Q
  qLeBits : Q ≤ 2 ^ I.bits
  gDag : Digraph
  dagVC : gDag.vertexCount = Q
  dagAcyc : gDag.IsAcyclic
  denseToOrig : Fin Q → Fin g.vertexCount
  origToDense : Fin g.vertexCount → Nat
  rootEq : denseToOrig ⟨0, qPos⟩ = r
  unreachMap : ∀ v, ¬ g.InitiallyReachable r v → origToDense v = 0
  reachMap : ∀ v, g.InitiallyReachable r v → ∃ d : Fin Q, origToDense v = d.val + 1 ∧ denseToOrig d = v
  denseReach : ∀ d : Fin Q, g.InitiallyReachable r (denseToOrig d) ∧ origToDense (denseToOrig d) = d.val + 1
  dagSurvivingIff : ∀ (failed : Fin g.vertexCount → Prop) (tD : Fin Q),
    gDag.SurvivingPath (fun x => failed (denseToOrig ⟨x.val, dagVC ▸ x.isLt⟩))
      ⟨0, dagVC ▸ qPos⟩ ⟨tD.val, dagVC ▸ tD.isLt⟩ ↔
      g.SurvivingPath failed r (denseToOrig tD)
  parent : Fin Q → Fin Q
  depth : Fin Q → Nat
  parentSpec : gDag.ParentSpec ⟨0, dagVC ▸ qPos⟩
    (fun x => ⟨(parent ⟨x.val, dagVC ▸ x.isLt⟩).val, dagVC ▸ (parent ⟨x.val, dagVC ▸ x.isLt⟩).isLt⟩)
  tree : ValidDepthTree ⟨0, qPos⟩ parent depth
  order : Order ⟨0, qPos⟩ parent
  width : Nat
  positive : 0 < width
  widthFit : width + width < 2 ^ I.bits
  length : Nat
  nonempty : 0 < length
  tourLenFit : length ≤ 2 ^ I.bits
  tour : EulerColumns ⟨0, qPos⟩ parent length
  gtBase : Nat
  gtSlice : Array (Word I.bits)
  hGtFits : gtSlice.size ≤ 2 ^ I.bits
  gtFit : gtBase + gtSlice.size ≤ I.words.size
  gtAgree : ∀ j < gtSlice.size, I.words[gtBase + j]? = gtSlice[j]?
  eulerExtra : Nat
  eulerArena : Nat
  eulerBanks : RamStaticEulerTables.Banks length width (eulerExtra + 1) eulerArena
  eulerPayload : RamStaticEulerTables.QueryPayload eulerBanks
    (⟨gtSlice, rfl⟩ : Input (RamForestProgram.layout I.bits gtSlice.size 2 hGtFits
      (Nat.le_trans (by decide : 2 ≤ queryWorkCapV14) hWork)))
    (fun i => depth (tour.vertex i)) positive (Fin.pos (tour.first ⟨0, qPos⟩))
  firstBase : Nat
  visitBase : Nat
  eulerCols : Columns tour firstBase visitBase gtSlice
  treeHeader : Nat
  levelPayload : Payload (depth := depth)
    (⟨gtSlice, rfl⟩ : Input (RamForestProgram.layout I.bits gtSlice.size 0 hGtFits (Nat.zero_le _)))
    treeHeader tour order positive nonempty
  origToDenseBase : Nat
  entryBase : Nat
  stopBase : Nat
  depthBase : Nat
  ownerDirBase : Nat
  ownerCountBase : Nat
  selfSlotBase : Nat
  gtBaseW : Word I.bits
  hGT : I.words[hdrGlobalTreeBase]? = some gtBaseW ∧ gtBaseW.val = gtBase
  hODBase : ∃ w : Word I.bits, I.words[hdrOrigToDense]? = some w ∧ w.val = origToDenseBase
  hFirstHdr : ∃ w : Word I.bits, I.words[hdrFirstBase]? = some w ∧ w.val = firstBase
  hVisitHdr : ∃ w : Word I.bits, I.words[hdrVisitBase]? = some w ∧ w.val = visitBase
  hEulerOwnerHdr : ∃ w : Word I.bits,
    I.words[hdrEulerOwner]? = some w ∧ w.val = eulerBanks.euler.metadata.source + length
  hMicroHdr : ∃ w : Word I.bits, I.words[hdrMicroBase]? = some w ∧ w.val = eulerBanks.micro.base
  hEulerCtrlHdr : ∃ w : Word I.bits, I.words[hdrEulerControl]? = some w ∧ w.val = eulerBanks.euler.control
  hTourDepthHdr : ∃ w : Word I.bits, I.words[hdrTourDepth]? = some w ∧ w.val = eulerBanks.euler.metadata.source
  hTreeHdr : ∃ w : Word I.bits, I.words[hdrTreeHeader]? = some w ∧ w.val = treeHeader
  hEntryHdr : ∃ w : Word I.bits, I.words[hdrEntryBase]? = some w ∧ w.val = entryBase
  hStopHdr : ∃ w : Word I.bits, I.words[hdrStopBase]? = some w ∧ w.val = stopBase
  hDepthHdr : ∃ w : Word I.bits, I.words[hdrDepthBase]? = some w ∧ w.val = depthBase
  dirBaseW : Word I.bits
  hOwnerDirHdr : I.words[hdrOwnerDir]? = some dirBaseW ∧ dirBaseW.val = ownerDirBase
  hOwnerCntHdr : ∃ w : Word I.bits, I.words[hdrOwnerCountBase]? = some w ∧ w.val = ownerCountBase
  hSelfSlotHdr : ∃ w : Word I.bits, I.words[hdrSelfSlot]? = some w ∧ w.val = selfSlotBase
  origToDenseAt : ∀ v : Fin g.vertexCount, ∃ w : Word I.bits,
    I.words[origToDenseBase + v.val]? = some w ∧ w.val = origToDense v
  entryAt : ∀ d : Fin Q, ∃ w : Word I.bits,
    I.words[entryBase + d.val]? = some w ∧ w.val = entry ⟨0, qPos⟩ parent depth d
  stopAt : ∀ d : Fin Q, ∃ w : Word I.bits,
    I.words[stopBase + d.val]? = some w ∧
      w.val = entry ⟨0, qPos⟩ parent depth d + (dfsSubtree ⟨0, qPos⟩ parent depth d).length
  depthAt : ∀ d : Fin Q, ∃ w : Word I.bits,
    I.words[depthBase + d.val]? = some w ∧ w.val = depth d ∧
      w.val + 1 < 2 ^ I.bits ∧ w.val + 1 + width < 2 ^ I.bits
  ownerCountAt : ∀ d : Fin Q, ∃ w : Word I.bits,
    I.words[ownerCountBase + d.val]? = some w ∧
      (∀ u v y : Fin Q, parent u = d → parent v = d → parent y = d →
        u ≠ d → v ≠ d → y ≠ d → u ≠ v → y ≠ u → y ≠ v → 3 ≤ w.val)
  selfSlotAt : ∀ d : Fin Q, ∃ w : Word I.bits, I.words[selfSlotBase + d.val]? = some w
  ownerBridge : ∀ {d a b tD u v y : Fin Q} {uSlotW vSlotW ySlotW : Word I.bits},
    I.words[selfSlotBase + u.val]? = some uSlotW →
    I.words[selfSlotBase + v.val]? = some vSlotW →
    I.words[selfSlotBase + y.val]? = some ySlotW →
    ¬ IsForestAncestor parent a b → ¬ IsForestAncestor parent b a →
    IsForestAncestor parent d a → IsForestAncestor parent d b → IsForestAncestor parent d tD →
    tD ≠ d → tD ≠ a → tD ≠ b →
    (∀ z, IsForestAncestor parent z a → IsForestAncestor parent z b → IsForestAncestor parent z d) →
    IsForestAncestor parent u a → depth u = depth d + 1 →
    IsForestAncestor parent v b → depth v = depth d + 1 →
    IsForestAncestor parent y tD → depth y = depth d + 1 →
    u ≠ v → y ≠ u → y ≠ v →
    ∀ {s : State (layout16 I.bits I.words.size queryWorkCapV14 hI hWork)},
      s.pc = (computeLayoutPCs I.bits h24 owner.codeLen).offOwner →
      s.data.size = 64 →
      (readReg s r0).val = d.val →
      readReg s r1 = uSlotW →
      readReg s r2 = vSlotW →
      readReg s r3 = ySlotW →
      readReg s r4 = dirBaseW →
      readReg s r15 = gtBaseW →
      ∀ {aW bW : Word I.bits},
        aW.val = a.val → bW.val = b.val →
        s.data[scA]? = some aW → s.data[scB]? = some bW →
        ∃ res k, k ≤ owner.stepBound ∧
        Steps (v14QueryArray I.bits h24 owner) ⟨I.words, rfl⟩ k s res ∧
        res.pc = (computeLayoutPCs I.bits h24 owner.codeLen).offHalt ∧
        ((readReg res r0).val ≠ 0 ↔
          gDag.SurvivingPath (fun w => w.val = a.val ∨ w.val = b.val)
            ⟨0, dagVC ▸ qPos⟩ ⟨tD.val, dagVC ▸ tD.isLt⟩)

end IndexAndCorrectness

/-! ### 6. Uniform `O(1)` Word-RAM Query Execution & Correctness (`Theorem 1.1`) -/

section MasterQueryProof

open PaperB.OracleContract (WordIndex)
open PaperB.StaticLookup.RamEulerLCA
open PaperB.StaticLookup.RamLevelQuery
open PaperB.StaticLookup.LadderHeights (Order)
open PaperB.LabelledQuotient

private def toQ {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (x : Fin V.gDag.vertexCount) : Fin V.Q :=
  ⟨x.val, Nat.lt_of_lt_of_eq x.isLt V.dagVC⟩

private def toDag {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (x : Fin V.Q) : Fin V.gDag.vertexCount :=
  ⟨x.val, Nat.lt_of_lt_of_eq x.isLt V.dagVC.symm⟩

private def parDag {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I) :
    Fin V.gDag.vertexCount → Fin V.gDag.vertexCount :=
  fun x => toDag V (V.parent (toQ V x))

private theorem ancestor_parDag_iff {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (x y : Fin V.Q) :
    Digraph.Ancestor (parDag V) (toDag V x) (toDag V y) ↔
      IsForestAncestor V.parent x y := by
  constructor
  · intro h
    have aux : ∀ {a b : Fin V.gDag.vertexCount}, Digraph.Ancestor (parDag V) a b →
        IsForestAncestor V.parent (toQ V a) (toQ V b) := by
      intro a b hab
      induction hab with
      | refl => exact IsForestAncestor.refl
      | step v _ ih => exact IsForestAncestor.step (toQ V v) ih
    exact aux h
  · intro h
    induction h with
    | refl => exact Digraph.Ancestor.refl
    | step v _ ih => exact Digraph.Ancestor.step (toDag V v) ih

private theorem surviving_dag_to_orig {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (failed : Fin g.vertexCount → Prop) (t : Fin g.vertexCount) (tD : Fin V.Q)
    (htD : V.denseToOrig tD = t) :
    V.gDag.SurvivingPath (fun x => failed (V.denseToOrig (toQ V x)))
      (toDag V ⟨0, V.qPos⟩) (toDag V tD) ↔ g.SurvivingPath failed r t := by
  rw [← htD]
  exact V.dagSurvivingIff failed tD

private theorem denseToOrig_inj {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    {x y : Fin V.Q} (eq : V.denseToOrig x = V.denseToOrig y) : x = y := by
  have hx := (V.denseReach x).2
  have hy := (V.denseReach y).2
  rw [eq] at hx
  exact Fin.ext (by omega)

private theorem dominates_dag_iff_anc {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (x y : Fin V.Q) :
    V.gDag.Dominates (toDag V ⟨0, V.qPos⟩) (toDag V x) (toDag V y) ↔
      IsForestAncestor V.parent x y := by
  let rD : Fin V.gDag.vertexCount := toDag V ⟨0, V.qPos⟩
  let y' : Fin V.gDag.vertexCount := toDag V y
  have hReachY : V.gDag.InitiallyReachable rD y' :=
    (V.dagSurvivingIff (fun _ => False) y).mpr (V.denseReach y).1
  obtain ⟨rank, progress, _⟩ := rank_injective_of_acyclic V.dagAcyc
  have hAnc := (Digraph.ancestor_iff_dominates progress V.parentSpec
    (d := toDag V x) hReachY).symm
  exact hAnc.trans (ancestor_parDag_iff V x y)

private theorem ancestor_iff_surviving_single {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (aD tD : Fin V.Q) :
    V.gDag.SurvivingPath (fun x => V.denseToOrig (toQ V x) = V.denseToOrig aD)
      (toDag V ⟨0, V.qPos⟩) (toDag V tD) ↔
      ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth aD tD := by
  have hPred : (fun x : Fin V.gDag.vertexCount =>
      V.denseToOrig (toQ V x) = V.denseToOrig aD) =
      (fun x : Fin V.gDag.vertexCount => x = toDag V aD) := by
    funext x
    apply propext
    constructor
    · intro h
      exact Fin.ext (congrArg (Fin.val : Fin V.Q → Nat) (denseToOrig_inj V h))
    · intro h
      subst h
      rfl
  rw [hPred, ← isForestAncestor_iff_dfsIntervalContains V.tree aD tD, ← dominates_dag_iff_anc V aD tD]
  exact Classical.not_not.symm

private theorem pred_pair_dag_eq {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (aD bD : Fin V.Q) :
    (fun x : Fin V.gDag.vertexCount =>
      V.denseToOrig (toQ V x) = V.denseToOrig aD ∨
      V.denseToOrig (toQ V x) = V.denseToOrig bD) =
      (fun x : Fin V.gDag.vertexCount => x = toDag V aD ∨ x = toDag V bD) := by
  funext x
  apply propext
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext (congrArg (Fin.val : Fin V.Q → Nat) (denseToOrig_inj V h)))
    · exact Or.inr (Fin.ext (congrArg (Fin.val : Fin V.Q → Nat) (denseToOrig_inj V h)))
  · rintro (h | h)
    · exact Or.inl (by subst h; rfl)
    · exact Or.inr (by subst h; rfl)

private theorem pred_pair_val_eq {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (aD bD : Fin V.Q) :
    (fun x : Fin V.gDag.vertexCount => x.val = aD.val ∨ x.val = bD.val) =
      (fun x : Fin V.gDag.vertexCount => x = toDag V aD ∨ x = toDag V bD) := by
  funext x
  apply propext
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · rintro (h | h)
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)

private theorem exec_two_fail_uvy {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (F : FailureSet I.vertices) (tOrig : Fin I.vertices) (fuel : Nat)
    (hFuel : 1130 + owner.stepBound ≤ fuel)
    {aOrig bOrig : Fin g.vertexCount}
    (hFg : (V.hVerts ▸ F) = .two aOrig bOrig)
    (aD bD tD d u v y : Fin V.Q)
    (haOrig : V.denseToOrig aD = aOrig) (hbOrig : V.denseToOrig bD = bOrig)
    (htOrig : V.denseToOrig tD = ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩)
    (hnab : ¬ IsForestAncestor V.parent aD bD) (hnba : ¬ IsForestAncestor V.parent bD aD)
    (hda : IsForestAncestor V.parent d aD) (hdb : IsForestAncestor V.parent d bD)
    (hdt : IsForestAncestor V.parent d tD)
    (htNeD : tD ≠ d) (htNeA : tD ≠ aD) (htNeB : tD ≠ bD)
    (hlcaMax : ∀ z, IsForestAncestor V.parent z aD → IsForestAncestor V.parent z bD →
      IsForestAncestor V.parent z d)
    (hua : IsForestAncestor V.parent u aD) (hdepU : V.depth u = V.depth d + 1)
    (hvb : IsForestAncestor V.parent v bD) (hdepV : V.depth v = V.depth d + 1)
    (hyt : IsForestAncestor V.parent y tD) (hdepY : V.depth y = V.depth d + 1)
    {s : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
    {k : Nat} (hk : k ≤ 1068)
    (hsteps : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ k
      ((SealedQueryR.Phase.mk (by decide) I.words queryWorkCapV14 V.hI V.hWork
        (v14QueryCode owner I.bits I.words.size V.hI V.hWork
          (Nat.lt_trans (by decide : 2 < 24) V.h24))).initialState
        (SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV)
          (Nat.lt_trans (by decide : 2 < 24) V.h24) F tOrig)) s)
    (hpc : s.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offUVY)
    (hsz : s.data.size = 64)
    {uW vW aW bW dW tW : Word I.bits}
    (hr3 : (readReg s r3).val = y.val) (hr15 : readReg s r15 = V.gtBaseW)
    (hU : s.data[scU]? = some uW) (huW : uW.val = u.val)
    (hV : s.data[scV]? = some vW) (hvW : vW.val = v.val)
    (hA : s.data[scA]? = some aW) (haW : aW.val = aD.val)
    (hB : s.data[scB]? = some bW) (hbW : bW.val = bD.val)
    (hD : s.data[scD]? = some dW) (hdW : dW.val = d.val)
    (hT : s.data[scT]? = some tW) (htW : tW.val = tD.val) :
    let h2 : 2 < 2 ^ I.bits := Nat.lt_trans (by decide : 2 < 24) V.h24
    let phase : SealedQueryR.Phase I.bits 16 :=
      { index := I.words, workCap := queryWorkCapV14, hR := by decide
        hI := V.hI, hWork := V.hWork
        code := v14QueryCode owner I.bits I.words.size V.hI V.hWork h2 }
    ∃ obs : SealedQuery.Observation,
      phase.observe (SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig) fuel = some obs ∧
      obs.operations ≤ 1210 + owner.stepBound ∧
      (obs.answer = true ↔
        g.ReachableAvoiding (V.hVerts ▸ F) r ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩) := by
  intro h2 phase
  let q := SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig
  let s0 : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork) := phase.initialState q
  let t : Fin g.vertexCount := ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩
  let Fg : FailureSet g.vertexCount := V.hVerts ▸ F
  have hCode : phase.code = v14QueryArray I.bits V.h24 owner := by
    dsimp [phase, v14QueryCode]
    split
    case isTrue _ => rfl
    case isFalse h => exact absurd V.h24 h
  have hFgGoal : g.ReachableAvoiding Fg r t ↔
      V.gDag.SurvivingPath (fun w => w = toDag V aD ∨ w = toDag V bD)
        (toDag V ⟨0, V.qPos⟩) (toDag V tD) := by
    rw [show Fg = V.hVerts ▸ F from rfl, hFg]
    change g.SurvivingPath (fun x => x = aOrig ∨ x = bOrig) r t ↔ _
    rw [← surviving_dag_to_orig V (fun x => x = aOrig ∨ x = bOrig) t tD htOrig,
      ← haOrig, ← hbOrig, pred_pair_dag_eq]
  obtain ⟨rank, progress, injRank⟩ := rank_injective_of_acyclic V.dagAcyc
  let rD : Fin V.gDag.vertexCount := toDag V ⟨0, V.qPos⟩
  let a' : Fin V.gDag.vertexCount := toDag V aD
  let b' : Fin V.gDag.vertexCount := toDag V bD
  let t' : Fin V.gDag.vertexCount := toDag V tD
  have hReachD : V.gDag.InitiallyReachable rD (toDag V d) :=
    (V.dagSurvivingIff (fun _ => False) d).mpr (V.denseReach d).1
  have hReachA : V.gDag.InitiallyReachable rD a' :=
    (V.dagSurvivingIff (fun _ => False) aD).mpr (V.denseReach aD).1
  have hReachB : V.gDag.InitiallyReachable rD b' :=
    (V.dagSurvivingIff (fun _ => False) bD).mpr (V.denseReach bD).1
  have hReachT : V.gDag.InitiallyReachable rD t' :=
    (V.dagSurvivingIff (fun _ => False) tD).mpr (V.denseReach tD).1
  have habDag : ¬ Digraph.Ancestor (parDag V) a' b' := fun h => hnab ((ancestor_parDag_iff V aD bD).mp h)
  have hbaDag : ¬ Digraph.Ancestor (parDag V) b' a' := fun h => hnba ((ancestor_parDag_iff V bD aD).mp h)
  have hlet := last_exit_test V.dagAcyc progress injRank V.parentSpec habDag hbaDag
  obtain ⟨d', hd', hLcaDag, A, C, B, hAC, hBfst, hBsnd, hBranches⟩ := hlet.2.2.2.2 hReachA hReachB
  have hdEq : d' = toDag V d := by
    have haDom : V.gDag.Dominates rD d' a' ∧ V.gDag.Dominates rD d' b' :=
      (hLcaDag d').mpr (Digraph.dominates_refl (g := V.gDag) (r := rD))
    have hancD : IsForestAncestor V.parent (toQ V d') d :=
      hlcaMax _ ((dominates_dag_iff_anc V (toQ V d') aD).mp haDom.1)
        ((dominates_dag_iff_anc V (toQ V d') bD).mp haDom.2)
    have hdaDom : V.gDag.Dominates rD (toDag V d) d' :=
      (hLcaDag (toDag V d)).mp
        ⟨(dominates_dag_iff_anc V d aD).mpr hda, (dominates_dag_iff_anc V d bD).mpr hdb⟩
    have hancD' : IsForestAncestor V.parent d (toQ V d') :=
      (dominates_dag_iff_anc V d (toQ V d')).mp hdaDom
    have hEqVal := V.tree.eq_of_isForestAncestor_le_depth hancD' (V.tree.depth_le_of_isForestAncestor hancD)
    exact Fin.ext (congrArg Fin.val hEqVal).symm
  subst d'
  obtain ⟨ocW, hOC, hOCVal⟩ := V.hOwnerCntHdr
  obtain ⟨cntW, hCnt, hCntGe⟩ := V.ownerCountAt d
  obtain ⟨ssW, hSS, hSSVal⟩ := V.hSelfSlotHdr
  obtain ⟨uSlotW, hUS⟩ := V.selfSlotAt u
  obtain ⟨vSlotW, hVS⟩ := V.selfSlotAt v
  obtain ⟨ySlotW, hYS⟩ := V.selfSlotAt y
  let dirW := V.dirBaseW
  obtain ⟨hDir, _⟩ := V.hOwnerDirHdr
  have hUV : u ≠ v := by
    intro eq
    rw [eq] at hua
    have hvd := hlcaMax v hua hvb
    have := V.tree.depth_le_of_isForestAncestor hvd
    omega
  obtain ⟨hpu, huNe⟩ := child_of_depth_succ V.tree hdepU hda hua
  obtain ⟨hpv, hvNe⟩ := child_of_depth_succ V.tree hdepV hdb hvb
  obtain ⟨hpy, hyNe⟩ := child_of_depth_succ V.tree hdepY hdt hyt
  have hSegUVY := run_segUVY V.h24 owner (input := ⟨I.words, rfl⟩) hpc hsz hU hV hA hB hD
    hOC (by rw [hdW, hOCVal]; exact hCnt) hSS (by rw [huW, hSSVal]; exact hUS)
    (by rw [hvW, hSSVal]; exact hVS) (by rw [hr3, hSSVal]; exact hYS) hDir
  have finishSingleUVY {kS : Nat} {uS : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
      (hkS : kS ≤ 1106)
      (hstepsS : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ kS s0 uS)
      (hpcS : uS.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offSingle)
      (hszS : uS.data.size = 64)
      {xD : Fin V.Q} {xW : Word I.bits} (hxW : xW.val = xD.val)
      (hx : uS.data[scX]? = some xW) (ht : uS.data[scT]? = some tW)
      (hEquiv : V.gDag.SurvivingPath (fun w => w = a' ∨ w = b') rD t' ↔
        ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD) :
      ∃ obs : SealedQuery.Observation,
        phase.observe q fuel = some obs ∧
        obs.operations ≤ 1210 + owner.stepBound ∧
        (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
    obtain ⟨ebW, hE, hEVal⟩ := V.hEntryHdr
    obtain ⟨sbW, hS, hSVal⟩ := V.hStopHdr
    obtain ⟨exW, hEx, hExVal⟩ := V.entryAt xD
    obtain ⟨sxW, hSx, hSxVal⟩ := V.stopAt xD
    obtain ⟨etW, hEt, hEtVal⟩ := V.entryAt tD
    obtain ⟨sRes, ks, hks, hsSteps, hsPC, _⟩ :=
      run_segSingle V.h24 owner (input := ⟨I.words, rfl⟩) hpcS hszS hx ht hE hS
        (by rw [hEVal, hxW]; exact hEx) (by rw [hSVal, hxW]; exact hSx)
        (by rw [hEVal, htW]; exact hEt)
    by_cases hIn : exW.val ≤ etW.val ∧ etW.val < sxW.val
    · rw [ite_eq_left hIn] at hsPC
      have hInt : dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
        rw [dfsIntervalContains, ← hSxVal, ← hExVal, ← hEtVal]; exact hIn
      obtain ⟨f, hFst, hFhalt, hFr0⟩ := run_segFalse V.h24 owner (input := ⟨I.words, rfl⟩) hsPC
      have hrun : run phase.code phase.input fuel s0 = some ⟨f, (kS + ks + 1) + 1⟩ := by
        rw [hCode]
        exact run_of_steps_halt ((hstepsS.append hsSteps).append hFst) hFhalt (by omega)
      refine ⟨phase.report s0 ⟨f, (kS + ks + 1) + 1⟩, ?_, ?_, ?_⟩
      · simp only [SealedQueryR.Phase.observe, show phase.initialState q = s0 from rfl, hrun]; rfl
      · simp only [SealedQueryR.Phase.report]
        have hr : s0.regs.size = 16 := s0.regs_size
        have hd : s0.data.size = 64 := s0.data_size
        omega
      · simp only [SealedQueryR.Phase.report, decide_eq_true_eq, hFgGoal]
        exact ⟨fun hz => False.elim (hz hFr0), fun hp => False.elim (hEquiv.mp hp hInt)⟩
    · rw [ite_eq_right hIn] at hsPC
      have hNotInt : ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
        rw [dfsIntervalContains, ← hSxVal, ← hExVal, ← hEtVal]; exact hIn
      obtain ⟨f, hTst, hThalt, hTr0⟩ := run_segTrue V.h24 owner (input := ⟨I.words, rfl⟩) hsPC
      have hrun : run phase.code phase.input fuel s0 = some ⟨f, (kS + ks + 1) + 1⟩ := by
        rw [hCode]
        exact run_of_steps_halt ((hstepsS.append hsSteps).append hTst) hThalt (by omega)
      refine ⟨phase.report s0 ⟨f, (kS + ks + 1) + 1⟩, ?_, ?_, ?_⟩
      · simp only [SealedQueryR.Phase.observe, show phase.initialState q = s0 from rfl, hrun]; rfl
      · simp only [SealedQueryR.Phase.report]
        have hr : s0.regs.size = 16 := s0.regs_size
        have hd : s0.data.size = 64 := s0.data_size
        omega
      · simp only [SealedQueryR.Phase.report, decide_eq_true_eq, hFgGoal]
        exact ⟨fun _ => hEquiv.mpr hNotInt, fun _ => by exact (by rw [hTr0]; decide : (readReg f r0).val ≠ 0)⟩
  have hDomT : V.gDag.Dominates rD (toDag V d) t' :=
    (dominates_dag_iff_anc V d tD).mpr hdt
  let Z : Digraph.SiblingVertex V.gDag rD (toDag V d) := ⟨t', hReachT, hDomT⟩
  have hSameChildEquiv : ∀ (c xD : Fin V.Q) (hcPar : V.parent c = d) (hcNe : c ≠ d)
      (hcx : IsForestAncestor V.parent c xD) (hct : IsForestAncestor V.parent c tD)
      (hxEq : xD = aD ∨ xD = bD),
      V.gDag.SurvivingPath (fun w => w = a' ∨ w = b') rD t' ↔
        ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
    intro c xD hcPar hcNe hcx hct hxEq
    have hcReach : V.gDag.InitiallyReachable rD (toDag V c) :=
      (V.dagSurvivingIff (fun _ => False) c).mpr (V.denseReach c).1
    let cKey : Digraph.SiblingBlockKey V.gDag rD (toDag V d) (parDag V) :=
      ⟨toDag V c, Or.inr ⟨Fin.ext (congrArg (Fin.val : Fin V.Q → Nat) hcPar),
        fun h => hcNe (Fin.ext (congrArg (Fin.val : Fin V.gDag.vertexCount → Nat) h)), hcReach⟩⟩
    have hcKeyNe : cKey.val ≠ toDag V d :=
      fun h => hcNe (Fin.ext (congrArg (Fin.val : Fin V.gDag.vertexCount → Nat) h))
    have hZBlock : Digraph.siblingBlockOf progress injRank V.parentSpec Z = cKey :=
      (Digraph.siblingBlockOf_eq_child_iff progress injRank V.parentSpec Z cKey hcKeyNe).2
        ((dominates_dag_iff_anc V c tD).mpr hct)
    have hXBlock : ∀ K : Digraph.SiblingVertex V.gDag rD (toDag V d),
        K.val = toDag V xD →
        Digraph.siblingBlockOf progress injRank V.parentSpec K = cKey := by
      intro K hKx
      exact (Digraph.siblingBlockOf_eq_child_iff progress injRank V.parentSpec K cKey hcKeyNe).2
        (by rw [hKx]; exact (dominates_dag_iff_anc V c xD).mpr hcx)
    have hDomX : V.gDag.SurvivingPath (fun w => w = a' ∨ w = b') rD t' ↔
        ¬ V.gDag.Dominates rD (toDag V xD) t' := by
      rcases hBranches with ⟨_, _, hBranchA, hBranchC, _⟩
      rcases hxEq with rfl | rfl
      · rcases hAC with ⟨hAa, _⟩ | ⟨_, hCa⟩
        · have hSA := hBranchA Z (hZBlock.trans (hXBlock A hAa).symm)
          rwa [hAa] at hSA
        · have hSC := hBranchC Z (hZBlock.trans (hXBlock C hCa).symm)
          rwa [hCa] at hSC
      · rcases hAC with ⟨_, hCb⟩ | ⟨hAb, _⟩
        · have hSC := hBranchC Z (hZBlock.trans (hXBlock C hCb).symm)
          rwa [hCb] at hSC
        · have hSA := hBranchA Z (hZBlock.trans (hXBlock A hAb).symm)
          rwa [hAb] at hSA
    exact hDomX.trans (not_congr ((dominates_dag_iff_anc V xD tD).trans
      (isForestAncestor_iff_dfsIntervalContains V.tree xD tD)))
  by_cases hyu : y.val = u.val
  · have heqCond : (readReg s r3).val = uW.val := by rw [hr3, huW, hyu]
    rw [ite_eq_left heqCond] at hSegUVY
    obtain ⟨sU, ku, hku, hstU, hpcU, hszU, hsX, hsT⟩ := hSegUVY
    have hyuFin : y = u := Fin.ext hyu
    exact finishSingleUVY (by omega) (hsteps.append hstU) hpcU hszU haW hsX (hsT.trans hT)
      (hSameChildEquiv u aD hpu huNe hua (hyuFin ▸ hyt) (Or.inl rfl))
  · have heqCond : (readReg s r3).val ≠ uW.val := by rw [hr3, huW]; exact hyu
    rw [ite_eq_right heqCond] at hSegUVY
    by_cases hyv : y.val = v.val
    · have heqCondV : (readReg s r3).val = vW.val := by rw [hr3, hvW, hyv]
      rw [ite_eq_left heqCondV] at hSegUVY
      obtain ⟨sV, kv, hkv, hstV, hpcV, hszV, hsX, hsT⟩ := hSegUVY
      have hyvFin : y = v := Fin.ext hyv
      exact finishSingleUVY (by omega) (hsteps.append hstV) hpcV hszV hbW hsX (hsT.trans hT)
        (hSameChildEquiv v bD hpv hvNe hvb (hyvFin ▸ hyt) (Or.inr rfl))
    · have heqCondV : (readReg s r3).val ≠ vW.val := by rw [hr3, hvW]; exact hyv
      rw [ite_eq_right heqCondV] at hSegUVY
      have hyNeU : y ≠ u := fun h => hyu (congrArg Fin.val h)
      have hyNeV : y ≠ v := fun h => hyv (congrArg Fin.val h)
      have hCnt3 : ¬ cntW.val < 3 := by
        have hGe := hCntGe u v y hpu hpv hpy huNe hvNe hyNe hUV hyNeU hyNeV
        omega
      rw [ite_eq_right hCnt3] at hSegUVY
      obtain ⟨sO, ko, hko, hstO, hpcO, hszO, hr0O, hr1O, hr2O, hr3O, hr4O, hr15O, _, hScAO, hScBO⟩ := hSegUVY
      obtain ⟨sH, kH, hkH, hstH, hpcH, hAnsH⟩ := V.ownerBridge hUS hVS hYS hnab hnba hda hdb hdt
        htNeD htNeA htNeB hlcaMax hua hdepU hvb hdepV hyt hdepY hUV hyNeU hyNeV
        hpcO hszO (by rw [hr0O, hdW]) (by rw [hr1O]) (by rw [hr2O]) (by rw [hr3O])
        (by rw [hr4O]) (by rw [hr15O, hr15]) haW hbW (hScAO.trans hA) (hScBO.trans hB)
      have hHalt := step_segHalt V.h24 owner (input := ⟨I.words, rfl⟩) hpcH
      have hrun : run phase.code phase.input fuel s0 = some ⟨sH, (k + ko + kH) + 1⟩ := by
        rw [hCode]
        exact run_of_steps_halt (input := ⟨I.words, rfl⟩) ((hsteps.append hstO).append hstH) hHalt (by omega)
      refine ⟨phase.report s0 ⟨sH, (k + ko + kH) + 1⟩, ?_, ?_, ?_⟩
      · simp only [SealedQueryR.Phase.observe]
        rw [show SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig = q from rfl,
          show phase.initialState q = s0 from rfl, hrun]; rfl
      · simp only [SealedQueryR.Phase.report]
        have hr : s0.regs.size = 16 := s0.regs_size
        have hd : s0.data.size = 64 := s0.data_size
        omega
      · simp only [SealedQueryR.Phase.report, decide_eq_true_eq]
        rw [show g.ReachableAvoiding (V.hVerts ▸ F) r ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩ =
            g.ReachableAvoiding Fg r t from rfl, hFgGoal, ← pred_pair_val_eq V aD bD]
        exact hAnsH

private theorem exec_two_fail_comp_lca {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (F : FailureSet I.vertices) (tOrig : Fin I.vertices) (fuel : Nat)
    (hFuel : 1130 + owner.stepBound ≤ fuel)
    {aOrig bOrig : Fin g.vertexCount}
    (hFg : (V.hVerts ▸ F) = .two aOrig bOrig)
    (aD bD tD : Fin V.Q)
    (haOrig : V.denseToOrig aD = aOrig) (hbOrig : V.denseToOrig bD = bOrig)
    (htOrig : V.denseToOrig tD = ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩)
    (_haNeR : aD.val ≠ 0) (haNeT : aD.val ≠ tD.val)
    (_hbNeR : bD.val ≠ 0) (hbNeT : bD.val ≠ tD.val)
    {s : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
    {k : Nat} (hk : k ≤ 57)
    (hsteps : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ k
      ((SealedQueryR.Phase.mk (by decide) I.words queryWorkCapV14 V.hI V.hWork
        (v14QueryCode owner I.bits I.words.size V.hI V.hWork
          (Nat.lt_trans (by decide : 2 < 24) V.h24))).initialState
        (SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV)
          (Nat.lt_trans (by decide : 2 < 24) V.h24) F tOrig)) s)
    (hpc : s.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offComp)
    (hsz : s.data.size = 64)
    {aW bW tW : Word I.bits}
    (hA : s.data[scA]? = some aW) (haW : aW.val = aD.val)
    (hB : s.data[scB]? = some bW) (hbW : bW.val = bD.val)
    (hT : s.data[scT]? = some tW) (htW : tW.val = tD.val) :
    let h2 : 2 < 2 ^ I.bits := Nat.lt_trans (by decide : 2 < 24) V.h24
    let phase : SealedQueryR.Phase I.bits 16 :=
      { index := I.words, workCap := queryWorkCapV14, hR := by decide
        hI := V.hI, hWork := V.hWork
        code := v14QueryCode owner I.bits I.words.size V.hI V.hWork h2 }
    ∃ obs : SealedQuery.Observation,
      phase.observe (SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig) fuel = some obs ∧
      obs.operations ≤ 1210 + owner.stepBound ∧
      (obs.answer = true ↔
        g.ReachableAvoiding (V.hVerts ▸ F) r ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩) := by
  intro h2 phase
  let q := SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig
  let s0 : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork) := phase.initialState q
  let t : Fin g.vertexCount := ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩
  let Fg : FailureSet g.vertexCount := V.hVerts ▸ F
  have hCode : phase.code = v14QueryArray I.bits V.h24 owner := by
    dsimp [phase, v14QueryCode]
    split
    case isTrue _ => rfl
    case isFalse h => exact absurd V.h24 h
  obtain ⟨ebW, hE, hEVal⟩ := V.hEntryHdr
  obtain ⟨sbW, hS, hSVal⟩ := V.hStopHdr
  obtain ⟨eaW, hEa, hEaVal⟩ := V.entryAt aD
  obtain ⟨saW, hSa, hSaVal⟩ := V.stopAt aD
  obtain ⟨eb_W, hEb, hEbVal⟩ := V.entryAt bD
  obtain ⟨sb_W, hSb, hSbVal⟩ := V.stopAt bD
  have hSegC := run_segComp V.h24 owner (input := ⟨I.words, rfl⟩) hpc hA hB hE hS
    (by rw [hEVal, haW]; exact hEa) (by rw [hSVal, haW]; exact hSa)
    (by rw [hEVal, hbW]; exact hEb) (by rw [hSVal, hbW]; exact hSb) hsz
  have finishSingleComp {kS : Nat} {uS : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
      (hkS : kS ≤ 1106)
      (hstepsS : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ kS s0 uS)
      (hpcS : uS.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offSingle)
      (hszS : uS.data.size = 64)
      {xD : Fin V.Q} {xW : Word I.bits} (hxW : xW.val = xD.val)
      (hx : uS.data[scX]? = some xW) (ht : uS.data[scT]? = some tW)
      (hEquiv : g.ReachableAvoiding Fg r t ↔ ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD) :
      ∃ obs : SealedQuery.Observation,
        phase.observe q fuel = some obs ∧
        obs.operations ≤ 1210 + owner.stepBound ∧
        (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
    obtain ⟨exW, hEx, hExVal⟩ := V.entryAt xD
    obtain ⟨sxW, hSx, hSxVal⟩ := V.stopAt xD
    obtain ⟨etW, hEt, hEtVal⟩ := V.entryAt tD
    obtain ⟨sRes, ks, hks, hsSteps, hsPC, _⟩ :=
      run_segSingle V.h24 owner (input := ⟨I.words, rfl⟩) hpcS hszS hx ht hE hS
        (by rw [hEVal, hxW]; exact hEx) (by rw [hSVal, hxW]; exact hSx)
        (by rw [hEVal, htW]; exact hEt)
    by_cases hIn : exW.val ≤ etW.val ∧ etW.val < sxW.val
    · rw [ite_eq_left hIn] at hsPC
      have hInt : dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
        rw [dfsIntervalContains, ← hSxVal, ← hExVal, ← hEtVal]; exact hIn
      obtain ⟨f, hFst, hFhalt, hFr0⟩ := run_segFalse V.h24 owner hsPC
      have hrun : run phase.code phase.input fuel s0 = some ⟨f, (kS + ks + 1) + 1⟩ := by
        rw [hCode]
        exact run_of_steps_halt ((hstepsS.append hsSteps).append hFst) hFhalt (by omega)
      refine ⟨phase.report s0 ⟨f, (kS + ks + 1) + 1⟩, ?_, ?_, ?_⟩
      · simp only [SealedQueryR.Phase.observe, show phase.initialState q = s0 from rfl, hrun]; rfl
      · simp only [SealedQueryR.Phase.report]
        have hr : s0.regs.size = 16 := s0.regs_size
        have hd : s0.data.size = 64 := s0.data_size
        omega
      · simp only [SealedQueryR.Phase.report, decide_eq_true_eq]
        exact ⟨fun hz => False.elim (hz hFr0), fun hp => False.elim (hEquiv.mp hp hInt)⟩
    · rw [ite_eq_right hIn] at hsPC
      have hNotInt : ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
        rw [dfsIntervalContains, ← hSxVal, ← hExVal, ← hEtVal]; exact hIn
      obtain ⟨f, hTst, hThalt, hTr0⟩ := run_segTrue V.h24 owner hsPC
      have hrun : run phase.code phase.input fuel s0 = some ⟨f, (kS + ks + 1) + 1⟩ := by
        rw [hCode]
        exact run_of_steps_halt ((hstepsS.append hsSteps).append hTst) hThalt (by omega)
      refine ⟨phase.report s0 ⟨f, (kS + ks + 1) + 1⟩, ?_, ?_, ?_⟩
      · simp only [SealedQueryR.Phase.observe, show phase.initialState q = s0 from rfl, hrun]; rfl
      · simp only [SealedQueryR.Phase.report]
        have hr : s0.regs.size = 16 := s0.regs_size
        have hd : s0.data.size = 64 := s0.data_size
        omega
      · simp only [SealedQueryR.Phase.report, decide_eq_true_eq]
        exact ⟨fun _ => hEquiv.mpr hNotInt, fun _ => by exact (by rw [hTr0]; decide : (readReg f r0).val ≠ 0)⟩
  by_cases hAB : eaW.val ≤ eb_W.val ∧ eb_W.val < saW.val
  · rw [ite_eq_left hAB] at hSegC
    obtain ⟨sC, kc, hkc, hstC, hpcC, hszC, hCx, hCt⟩ := hSegC
    have hAncAB : IsForestAncestor V.parent aD bD := by
      rw [isForestAncestor_iff_dfsIntervalContains V.tree aD bD, dfsIntervalContains,
        ← hSaVal, ← hEaVal, ← hEbVal]
      exact hAB
    have hDomAB : V.gDag.Dominates (toDag V ⟨0, V.qPos⟩) (toDag V aD) (toDag V bD) :=
      (dominates_dag_iff_anc V aD bD).mpr hAncAB
    refine finishSingleComp (by omega) (hsteps.append hstC) hpcC hszC haW hCx (hCt.trans hT) ?_
    rw [show Fg = V.hVerts ▸ F from rfl, hFg]
    change g.SurvivingPath (fun x => x = aOrig ∨ x = bOrig) r t ↔ _
    rw [← surviving_dag_to_orig V (fun x => x = aOrig ∨ x = bOrig) t tD htOrig,
      ← haOrig, ← hbOrig, pred_pair_dag_eq, avoidPath_comparable_dom hDomAB]
    rw [← ancestor_iff_surviving_single V aD tD]
    have : (fun x : Fin V.gDag.vertexCount => V.denseToOrig (toQ V x) = V.denseToOrig aD) =
        (fun x : Fin V.gDag.vertexCount => x = toDag V aD) := by
      funext x; apply propext; constructor
      · intro h; exact Fin.ext (congrArg (Fin.val : Fin V.Q → Nat) (denseToOrig_inj V h))
      · intro h; subst h; rfl
    rw [this]
  · rw [ite_eq_right hAB] at hSegC
    by_cases hBA : eb_W.val ≤ eaW.val ∧ eaW.val < sb_W.val
    · rw [ite_eq_left hBA] at hSegC
      obtain ⟨sC, kc, hkc, hstC, hpcC, hszC, hCx, hCt⟩ := hSegC
      have hAncBA : IsForestAncestor V.parent bD aD := by
        rw [isForestAncestor_iff_dfsIntervalContains V.tree bD aD, dfsIntervalContains,
          ← hSbVal, ← hEbVal, ← hEaVal]
        exact hBA
      have hDomBA : V.gDag.Dominates (toDag V ⟨0, V.qPos⟩) (toDag V bD) (toDag V aD) :=
        (dominates_dag_iff_anc V bD aD).mpr hAncBA
      refine finishSingleComp (by omega) (hsteps.append hstC) hpcC hszC hbW hCx (hCt.trans hT) ?_
      rw [show Fg = V.hVerts ▸ F from rfl, hFg]
      change g.SurvivingPath (fun x => x = aOrig ∨ x = bOrig) r t ↔ _
      rw [← surviving_dag_to_orig V (fun x => x = aOrig ∨ x = bOrig) t tD htOrig,
        ← haOrig, ← hbOrig, pred_pair_dag_eq]
      have hSymm : (fun w : Fin V.gDag.vertexCount => w = toDag V aD ∨ w = toDag V bD) =
          (fun w : Fin V.gDag.vertexCount => w = toDag V bD ∨ w = toDag V aD) := by
        funext w; exact propext or_comm
      rw [hSymm, avoidPath_comparable_dom hDomBA, ← ancestor_iff_surviving_single V bD tD]
      have : (fun x : Fin V.gDag.vertexCount => V.denseToOrig (toQ V x) = V.denseToOrig bD) =
          (fun x : Fin V.gDag.vertexCount => x = toDag V bD) := by
        funext x; apply propext; constructor
        · intro h; exact Fin.ext (congrArg (Fin.val : Fin V.Q → Nat) (denseToOrig_inj V h))
        · intro h; subst h; rfl
      rw [this]
    · rw [ite_eq_right hBA] at hSegC
      obtain ⟨sLPrep, kc, hkc, hstC, hpcLPrep, hdataC⟩ := hSegC
      have hnab : ¬ IsForestAncestor V.parent aD bD := by
        rw [isForestAncestor_iff_dfsIntervalContains V.tree aD bD, dfsIntervalContains,
          ← hSaVal, ← hEaVal, ← hEbVal]
        exact hAB
      have hnba : ¬ IsForestAncestor V.parent bD aD := by
        rw [isForestAncestor_iff_dfsIntervalContains V.tree bD aD, dfsIntervalContains,
          ← hSbVal, ← hEbVal, ← hEaVal]
        exact hBA
      obtain ⟨fW, hFHdr, hFVal⟩ := V.hFirstHdr
      obtain ⟨vW, hVHdr, hVVal⟩ := V.hVisitHdr
      obtain ⟨eoW, hEoHdr, hEoVal⟩ := V.hEulerOwnerHdr
      obtain ⟨mW, hMHdr, hMVal⟩ := V.hMicroHdr
      obtain ⟨cW, hCHdr, hCVal⟩ := V.hEulerCtrlHdr
      obtain ⟨tdW, hTDHdr, hTDVal⟩ := V.hTourDepthHdr
      obtain ⟨sLCA, hstLP, hpcLCA, hdataLP, hr15_L, hr10_L, hr11_L, hr2_L, hr3_L,
          hr0_L, hr12_L, hr13_L, hr14_L⟩ :=
        run_segLCAPrep V.h24 owner (input := ⟨I.words, rfl⟩) hpcLPrep
          (by rw [hdataC]; exact hA) (by rw [hdataC]; exact hB)
          V.hGT.1 hFHdr hVHdr hEoHdr hMHdr hCHdr hTDHdr
      obtain ⟨sCD, kLCA, d, hkLCA, hstLCA, hpcCD, hszCD, hdValCD, hda, hdb, hlcaMax, hr15_CD, hDataCD⟩ :=
        exec_relocated_lca V.h24 owner (input := ⟨I.words, rfl⟩) hpcLCA V.hGtFits V.gtFit V.gtAgree
          V.tree V.tour V.eulerBanks V.positive V.tourLenFit V.eulerPayload V.eulerCols aD bD
          (by rw [hr15_L, V.hGT.2]) (by rw [hr2_L, hFVal]) (by rw [hr3_L, hVVal])
          (by rw [hr10_L, haW]) (by rw [hr11_L, hbW])
          (by rw [hr0_L, hEoVal]) (by rw [hr12_L, hMVal]) (by rw [hr13_L, hCVal]) (by rw [hr14_L, hTDVal])
      have hCD_sz : sCD.data.size = 64 := hszCD
      have hCD_T : sCD.data[scT]? = some tW := by rw [hDataCD _ (by decide), hdataLP, hdataC, hT]
      have hCD_A : sCD.data[scA]? = some aW := by rw [hDataCD _ (by decide), hdataLP, hdataC, hA]
      have hCD_B : sCD.data[scB]? = some bW := by rw [hDataCD _ (by decide), hdataLP, hdataC, hB]
      obtain ⟨dbW, hDepHdr, hDepHdrVal⟩ := V.hDepthHdr
      obtain ⟨edW, hEd, hEdVal⟩ := V.entryAt d
      obtain ⟨sdW, hSd, hSdVal⟩ := V.stopAt d
      obtain ⟨etW, hEt, hEtVal⟩ := V.entryAt tD
      obtain ⟨depDW, hDepD, hDepDVal, hDepSucc, hDepWit⟩ := V.depthAt d
      obtain ⟨thW, hTHdr, hTHdrVal⟩ := V.hTreeHdr
      have hSegCD := run_segCheckD V.h24 owner (input := ⟨I.words, rfl⟩) hpcCD hCD_sz hCD_T hCD_A
        hE hS (by rw [hEVal, hdValCD]; exact hEd) (by rw [hSVal, hdValCD]; exact hSd)
        (by rw [hEVal, htW]; exact hEt) hDepHdr (by rw [hDepHdrVal, hdValCD]; exact hDepD)
        hTHdr hDepSucc
      have hDtOutsideOrEq : ∀ (_ : tD.val = (readReg sCD r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val)),
          g.ReachableAvoiding Fg r t := by
        intro hCond
        obtain ⟨rank, progress, injRank⟩ := rank_injective_of_acyclic V.dagAcyc
        let rD : Fin V.gDag.vertexCount := toDag V ⟨0, V.qPos⟩
        let a' : Fin V.gDag.vertexCount := toDag V aD
        let b' : Fin V.gDag.vertexCount := toDag V bD
        let t' : Fin V.gDag.vertexCount := toDag V tD
        have hReachA : V.gDag.InitiallyReachable rD a' :=
          (V.dagSurvivingIff (fun _ => False) aD).mpr (V.denseReach aD).1
        have hReachB : V.gDag.InitiallyReachable rD b' :=
          (V.dagSurvivingIff (fun _ => False) bD).mpr (V.denseReach bD).1
        have hReachT : V.gDag.InitiallyReachable rD t' :=
          (V.dagSurvivingIff (fun _ => False) tD).mpr (V.denseReach tD).1
        have habDag : ¬ Digraph.Ancestor (parDag V) a' b' := fun h => hnab ((ancestor_parDag_iff V aD bD).mp h)
        have hbaDag : ¬ Digraph.Ancestor (parDag V) b' a' := fun h => hnba ((ancestor_parDag_iff V bD aD).mp h)
        have hlet := last_exit_test V.dagAcyc progress injRank V.parentSpec habDag hbaDag
        obtain ⟨d', _, hLcaDag, A, C, _, _, _, _, hBranches⟩ := hlet.2.2.2.2 hReachA hReachB
        have hdEq : d' = toDag V d := by
          have haDom : V.gDag.Dominates rD d' a' ∧ V.gDag.Dominates rD d' b' :=
            (hLcaDag d').mpr (Digraph.dominates_refl (g := V.gDag) (r := rD))
          have hancD : IsForestAncestor V.parent (toQ V d') d :=
            hlcaMax _ ((dominates_dag_iff_anc V (toQ V d') aD).mp haDom.1)
              ((dominates_dag_iff_anc V (toQ V d') bD).mp haDom.2)
          have hdaDom : V.gDag.Dominates rD (toDag V d) d' :=
            (hLcaDag (toDag V d)).mp
              ⟨(dominates_dag_iff_anc V d aD).mpr hda, (dominates_dag_iff_anc V d bD).mpr hdb⟩
          have hancD' : IsForestAncestor V.parent d (toQ V d') :=
            (dominates_dag_iff_anc V d (toQ V d')).mp hdaDom
          exact Fin.ext (congrArg Fin.val
            (V.tree.eq_of_isForestAncestor_le_depth hancD' (V.tree.depth_le_of_isForestAncestor hancD))).symm
        subst d'
        have hDagSurv : V.gDag.SurvivingPath (fun w => w = a' ∨ w = b') rD t' := by
          rcases hBranches with ⟨hOut, hAtD, _⟩
          rcases hCond with heq | hout
          · have : t' = toDag V d := by dsimp only [t']; exact Fin.ext (heq.trans hdValCD)
            rw [this]; exact hAtD
          · apply hOut t' hReachT
            intro ha
            apply hout
            have hInt := (isForestAncestor_iff_dfsIntervalContains V.tree d tD).mp
              ((ancestor_parDag_iff V d tD).mp ha)
            rw [dfsIntervalContains, ← hSdVal, ← hEdVal, ← hEtVal] at hInt
            exact hInt
        rw [show Fg = V.hVerts ▸ F from rfl, hFg]
        change g.SurvivingPath (fun x => x = aOrig ∨ x = bOrig) r t
        rw [← surviving_dag_to_orig V (fun x => x = aOrig ∨ x = bOrig) t tD htOrig,
          ← haOrig, ← hbOrig, pred_pair_dag_eq]
        exact hDagSurv
      by_cases hOut : tD.val = (readReg sCD r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val)
      · have hOut' : tW.val = (readReg sCD r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val) := by
          rwa [htW]
        rw [ite_eq_left hOut'] at hSegCD
        obtain ⟨sDone, kCD, hkCD, hstCD, hpcDone⟩ := hSegCD
        obtain ⟨f, hTst, hThalt, hTr0⟩ := run_segTrue V.h24 owner (input := ⟨I.words, rfl⟩) hpcDone
        have hrun : run phase.code phase.input fuel s0 =
            some ⟨f, (((((k + kc + 18) + kLCA) + kCD) + 1) + 1)⟩ := by
          rw [hCode]
          exact run_of_steps_halt (input := ⟨I.words, rfl⟩)
            ((((((hsteps.append hstC).append hstLP).append hstLCA).append hstCD).append hTst))
            hThalt (by omega)
        refine ⟨phase.report s0 ⟨f, (((((k + kc + 18) + kLCA) + kCD) + 1) + 1)⟩, ?_, ?_, ?_⟩
        · simp only [SealedQueryR.Phase.observe]
          rw [show SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig = q from rfl,
            show phase.initialState q = s0 from rfl, hrun]; rfl
        · simp only [SealedQueryR.Phase.report]
          have hr : s0.regs.size = 16 := s0.regs_size
          have hd : s0.data.size = 64 := s0.data_size
          omega
        · simp only [SealedQueryR.Phase.report, decide_eq_true_eq]
          exact ⟨fun _ => hDtOutsideOrEq hOut, fun _ => by exact (by rw [hTr0]; decide : (readReg f r0).val ≠ 0)⟩
      · have hOut' : ¬ (tW.val = (readReg sCD r0).val ∨ ¬ (edW.val ≤ etW.val ∧ etW.val < sdW.val)) := by
          rwa [htW]
        rw [ite_eq_right hOut'] at hSegCD
        obtain ⟨sLAu, kCD, hkCD, hstCD, hpcLAu, hszLAu, hr15_LAu, hr3_LAu, hr14_LAu, hr13_LAu,
          hLAu_D, hLAu_H, hLAu_A, hLAu_B, hLAu_T, _⟩ := hSegCD
        have hdt : IsForestAncestor V.parent d tD := by
          have hInt : dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth d tD := by
            rw [dfsIntervalContains, ← hSdVal, ← hEdVal, ← hEtVal]
            omega
          exact (isForestAncestor_iff_dfsIntervalContains V.tree d tD).mpr hInt
        have htNeD : tD ≠ d := by
          intro eq; apply hOut; left; rw [hdValCD, eq]
        have htNeA : tD ≠ aD := fun eq => haNeT (congrArg Fin.val eq).symm
        have htNeB : tD ≠ bD := fun eq => hbNeT (congrArg Fin.val eq).symm
        have hdNeA : d ≠ aD := fun eq => hnab (eq ▸ hdb)
        have hdNeB : d ≠ bD := fun eq => hnba (eq ▸ hda)
        have hDepLtA : V.depth d + 1 ≤ V.depth aD := by
          have := V.tree.depth_le_of_isForestAncestor hda
          by_cases hEq : V.depth d = V.depth aD
          · exact False.elim (hdNeA (V.tree.eq_of_isForestAncestor_le_depth hda (by omega)))
          · omega
        have hDepLtB : V.depth d + 1 ≤ V.depth bD := by
          have := V.tree.depth_le_of_isForestAncestor hdb
          by_cases hEq : V.depth d = V.depth bD
          · exact False.elim (hdNeB (V.tree.eq_of_isForestAncestor_le_depth hdb (by omega)))
          · omega
        have hDepLtT : V.depth d + 1 ≤ V.depth tD := by
          have := V.tree.depth_le_of_isForestAncestor hdt
          by_cases hEq : V.depth d = V.depth tD
          · exact False.elim (htNeD (V.tree.eq_of_isForestAncestor_le_depth hdt (by omega)).symm)
          · omega
        have hDepthSuccEq : (readReg sLAu r14).val = V.depth d + 1 := by
          rw [hr14_LAu, hDepDVal]
        have hAboveA : (readReg sLAu r14).val ≤ V.depth aD := by rw [hDepthSuccEq]; exact hDepLtA
        have hFitW : (readReg sLAu r14).val + V.width < 2 ^ I.bits := by
          rw [hDepthSuccEq, ← hDepDVal]; exact hDepWit
        obtain ⟨sPrepV, ku, u, hku, hstLAu, hpcPrepV, hszPrepV, hr3_PV, hua, hdepU, hr15_PV, hDataPV⟩ :=
          exec_relocated_la V.h24 owner (input := ⟨I.words, rfl⟩) 0 hpcLAu V.hGtFits V.gtFit V.gtAgree
            V.tree V.levelPayload aD (readReg sLAu r14).val hAboveA hFitW V.widthFit
            (by rw [hr15_LAu, hr15_CD, hr15_L, V.hGT.2]) (by rw [hr3_LAu, haW]) rfl
            (by rw [hr13_LAu, hTHdrVal])
        have hPV_B : sPrepV.data[scB]? = some bW := by rw [hDataPV scB, hLAu_B, hCD_B]
        have hPV_H : sPrepV.data[scH]? = some (readReg sLAu r14) := by rw [hDataPV scH, hLAu_H]
        obtain ⟨sLAv, hstPV, hpcLAv, hszLAv, hr15_LAv, hr3_LAv, hr14_LAv, hr13_LAv,
          hLAv_U, hLAv_D, hLAv_A, hLAv_B, hLAv_T, hLAv_H, _⟩ :=
          run_segPrepV V.h24 owner (input := ⟨I.words, rfl⟩) hpcPrepV hszPrepV hPV_B hPV_H hTHdr
        have hAboveB : (readReg sLAv r14).val ≤ V.depth bD := by
          rw [hr14_LAv, hDepthSuccEq]; exact hDepLtB
        obtain ⟨sPrepY, kv, v, hkv, hstLAv, hpcPrepY, hszPrepY, hr3_PY, hvb, hdepV, hr15_PY, hDataPY⟩ :=
          exec_relocated_la V.h24 owner (input := ⟨I.words, rfl⟩) 1 hpcLAv V.hGtFits V.gtFit V.gtAgree
            V.tree V.levelPayload bD (readReg sLAv r14).val hAboveB (by rw [hr14_LAv]; exact hFitW) V.widthFit
            (by rw [hr15_LAv, hr15_PV, hr15_LAu, hr15_CD, hr15_L, V.hGT.2])
            (by rw [hr3_LAv, hbW]) rfl (by rw [hr13_LAv, hTHdrVal])
        have hPY_T : sPrepY.data[scT]? = some tW := by rw [hDataPY scT, hLAv_T, hDataPV scT, hLAu_T, hCD_T]
        have hPY_H : sPrepY.data[scH]? = some (readReg sLAu r14) := by rw [hDataPY scH, hLAv_H, hPV_H]
        obtain ⟨sLAy, hstPY, hpcLAy, hszLAy, hr15_LAy, hr3_LAy, hr14_LAy, hr13_LAy,
          hLAy_V, hLAy_U, hLAy_D, hLAy_A, hLAy_B, hLAy_T, _⟩ :=
          run_segPrepY V.h24 owner (input := ⟨I.words, rfl⟩) hpcPrepY hszPrepY hPY_T hPY_H hTHdr
        have hAboveT : (readReg sLAy r14).val ≤ V.depth tD := by
          rw [hr14_LAy, hDepthSuccEq]; exact hDepLtT
        obtain ⟨sUVY, ky, y, hky, hstLAy, hpcUVY, hszUVY, hr3_UVY, hyt, hdepY, hr15_UVY, hDataUVY⟩ :=
          exec_relocated_la V.h24 owner (input := ⟨I.words, rfl⟩) 2 hpcLAy V.hGtFits V.gtFit V.gtAgree
            V.tree V.levelPayload tD (readReg sLAy r14).val hAboveT (by rw [hr14_LAy]; exact hFitW) V.widthFit
            (by rw [hr15_LAy, hr15_PY, hr15_LAv, hr15_PV, hr15_LAu, hr15_CD, hr15_L, V.hGT.2])
            (by rw [hr3_LAy, htW]) rfl (by rw [hr13_LAy, hTHdrVal])
        let kTotal := (((((((k + kc + 18) + kLCA) + kCD) + ku) + 8) + kv) + 8) + ky
        have hStepsTotal : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ kTotal s0 sUVY :=
          (((((((((hsteps.append hstC).append hstLP).append hstLCA).append hstCD).append hstLAu).append hstPV).append hstLAv).append hstPY).append hstLAy)
        have hr15Total : readReg sUVY r15 = V.gtBaseW := by
          rw [hr15_UVY, hr15_LAy, hr15_PY, hr15_LAv, hr15_PV, hr15_LAu, hr15_CD, hr15_L]
        exact exec_two_fail_uvy V F tOrig fuel hFuel hFg aD bD tD d u v y
          haOrig hbOrig htOrig hnab hnba hda hdb hdt htNeD htNeA htNeB hlcaMax
          hua (by rw [← hDepthSuccEq]; exact hdepU)
          hvb (by rw [hr14_LAv] at hdepV; rw [← hDepthSuccEq]; exact hdepV)
          hyt (by rw [hr14_LAy] at hdepY; rw [← hDepthSuccEq]; exact hdepY)
          (by omega) hStepsTotal hpcUVY hszUVY hr3_UVY hr15Total
          (by rw [hDataUVY scU, hLAy_U, hDataPY scU, hLAv_U]) hr3_PV
          (by rw [hDataUVY scV, hLAy_V]) hr3_PY
          (by rw [hDataUVY scA, hLAy_A, hDataPY scA, hLAv_A, hDataPV scA, hLAu_A, hCD_A]) haW
          (by rw [hDataUVY scB, hLAy_B, hDataPY scB, hLAv_B, hDataPV scB, hLAu_B, hCD_B]) hbW
          (by rw [hDataUVY scD, hLAy_D, hDataPY scD, hLAv_D, hDataPV scD, hLAu_D]) hdValCD
          (by rw [hDataUVY scT, hLAy_T, hDataPY scT, hLAv_T, hDataPV scT, hLAu_T, hCD_T]) htW

private theorem exec_two_fail_fromFail1 {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex} (V : ValidGlobalQueryIndexV14 owner g r I)
    (F : FailureSet I.vertices) (tOrig : Fin I.vertices) (fuel : Nat)
    (hFuel : 1130 + owner.stepBound ≤ fuel)
    {aOrig bOrig : Fin g.vertexCount}
    (hFg : (V.hVerts ▸ F) = .two aOrig bOrig)
    (tD : Fin V.Q) (htOrig : V.denseToOrig tD = ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩)
    {s : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
    {k : Nat} (hk : k ≤ 35)
    (hsteps : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ k
      ((SealedQueryR.Phase.mk (by decide) I.words queryWorkCapV14 V.hI V.hWork
        (v14QueryCode owner I.bits I.words.size V.hI V.hWork
          (Nat.lt_trans (by decide : 2 < 24) V.h24))).initialState
        (SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV)
          (Nat.lt_trans (by decide : 2 < 24) V.h24) F tOrig)) s)
    (hpc : s.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offFail1)
    (hsz : s.data.size = 64)
    (hr7 : (readReg s r7).val = tD.val)
    (hr9 : (readReg s r9).val = bOrig.val)
    (hr10 : readReg s r10 = oneW V.h24)
    {aDW hasAW tW : Word I.bits}
    (hHasA : s.data[scHasA]? = some hasAW)
    (hA : s.data[scA]? = some aDW)
    (hUnreach : hasAW.val = 0 → ¬ g.InitiallyReachable r aOrig)
    (hReach : hasAW.val ≠ 0 → ∃ aD : Fin V.Q,
      V.denseToOrig aD = aOrig ∧ aD.val ≠ 0 ∧ aD.val ≠ tD.val ∧ aDW.val = aD.val)
    (hT : s.data[scT]? = some tW) (htW : tW.val = tD.val) :
    let h2 : 2 < 2 ^ I.bits := Nat.lt_trans (by decide : 2 < 24) V.h24
    let phase : SealedQueryR.Phase I.bits 16 :=
      { index := I.words, workCap := queryWorkCapV14, hR := by decide
        hI := V.hI, hWork := V.hWork
        code := v14QueryCode owner I.bits I.words.size V.hI V.hWork h2 }
    ∃ obs : SealedQuery.Observation,
      phase.observe (SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig) fuel = some obs ∧
      obs.operations ≤ 1210 + owner.stepBound ∧
      (obs.answer = true ↔
        g.ReachableAvoiding (V.hVerts ▸ F) r ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩) := by
  intro h2 phase
  let q := SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig
  let s0 : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork) := phase.initialState q
  let t : Fin g.vertexCount := ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩
  let Fg : FailureSet g.vertexCount := V.hVerts ▸ F
  have hCode : phase.code = v14QueryArray I.bits V.h24 owner := by
    dsimp [phase, v14QueryCode]
    split
    case isTrue _ => rfl
    case isFalse h => exact absurd V.h24 h
  have htReach : g.InitiallyReachable r t := by dsimp only [t]; rw [← htOrig]; exact (V.denseReach tD).1
  have hFgGoal : ∀ u, g.ReachableAvoiding Fg r u ↔
      g.SurvivingPath (fun x => x = aOrig ∨ x = bOrig) r u := by
    intro u
    rw [show Fg = V.hVerts ▸ F from rfl, hFg]
    rfl
  obtain ⟨odBaseW, hodBase, hodBaseVal⟩ := V.hODBase
  obtain ⟨bOdw, hBOdw, hBOdwVal⟩ := V.origToDenseAt bOrig
  have hbOdw' : (⟨I.words, rfl⟩ : Input (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)).words[odBaseW.val + (readReg s r9).val]? =
      some bOdw := by
    rw [hr9, hodBaseVal]; exact hBOdw
  have hSeg1 := run_segFail1 V.h24 owner (input := ⟨I.words, rfl⟩) hpc hsz hr10 hodBase hbOdw' hA hHasA
  have finishFalse {kB : Nat} {uB : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
      (hkB : kB ≤ 1124) (hstepsB : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ kB s0 uB)
      (hpcB : uB.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offFalse)
      (hRes : ¬ g.ReachableAvoiding Fg r t) :
      ∃ obs : SealedQuery.Observation,
        phase.observe q fuel = some obs ∧
        obs.operations ≤ 1210 + owner.stepBound ∧
        (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
    obtain ⟨f, hFst, hFhalt, hFr0⟩ := run_segFalse V.h24 owner (input := ⟨I.words, rfl⟩) hpcB
    have hrun : run phase.code phase.input fuel s0 = some ⟨f, (kB + 1) + 1⟩ := by
      rw [hCode]; exact run_of_steps_halt (hstepsB.append hFst) hFhalt (by omega)
    refine ⟨phase.report s0 ⟨f, (kB + 1) + 1⟩, ?_, ?_, ?_⟩
    · simp only [SealedQueryR.Phase.observe, show phase.initialState q = s0 from rfl, hrun]; rfl
    · simp only [SealedQueryR.Phase.report]
      have hr : s0.regs.size = 16 := s0.regs_size
      have hd : s0.data.size = 64 := s0.data_size
      omega
    · simp only [SealedQueryR.Phase.report, decide_eq_true_eq]
      exact ⟨fun hz => False.elim (hz hFr0), fun hp => False.elim (hRes hp)⟩
  have finishTrue {kB : Nat} {uB : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
      (hkB : kB ≤ 1124) (hstepsB : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ kB s0 uB)
      (hpcB : uB.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offTrue)
      (hRes : g.ReachableAvoiding Fg r t) :
      ∃ obs : SealedQuery.Observation,
        phase.observe q fuel = some obs ∧
        obs.operations ≤ 1210 + owner.stepBound ∧
        (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
    obtain ⟨f, hTst, hThalt, hTr0⟩ := run_segTrue V.h24 owner (input := ⟨I.words, rfl⟩) hpcB
    have hrun : run phase.code phase.input fuel s0 = some ⟨f, (kB + 1) + 1⟩ := by
      rw [hCode]; exact run_of_steps_halt (hstepsB.append hTst) hThalt (by omega)
    refine ⟨phase.report s0 ⟨f, (kB + 1) + 1⟩, ?_, ?_, ?_⟩
    · simp only [SealedQueryR.Phase.observe, show phase.initialState q = s0 from rfl, hrun]; rfl
    · simp only [SealedQueryR.Phase.report]
      have hr : s0.regs.size = 16 := s0.regs_size
      have hd : s0.data.size = 64 := s0.data_size
      omega
    · simp only [SealedQueryR.Phase.report, decide_eq_true_eq]
      exact ⟨fun _ => hRes, fun _ => by exact (by rw [hTr0]; decide : (readReg f r0).val ≠ 0)⟩
  have finishSingleFail1 {kS : Nat} {uS : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
      (hkS : kS ≤ 1106)
      (hstepsS : Steps (v14QueryArray I.bits V.h24 owner) ⟨I.words, rfl⟩ kS s0 uS)
      (hpcS : uS.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offSingle)
      (hszS : uS.data.size = 64)
      {xD : Fin V.Q} {xW : Word I.bits} (hxW : xW.val = xD.val)
      (hx : uS.data[scX]? = some xW) (ht : uS.data[scT]? = some tW)
      (hEquiv : g.ReachableAvoiding Fg r t ↔ ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD) :
      ∃ obs : SealedQuery.Observation,
        phase.observe q fuel = some obs ∧
        obs.operations ≤ 1210 + owner.stepBound ∧
        (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
    obtain ⟨ebW, hE, hEVal⟩ := V.hEntryHdr
    obtain ⟨sbW, hS, hSVal⟩ := V.hStopHdr
    obtain ⟨exW, hEx, hExVal⟩ := V.entryAt xD
    obtain ⟨sxW, hSx, hSxVal⟩ := V.stopAt xD
    obtain ⟨etW, hEt, hEtVal⟩ := V.entryAt tD
    obtain ⟨sRes, ks, hks, hsSteps, hsPC, _⟩ :=
      run_segSingle V.h24 owner (input := ⟨I.words, rfl⟩) hpcS hszS hx ht hE hS
        (by rw [hEVal, hxW]; exact hEx) (by rw [hSVal, hxW]; exact hSx)
        (by rw [hEVal, htW]; exact hEt)
    by_cases hIn : exW.val ≤ etW.val ∧ etW.val < sxW.val
    · rw [ite_eq_left hIn] at hsPC
      have hInt : dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
        rw [dfsIntervalContains, ← hSxVal, ← hExVal, ← hEtVal]; exact hIn
      exact finishFalse (by omega) (hstepsS.append hsSteps) hsPC (fun h => hEquiv.mp h hInt)
    · rw [ite_eq_right hIn] at hsPC
      have hNotInt : ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
        rw [dfsIntervalContains, ← hSxVal, ← hExVal, ← hEtVal]; exact hIn
      exact finishTrue (by omega) (hstepsS.append hsSteps) hsPC (hEquiv.mpr hNotInt)
  by_cases hbReach : ¬ g.InitiallyReachable r bOrig
  · have hBOz : bOdw.val = 0 := hBOdwVal.trans (V.unreachMap bOrig hbReach)
    rw [ite_eq_left hBOz] at hSeg1
    by_cases hHasZ : hasAW.val = 0
    · rw [ite_eq_left hHasZ] at hSeg1
      obtain ⟨sDone, k1, hk1, hst1, hpcDone⟩ := hSeg1
      have haUnreach := hUnreach hHasZ
      have hBothUnreach : g.ReachableAvoiding Fg r t := by
        rw [hFgGoal, avoidPath_drop_unreachable_right hbReach, avoidPath_drop_unreachable_one haUnreach]
        exact htReach
      exact finishTrue (by omega) (hsteps.append hst1) hpcDone hBothUnreach
    · rw [ite_eq_right hHasZ] at hSeg1
      obtain ⟨sS, k1, hk1, hst1, hpcS, hszS, hsX, hsT⟩ := hSeg1
      obtain ⟨aD, haOrig, _, _, haDWVal⟩ := hReach hHasZ
      refine finishSingleFail1 (by omega) (hsteps.append hst1) hpcS hszS haDWVal hsX (hsT.trans hT) ?_
      rw [hFgGoal, avoidPath_drop_unreachable_right hbReach,
        ← surviving_dag_to_orig V (· = aOrig) t tD htOrig, ← haOrig]
      exact ancestor_iff_surviving_single V aD tD
  · replace hbReach := Classical.not_not.mp hbReach
    obtain ⟨bD, hbD_val, hbD_orig⟩ := V.reachMap bOrig hbReach
    have hBOpos : bOdw.val ≠ 0 := by rw [hBOdwVal, hbD_val]; omega
    rw [ite_eq_right hBOpos] at hSeg1
    have hbSubVal : (sub bOdw (oneW V.h24)).val = bD.val := by
      rw [sub_val_exact _ _ (by rw [hBOdwVal, hbD_val]; change 1 ≤ bD.val + 1; omega),
        hBOdwVal, hbD_val, show (oneW V.h24).val = 1 from rfl]; omega
    by_cases hbRoot : bD.val = 0
    · have hCond : bOdw.val - 1 = 0 ∨ bOdw.val - 1 = (readReg s r7).val := Or.inl (by omega)
      rw [ite_eq_left hCond] at hSeg1
      obtain ⟨sDone, k1, hk1, hst1, hpcDone⟩ := hSeg1
      have hbIsRoot : bOrig = r := by
        rw [← hbD_orig]; exact (congrArg V.denseToOrig (Fin.ext hbRoot)).trans V.rootEq
      exact finishFalse (by omega) (hsteps.append hst1) hpcDone fun hp =>
        ((hFgGoal t).mp hp).source_alive (Or.inr hbIsRoot.symm)
    · by_cases hbEqT : bD.val = tD.val
      · have hCond : bOdw.val - 1 = 0 ∨ bOdw.val - 1 = (readReg s r7).val := Or.inr (by omega)
        rw [ite_eq_left hCond] at hSeg1
        obtain ⟨sDone, k1, hk1, hst1, hpcDone⟩ := hSeg1
        have hbIsT : bOrig = t := by
          dsimp only [t]; rw [← hbD_orig, ← htOrig]; exact congrArg V.denseToOrig (Fin.ext hbEqT)
        exact finishFalse (by omega) (hsteps.append hst1) hpcDone fun hp =>
          ((hFgGoal t).mp hp).target_alive (Or.inr hbIsT.symm)
      · have hNotCond : ¬ (bOdw.val - 1 = 0 ∨ bOdw.val - 1 = (readReg s r7).val) := by omega
        rw [ite_eq_right hNotCond] at hSeg1
        by_cases hHasZ : hasAW.val = 0
        · rw [ite_eq_left hHasZ] at hSeg1
          obtain ⟨sS, k1, hk1, hst1, hpcS, hszS, hsX, hsT⟩ := hSeg1
          have haUnreach := hUnreach hHasZ
          have hSymm : (fun x : Fin g.vertexCount => x = aOrig ∨ x = bOrig) =
              (fun x : Fin g.vertexCount => x = bOrig ∨ x = aOrig) := by
            funext x; exact propext or_comm
          refine finishSingleFail1 (by omega) (hsteps.append hst1) hpcS hszS hbSubVal hsX (hsT.trans hT) ?_
          rw [hFgGoal, hSymm, avoidPath_drop_unreachable_right haUnreach,
            ← surviving_dag_to_orig V (· = bOrig) t tD htOrig, ← hbD_orig]
          exact ancestor_iff_surviving_single V bD tD
        · rw [ite_eq_right hHasZ] at hSeg1
          obtain ⟨sC, k1, hk1, hst1, hpcC, hszC, hCA, hCB, hCT, _, _⟩ := hSeg1
          obtain ⟨aD, haOrig, haNeR, haNeT, haDWVal⟩ := hReach hHasZ
          exact exec_two_fail_comp_lca V F tOrig fuel hFuel hFg aD bD tD haOrig hbD_orig htOrig
            haNeR haNeT hbRoot hbEqT (by omega) (hsteps.append hst1) hpcC hszC
            hCA haDWVal hCB hbSubVal (hCT.trans hT) htW

private theorem encode_target_val {bits n : Nat} (hn : n ≤ 2 ^ bits) (htag : 2 < 2 ^ bits)
    (F : FailureSet n) (t : Fin n) :
    (SealedQuery.Params.encode hn htag F t).target.val = t.val := by
  cases F <;> rfl

private theorem encode_cast_tag {bits n m : Nat} (h : n = m) (hn : n ≤ 2 ^ bits) (htag : 2 < 2 ^ bits)
    (F : FailureSet n) (t : Fin n) :
    (SealedQuery.Params.encode hn htag F t).tag.val =
      match (h ▸ F : FailureSet m) with | .none => 0 | .one _ => 1 | .two _ _ => 2 := by
  subst h; cases F <;> rfl

private theorem encode_cast_f0 {bits n m : Nat} (h : n = m) (hn : n ≤ 2 ^ bits) (htag : 2 < 2 ^ bits)
    {F : FailureSet n} {a : Fin m} (t : Fin n) (ha : (h ▸ F : FailureSet m) = .one a) :
    (SealedQuery.Params.encode hn htag F t).failure0.val = a.val := by
  subst h; subst ha; rfl

private theorem encode_cast_f01 {bits n m : Nat} (h : n = m) (hn : n ≤ 2 ^ bits) (htag : 2 < 2 ^ bits)
    {F : FailureSet n} {a b : Fin m} (t : Fin n) (hab : (h ▸ F : FailureSet m) = .two a b) :
    (SealedQuery.Params.encode hn htag F t).failure0.val = a.val ∧
    (SealedQuery.Params.encode hn htag F t).failure1.val = b.val := by
  subst h; subst hab; exact ⟨rfl, rfl⟩

/-- Master uniform `O(1)` Word-RAM execution + correctness theorem on any
`ValidGlobalQueryIndexV14`. -/
theorem v14QueryProgram_spec {owner : OwnerCodeFactory} {g : Digraph}
    {r : Fin g.vertexCount} {I : WordIndex}
    (V : ValidGlobalQueryIndexV14 owner g r I)
    (F : FailureSet I.vertices) (tOrig : Fin I.vertices)
    (fuel : Nat) (hFuel : 1130 + owner.stepBound ≤ fuel) :
    let h2 : 2 < 2 ^ I.bits := Nat.lt_trans (by decide : 2 < 24) V.h24
    let phase : SealedQueryR.Phase I.bits 16 :=
      { index := I.words
        workCap := queryWorkCapV14
        hR := by decide
        hI := V.hI
        hWork := V.hWork
        code := v14QueryCode owner I.bits I.words.size V.hI V.hWork h2 }
    let t : Fin g.vertexCount := ⟨tOrig.val, V.hVerts ▸ tOrig.isLt⟩
    let Fg : FailureSet g.vertexCount := V.hVerts ▸ F
    ∃ obs : SealedQuery.Observation,
      phase.observe (SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig) fuel = some obs ∧
      obs.operations ≤ 1210 + owner.stepBound ∧
      (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
  intro h2 phase t Fg
  have hCode : phase.code = v14QueryArray I.bits V.h24 owner := by
    dsimp [phase, v14QueryCode]
    split
    case isTrue _ => rfl
    case isFalse h => exact absurd V.h24 h
  let q := SealedQuery.Params.encode (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig
  let in16 : Input (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork) := ⟨I.words, rfl⟩
  let s0 : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork) := phase.initialState q
  have hpc0 : s0.pc = 0 := rfl
  have hdata0 : s0.data.size = 64 := rfl
  have hiEq : phase.input = in16 := rfl
  obtain ⟨odBaseW, hodBase, hodBaseVal⟩ := V.hODBase
  obtain ⟨tOdw, hTOdw, hTOdwVal⟩ := V.origToDenseAt t
  have hr3_0 : (readReg s0 r3).val = t.val := by
    change (SealedQuery.Params.reg q ⟨3, by decide⟩).val = tOrig.val
    exact encode_target_val (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig
  have hr0_tag : (readReg s0 r0).val = match Fg with
      | .none => 0 | .one _ => 1 | .two _ _ => 2 := by
    have htag := encode_cast_tag V.hVerts (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 F tOrig
    change (SealedQuery.Params.reg q ⟨0, by decide⟩).val = _
    simp only [SealedQuery.Params.reg]
    dsimp only [q, Fg]
    rw [htag]
    cases (V.hVerts ▸ F : FailureSet g.vertexCount) <;> rfl
  have hTOdw' : in16.words[odBaseW.val + (readReg s0 r3).val]? = some tOdw := by
    rw [hr3_0, hodBaseVal]; exact hTOdw
  have finishFalse {k : Nat} {u : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
      (hk : k ≤ 1124) (hsteps : Steps (v14QueryArray I.bits V.h24 owner) in16 k s0 u)
      (hpc : u.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offFalse)
      (hRes : ¬ g.ReachableAvoiding Fg r t) :
      ∃ obs : SealedQuery.Observation,
        phase.observe q fuel = some obs ∧
        obs.operations ≤ 1210 + owner.stepBound ∧
        (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
    obtain ⟨f, hFst, hFhalt, hFr0⟩ := run_segFalse V.h24 owner (input := in16) hpc
    have hrun : run phase.code phase.input fuel s0 = some ⟨f, (k + 1) + 1⟩ := by
      rw [hCode]; exact run_of_steps_halt (hsteps.append hFst) hFhalt (by omega)
    refine ⟨phase.report s0 ⟨f, (k + 1) + 1⟩, ?_, ?_, ?_⟩
    · simp only [SealedQueryR.Phase.observe, show phase.initialState q = s0 from rfl, hrun]; rfl
    · simp only [SealedQueryR.Phase.report]
      have hr : s0.regs.size = 16 := s0.regs_size
      have hd : s0.data.size = 64 := s0.data_size
      omega
    · simp only [SealedQueryR.Phase.report, decide_eq_true_eq]
      exact ⟨fun hz => False.elim (hz hFr0), fun hp => False.elim (hRes hp)⟩
  have finishTrue {k : Nat} {u : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
      (hk : k ≤ 1124) (hsteps : Steps (v14QueryArray I.bits V.h24 owner) in16 k s0 u)
      (hpc : u.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offTrue)
      (hRes : g.ReachableAvoiding Fg r t) :
      ∃ obs : SealedQuery.Observation,
        phase.observe q fuel = some obs ∧
        obs.operations ≤ 1210 + owner.stepBound ∧
        (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
    obtain ⟨f, hTst, hThalt, hTr0⟩ := run_segTrue V.h24 owner (input := in16) hpc
    have hrun : run phase.code phase.input fuel s0 = some ⟨f, (k + 1) + 1⟩ := by
      rw [hCode]; exact run_of_steps_halt (hsteps.append hTst) hThalt (by omega)
    refine ⟨phase.report s0 ⟨f, (k + 1) + 1⟩, ?_, ?_, ?_⟩
    · simp only [SealedQueryR.Phase.observe, show phase.initialState q = s0 from rfl, hrun]; rfl
    · simp only [SealedQueryR.Phase.report]
      have hr : s0.regs.size = 16 := s0.regs_size
      have hd : s0.data.size = 64 := s0.data_size
      omega
    · simp only [SealedQueryR.Phase.report, decide_eq_true_eq]
      exact ⟨fun _ => hRes, fun _ => by exact (by rw [hTr0]; decide : (readReg f r0).val ≠ 0)⟩
  have finishSingle {k : Nat} {u : State (layout16 I.bits I.words.size queryWorkCapV14 V.hI V.hWork)}
      (hk : k ≤ 1106) (hsteps : Steps (v14QueryArray I.bits V.h24 owner) in16 k s0 u)
      (hpc : u.pc = (computeLayoutPCs I.bits V.h24 owner.codeLen).offSingle)
      (hdata : u.data.size = 64)
      {xD tD : Fin V.Q} {xW tW : Word I.bits}
      (hxW : xW.val = xD.val) (htW : tW.val = tD.val)
      (hx : u.data[scX]? = some xW) (ht : u.data[scT]? = some tW)
      (hEquiv : g.ReachableAvoiding Fg r t ↔ ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD) :
      ∃ obs : SealedQuery.Observation,
        phase.observe q fuel = some obs ∧
        obs.operations ≤ 1210 + owner.stepBound ∧
        (obs.answer = true ↔ g.ReachableAvoiding Fg r t) := by
    obtain ⟨ebW, hE, hEVal⟩ := V.hEntryHdr
    obtain ⟨sbW, hS, hSVal⟩ := V.hStopHdr
    obtain ⟨exW, hEx, hExVal⟩ := V.entryAt xD
    obtain ⟨sxW, hSx, hSxVal⟩ := V.stopAt xD
    obtain ⟨etW, hEt, hEtVal⟩ := V.entryAt tD
    obtain ⟨sRes, ks, hks, hsSteps, hsPC, _⟩ :=
      run_segSingle V.h24 owner (input := in16) hpc hdata hx ht hE hS
        (by rw [hEVal, hxW]; exact hEx) (by rw [hSVal, hxW]; exact hSx)
        (by rw [hEVal, htW]; exact hEt)
    by_cases hIn : exW.val ≤ etW.val ∧ etW.val < sxW.val
    · rw [ite_eq_left hIn] at hsPC
      have hInt : dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
        rw [dfsIntervalContains, ← hSxVal, ← hExVal, ← hEtVal]; exact hIn
      exact finishFalse (by omega) (hsteps.append hsSteps) hsPC (fun h => hEquiv.mp h hInt)
    · rw [ite_eq_right hIn] at hsPC
      have hNotInt : ¬ dfsIntervalContains ⟨0, V.qPos⟩ V.parent V.depth xD tD := by
        rw [dfsIntervalContains, ← hSxVal, ← hExVal, ← hEtVal]; exact hIn
      exact finishTrue (by omega) (hsteps.append hsSteps) hsPC (hEquiv.mpr hNotInt)
  have hSegT := run_segT V.h24 owner (input := in16) hpc0 hdata0 hodBase hTOdw'
  by_cases htReach : ¬ g.InitiallyReachable r t
  · have hZ : tOdw.val = 0 := hTOdwVal.trans (V.unreachMap t htReach)
    rw [ite_eq_left hZ] at hSegT
    obtain ⟨s1, hst1, hpc1⟩ := hSegT
    exact finishFalse (by omega) hst1 hpc1 fun h =>
      htReach (AvoidPath.mono h (fun _ hf => False.elim hf))
  · replace htReach := Classical.not_not.mp htReach
    obtain ⟨tD, htD_val, htD_orig⟩ := V.reachMap t htReach
    have htPos : tOdw.val ≠ 0 := by rw [hTOdwVal, htD_val]; omega
    rw [ite_eq_right htPos] at hSegT
    have hFgCases : Fg = .none ∨ (∃ aOrig, Fg = .one aOrig) ∨ (∃ aOrig bOrig, Fg = .two aOrig bOrig) :=
      match Fg with
      | .none => Or.inl rfl
      | .one a => Or.inr (Or.inl ⟨a, rfl⟩)
      | .two a b => Or.inr (Or.inr ⟨a, b, rfl⟩)
    rcases hFgCases with hFg | ⟨aOrig, hFg⟩ | ⟨aOrig, bOrig, hFg⟩
    · have hTag0 : (readReg s0 r0).val = 0 := by rw [hr0_tag, hFg]
      rw [ite_eq_left hTag0] at hSegT
      obtain ⟨s1, hst1, hpc1⟩ := hSegT
      have hSurv : g.ReachableAvoiding Fg r t := by rw [hFg]; exact htReach
      exact finishTrue (by omega) hst1 hpc1 hSurv
    · have hTagEq1 : (readReg s0 r0).val = 1 := by rw [hr0_tag, hFg]
      have hTag0 : (readReg s0 r0).val ≠ 0 := by omega
      rw [ite_eq_right hTag0] at hSegT
      obtain ⟨s1, hst1, hpc1, hsz1, hr0_1, hr7_1, hr8_1, _, hr10_1, _, hT_1, _, _⟩ := hSegT
      have hFgGoal : ∀ u, g.ReachableAvoiding Fg r u ↔ g.SurvivingPath (· = aOrig) r u := by
        intro u; rw [hFg]; rfl
      have hr8_a : (readReg s1 r8).val = aOrig.val := by
        rw [hr8_1]
        change (SealedQuery.Params.reg q ⟨1, by decide⟩).val = aOrig.val
        exact encode_cast_f0 V.hVerts (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 tOrig hFg
      obtain ⟨aOdw, hAOdw, hAOdwVal⟩ := V.origToDenseAt aOrig
      have haOdw' : in16.words[odBaseW.val + (readReg s1 r8).val]? = some aOdw := by
        rw [hr8_a, hodBaseVal]; exact hAOdw
      have hSeg0 := run_segFail0 V.h24 owner (input := in16) hpc1 hsz1
        hr10_1 hodBase haOdw'
      have htW_val : (readReg s1 r7).val = tD.val := by rw [hr7_1, hTOdwVal, htD_val]; omega
      by_cases haReach : ¬ g.InitiallyReachable r aOrig
      · have hAOz : aOdw.val = 0 := hAOdwVal.trans (V.unreachMap aOrig haReach)
        rw [ite_eq_left hAOz] at hSeg0
        have hTagLt : (readReg s1 r0).val < 2 := by rw [hr0_1, hTagEq1]; omega
        rw [ite_eq_left hTagLt] at hSeg0
        obtain ⟨s2, k2, hk2, hst2, hpc2⟩ := hSeg0
        exact finishTrue (by omega) (hst1.append hst2) hpc2
          ((hFgGoal t).mpr ((avoidPath_drop_unreachable_one haReach).mpr htReach))
      · replace haReach := Classical.not_not.mp haReach
        obtain ⟨aD, haD_val, haD_orig⟩ := V.reachMap aOrig haReach
        have hAOpos : aOdw.val ≠ 0 := by rw [hAOdwVal, haD_val]; omega
        rw [ite_eq_right hAOpos] at hSeg0
        have haSubVal : (sub aOdw (oneW V.h24)).val = aD.val := by
          rw [sub_val_exact _ _ (by rw [hAOdwVal, haD_val]; change 1 ≤ aD.val + 1; omega),
            hAOdwVal, haD_val, show (oneW V.h24).val = 1 from rfl]; omega
        by_cases haRoot : aD.val = 0
        · have hCond : aOdw.val - 1 = 0 ∨ aOdw.val - 1 = (readReg s1 r7).val :=
            Or.inl (by rw [hAOdwVal, haD_val]; omega)
          rw [ite_eq_left hCond] at hSeg0
          obtain ⟨s2, k2, hk2, hst2, hpc2⟩ := hSeg0
          have haIsRoot : aOrig = r := by
            rw [← haD_orig]; exact (congrArg V.denseToOrig (Fin.ext haRoot)).trans V.rootEq
          exact finishFalse (by omega) (hst1.append hst2) hpc2 fun hp =>
            ((hFgGoal t).mp hp).source_alive haIsRoot.symm
        · by_cases haEqT : aD.val = tD.val
          · have hCond : aOdw.val - 1 = 0 ∨ aOdw.val - 1 = (readReg s1 r7).val :=
              Or.inr (by rw [hAOdwVal, haD_val, htW_val]; omega)
            rw [ite_eq_left hCond] at hSeg0
            obtain ⟨s2, k2, hk2, hst2, hpc2⟩ := hSeg0
            have haIsT : aOrig = t := by
              rw [← haD_orig, ← htD_orig]; exact congrArg V.denseToOrig (Fin.ext haEqT)
            exact finishFalse (by omega) (hst1.append hst2) hpc2 fun hp =>
              ((hFgGoal t).mp hp).target_alive haIsT.symm
          · have hNotCond : ¬ (aOdw.val - 1 = 0 ∨ aOdw.val - 1 = (readReg s1 r7).val) := by
              rw [hAOdwVal, haD_val, htW_val]; omega
            rw [ite_eq_right hNotCond] at hSeg0
            have hTagLt : (readReg s1 r0).val < 2 := by rw [hr0_1, hTagEq1]; omega
            rw [ite_eq_left hTagLt] at hSeg0
            obtain ⟨s2, k2, hk2, hst2, hpc2, hsz2, h2_x, h2_t⟩ := hSeg0
            exact finishSingle (by omega) (hst1.append hst2) hpc2 hsz2 haSubVal htW_val
              h2_x (h2_t.trans hT_1)
              ((hFgGoal t).trans <| (surviving_dag_to_orig V (· = aOrig) t tD htD_orig).symm.trans <|
                (show _ ↔ _ from by rw [← haD_orig]; exact ancestor_iff_surviving_single V aD tD))
    · have hTagEq2 : (readReg s0 r0).val = 2 := by rw [hr0_tag, hFg]
      have hTag0 : (readReg s0 r0).val ≠ 0 := by omega
      rw [ite_eq_right hTag0] at hSegT
      obtain ⟨s1, hst1, hpc1, hsz1, hr0_1, hr7_1, hr8_1, hr9_1, hr10_1, _, hT_1, _, _⟩ := hSegT
      have hFgGoal : ∀ u, g.ReachableAvoiding Fg r u ↔
          g.SurvivingPath (fun x => x = aOrig ∨ x = bOrig) r u := by
        intro u; rw [hFg]; rfl
      have hr8_a : (readReg s1 r8).val = aOrig.val ∧ (readReg s1 r9).val = bOrig.val := by
        rw [hr8_1, hr9_1]
        change (SealedQuery.Params.reg q ⟨1, by decide⟩).val = aOrig.val ∧
          (SealedQuery.Params.reg q ⟨2, by decide⟩).val = bOrig.val
        exact encode_cast_f01 V.hVerts (Nat.le_trans (Nat.le_of_eq V.hVerts) V.hV) h2 tOrig hFg
      obtain ⟨aOdw, hAOdw, hAOdwVal⟩ := V.origToDenseAt aOrig
      have haOdw' : in16.words[odBaseW.val + (readReg s1 r8).val]? = some aOdw := by
        rw [hr8_a.1, hodBaseVal]; exact hAOdw
      have hSeg0 := run_segFail0 V.h24 owner (input := in16) hpc1 hsz1
        hr10_1 hodBase haOdw'
      have htW_val : (readReg s1 r7).val = tD.val := by rw [hr7_1, hTOdwVal, htD_val]; omega
      have hTagNotLt2 : ¬ ((readReg s1 r0).val < 2) := by rw [hr0_1, hTagEq2]; omega
      by_cases haReach : ¬ g.InitiallyReachable r aOrig
      · have hAOz : aOdw.val = 0 := hAOdwVal.trans (V.unreachMap aOrig haReach)
        rw [ite_eq_left hAOz] at hSeg0
        rw [ite_eq_right hTagNotLt2] at hSeg0
        obtain ⟨s2, k2, hk2, hst2, hpc2, hsz2, hr7_2, hr9_2, hr10_2, h2_hasA, h2_T, _, _⟩ := hSeg0
        have hscA_lt : scA < s2.data.size := by rw [hsz2]; decide
        let aDummy := s2.data[scA]'hscA_lt
        have h2_A : s2.data[scA]? = some aDummy := getElem?_pos s2.data scA hscA_lt
        exact exec_two_fail_fromFail1 V F tOrig fuel hFuel hFg tD htD_orig (by omega)
          (hst1.append hst2) hpc2 hsz2 (by rw [hr7_2, htW_val]) (by rw [hr9_2, hr8_a.2]) hr10_2
          h2_hasA h2_A (fun _ => haReach) (fun hnz => False.elim (hnz (by simp [zeroW])))
          (h2_T.trans hT_1) htW_val
      · replace haReach := Classical.not_not.mp haReach
        obtain ⟨aD, haD_val, haD_orig⟩ := V.reachMap aOrig haReach
        have hAOpos : aOdw.val ≠ 0 := by rw [hAOdwVal, haD_val]; omega
        rw [ite_eq_right hAOpos] at hSeg0
        have haSubVal : (sub aOdw (oneW V.h24)).val = aD.val := by
          rw [sub_val_exact _ _ (by rw [hAOdwVal, haD_val]; change 1 ≤ aD.val + 1; omega),
            hAOdwVal, haD_val, show (oneW V.h24).val = 1 from rfl]; omega
        by_cases haRoot : aD.val = 0
        · have hCond : aOdw.val - 1 = 0 ∨ aOdw.val - 1 = (readReg s1 r7).val :=
            Or.inl (by rw [hAOdwVal, haD_val]; omega)
          rw [ite_eq_left hCond] at hSeg0
          obtain ⟨s2, k2, hk2, hst2, hpc2⟩ := hSeg0
          have haIsRoot : aOrig = r := by
            rw [← haD_orig]; exact (congrArg V.denseToOrig (Fin.ext haRoot)).trans V.rootEq
          exact finishFalse (by omega) (hst1.append hst2) hpc2 fun hp =>
            ((hFgGoal t).mp hp).source_alive (Or.inl haIsRoot.symm)
        · by_cases haEqT : aD.val = tD.val
          · have hCond : aOdw.val - 1 = 0 ∨ aOdw.val - 1 = (readReg s1 r7).val :=
              Or.inr (by rw [hAOdwVal, haD_val, htW_val]; omega)
            rw [ite_eq_left hCond] at hSeg0
            obtain ⟨s2, k2, hk2, hst2, hpc2⟩ := hSeg0
            have haIsT : aOrig = t := by
              rw [← haD_orig, ← htD_orig]; exact congrArg V.denseToOrig (Fin.ext haEqT)
            exact finishFalse (by omega) (hst1.append hst2) hpc2 fun hp =>
              ((hFgGoal t).mp hp).target_alive (Or.inl haIsT.symm)
          · have hNotCond : ¬ (aOdw.val - 1 = 0 ∨ aOdw.val - 1 = (readReg s1 r7).val) := by
              rw [hAOdwVal, haD_val, htW_val]; omega
            rw [ite_eq_right hNotCond] at hSeg0
            rw [ite_eq_right hTagNotLt2] at hSeg0
            obtain ⟨s2, k2, hk2, hst2, hpc2, hsz2, hr7_2, hr9_2, hr10_2, h2_A, h2_hasA, h2_T, _, _⟩ := hSeg0
            exact exec_two_fail_fromFail1 V F tOrig fuel hFuel hFg tD htD_orig (by omega)
              (hst1.append hst2) hpc2 hsz2 (by rw [hr7_2, htW_val]) (by rw [hr9_2, hr8_a.2]) hr10_2
              h2_hasA h2_A (fun hz => False.elim (by simp [oneW, wImm] at hz))
              (fun _ => ⟨aD, haD_orig, haRoot, haEqT, haSubVal⟩)
              (h2_T.trans hT_1) htW_val

end MasterQueryProof

end PaperB.RamV14QueryDispatch
