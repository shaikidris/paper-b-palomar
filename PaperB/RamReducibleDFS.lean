module

public import PaperB.ReducibleFlowgraph
public import PaperB.RamDagReachSetup

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
M2b (Part 1): Deterministic Word-RAM DFS + ancestor-interval phase (`reducibleDfsPhase`).

Given raw CSR outgoing adjacency input `(n, m, r)` (`RawDagInput input g r`) for ANY
finite digraph `g` (not necessarily acyclic) with source `r : Fin g.vertexCount`,
runs a single 16-register Word-RAM program in `O(n + m)` operations and `O(n + m)`
peak live words, producing:
- `vis[0 .. n)` in `data[0 .. n)`: `1` iff `g.InitiallyReachable r v`,
- `tin[0 .. n)` in `data[n .. 2n)`: DFS preorder entry timestamps `< n`,
- `tout[0 .. n)` in `data[2n .. 3n)`: DFS exit timestamps `≤ n`,
- a certified `Digraph.RootedSearchTree g r` witness `T` such that for all
  initially reachable `u, v`, `T.Ancestor v u ↔ tin[v] ≤ tin[u] ∧ tin[u] < tout[v]`,
- preserving `data[j]` for all `5 * n ≤ j`.
-/

namespace PaperB.RamReducibleDFS

open PaperB
open PaperB.Machine (Word)
open PaperB.WordOps (add sub ltb add_no_wrap sub_val ltb_eq_true)
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamDagReach
open PaperB.Digraph

/-! ### 1. Work-memory layout & bit-width bounds -/

/-- Total mutable workspace required for DFS (`[0 .. 5n)`) plus the filtered
outgoing CSR output (`[5n .. 5n + 4 + n + m)`). -/
def reducibleWorkCap (n m : Nat) : Nat := 6 * n + m + 5

theorem reducibleWorkCap_le (n m : Nat) :
    reducibleWorkCap n m ≤ 6 * (n + m + 1) := by
  unfold reducibleWorkCap
  omega

theorem reducibleWorkCap_ge_5n (n m : Nat) :
    5 * n + 1 ≤ reducibleWorkCap n m := by
  unfold reducibleWorkCap
  omega

theorem reducibleWordBits_fit (slack n m : Nat) (hSlack : 3 ≤ slack) :
    let bits := OracleContract.wordBits slack n m
    rawDagInputCap n m ≤ 2 ^ bits ∧ reducibleWorkCap n m ≤ 2 ^ bits := by
  intro bits
  have hpow : 6 ≤ 2 ^ slack := by
    have : 2 ^ 3 ≤ 2 ^ slack := Nat.pow_le_pow_right (by decide) hSlack
    omega
  have hIn : rawDagInputCap n m < 2 ^ bits :=
    OracleContract.linear_payload_fits slack n m 4 (rawDagInputCap n m)
      (by omega) (rawDagInputCap_le n m)
  have hWork : reducibleWorkCap n m < 2 ^ bits :=
    OracleContract.linear_payload_fits slack n m 6 (reducibleWorkCap n m)
      hpow (reducibleWorkCap_le n m)
  exact ⟨Nat.le_of_lt hIn, Nat.le_of_lt hWork⟩

def visBase (n : Nat) : Nat := 0 * n
def tinBase (n : Nat) : Nat := n
def toutBase (n : Nat) : Nat := 2 * n
def stkBase (n : Nat) : Nat := 3 * n
def curBase (n : Nat) : Nat := 4 * n
def filteredOutBase (n : Nat) : Nat := 5 * n

@[simp] theorem visBase_eq (n : Nat) : visBase n = 0 := by simp [visBase]
@[simp] theorem tinBase_eq (n : Nat) : tinBase n = n := rfl
@[simp] theorem toutBase_eq (n : Nat) : toutBase n = 2 * n := rfl
@[simp] theorem stkBase_eq (n : Nat) : stkBase n = 3 * n := rfl
@[simp] theorem curBase_eq (n : Nat) : curBase n = 4 * n := rfl
@[simp] theorem filteredOutBase_eq (n : Nat) : filteredOutBase n = 5 * n := rfl

/-! ### 2. Pure Reference DFS & RootedSearchTree + Interval Certification -/

section RefDFS

private theorem list_filter_length_lt_of_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {x : α}, x ∈ xs → p x = false → (xs.filter p).length < xs.length
  | [], _, hx, _ => False.elim (by nomatch hx)
  | y :: ys, x, hx, hpx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le p ys)
    · have ih := list_filter_length_lt_of_false p ys hx' hpx
      by_cases hpy : p y = true
      · simp only [List.filter_cons, hpy, ↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ ih
      · have hpy' : p y = false := by cases h : p y <;> simp_all
        simp only [List.filter_cons, hpy', Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_lt ih

private theorem list_filter_set_true_length {n : Nat} (arr : Array Bool) (hsz : arr.size = n)
    (v : Fin n) (hv : arr[v.val]'(by rw [hsz]; exact v.isLt) = false) :
    let arr' := arr.set v.val true (by rw [hsz]; exact v.isLt)
    ((List.finRange n).filter (fun u => arr'[u.val]'(by rw [Array.size_set, hsz]; exact u.isLt))).length =
      ((List.finRange n).filter (fun u => arr[u.val]'(by rw [hsz]; exact u.isLt))).length + 1 := by
  intro arr'
  have hAux : ∀ (xs : List (Fin n)), xs.Nodup →
      (xs.filter (fun u => arr'[u.val]'(by rw [Array.size_set, hsz]; exact u.isLt))).length =
        (xs.filter (fun u => arr[u.val]'(by rw [hsz]; exact u.isLt))).length +
          (if v ∈ xs then 1 else 0) := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hcons := List.nodup_cons.mp hnd
      have ih' := ih hcons.2
      by_cases hxv : x = v
      · subst x
        have h1 : arr'[v.val]'(by rw [Array.size_set, hsz]; exact v.isLt) = true :=
          Array.getElem_set_self (by rw [hsz]; exact v.isLt)
        simp only [List.filter_cons, h1, hv, ↓reduceIte, Bool.false_eq_true, List.length_cons,
          List.mem_cons, true_or]
        have hn : ¬ v ∈ xs := hcons.1
        simp only [hn, ↓reduceIte, Nat.add_zero] at ih'
        rw [ih']
      · have hne : arr'[x.val]'(by rw [Array.size_set, hsz]; exact x.isLt) =
            arr[x.val]'(by rw [hsz]; exact x.isLt) :=
          Array.getElem_set_ne _ _ (fun he => hxv (Fin.ext he.symm))
        have hmem : (v ∈ x :: xs) ↔ (v ∈ xs) := by
          simp [List.mem_cons, Ne.symm hxv]
        simp only [List.filter_cons, hne, hmem]
        cases hbx : arr[x.val]'(by rw [hsz]; exact x.isLt)
        · simp [ih']
        · simp [ih']; omega
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  simpa [hmem] using hAux (List.finRange n) hnd

private theorem nodup_length_le_fin {n : Nat} :
    ∀ (k : Nat) (xs : List (Fin n)), xs.Nodup → (∀ x ∈ xs, x.val < k) → xs.length ≤ k
  | 0, xs, _, hlt => by
    cases xs with
    | nil => simp
    | cons x _ => have := hlt x (List.mem_cons_self ..); omega
  | k + 1, xs, hnd, hlt => by
    let p : Fin n → Bool := fun x => decide (x.val ≠ k)
    let xs' := xs.filter p
    have hnd' : xs'.Nodup := hnd.filter p
    have hlt' : ∀ x ∈ xs', x.val < k := by
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hxm, hxp⟩
      have h1 := hlt x hxm
      have h2 : x.val ≠ k := by simpa [p] using hxp
      omega
    have ih := nodup_length_le_fin k xs' hnd' hlt'
    have hstep : ∀ (ys : List (Fin n)), ys.Nodup →
        ys.length ≤ (ys.filter p).length + 1 := by
      intro ys hynd
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        have hcons := List.nodup_cons.mp hynd
        by_cases hyk : p y = true
        · simp only [List.filter_cons, hyk, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ (ihy hcons.2)
        · have hyk' : p y = false := by cases h : p y <;> simp_all
          have hyEq : y.val = k := by
            by_cases he : y.val = k
            · exact he
            · exfalso
              have hpt : p y = true := by simp [p, he]
              rw [hpt] at hyk'; cases hyk'
          have hAll : ∀ z ∈ ys, p z = true := by
            intro z hz
            have hne : z ≠ y := fun h => hcons.1 (h ▸ hz)
            have hzNe : z.val ≠ k := fun h => hne (Fin.ext (h.trans hyEq.symm))
            simp [p, hzNe]
          have hEqF : ys.filter p = ys := List.filter_eq_self.mpr hAll
          simp only [List.filter_cons, hyk', Bool.false_eq_true, ↓reduceIte, hEqF, List.length_cons]
          omega
    exact Nat.le_trans (hstep xs hnd) (Nat.add_le_add_right ih 1)

private theorem nodup_length_lt_of_not_mem {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup)
    (v : Fin n) (hv : v ∉ xs) : xs.length < n := by
  have hnd' : (v :: xs).Nodup := List.nodup_cons.mpr ⟨hv, hnd⟩
  have hle := nodup_length_le_fin n (v :: xs) hnd' (fun x _ => x.isLt)
  simp only [List.length_cons] at hle
  omega

def TreeEdge {n : Nat} (parent : Array (Option (Fin n))) (u v : Fin n) : Prop :=
  parent[v.val]? = some (some u)

structure RefState (g : Digraph) where
  stack : List (Fin g.vertexCount)
  vis : Array Bool
  curIdx : Array Nat
  tin : Array Nat
  tout : Array Nat
  clk : Nat
  parent : Array (Option (Fin g.vertexCount))
  depth : Array Nat
  vis_size : vis.size = g.vertexCount
  curIdx_size : curIdx.size = g.vertexCount
  tin_size : tin.size = g.vertexCount
  tout_size : tout.size = g.vertexCount
  parent_size : parent.size = g.vertexCount
  depth_size : depth.size = g.vertexCount

namespace RefState

def getVis {g : Digraph} (s : RefState g) (v : Fin g.vertexCount) : Bool :=
  s.vis[v.val]'(by rw [s.vis_size]; exact v.isLt)

def getCur {g : Digraph} (s : RefState g) (v : Fin g.vertexCount) : Nat :=
  s.curIdx[v.val]'(by rw [s.curIdx_size]; exact v.isLt)

def getTin {g : Digraph} (s : RefState g) (v : Fin g.vertexCount) : Nat :=
  s.tin[v.val]'(by rw [s.tin_size]; exact v.isLt)

def getTout {g : Digraph} (s : RefState g) (v : Fin g.vertexCount) : Nat :=
  s.tout[v.val]'(by rw [s.tout_size]; exact v.isLt)

def getParent {g : Digraph} (s : RefState g) (v : Fin g.vertexCount) : Option (Fin g.vertexCount) :=
  s.parent[v.val]'(by rw [s.parent_size]; exact v.isLt)

def getDepth {g : Digraph} (s : RefState g) (v : Fin g.vertexCount) : Nat :=
  s.depth[v.val]'(by rw [s.depth_size]; exact v.isLt)

theorem treeEdge_iff {g : Digraph} (s : RefState g) (u v : Fin g.vertexCount) :
    TreeEdge s.parent u v ↔ s.getParent v = some u := by
  unfold TreeEdge getParent
  have hv : v.val < s.parent.size := by rw [s.parent_size]; exact v.isLt
  rw [Array.getElem?_eq_getElem hv, Option.some.injEq]

def initial (g : Digraph) (r : Fin g.vertexCount) : RefState g where
  stack := [r]
  vis := (Array.replicate g.vertexCount false).set r.val true (by simp [r.isLt])
  curIdx := Array.replicate g.vertexCount 0
  tin := Array.replicate g.vertexCount 0
  tout := Array.replicate g.vertexCount 0
  clk := 1
  parent := Array.replicate g.vertexCount none
  depth := Array.replicate g.vertexCount 0
  vis_size := by simp
  curIdx_size := by simp
  tin_size := by simp
  tout_size := by simp
  parent_size := by simp
  depth_size := by simp

def totalCurIdxAux (cur : Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => totalCurIdxAux cur k + cur.getD k 0

def totalCurIdx {g : Digraph} (s : RefState g) : Nat :=
  totalCurIdxAux s.curIdx g.vertexCount

private theorem totalCurIdxAux_le (g : Digraph) (cur : Array Nat)
    (hsz : cur.size = g.vertexCount)
    (hle : ∀ u : Fin g.vertexCount, cur[u.val]'(by rw [hsz]; exact u.isLt) ≤ (g.outArcs u).length) :
    ∀ k : Nat, k ≤ g.vertexCount →
      totalCurIdxAux cur k ≤ (((List.ofFn g.outArcs).take k).map List.length).sum := by
  intro k
  induction k with
  | zero => intro _; simp [totalCurIdxAux]
  | succ k ih =>
    intro hk
    have hkLt : k < g.vertexCount := by omega
    have htake : (List.ofFn g.outArcs).take (k + 1) =
        (List.ofFn g.outArcs).take k ++ [g.outArcs ⟨k, hkLt⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn, dite_eq_left hkLt]
      rfl
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hcurK : cur.getD k 0 = cur[k]'(by rw [hsz]; exact hkLt) := by
      simp [Array.getD, show k < cur.size by rw [hsz]; exact hkLt]
    simp only [totalCurIdxAux, hcurK]
    exact Nat.add_le_add (ih (by omega)) (hle ⟨k, hkLt⟩)

theorem totalCurIdx_le_arcCount {g : Digraph} (s : RefState g)
    (hle : ∀ u : Fin g.vertexCount, s.getCur u ≤ (g.outArcs u).length) :
    s.totalCurIdx ≤ g.arcCount := by
  unfold totalCurIdx
  have h1 := totalCurIdxAux_le g s.curIdx s.curIdx_size hle g.vertexCount (Nat.le_refl _)
  have htake : (List.ofFn g.outArcs).take g.vertexCount = List.ofFn g.outArcs :=
    List.take_of_length_le (by simp)
  rw [htake] at h1
  have hAdj : List.ofFn g.outArcs = g.adj.toList := by
    apply List.ext_getElem
    · simp [g.adj_size]
    · intro i hi1 hi2
      simp [Digraph.outArcs]
  rw [hAdj, ← listLengthSum_eq_sum_lengths] at h1
  exact h1

private theorem totalCurIdxAux_set_add_one {n : Nat} (cur : Array Nat)
    (hsz : cur.size = n) (u : Fin n) :
    ∀ k : Nat, k ≤ n →
      totalCurIdxAux (cur.set u.val ((cur[u.val]'(by rw [hsz]; exact u.isLt)) + 1)
        (by rw [hsz]; exact u.isLt)) k =
        totalCurIdxAux cur k + (if u.val < k then 1 else 0) := by
  intro k
  induction k with
  | zero => intro _; simp [totalCurIdxAux]
  | succ k ih =>
    intro hk
    have hkLt : k < n := by omega
    have ih' := ih (by omega)
    simp only [totalCurIdxAux, ih']
    have h1 : (cur.set u.val ((cur[u.val]'(by rw [hsz]; exact u.isLt)) + 1)
        (by rw [hsz]; exact u.isLt)).getD k 0 =
        if u.val = k then (cur[u.val]'(by rw [hsz]; exact u.isLt)) + 1 else cur.getD k 0 := by
      by_cases huk : u.val = k
      · subst huk
        simp [Array.getD, Array.size_set, show u.val < cur.size by rw [hsz]; exact u.isLt]
      · simp [Array.getD, Array.size_set, show k < cur.size by rw [hsz]; exact hkLt, huk,
          Array.getElem_set_ne _ _ huk]
    rw [h1]
    by_cases huk : u.val = k
    · subst huk
      have hk1 : cur.getD u.val 0 = cur[u.val]'(by rw [hsz]; exact u.isLt) := by
        simp [Array.getD, show u.val < cur.size by rw [hsz]; exact u.isLt]
      simp [hk1]; omega
    · by_cases hlt : u.val < k
      · have hlt' : u.val < k + 1 := by omega
        simp [huk, hlt, hlt']; omega
      · have hlt' : ¬ u.val < k + 1 := by omega
        simp [huk, hlt, hlt']

theorem totalCurIdx_set_add_one {g : Digraph} (s : RefState g) (u : Fin g.vertexCount) :
    totalCurIdxAux (s.curIdx.set u.val (s.getCur u + 1) (by rw [s.curIdx_size]; exact u.isLt))
      g.vertexCount = s.totalCurIdx + 1 := by
  unfold totalCurIdx getCur
  rw [totalCurIdxAux_set_add_one s.curIdx s.curIdx_size u g.vertexCount (Nat.le_refl _)]
  simp [u.isLt]

def StackChain {n : Nat} (parent : Array (Option (Fin n))) (r : Fin n) :
    List (Fin n) → Prop
  | [] => True
  | [x] => x = r ∧ parent[x.val]? = some none
  | x :: y :: rest => parent[x.val]? = some (some y) ∧ StackChain parent r (y :: rest)

private theorem stackChain_avoidPath {n : Nat} {parent : Array (Option (Fin n))} {r : Fin n}
    {stk : List (Fin n)} (hc : StackChain parent r stk) :
    ∀ {u : Fin n}, stk.head? = some u →
      ∀ x : Fin n, x ∈ stk → AvoidPath (TreeEdge parent) (fun _ => False) x u := by
  induction stk with
  | nil => intro u hu; cases hu
  | cons h rest ih =>
    intro u hu x hx
    rw [List.head?_cons, Option.some.injEq] at hu
    subst h
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact .refl _ (fun f => f)
    | cons y ys =>
      rcases hc with ⟨hpu, hc'⟩
      rcases List.mem_cons.mp hx with hxu | hx'
      · subst hxu; exact .refl _ (fun f => f)
      · exact AvoidPath.trans (ih hc' rfl x hx') (.step y _ _ (fun f => f) hpu (.refl _ (fun f => f)))

private theorem avoidPath_of_stackChain {n : Nat} {parent : Array (Option (Fin n))} {r : Fin n}
    {stk : List (Fin n)} (hc : StackChain parent r stk) :
    ∀ {u : Fin n}, stk.head? = some u →
      ∀ x : Fin n, AvoidPath (TreeEdge parent) (fun _ => False) x u → x ∈ stk := by
  induction stk with
  | nil => intro u hu; cases hu
  | cons h rest ih =>
    intro u hu x hpath
    rw [List.head?_cons, Option.some.injEq] at hu
    subst h
    cases rest with
    | nil =>
      rcases AvoidPath.eq_or_exists_last_arc hpath with rfl | ⟨p, _, hp⟩
      · exact List.mem_cons_self ..
      · rcases hc with ⟨_, hpr⟩
        change parent[u.val]? = some (some p) at hp
        rw [hpr] at hp
        cases hp
    | cons y ys =>
      rcases hc with ⟨hpu, hc'⟩
      rcases AvoidPath.eq_or_exists_last_arc hpath with rfl | ⟨p, hpre, hp⟩
      · exact List.mem_cons_self ..
      · change parent[u.val]? = some (some p) at hp
        rw [hpu] at hp
        have hpEq : p = y := (Option.some.inj (Option.some.inj hp)).symm
        subst p
        exact List.mem_cons_of_mem _ (ih hc' rfl x hpre)

private theorem stackChain_set_fresh {n : Nat} {parent : Array (Option (Fin n))}
    {r v u : Fin n} {rest : List (Fin n)}
    (hsz : parent.size = n) (_ : parent[v.val]? = some none)
    (hstk : ∀ x ∈ u :: rest, x ≠ v)
    (hc : StackChain parent r (u :: rest)) :
    StackChain (parent.set v.val (some u) (by rw [hsz]; exact v.isLt)) r (v :: u :: rest) := by
  have hvLt : v.val < parent.size := by rw [hsz]; exact v.isLt
  have h1 : (parent.set v.val (some u) hvLt)[v.val]? = some (some u) := by
    rw [Array.getElem?_set_self hvLt]
  have hPres : ∀ stk : List (Fin n), (∀ x ∈ stk, x ≠ v) → StackChain parent r stk →
      StackChain (parent.set v.val (some u) hvLt) r stk := by
    intro stk
    induction stk with
    | nil => intro _ _; exact True.intro
    | cons a as ih =>
      intro ha hca
      have hav : a ≠ v := ha a (List.mem_cons_self ..)
      have havVal : v.val ≠ a.val := fun e => hav (Fin.ext e.symm)
      cases as with
      | nil =>
        rcases hca with ⟨har, hpa⟩
        refine ⟨har, ?_⟩
        rw [Array.getElem?_set_ne hvLt havVal]
        exact hpa
      | cons b bs =>
        rcases hca with ⟨hpab, hcb⟩
        refine ⟨?_, ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)) hcb⟩
        rw [Array.getElem?_set_ne hvLt havVal]
        exact hpab
  exact ⟨h1, hPres (u :: rest) hstk hc⟩

structure Inv {g : Digraph} (r : Fin g.vertexCount) (s : RefState g) : Prop where
  vis_r : s.getVis r = true
  unvis_cur : ∀ u : Fin g.vertexCount, s.getVis u = false → s.getCur u = 0
  unvis_stk : ∀ u : Fin g.vertexCount, s.getVis u = false → u ∉ s.stack
  unvis_par : ∀ u : Fin g.vertexCount, s.getVis u = false → s.getParent u = none
  unvis_tin : ∀ u : Fin g.vertexCount, s.getVis u = false → s.getTin u = 0
  unvis_tout : ∀ u : Fin g.vertexCount, s.getVis u = false → s.getTout u = 0
  stack_vis : ∀ u ∈ s.stack, s.getVis u = true
  stack_nodup : s.stack.Nodup
  stack_chain : StackChain s.parent r s.stack
  cur_le : ∀ u : Fin g.vertexCount, s.getCur u ≤ (g.outArcs u).length
  cur_done_popped : ∀ u : Fin g.vertexCount, s.getVis u = true → u ∉ s.stack →
    s.getCur u = (g.outArcs u).length
  scanned_vis : ∀ (u : Fin g.vertexCount) (j : Nat), j < s.getCur u →
    ∃ hj : j < (g.outArcs u).length, s.getVis ((g.outArcs u)[j]'hj) = true
  parent_arc : ∀ v u : Fin g.vertexCount, s.getParent v = some u →
    g.HasArc u v ∧ s.getVis u = true ∧ s.getVis v = true ∧ s.getDepth v = s.getDepth u + 1
  vis_reach : ∀ u : Fin g.vertexCount, s.getVis u = true → g.InitiallyReachable r u
  root_path : ∀ u : Fin g.vertexCount, s.getVis u = true →
    AvoidPath (TreeEdge s.parent) (fun _ => False) r u
  clk_eq_count : s.clk = ((List.finRange g.vertexCount).filter s.getVis).length
  clk_pos : 1 ≤ s.clk
  clk_le : s.clk ≤ g.vertexCount
  tin_lt_clk : ∀ u : Fin g.vertexCount, s.getVis u = true → s.getTin u < s.clk
  tout_popped : ∀ u : Fin g.vertexCount, s.getVis u = true → u ∉ s.stack →
    s.getTin u < s.getTout u ∧ s.getTout u ≤ s.clk
  anc_active : ∀ v w : Fin g.vertexCount, s.getVis v = true → s.getVis w = true →
    v ∈ s.stack → (AvoidPath (TreeEdge s.parent) (fun _ => False) v w ↔ s.getTin v ≤ s.getTin w)
  anc_finished : ∀ v w : Fin g.vertexCount, s.getVis v = true → s.getVis w = true →
    v ∉ s.stack →
    (AvoidPath (TreeEdge s.parent) (fun _ => False) v w ↔ s.getTin v ≤ s.getTin w ∧ s.getTin w < s.getTout v)

theorem Inv.clk_lt_of_unvis {g : Digraph} {r : Fin g.vertexCount}
    {s : RefState g} (h : Inv r s) {v : Fin g.vertexCount} (hv : s.getVis v = false) :
    s.clk < g.vertexCount := by
  rw [h.clk_eq_count]
  have h1 := list_filter_length_lt_of_false s.getVis (List.finRange g.vertexCount)
    (List.mem_finRange v) hv
  simpa [List.length_finRange] using h1

theorem Inv.stack_lt_of_unvis {g : Digraph} {r : Fin g.vertexCount}
    {s : RefState g} (h : Inv r s) {v : Fin g.vertexCount} (hv : s.getVis v = false) :
    s.stack.length < g.vertexCount :=
  nodup_length_lt_of_not_mem s.stack h.stack_nodup v (h.unvis_stk v hv)

theorem Inv.stack_le {g : Digraph} {r : Fin g.vertexCount}
    {s : RefState g} (h : Inv r s) : s.stack.length ≤ g.vertexCount :=
  nodup_length_le_fin g.vertexCount s.stack h.stack_nodup (fun x _ => x.isLt)

theorem Inv.initial {g : Digraph} (r : Fin g.vertexCount) : Inv r (RefState.initial g r) := by
  have hrLt : r.val < (Array.replicate g.vertexCount false).size := by simp [r.isLt]
  have hVisR : (RefState.initial g r).getVis r = true := by
    change ((Array.replicate g.vertexCount false).set r.val true hrLt)[r.val]'_ = true
    exact Array.getElem_set_self hrLt
  have hVisNe : ∀ u : Fin g.vertexCount, u ≠ r → (RefState.initial g r).getVis u = false := by
    intro u hu
    dsimp only [getVis, RefState.initial]
    rw [Array.getElem_set_ne _ _ (fun e => hu (Fin.ext e.symm))]
    · simp
    · simp [u.isLt]
  have hFilterEq : ((List.finRange g.vertexCount).filter (RefState.initial g r).getVis).length = 1 := by
    have hAux : ∀ (xs : List (Fin g.vertexCount)), xs.Nodup →
        (xs.filter (RefState.initial g r).getVis).length = if r ∈ xs then 1 else 0 := by
      intro xs hnd
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hcons := List.nodup_cons.mp hnd
        have ih' := ih hcons.2
        by_cases hxr : x = r
        · subst x
          simp only [List.filter_cons, hVisR, ↓reduceIte, List.mem_cons, true_or, List.length_cons]
          have hn : ¬ r ∈ xs := hcons.1
          simp only [hn, ↓reduceIte] at ih'
          omega
        · have hxf := hVisNe x hxr
          simp only [List.filter_cons, hxf, List.mem_cons, Ne.symm hxr, false_or]
          exact ih'
    rw [hAux (List.finRange g.vertexCount) (List.nodup_finRange _)]
    simp [List.mem_finRange]
  refine ⟨hVisR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u _; simp [getCur, RefState.initial]
  · intro u hu hmem
    simp only [RefState.initial, List.mem_singleton] at hmem
    subst u
    rw [hVisR] at hu; cases hu
  · intro u _; simp [getParent, RefState.initial]
  · intro u _; simp [getTin, RefState.initial]
  · intro u _; simp [getTout, RefState.initial]
  · intro u hu
    simp only [RefState.initial, List.mem_singleton] at hu
    subst u; exact hVisR
  · simp [RefState.initial]
  · simp [StackChain, RefState.initial, r.isLt]
  · intro u; simp [getCur, RefState.initial]
  · intro u hu hmem
    exfalso; apply hmem
    by_cases hur : u = r
    · subst u; simp [RefState.initial]
    · rw [hVisNe u hur] at hu; cases hu
  · intro u j hj; simp [getCur, RefState.initial] at hj
  · intro v u hp; simp [getParent, RefState.initial] at hp
  · intro u hu
    by_cases hur : u = r
    · subst u; exact initiallyReachable_source g r
    · rw [hVisNe u hur] at hu; cases hu
  · intro u hu
    by_cases hur : u = r
    · subst u; exact .refl r (fun f => f)
    · rw [hVisNe u hur] at hu; cases hu
  · simp only [RefState.initial] at hFilterEq ⊢; rw [hFilterEq]
  · simp [RefState.initial]
  · simp [RefState.initial]; exact Fin.pos r
  · intro u _; simp [getTin, RefState.initial]
  · intro u hu hmem
    exfalso; apply hmem
    by_cases hur : u = r
    · subst u; simp [RefState.initial]
    · rw [hVisNe u hur] at hu; cases hu
  · intro v w hv hw _
    by_cases hvr : v = r
    · by_cases hwr : w = r
      · subst v; subst w; simp [getTin, RefState.initial]; exact .refl r (fun f => f)
      · rw [hVisNe w hwr] at hw; cases hw
    · rw [hVisNe v hvr] at hv; cases hv
  · intro v w hv hw hvN
    by_cases hvr : v = r
    · subst v; exfalso; apply hvN; simp [RefState.initial]
    · rw [hVisNe v hvr] at hv; cases hv

theorem Inv.step_skip {g : Digraph} {r : Fin g.vertexCount} {s : RefState g}
    (h : Inv r s) {u : Fin g.vertexCount} {rest : List (Fin g.vertexCount)}
    (hstk : s.stack = u :: rest) (hj : s.getCur u < (g.outArcs u).length)
    (hvis : s.getVis ((g.outArcs u)[s.getCur u]'hj) = true) :
    let cur' := s.curIdx.set u.val (s.getCur u + 1) (by rw [s.curIdx_size]; exact u.isLt)
    let s' : RefState g := { s with curIdx := cur', curIdx_size := by simp [cur', s.curIdx_size] }
    Inv r s' ∧ s'.totalCurIdx = s.totalCurIdx + 1 ∧ s'.stack.length = s.stack.length := by
  intro cur' s'
  have hcurEq : ∀ x : Fin g.vertexCount,
      s'.getCur x = if x = u then s.getCur u + 1 else s.getCur x := by
    intro x
    dsimp only [getCur]
    by_cases hxu : x = u
    · subst x; simp [s', cur', getCur]
    · simp only [hxu, ↓reduceIte, s', cur']
      exact Array.getElem_set_ne _ _ (fun e => hxu (Fin.ext e.symm))
  have hUVis : s.getVis u = true := h.stack_vis u (by rw [hstk]; exact List.mem_cons_self ..)
  refine ⟨?_, totalCurIdx_set_add_one s u, rfl⟩
  refine ⟨h.vis_r, ?_, h.unvis_stk, h.unvis_par, h.unvis_tin, h.unvis_tout, h.stack_vis, h.stack_nodup,
    h.stack_chain, ?_, ?_, ?_, h.parent_arc, h.vis_reach, h.root_path, h.clk_eq_count,
    h.clk_pos, h.clk_le, h.tin_lt_clk, h.tout_popped, h.anc_active, h.anc_finished⟩
  · intro x hx
    rw [hcurEq x]
    by_cases hxu : x = u
    · subst x; change s.getVis u = false at hx; rw [hUVis] at hx; cases hx
    · rw [ite_eq_right hxu]; exact h.unvis_cur x hx
  · intro x
    rw [hcurEq x]
    by_cases hxu : x = u
    · subst x; simp; omega
    · rw [ite_eq_right hxu]; exact h.cur_le x
  · intro x hx hxN
    rw [hcurEq x]
    have hxu : x ≠ u := fun e => hxN (e ▸ by rw [hstk]; exact List.mem_cons_self ..)
    rw [ite_eq_right hxu]; exact h.cur_done_popped x hx hxN
  · intro x k hk
    rw [hcurEq x] at hk
    by_cases hxu : x = u
    · subst x
      simp only [↓reduceIte] at hk
      by_cases hkj : k = s.getCur u
      · subst k; exact ⟨hj, hvis⟩
      · exact h.scanned_vis u k (by omega)
    · rw [ite_eq_right hxu] at hk
      exact h.scanned_vis x k hk

theorem Inv.step_pop {g : Digraph} {r : Fin g.vertexCount} {s : RefState g}
    (h : Inv r s) {u : Fin g.vertexCount} {rest : List (Fin g.vertexCount)}
    (hstk : s.stack = u :: rest) (hdone : s.getCur u = (g.outArcs u).length) :
    let tout' := s.tout.set u.val s.clk (by rw [s.tout_size]; exact u.isLt)
    let s' : RefState g := { s with stack := rest, tout := tout', tout_size := by simp [tout', s.tout_size] }
    Inv r s' ∧ s'.totalCurIdx = s.totalCurIdx ∧ s'.stack.length + 1 = s.stack.length := by
  intro tout' s'
  have hUVis : s.getVis u = true := h.stack_vis u (by rw [hstk]; exact List.mem_cons_self ..)
  have huNotRest : u ∉ rest := by
    have hnd := h.stack_nodup
    rw [hstk] at hnd
    exact (List.nodup_cons.mp hnd).1
  have hToutEq : ∀ x : Fin g.vertexCount,
      s'.getTout x = if x = u then s.clk else s.getTout x := by
    intro x
    dsimp only [getTout]
    by_cases hxu : x = u
    · subst x; simp [s', tout']
    · simp only [hxu, ↓reduceIte, s', tout']
      exact Array.getElem_set_ne _ _ (fun e => hxu (Fin.ext e.symm))
  have hChain' : StackChain s.parent r rest := by
    have hc := h.stack_chain
    rw [hstk] at hc
    cases rest with
    | nil => exact True.intro
    | cons y ys => exact hc.2
  have hstkLen : s'.stack.length + 1 = s.stack.length := by
    simp only [s', hstk, List.length_cons]
  refine ⟨?_, rfl, hstkLen⟩
  refine ⟨h.vis_r, h.unvis_cur, ?_, h.unvis_par, h.unvis_tin, ?_, ?_, ?_, hChain', h.cur_le, ?_,
    h.scanned_vis, h.parent_arc, h.vis_reach, h.root_path, h.clk_eq_count, h.clk_pos,
    h.clk_le, h.tin_lt_clk, ?_, ?_, ?_⟩
  · intro x hx hmem
    exact h.unvis_stk x hx (by rw [hstk]; exact List.mem_cons_of_mem _ hmem)
  · intro x hx
    have hxu : x ≠ u := fun e => by
      subst e
      change s.getVis x = false at hx
      rw [hUVis] at hx
      cases hx
    rw [hToutEq x, ite_eq_right hxu]
    exact h.unvis_tout x hx
  · intro x hx
    exact h.stack_vis x (by rw [hstk]; exact List.mem_cons_of_mem _ hx)
  · have hnd := h.stack_nodup
    rw [hstk] at hnd
    exact (List.nodup_cons.mp hnd).2
  · intro x hx hxN
    by_cases hxu : x = u
    · subst x; exact hdone
    · apply h.cur_done_popped x hx
      rw [hstk, List.mem_cons]
      rintro (rfl | hmem)
      · exact hxu rfl
      · exact hxN hmem
  · intro x hx hxN
    rw [hToutEq x]
    by_cases hxu : x = u
    · subst x
      simp only [↓reduceIte]
      exact ⟨h.tin_lt_clk u hx, Nat.le_refl _⟩
    · rw [ite_eq_right hxu]
      apply h.tout_popped x hx
      rw [hstk, List.mem_cons]
      rintro (rfl | hmem)
      · exact hxu rfl
      · exact hxN hmem
  · intro v w hv hw hvRest
    exact h.anc_active v w hv hw (by rw [hstk]; exact List.mem_cons_of_mem _ hvRest)
  · intro v w hv hw hvNotRest
    rw [hToutEq v]
    by_cases hvu : v = u
    · subst v
      simp only [↓reduceIte]
      have hwLt : s.getTin w < s.clk := h.tin_lt_clk w hw
      have hOld := h.anc_active u w hv hw (by rw [hstk]; exact List.mem_cons_self ..)
      constructor
      · intro hanc
        exact ⟨hOld.mp hanc, hwLt⟩
      · rintro ⟨hle, _⟩
        exact hOld.mpr hle
    · rw [ite_eq_right hvu]
      apply h.anc_finished v w hv hw
      rw [hstk, List.mem_cons]
      rintro (rfl | hmem)
      · exact hvu rfl
      · exact hvNotRest hmem

theorem Inv.step_push {g : Digraph} {r : Fin g.vertexCount} {s : RefState g}
    (h : Inv r s) {u : Fin g.vertexCount} {rest : List (Fin g.vertexCount)}
    (hstk : s.stack = u :: rest) (hj : s.getCur u < (g.outArcs u).length)
    (hvis : s.getVis ((g.outArcs u)[s.getCur u]'hj) = false) :
    let v := (g.outArcs u)[s.getCur u]'hj
    let vis' := s.vis.set v.val true (by rw [s.vis_size]; exact v.isLt)
    let cur' := s.curIdx.set u.val (s.getCur u + 1) (by rw [s.curIdx_size]; exact u.isLt)
    let tin' := s.tin.set v.val s.clk (by rw [s.tin_size]; exact v.isLt)
    let par' := s.parent.set v.val (some u) (by rw [s.parent_size]; exact v.isLt)
    let dep' := s.depth.set v.val (s.getDepth u + 1) (by rw [s.depth_size]; exact v.isLt)
    let s' : RefState g :=
      { s with
        stack := v :: u :: rest
        vis := vis'
        curIdx := cur'
        tin := tin'
        clk := s.clk + 1
        parent := par'
        depth := dep'
        vis_size := by simp [vis', s.vis_size]
        curIdx_size := by simp [cur', s.curIdx_size]
        tin_size := by simp [tin', s.tin_size]
        parent_size := by simp [par', s.parent_size]
        depth_size := by simp [dep', s.depth_size] }
    Inv r s' ∧ s'.totalCurIdx = s.totalCurIdx + 1 ∧ s'.stack.length = s.stack.length + 1 := by
  intro v vis' cur' tin' par' dep' s'
  have hUVis : s.getVis u = true := h.stack_vis u (by rw [hstk]; exact List.mem_cons_self ..)
  have huvNe : u ≠ v := fun he => by
    have hvs : s.getVis v = true := he ▸ hUVis
    rw [hvis] at hvs; cases hvs
  have hvNotStk : v ∉ s.stack := h.unvis_stk v hvis
  have hvNotURest : v ∉ u :: rest := by rwa [← hstk]
  have hArcUV : g.HasArc u v := List.getElem_mem hj
  have hClkLt : s.clk < g.vertexCount := h.clk_lt_of_unvis hvis
  have hVisEq : ∀ x : Fin g.vertexCount, s'.getVis x = (if x = v then true else s.getVis x) := by
    intro x
    dsimp only [getVis]
    by_cases hxv : x = v
    · subst x; simp [s', vis']
    · simp only [hxv, ↓reduceIte, s', vis']
      exact Array.getElem_set_ne _ _ (fun e => hxv (Fin.ext e.symm))
  have hCurEq : ∀ x : Fin g.vertexCount, s'.getCur x = (if x = u then s.getCur u + 1 else s.getCur x) := by
    intro x
    dsimp only [getCur]
    by_cases hxu : x = u
    · subst x; simp [s', cur', getCur]
    · simp only [hxu, ↓reduceIte, s', cur']
      exact Array.getElem_set_ne _ _ (fun e => hxu (Fin.ext e.symm))
  have hTinEq : ∀ x : Fin g.vertexCount, s'.getTin x = (if x = v then s.clk else s.getTin x) := by
    intro x
    dsimp only [getTin]
    by_cases hxv : x = v
    · subst x; simp [s', tin']
    · simp only [hxv, ↓reduceIte, s', tin']
      exact Array.getElem_set_ne _ _ (fun e => hxv (Fin.ext e.symm))
  have hParEq : ∀ x : Fin g.vertexCount, s'.getParent x = (if x = v then some u else s.getParent x) := by
    intro x
    dsimp only [getParent]
    by_cases hxv : x = v
    · subst x; simp [s', par']
    · simp only [hxv, ↓reduceIte, s', par']
      exact Array.getElem_set_ne _ _ (fun e => hxv (Fin.ext e.symm))
  have hDepEq : ∀ x : Fin g.vertexCount,
      s'.getDepth x = (if x = v then s.getDepth u + 1 else s.getDepth x) := by
    intro x
    dsimp only [getDepth]
    by_cases hxv : x = v
    · subst x; simp [s', dep', getDepth]
    · simp only [hxv, ↓reduceIte, s', dep']
      exact Array.getElem_set_ne _ _ (fun e => hxv (Fin.ext e.symm))
  have hOldEdge : ∀ a b : Fin g.vertexCount,
      TreeEdge par' a b → b ≠ v → TreeEdge s.parent a b := by
    intro a b hab hbv
    rw [s'.treeEdge_iff, hParEq b, ite_eq_right hbv] at hab
    exact (s.treeEdge_iff a b).mpr hab
  have hNoOutV : ∀ b : Fin g.vertexCount, ¬ TreeEdge par' v b := by
    intro b hvb
    rw [s'.treeEdge_iff, hParEq b] at hvb
    by_cases hbv : b = v
    · rw [ite_eq_left hbv] at hvb
      exact huvNe (Option.some.inj hvb)
    · rw [ite_eq_right hbv] at hvb
      rcases h.parent_arc b v hvb with ⟨_, hvOld, _⟩
      rw [hvis] at hvOld; cases hvOld
  have hLiftOld : ∀ a b : Fin g.vertexCount, s.getVis b = true →
      (AvoidPath (TreeEdge par') (fun _ => False) a b ↔
       AvoidPath (TreeEdge s.parent) (fun _ => False) a b) := by
    intro a b hb
    constructor
    · intro hp
      induction hp with
      | refl x _ => exact .refl x (fun f => f)
      | step x y z _ hxy hrest ih =>
        have hzNe : z ≠ v := fun e => by subst e; rw [hvis] at hb; cases hb
        have hyNe : y ≠ v := by
          intro hyEq
          subst y
          cases hrest with
          | refl _ _ => exact hzNe rfl
          | step _ w _ _ hvw _ => exact hNoOutV w hvw
        exact .step x y z (fun f => f) (hOldEdge x y hxy hyNe) (ih hb)
    · intro hp
      induction hp with
      | refl x _ => exact .refl x (fun f => f)
      | step x y z _ hxy hrest ih =>
        have hyOld : s.getVis y = true := by
          rcases h.parent_arc y x ((s.treeEdge_iff x y).mp hxy) with ⟨_, _, hyV, _⟩
          exact hyV
        have hyNe : y ≠ v := fun e => by subst e; rw [hvis] at hyOld; cases hyOld
        have hxy' : TreeEdge par' x y := by
          rw [s'.treeEdge_iff, hParEq y, ite_eq_right hyNe]
          exact (s.treeEdge_iff x y).mp hxy
        exact .step x y z (fun f => f) hxy' (ih hb)
  have hParVNone : s.parent[v.val]? = some none := by
    have hvSz : v.val < s.parent.size := by rw [s.parent_size]; exact v.isLt
    rw [Array.getElem?_eq_getElem hvSz]
    exact congrArg some (h.unvis_par v hvis)
  have hChain' : StackChain par' r (v :: u :: rest) :=
    stackChain_set_fresh s.parent_size hParVNone (fun x hx e => hvNotURest (e ▸ hx))
      (hstk ▸ h.stack_chain)
  have hClkCount' : s'.clk = ((List.finRange g.vertexCount).filter s'.getVis).length := by
    change s.clk + 1 = ((List.finRange g.vertexCount).filter
      (fun x => vis'[x.val]'(by rw [Array.size_set, s.vis_size]; exact x.isLt))).length
    rw [list_filter_set_true_length s.vis s.vis_size v hvis, h.clk_eq_count]
    rfl
  have hAncToV : ∀ x : Fin g.vertexCount, s.getVis x = true →
      (AvoidPath (TreeEdge par') (fun _ => False) x v ↔ x ∈ s.stack) := by
    intro x hx
    have hxNe : x ≠ v := fun e => by subst e; rw [hvis] at hx; cases hx
    constructor
    · intro hp
      rcases AvoidPath.eq_or_exists_last_arc hp with rfl | ⟨p, hpre, hpv⟩
      · exact False.elim (hxNe rfl)
      · rw [s'.treeEdge_iff, hParEq v, ite_eq_left rfl] at hpv
        have hpu : p = u := (Option.some.inj hpv).symm
        subst p
        have hpreOld := (hLiftOld x u hUVis).mp hpre
        exact avoidPath_of_stackChain h.stack_chain (by rw [hstk]; rfl) x hpreOld
    · intro hxStk
      have hxuOld := stackChain_avoidPath h.stack_chain (by rw [hstk]; rfl) x hxStk
      have hxuNew := (hLiftOld x u hUVis).mpr hxuOld
      have huvNew : TreeEdge par' u v := by rw [s'.treeEdge_iff, hParEq v, ite_eq_left rfl]
      exact AvoidPath.trans hxuNew (.step u v v (fun f => f) huvNew (.refl v (fun f => f)))
  refine ⟨?_, totalCurIdx_set_add_one s u, by simp [s', hstk]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hChain', ?_, ?_, ?_, ?_, ?_, ?_, hClkCount', ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hVisEq r]
    by_cases hrv : r = v
    · rw [ite_eq_left hrv]
    · rw [ite_eq_right hrv]; exact h.vis_r
  · intro x hx
    rw [hVisEq x] at hx
    by_cases hxv : x = v
    · rw [ite_eq_left hxv] at hx; cases hx
    · rw [ite_eq_right hxv] at hx
      rw [hCurEq x, ite_eq_right (fun hxu => by subst hxu; rw [hUVis] at hx; cases hx)]
      exact h.unvis_cur x hx
  · intro x hx hmem
    rw [hVisEq x] at hx
    by_cases hxv : x = v
    · rw [ite_eq_left hxv] at hx; cases hx
    · rw [ite_eq_right hxv] at hx
      simp only [s', List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hxv rfl
      · exact h.unvis_stk x hx (by rw [hstk, List.mem_cons]; exact hmem')
  · intro x hx
    rw [hVisEq x] at hx
    by_cases hxv : x = v
    · rw [ite_eq_left hxv] at hx; cases hx
    · rw [ite_eq_right hxv] at hx
      rw [hParEq x, ite_eq_right hxv]
      exact h.unvis_par x hx
  · intro x hx
    rw [hVisEq x] at hx
    by_cases hxv : x = v
    · rw [ite_eq_left hxv] at hx; cases hx
    · rw [ite_eq_right hxv] at hx
      rw [hTinEq x, ite_eq_right hxv]
      exact h.unvis_tin x hx
  · intro x hx
    rw [hVisEq x] at hx
    by_cases hxv : x = v
    · rw [ite_eq_left hxv] at hx; cases hx
    · rw [ite_eq_right hxv] at hx
      exact h.unvis_tout x hx
  · intro x hx
    rw [hVisEq x]
    simp only [s', List.mem_cons] at hx
    rcases hx with rfl | hx'
    · rw [ite_eq_left rfl]
    · by_cases hxv : x = v
      · rw [ite_eq_left hxv]
      · rw [ite_eq_right hxv]; exact h.stack_vis x (by rw [hstk, List.mem_cons]; exact hx')
  · exact List.nodup_cons.mpr ⟨hvNotURest, hstk ▸ h.stack_nodup⟩
  · intro x
    rw [hCurEq x]
    by_cases hxu : x = u
    · subst x; rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right hxu]; exact h.cur_le x
  · intro x hx hxN
    rw [hVisEq x] at hx
    simp only [s', List.mem_cons] at hxN
    have hxv : x ≠ v := fun e => hxN (Or.inl e)
    have hxu : x ≠ u := fun e => hxN (Or.inr (Or.inl e))
    rw [ite_eq_right hxv] at hx
    rw [hCurEq x, ite_eq_right hxu]
    apply h.cur_done_popped x hx
    rw [hstk, List.mem_cons]
    rintro (rfl | hmem)
    · exact hxu rfl
    · exact hxN (Or.inr (Or.inr hmem))
  · intro x k hk
    rw [hCurEq x] at hk
    by_cases hxu : x = u
    · subst x
      rw [ite_eq_left rfl] at hk
      by_cases hkj : k = s.getCur u
      · subst k
        refine ⟨hj, ?_⟩
        rw [hVisEq v, ite_eq_left rfl]
      · obtain ⟨hk', hv'⟩ := h.scanned_vis u k (by omega)
        refine ⟨hk', ?_⟩
        rw [hVisEq _]
        split
        · rfl
        · exact hv'
    · rw [ite_eq_right hxu] at hk
      obtain ⟨hk', hv'⟩ := h.scanned_vis x k hk
      refine ⟨hk', ?_⟩
      rw [hVisEq _]
      split
      · rfl
      · exact hv'
  · intro y x hp
    rw [hParEq y] at hp
    by_cases hyv : y = v
    · subst y
      rw [ite_eq_left rfl, Option.some.injEq] at hp
      subst x
      refine ⟨hArcUV, ?_, ?_, ?_⟩
      · rw [hVisEq u, ite_eq_right huvNe]; exact hUVis
      · rw [hVisEq v, ite_eq_left rfl]
      · rw [hDepEq v, ite_eq_left rfl, hDepEq u, ite_eq_right huvNe]
    · rw [ite_eq_right hyv] at hp
      rcases h.parent_arc y x hp with ⟨harc, hxVis, hyVis, hdep⟩
      have hxv : x ≠ v := fun e => by subst e; rw [hvis] at hxVis; cases hxVis
      refine ⟨harc, ?_, ?_, ?_⟩
      · rw [hVisEq x, ite_eq_right hxv]; exact hxVis
      · rw [hVisEq y, ite_eq_right hyv]; exact hyVis
      · rw [hDepEq y, ite_eq_right hyv, hDepEq x, ite_eq_right hxv]; exact hdep
  · intro x hx
    rw [hVisEq x] at hx
    by_cases hxv : x = v
    · subst x
      exact initiallyReachable_extend (h.vis_reach u hUVis) hArcUV
    · rw [ite_eq_right hxv] at hx
      exact h.vis_reach x hx
  · intro x hx
    rw [hVisEq x] at hx
    by_cases hxv : x = v
    · subst x
      have hrOld := h.root_path u hUVis
      have hrNew := (hLiftOld r u hUVis).mpr hrOld
      have huvNew : TreeEdge par' u v := by rw [s'.treeEdge_iff, hParEq v, ite_eq_left rfl]
      exact AvoidPath.trans hrNew (.step u v v (fun f => f) huvNew (.refl v (fun f => f)))
    · rw [ite_eq_right hxv] at hx
      exact (hLiftOld r x hx).mpr (h.root_path x hx)
  · change 0 < s.clk + 1; omega
  · exact hClkLt
  · intro x hx
    rw [hVisEq x] at hx
    rw [hTinEq x]
    by_cases hxv : x = v
    · subst x; rw [ite_eq_left rfl]; change s.clk < s.clk + 1; omega
    · rw [ite_eq_right hxv] at hx ⊢
      have := h.tin_lt_clk x hx
      change s.getTin x < s.clk + 1
      omega
  · intro x hx hxN
    rw [hVisEq x] at hx
    simp only [s', List.mem_cons] at hxN
    have hxv : x ≠ v := fun e => hxN (Or.inl e)
    rw [ite_eq_right hxv] at hx
    have hOld := h.tout_popped x hx (fun hm => hxN (Or.inr (List.mem_cons.mp (by rw [← hstk]; exact hm))))
    rw [hTinEq x, ite_eq_right hxv]
    exact ⟨hOld.1, Nat.le_succ_of_le hOld.2⟩
  · intro x y hx hy hxStk
    rw [hVisEq x] at hx; rw [hVisEq y] at hy
    rw [hTinEq x, hTinEq y]
    simp only [s', List.mem_cons] at hxStk
    by_cases hxv : x = v
    · subst x
      rw [ite_eq_left rfl]
      by_cases hyv : y = v
      · subst y; rw [ite_eq_left rfl]; exact ⟨fun _ => Nat.le_refl _, fun _ => .refl _ (fun f => f)⟩
      · rw [ite_eq_right hyv] at hy ⊢
        have hyLt := h.tin_lt_clk y hy
        constructor
        · intro hp
          cases hp with
          | refl _ _ => exact False.elim (hyv rfl)
          | step _ w _ _ hvw _ => exact False.elim (hNoOutV w hvw)
        · intro hle; omega
    · rw [ite_eq_right hxv] at hx ⊢
      have hxOldStk : x ∈ s.stack := by
        rcases hxStk with rfl | hmem
        · exact False.elim (hxv rfl)
        · rw [hstk, List.mem_cons]; exact hmem
      by_cases hyv : y = v
      · subst y
        rw [ite_eq_left rfl]
        have hxLt := h.tin_lt_clk x hx
        rw [hAncToV x hx]
        exact ⟨fun _ => Nat.le_of_lt hxLt, fun _ => hxOldStk⟩
      · rw [ite_eq_right hyv] at hy ⊢
        rw [hLiftOld x y hy]
        exact h.anc_active x y hx hy hxOldStk
  · intro x y hx hy hxN
    rw [hVisEq x] at hx; rw [hVisEq y] at hy
    rw [hTinEq x, hTinEq y]
    simp only [s', List.mem_cons] at hxN
    have hxv : x ≠ v := fun e => hxN (Or.inl e)
    rw [ite_eq_right hxv] at hx ⊢
    have hxNotOldStk : x ∉ s.stack := fun hm => hxN (Or.inr (List.mem_cons.mp (by rw [← hstk]; exact hm)))
    by_cases hyv : y = v
    · subst y
      rw [ite_eq_left rfl]
      have hOldTout := h.tout_popped x hx hxNotOldStk
      rw [hAncToV x hx]
      constructor
      · intro hm; exact False.elim (hxNotOldStk hm)
      · rintro ⟨_, hlt⟩; change s.clk < s.getTout x at hlt; omega
    · rw [ite_eq_right hyv] at hy ⊢
      rw [hLiftOld x y hy]
      exact h.anc_finished x y hx hy hxNotOldStk

theorem Inv.complete_closed {g : Digraph} {r : Fin g.vertexCount} {s : RefState g}
    (h : Inv r s) (hempty : s.stack = []) {a b : Fin g.vertexCount}
    (ha : s.getVis a = true) (harc : g.HasArc a b) : s.getVis b = true := by
  have haNot : a ∉ s.stack := by rw [hempty]; exact List.not_mem_nil
  have hcur : s.getCur a = (g.outArcs a).length := h.cur_done_popped a ha haNot
  obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp harc
  have hj' : j < s.getCur a := by rw [hcur]; exact hj
  obtain ⟨hj'', hvis⟩ := h.scanned_vis a j hj'
  simpa [hbj] using hvis

theorem Inv.complete_vis_iff {g : Digraph} {r : Fin g.vertexCount} {s : RefState g}
    (h : Inv r s) (hempty : s.stack = []) (v : Fin g.vertexCount) :
    s.getVis v = true ↔ g.InitiallyReachable r v := by
  constructor
  · exact h.vis_reach v
  · intro hreach
    change AvoidPath g.HasArc (fun _ => False) r v at hreach
    have hWalk : ∀ {x y : Fin g.vertexCount}, AvoidPath g.HasArc (fun _ => False) x y →
        s.getVis x = true → s.getVis y = true := by
      intro x y hp hx
      induction hp with
      | refl _ _ => exact hx
      | step a b _ _ harc _ ih => exact ih (h.complete_closed hempty hx harc)
    exact hWalk hreach h.vis_r

def Inv.toRootedSearchTree {g : Digraph} {r : Fin g.vertexCount} {s : RefState g}
    (h : Inv r s) (hempty : s.stack = []) : RootedSearchTree g r where
  edge := TreeEdge s.parent
  depth := fun v => s.getDepth v
  original := fun u v he => (h.parent_arc v u ((s.treeEdge_iff u v).mp he)).1
  reachableTail := fun u v he => h.vis_reach u (h.parent_arc v u ((s.treeEdge_iff u v).mp he)).2.1
  depthStep := fun u v he => by
    have hdep := (h.parent_arc v u ((s.treeEdge_iff u v).mp he)).2.2.2
    omega
  rootPath := fun u hu => h.root_path u ((h.complete_vis_iff hempty u).mpr hu)

theorem Inv.ancestor_iff_intervals {g : Digraph} {r : Fin g.vertexCount} {s : RefState g}
    (h : Inv r s) (hempty : s.stack = []) {u v : Fin g.vertexCount}
    (hu : g.InitiallyReachable r u) (hv : g.InitiallyReachable r v) :
    (h.toRootedSearchTree hempty).Ancestor v u ↔
      s.getTin v ≤ s.getTin u ∧ s.getTin u < s.getTout v := by
  have hvisU : s.getVis u = true := (h.complete_vis_iff hempty u).mpr hu
  have hvisV : s.getVis v = true := (h.complete_vis_iff hempty v).mpr hv
  have hvNot : v ∉ s.stack := by rw [hempty]; exact List.not_mem_nil
  exact h.anc_finished v u hvisV hvisU hvNot

end RefState

end RefDFS

/-! ### 3. Word-RAM Helpers & Phase 1: `dfsInitPhase` -/

section WordRamHelpers

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L16" => layout16 bits inputCap workCap hi hw

theorem rawDagInput_outOff_eq {input : Input L16} {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) {u : Nat} (hu : u ≤ g.vertexCount)
    (hlt : outPrefix g u < 2 ^ bits) :
    input.words[3 + u]? = some ⟨outPrefix g u, hlt⟩ := by
  have h := raw.out_off u hu
  cases hcell : input.words[3 + u]? with
  | none => simp [hcell] at h
  | some w =>
    rw [hcell, Option.map_some] at h
    exact congrArg some (Fin.ext (Option.some.inj h))

theorem rawDagInput_outTarget_eq {input : Input L16} {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (u : Fin g.vertexCount) (j : Nat)
    (hj : j < (g.outArcs u).length) (hnLt : g.vertexCount < 2 ^ bits) :
    input.words[4 + g.vertexCount + outPrefix g u.val + j]? =
      some ⟨((g.outArcs u)[j]'hj).val, Nat.lt_trans ((g.outArcs u)[j]'hj).isLt hnLt⟩ := by
  have h := raw.out_targets u j hj
  cases hcell : input.words[4 + g.vertexCount + outPrefix g u.val + j]? with
  | none => simp [hcell] at h
  | some w =>
    rw [hcell, Option.map_some] at h
    exact congrArg some (Fin.ext (Option.some.inj h))

theorem word_val_eq_of_map {data : Array (Word bits)} {idx val : Nat}
    (h : (data[idx]?).map Fin.val = some val) (hlt : val < 2 ^ bits) :
    data[idx]? = some ⟨val, hlt⟩ := by
  cases hcell : data[idx]? with
  | none => simp [hcell] at h
  | some w =>
    rw [hcell, Option.map_some] at h
    exact congrArg some (Fin.ext (Option.some.inj h))

theorem DfsLoopRegs_eq_of_regs {s t : State L16} (h : t.regs = s.regs) (r : Fin 16) :
    reg t r = reg s r :=
  reg_eq_of_regs_eq h r

end WordRamHelpers

section DfsInit

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L16" => layout16 bits inputCap workCap hi hw

def dfsInitCode (h5 : 5 ≤ 2 ^ bits) : Program L16 :=
  #[.imm rZero ⟨0, by omega⟩,
    .imm rOne ⟨1, by omega⟩,
    .loadInput rN rZero,
    .loadInput rM rOne,
    .imm r5 ⟨2, by omega⟩,
    .loadInput rRoot r5,
    .add r10 rN rN,
    .add r7 r10 rN,
    .add r8 r7 rN,
    .imm r9 ⟨3, by omega⟩,
    .add r11 r9 rOne,
    .add r11 r11 rN,
    .imm r5 ⟨0, by omega⟩,
    .branchLt r5 r7 14 17,
    .storeData r5 rZero,
    .add r5 r5 rOne,
    .goto 13,
    .storeData rRoot rOne,
    .storeData r7 rRoot,
    .add r12 r9 rRoot,
    .loadInput r12 r12,
    .add r13 r8 rRoot,
    .storeData r13 r12,
    .imm r5 ⟨1, by omega⟩,
    .imm r6 ⟨1, by omega⟩,
    .halt]

def dfsInitPhase (h5 : 5 ≤ 2 ^ bits) : Phase L16 :=
  Phase.ofLast (dfsInitCode h5) 25 rfl rfl rfl

private theorem dfsInitPhase_size (h5 : 5 ≤ 2 ^ bits) :
    (dfsInitPhase (hi := hi) (hw := hw) h5).code.size = 26 := rfl

structure DfsLoopConsts (n m root : Nat) (s : State L16) : Prop where
  consts : ConstRegs n m root s
  stkBase_val : (reg s r7).val = 3 * n
  curBase_val : (reg s r8).val = 4 * n
  three_val : (reg s r9).val = 3
  toutBase_val : (reg s r10).val = 2 * n
  targetsBase_val : (reg s r11).val = 4 + n

private structure DfsZeroInv (n m root : Nat) (origData : Array (Word bits))
    (i : Nat) (s : State L16) : Prop where
  pc : s.pc = 13
  baseConsts : DfsLoopConsts n m root s
  idx : (reg s r5).val = i
  zeroes : ∀ j < i, (s.data[j]?).map Fin.val = some 0
  frame : ∀ j, i ≤ j → s.data[j]? = origData[j]?

private theorem dfsInitSetup_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : 5 * g.vertexCount + 1 ≤ workCap)
    (h5 : 5 ≤ 2 ^ bits) (s₀ : State L16) :
    let n := g.vertexCount
    let m := g.arcCount
    ∃ t : State L16,
      Steps (dfsInitPhase h5).code input 13 (Phase.initial s₀) t ∧
      DfsZeroInv n m r.val s₀.data 0 t := by
  intro n m
  let code : Program L16 := (dfsInitPhase h5).code
  have hSz : code.size = 26 := dfsInitPhase_size h5
  have hCap := raw.cap_ge
  unfold rawDagInputCap at hCap
  have hnLt : n < 2 ^ bits := by omega
  have hmLt : m < 2 ^ bits := by omega
  have hrLt : r.val < 2 ^ bits := Nat.lt_trans r.isLt hnLt
  have h5nLt : 5 * n + 1 ≤ workCap := workRoom
  have h5nBits : 5 * n + 1 ≤ 2 ^ bits := Nat.le_trans h5nLt hw
  have hnPos : 1 ≤ n := Fin.pos r
  have h4nBits : 4 + n < 2 ^ bits := by omega
  have hw0 : input.words[0]? = some ⟨n, hnLt⟩ := word_val_eq_of_map raw.hdr_n hnLt
  have hw1 : input.words[1]? = some ⟨m, hmLt⟩ := word_val_eq_of_map raw.hdr_m hmLt
  have hw2 : input.words[2]? = some ⟨r.val, hrLt⟩ := word_val_eq_of_map raw.hdr_r hrLt
  let s0 := Phase.initial s₀
  obtain ⟨t1, h1s, h1pc, h1v, h1o, h1d⟩ := step_imm16 (input := input)
    (s := s0) (code := code) rfl (by rw [hSz]; change 0 + 1 < 26; decide)
  obtain ⟨t2, h2s, h2pc, h2v, h2o, h2d⟩ := step_imm16 (input := input)
    (s := t1) (code := code) (by rw [h1pc]; rfl) (by rw [hSz, h1pc]; change 1 + 1 < 26; decide)
  have h2_0 : (reg t2 rZero).val = 0 := by rw [h2o _ (by decide), h1v]
  have h2_1 : (reg t2 rOne).val = 1 := by rw [h2v]
  obtain ⟨t3, h3s, h3pc, h3v, h3o, h3d⟩ := step_loadInput16 (input := input)
    (s := t2) (code := code) (by rw [h2pc, h1pc]; rfl)
    (by rw [hSz, h2pc, h1pc]; change 2 + 1 < 26; decide) (by rw [h2_0]; exact hw0)
  have h3_1 : (reg t3 rOne).val = 1 := by rw [h3o _ (by decide), h2_1]
  obtain ⟨t4, h4s, h4pc, h4v, h4o, h4d⟩ := step_loadInput16 (input := input)
    (s := t3) (code := code) (by rw [h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h3pc, h2pc, h1pc]; change 3 + 1 < 26; decide) (by rw [h3_1]; exact hw1)
  obtain ⟨t5, h5s, h5pc, h5v, h5o, h5d⟩ := step_imm16 (input := input)
    (s := t4) (code := code) (by rw [h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h4pc, h3pc, h2pc, h1pc]; change 4 + 1 < 26; decide)
  obtain ⟨t6, h6s, h6pc, h6v, h6o, h6d⟩ := step_loadInput16 (input := input)
    (s := t5) (code := code) (by rw [h5pc, h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h5pc, h4pc, h3pc, h2pc, h1pc]; change 5 + 1 < 26; decide)
    (by rw [h5v]; exact hw2)
  have h6_n : (reg t6 rN).val = n := by
    rw [h6o _ (by decide), h5o _ (by decide), h4o _ (by decide), h3v]
  obtain ⟨t7, h7s, h7pc, h7v, h7o, h7d⟩ := step_add16 (input := input)
    (s := t6) (code := code) (by rw [h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; change 6 + 1 < 26; decide)
  have h7_10 : (reg t7 r10).val = 2 * n := by
    rw [h7v, add_no_wrap _ _ (by rw [h6_n]; omega), h6_n]; omega
  have h7_n : (reg t7 rN).val = n := by rw [h7o _ (by decide), h6_n]
  obtain ⟨t8, h8s, h8pc, h8v, h8o, h8d⟩ := step_add16 (input := input)
    (s := t7) (code := code) (by rw [h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; change 7 + 1 < 26; decide)
  have h8_7 : (reg t8 r7).val = 3 * n := by
    rw [h8v, add_no_wrap _ _ (by rw [h7_10, h7_n]; omega), h7_10, h7_n]; omega
  have h8_n : (reg t8 rN).val = n := by rw [h8o _ (by decide), h7_n]
  obtain ⟨t9, h9s, h9pc, h9v, h9o, h9d⟩ := step_add16 (input := input)
    (s := t8) (code := code) (by rw [h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; change 8 + 1 < 26; decide)
  have h9_8 : (reg t9 r8).val = 4 * n := by
    rw [h9v, add_no_wrap _ _ (by rw [h8_7, h8_n]; omega), h8_7, h8_n]; omega
  obtain ⟨t10, h10s, h10pc, h10v, h10o, h10d⟩ := step_imm16 (input := input)
    (s := t9) (code := code) (by rw [h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; change 9 + 1 < 26; decide)
  have h10_9 : (reg t10 r9).val = 3 := by rw [h10v]
  have h10_1 : (reg t10 rOne).val = 1 := by
    rw [h10o _ (by decide), h9o _ (by decide), h8o _ (by decide), h7o _ (by decide),
      h6o _ (by decide), h5o _ (by decide), h4o _ (by decide), h3_1]
  obtain ⟨t11, h11s, h11pc, h11v, h11o, h11d⟩ := step_add16 (input := input)
    (s := t10) (code := code) (by rw [h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; change 10 + 1 < 26; decide)
  have h11_11 : (reg t11 r11).val = 4 := by
    rw [h11v, add_no_wrap _ _ (by rw [h10_9, h10_1]; omega), h10_9, h10_1]
  have h11_n : (reg t11 rN).val = n := by
    rw [h11o _ (by decide), h10o _ (by decide), h9o _ (by decide), h8_n]
  obtain ⟨t12, h12s, h12pc, h12v, h12o, h12d⟩ := step_add16 (input := input)
    (s := t11) (code := code)
    (by rw [h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; change 11 + 1 < 26; decide)
  have h12_11 : (reg t12 r11).val = 4 + n := by
    rw [h12v, add_no_wrap _ _ (by rw [h11_11, h11_n]; exact h4nBits), h11_11, h11_n]
  obtain ⟨t13, h13s, h13pc, h13v, h13o, h13d⟩ := step_imm16 (input := input)
    (s := t12) (code := code)
    (by rw [h12pc, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl)
    (by rw [hSz, h12pc, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; change 12 + 1 < 26; decide)
  have hSteps : Steps code input 13 s0 t13 :=
    Steps.cons h1s (Steps.cons h2s (Steps.cons h3s (Steps.cons h4s
      (Steps.cons h5s (Steps.cons h6s (Steps.cons h7s (Steps.cons h8s
      (Steps.cons h9s (Steps.cons h10s (Steps.cons h11s (Steps.cons h12s
      (Steps.cons h13s (Steps.zero t13)))))))))))))
  have hKeep (regIdx : Fin 16) (hn5 : regIdx ≠ r5) (hn11 : regIdx ≠ r11)
      (hn9 : regIdx ≠ r9) (hn8 : regIdx ≠ r8) (hn7 : regIdx ≠ r7) (hn10 : regIdx ≠ r10) :
      reg t13 regIdx = reg t6 regIdx := by
    rw [h13o _ hn5, h12o _ hn11, h11o _ hn11, h10o _ hn9, h9o _ hn8, h8o _ hn7, h7o _ hn10]
  have hC13 : ConstRegs n m r.val t13 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hKeep rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h6o _ (by decide), h5o _ (by decide), h4o _ (by decide), h3o _ (by decide), h2_0]
    · rw [hKeep rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h6o _ (by decide), h5o _ (by decide), h4o _ (by decide), h3_1]
    · rw [hKeep rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6_n]
    · rw [hKeep rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h6o _ (by decide), h5o _ (by decide), h4v]
    · rw [hKeep rRoot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6v]
  have hLC : DfsLoopConsts n m r.val t13 := by
    refine ⟨hC13, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h13o _ (by decide), h12o _ (by decide), h11o _ (by decide), h10o _ (by decide),
        h9o _ (by decide), h8_7]
    · rw [h13o _ (by decide), h12o _ (by decide), h11o _ (by decide), h10o _ (by decide), h9_8]
    · rw [h13o _ (by decide), h12o _ (by decide), h11o _ (by decide), h10_9]
    · rw [h13o _ (by decide), h12o _ (by decide), h11o _ (by decide), h10o _ (by decide),
        h9o _ (by decide), h8o _ (by decide), h7_10]
    · rw [h13o _ (by decide), h12_11]
  have hData : t13.data = s₀.data :=
    h13d.trans (h12d.trans (h11d.trans (h10d.trans (h9d.trans (h8d.trans
      (h7d.trans (h6d.trans (h5d.trans (h4d.trans (h3d.trans (h2d.trans h1d)))))))))))
  refine ⟨t13, hSteps, ?_, hLC, by rw [h13v], fun _ hj => False.elim (Nat.not_lt_zero _ hj),
    fun j _ => by rw [hData]⟩
  rw [h13pc, h12pc, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl

theorem run_dfsInitPhase (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : 5 * g.vertexCount + 1 ≤ workCap)
    (s₀ : State L16) :
    let n := g.vertexCount
    let m := g.arcCount
    let h5 : 5 ≤ 2 ^ bits := by
      have := Fin.pos r
      have := raw.cap_ge
      unfold rawDagInputCap at this
      omega
    ∃ t : State L16,
      run (dfsInitPhase h5).code input (12 * n + 23) (Phase.initial s₀) = some ⟨t, 12 * n + 23⟩ ∧
      DfsLoopConsts n m r.val t ∧
      (reg t r5).val = 1 ∧
      (reg t r6).val = 1 ∧
      (∀ v : Fin n, (t.data[visBase n + v.val]?).map Fin.val = some (if v = r then 1 else 0)) ∧
      (∀ v : Fin n, (t.data[tinBase n + v.val]?).map Fin.val = some 0) ∧
      (∀ v : Fin n, (t.data[toutBase n + v.val]?).map Fin.val = some 0) ∧
      (t.data[stkBase n]?).map Fin.val = some r.val ∧
      (t.data[curBase n + r.val]?).map Fin.val = some (outPrefix g r.val) ∧
      (∀ j, 5 * n ≤ j → t.data[j]? = s₀.data[j]?) := by
  intro n m h5
  let code : Program L16 := (dfsInitPhase h5).code
  have hSz : code.size = 26 := dfsInitPhase_size h5
  have hCap := raw.cap_ge
  unfold rawDagInputCap at hCap
  have hnPos : 1 ≤ n := Fin.pos r
  have h5nLt : 5 * n + 1 ≤ workCap := workRoom
  have h5nBits : 5 * n + 1 ≤ 2 ^ bits := Nat.le_trans h5nLt hw
  obtain ⟨t13, hSetup, hZero0⟩ := dfsInitSetup_steps input raw workRoom h5 s₀
  have hBody : ∀ i, i < 3 * n →
      BlockSpec code input 4 (DfsZeroInv n m r.val s₀.data i)
        (DfsZeroInv n m r.val s₀.data (i + 1)) := by
    intro i hiLt u hu
    have hCmp : ltb (reg u r5) (reg u r7) = true :=
      branchLt_true (by rw [hu.idx, hu.baseConsts.stkBase_val]; exact hiLt)
    have hf13 : code[u.pc]? = some (.branchLt r5 r7 14 17) := by rw [hu.pc]; rfl
    let u1 : State L16 := { u with pc := 14 }
    have hs13 : step code input u = some (.next u1) := by
      simpa only [u1, hCmp, ite_true] using
        step_branchLt_at (input := input) hf13 (by rw [hSz, hCmp]; decide)
    have hBound : (reg u1 r5).val < u1.data.size := by
      change (reg u r5).val < u.data.size
      rw [u.data_size, hu.idx]; change i < workCap; omega
    obtain ⟨u2, hs14, h2pc, h2regs, h2data⟩ := step_storeData16 (input := input)
      (s := u1) (code := code) rfl (by rw [hSz]; change 14 + 1 < 26; decide) hBound
    have h2_r5 : (reg u2 r5).val = i := by rw [reg_eq_of_regs_eq h2regs r5]; exact hu.idx
    have h2_1 : (reg u2 rOne).val = 1 := by
      rw [reg_eq_of_regs_eq h2regs rOne]; exact hu.baseConsts.consts.one
    obtain ⟨u3, hs15, h3pc, h3v, h3o, h3d⟩ := step_add16 (input := input)
      (s := u2) (code := code) (by rw [h2pc]; rfl)
      (by rw [hSz, h2pc]; change 15 + 1 < 26; decide)
    let u4 : State L16 := { u3 with pc := 13 }
    have hs16 : step code input u3 = some (.next u4) :=
      step_goto_at (by rw [h3pc, h2pc]; rfl) (by rw [hSz]; decide)
    have hKeep (regIdx : Fin 16) (hn5 : regIdx ≠ r5) : reg u4 regIdx = reg u regIdx := by
      change reg u3 regIdx = reg u regIdx
      rw [h3o _ hn5, reg_eq_of_regs_eq h2regs regIdx]; rfl
    have hLC4 : DfsLoopConsts n m r.val u4 :=
      ⟨⟨(congrArg Fin.val (hKeep rZero (by decide))).trans hu.baseConsts.consts.zero,
        (congrArg Fin.val (hKeep rOne (by decide))).trans hu.baseConsts.consts.one,
        (congrArg Fin.val (hKeep rN (by decide))).trans hu.baseConsts.consts.nVal,
        (congrArg Fin.val (hKeep rM (by decide))).trans hu.baseConsts.consts.mVal,
        (congrArg Fin.val (hKeep rRoot (by decide))).trans hu.baseConsts.consts.rootVal⟩,
       (congrArg Fin.val (hKeep r7 (by decide))).trans hu.baseConsts.stkBase_val,
       (congrArg Fin.val (hKeep r8 (by decide))).trans hu.baseConsts.curBase_val,
       (congrArg Fin.val (hKeep r9 (by decide))).trans hu.baseConsts.three_val,
       (congrArg Fin.val (hKeep r10 (by decide))).trans hu.baseConsts.toutBase_val,
       (congrArg Fin.val (hKeep r11 (by decide))).trans hu.baseConsts.targetsBase_val⟩
    have hData4 : u4.data = u.data.set i (reg u rZero)
        (by rw [u.data_size]; change i < workCap; omega) := by
      change u3.data = _; rw [h3d]
      have hu1idx : (reg u1 r5).val = i := hu.idx
      have hu1data : u1.data = u.data := rfl
      have hu1zero : reg u1 rZero = reg u rZero := rfl
      simpa only [hu1idx, hu1data, hu1zero] using h2data
    refine ⟨u4, Steps.cons hs13 (Steps.cons hs14 (Steps.cons hs15 (Steps.cons hs16 (Steps.zero u4)))),
      rfl, hLC4, ?_, ?_, ?_⟩
    · change (reg u3 r5).val = i + 1
      rw [h3v, add_no_wrap _ _ (by rw [h2_r5, h2_1]; omega), h2_r5, h2_1]
    · intro j hj
      rw [hData4]
      by_cases hji : j = i
      · subst j; rw [Array.getElem?_set_self, Option.map_some, hu.baseConsts.consts.zero]
      · rw [Array.getElem?_set_ne _ (Ne.symm hji)]; exact hu.zeroes j (by omega)
    · intro j hj
      rw [hData4, Array.getElem?_set_ne _ (by omega)]
      exact hu.frame j (by omega)
  have hIter := loop_steps (3 * n) (fun _ => 4) (DfsZeroInv n m r.val s₀.data) hBody t13 hZero0
  have hCostAll : ∀ k : Nat, iterationCost (fun _ => 4) k = 4 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [iterationCost, ih]; omega
  rw [hCostAll (3 * n), show 4 * (3 * n) = 12 * n by omega] at hIter
  obtain ⟨uEnd, hLoopSteps, huEnd⟩ := hIter
  have hCmpEnd : ltb (reg uEnd r5) (reg uEnd r7) = false :=
    branchLt_false (by rw [huEnd.idx, huEnd.baseConsts.stkBase_val]; exact Nat.le_refl _)
  let s17 : State L16 := { uEnd with pc := 17 }
  have hs13End : step code input uEnd = some (.next s17) := by
    have hf : code[uEnd.pc]? = some (.branchLt r5 r7 14 17) := by rw [huEnd.pc]; rfl
    simpa only [s17, hCmpEnd, Bool.false_eq_true, ite_false] using
      step_branchLt_at (input := input) hf (by rw [hSz, hCmpEnd]; decide)
  have hs17_r : (reg s17 rRoot).val < s17.data.size := by
    change (reg uEnd rRoot).val < uEnd.data.size
    rw [uEnd.data_size, huEnd.baseConsts.consts.rootVal]
    change r.val < workCap
    exact Nat.lt_of_lt_of_le r.isLt (by omega)
  obtain ⟨s18, hs17, h18pc, h18regs, h18data⟩ := step_storeData16 (input := input)
    (s := s17) (code := code) rfl (by rw [hSz]; change 17 + 1 < 26; decide) hs17_r
  have hs18_7 : (reg s18 r7).val < s18.data.size := by
    rw [s18.data_size, reg_eq_of_regs_eq h18regs r7]
    change (reg uEnd r7).val < workCap
    rw [huEnd.baseConsts.stkBase_val]; omega
  obtain ⟨s19, hs18, h19pc, h19regs, h19data⟩ := step_storeData16 (input := input)
    (s := s18) (code := code) (by rw [h18pc]; rfl)
    (by rw [hSz, h18pc]; change 18 + 1 < 26; decide) hs18_7
  have hKeep19 (regIdx : Fin 16) : reg s19 regIdx = reg uEnd regIdx := by
    rw [reg_eq_of_regs_eq h19regs regIdx, reg_eq_of_regs_eq h18regs regIdx]; rfl
  obtain ⟨s20, hs19, h20pc, h20v, h20o, h20d⟩ := step_add16 (input := input)
    (s := s19) (code := code) (by rw [h19pc, h18pc]; rfl)
    (by rw [hSz, h19pc, h18pc]; change 19 + 1 < 26; decide)
  have h20_12 : (reg s20 r12).val = 3 + r.val := by
    have hFit : (reg s19 r9).val + (reg s19 rRoot).val < 2 ^ bits := by
      rw [hKeep19 r9, hKeep19 rRoot, huEnd.baseConsts.three_val, huEnd.baseConsts.consts.rootVal]
      have := r.isLt; omega
    rw [h20v, add_no_wrap _ _ hFit, hKeep19 r9, hKeep19 rRoot,
      huEnd.baseConsts.three_val, huEnd.baseConsts.consts.rootVal]
  have hOutR : outPrefix g r.val < 2 ^ bits := by
    have := outPrefix_mono g (Nat.le_of_lt r.isLt)
    rw [outPrefix_vertexCount] at this
    omega
  obtain ⟨s21, hs20, h21pc, h21v, h21o, h21d⟩ := step_loadInput16 (input := input)
    (s := s20) (code := code) (by rw [h20pc, h19pc, h18pc]; rfl)
    (by rw [hSz, h20pc, h19pc, h18pc]; change 20 + 1 < 26; decide)
    (by rw [h20_12]; exact rawDagInput_outOff_eq raw (Nat.le_of_lt r.isLt) hOutR)
  obtain ⟨s22, hs21, h22pc, h22v, h22o, h22d⟩ := step_add16 (input := input)
    (s := s21) (code := code) (by rw [h21pc, h20pc, h19pc, h18pc]; rfl)
    (by rw [hSz, h21pc, h20pc, h19pc, h18pc]; change 21 + 1 < 26; decide)
  have h22_13 : (reg s22 r13).val = 4 * n + r.val := by
    have h8eq : reg s21 r8 = reg uEnd r8 := by
      rw [h21o _ (by decide), h20o _ (by decide), hKeep19 r8]
    have hReq : reg s21 rRoot = reg uEnd rRoot := by
      rw [h21o _ (by decide), h20o _ (by decide), hKeep19 rRoot]
    have hFit : (reg s21 r8).val + (reg s21 rRoot).val < 2 ^ bits := by
      rw [h8eq, hReq, huEnd.baseConsts.curBase_val, huEnd.baseConsts.consts.rootVal]
      have := r.isLt; omega
    rw [h22v, add_no_wrap _ _ hFit, h8eq, hReq,
      huEnd.baseConsts.curBase_val, huEnd.baseConsts.consts.rootVal]
  have hs22_13 : (reg s22 r13).val < s22.data.size := by
    rw [s22.data_size, h22_13]; change 4 * n + r.val < workCap; have := r.isLt; omega
  obtain ⟨s23, hs22, h23pc, h23regs, h23data⟩ := step_storeData16 (input := input)
    (s := s22) (code := code) (by rw [h22pc, h21pc, h20pc, h19pc, h18pc]; rfl)
    (by rw [hSz, h22pc, h21pc, h20pc, h19pc, h18pc]; change 22 + 1 < 26; decide) hs22_13
  obtain ⟨s24, hs23, h24pc, h24v, h24o, h24d⟩ := step_imm16 (input := input)
    (s := s23) (code := code) (by rw [h23pc, h22pc, h21pc, h20pc, h19pc, h18pc]; rfl)
    (by rw [hSz, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc]; change 23 + 1 < 26; decide)
  obtain ⟨t, hs24, htpc, htv, hto, htd⟩ := step_imm16 (input := input)
    (s := s24) (code := code) (by rw [h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc]; rfl)
    (by rw [hSz, h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc]; change 24 + 1 < 26; decide)
  have hHalt : step code input t = some (.halted t) :=
    step_halt_at (by rw [htpc, h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc]; rfl)
  have hTail : Steps code input 9 uEnd t :=
    Steps.cons hs13End (Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19
      (Steps.cons hs20 (Steps.cons hs21 (Steps.cons hs22 (Steps.cons hs23
      (Steps.cons hs24 (Steps.zero t)))))))))
  have hExec := ((hSetup.append hLoopSteps).append hTail).halts hHalt
  rw [show 13 + 12 * n + 9 + 1 = 12 * n + 23 by omega] at hExec
  have hKeepT (regIdx : Fin 16) (hn5 : regIdx ≠ r5) (hn6 : regIdx ≠ r6)
      (hn12 : regIdx ≠ r12) (hn13 : regIdx ≠ r13) :
      reg t regIdx = reg uEnd regIdx := by
    rw [hto _ hn6, h24o _ hn5, reg_eq_of_regs_eq h23regs regIdx, h22o _ hn13,
      h21o _ hn12, h20o _ hn12, hKeep19 regIdx]
  have hLCT : DfsLoopConsts n m r.val t :=
    ⟨⟨(congrArg Fin.val (hKeepT rZero (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.consts.zero,
      (congrArg Fin.val (hKeepT rOne (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.consts.one,
      (congrArg Fin.val (hKeepT rN (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.consts.nVal,
      (congrArg Fin.val (hKeepT rM (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.consts.mVal,
      (congrArg Fin.val (hKeepT rRoot (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.consts.rootVal⟩,
     (congrArg Fin.val (hKeepT r7 (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.stkBase_val,
     (congrArg Fin.val (hKeepT r8 (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.curBase_val,
     (congrArg Fin.val (hKeepT r9 (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.three_val,
     (congrArg Fin.val (hKeepT r10 (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.toutBase_val,
     (congrArg Fin.val (hKeepT r11 (by decide) (by decide) (by decide) (by decide))).trans huEnd.baseConsts.targetsBase_val⟩
  have hDataBase : s19.data = (uEnd.data.set r.val (reg uEnd rOne)
      (by rw [uEnd.data_size]; change r.val < workCap; exact Nat.lt_of_lt_of_le r.isLt (by omega))).set (3 * n) (reg uEnd rRoot)
      (by simp [uEnd.data_size]; change 3 * n < workCap; omega) := by
    rw [h19data]
    have hrEq : (reg s17 rRoot).val = r.val := huEnd.baseConsts.consts.rootVal
    have h18_7 : (reg s18 r7).val = 3 * n := by
      rw [reg_eq_of_regs_eq h18regs r7]; exact huEnd.baseConsts.stkBase_val
    have hr17_1 : reg s17 rOne = reg uEnd rOne := rfl
    have hr18_rt : reg s18 rRoot = reg uEnd rRoot := reg_eq_of_regs_eq h18regs rRoot
    simp only [h18data, hrEq, h18_7, hr17_1, hr18_rt]; rfl
  have hDataT : t.data = s19.data.set (4 * n + r.val) (reg s21 r12)
      (by rw [s19.data_size]; change 4 * n + r.val < workCap; have := r.isLt; omega) := by
    rw [htd, h24d, h23data]
    have h22d' : s22.data = s19.data := h22d.trans (h21d.trans h20d)
    have h22_12 : reg s22 r12 = reg s21 r12 := h22o _ (by decide)
    simp only [h22d', h22_12, h22_13]
  refine ⟨t, hExec, hLCT, by rw [hto _ (by decide), h24v], by rw [htv], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [visBase_eq, Nat.zero_add]
    rw [hDataT, Array.getElem?_set_ne _ (by have := v.isLt; omega),
      hDataBase, Array.getElem?_set_ne _ (by have := v.isLt; omega)]
    by_cases hvr : v = r
    · subst v; rw [Array.getElem?_set_self, Option.map_some, huEnd.baseConsts.consts.one, ite_eq_left rfl]
    · have hne : r.val ≠ v.val := fun e => hvr (Fin.ext e.symm)
      rw [Array.getElem?_set_ne _ hne, huEnd.zeroes v.val (by have := v.isLt; omega), ite_eq_right hvr]
  · intro v
    simp only [tinBase_eq]
    rw [hDataT, Array.getElem?_set_ne _ (by have := v.isLt; omega),
      hDataBase, Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_ne _ (by have := v.isLt; omega)]
    exact huEnd.zeroes (n + v.val) (by have := v.isLt; omega)
  · intro v
    simp only [toutBase_eq]
    rw [hDataT, Array.getElem?_set_ne _ (by have := v.isLt; omega),
      hDataBase, Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_ne _ (by have := v.isLt; omega)]
    exact huEnd.zeroes (2 * n + v.val) (by have := v.isLt; omega)
  · simp only [stkBase_eq]
    rw [hDataT, Array.getElem?_set_ne _ (by omega),
      hDataBase, Array.getElem?_set_self, Option.map_some, huEnd.baseConsts.consts.rootVal]
  · simp only [curBase_eq]
    rw [hDataT, Array.getElem?_set_self, Option.map_some, h21v]
  · intro j hj
    rw [hDataT, Array.getElem?_set_ne _ (by have := r.isLt; omega),
      hDataBase, Array.getElem?_set_ne _ (by omega),
      Array.getElem?_set_ne _ (by have := r.isLt; omega)]
    exact huEnd.frame j (by omega)

end DfsInit

/-! ### 4. Word-RAM Phase 2: `dfsLoopPhase` & Linked `reducibleDfsPhase` -/

section DfsLoop

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L16" => layout16 bits inputCap workCap hi hw

def dfsLoopCode : Program L16 :=
  #[.branchLt rZero r5 1 32,
    .sub r12 r5 rOne,
    .add r12 r7 r12,
    .loadData r12 r12,
    .add r13 r8 r12,
    .loadData r14 r13,
    .add r15 r9 r12,
    .add r15 r15 rOne,
    .loadInput r15 r15,
    .branchLt r14 r15 10 28,
    .add r15 r14 rOne,
    .storeData r13 r15,
    .add r13 r11 r14,
    .loadInput r13 r13,
    .loadData r14 r13,
    .branchLt r14 rOne 16 0,
    .storeData r13 rOne,
    .add r14 rN r13,
    .storeData r14 r6,
    .add r6 r6 rOne,
    .add r14 r9 r13,
    .loadInput r14 r14,
    .add r15 r8 r13,
    .storeData r15 r14,
    .add r14 r7 r5,
    .storeData r14 r13,
    .add r5 r5 rOne,
    .goto 0,
    .add r13 r10 r12,
    .storeData r13 r6,
    .sub r5 r5 rOne,
    .goto 0,
    .halt]

def dfsLoopPhase : Phase L16 :=
  Phase.ofLast dfsLoopCode 32 rfl rfl rfl

private theorem dfsLoopPhase_size : (dfsLoopPhase (hi := hi) (hw := hw)).code.size = 33 := rfl

private structure DfsMatch {g : Digraph} (r : Fin g.vertexCount) (origData : Array (Word bits))
    (ref : RefState g) (s : State L16) : Prop where
  inv : RefState.Inv r ref
  pc : s.pc = 0
  consts : DfsLoopConsts g.vertexCount g.arcCount r.val s
  r5 : (reg s r5).val = ref.stack.length
  r6 : (reg s r6).val = ref.clk
  vis : ∀ v : Fin g.vertexCount,
    (s.data[visBase g.vertexCount + v.val]?).map Fin.val =
      some (if ref.getVis v then 1 else 0)
  tin : ∀ v : Fin g.vertexCount,
    (s.data[tinBase g.vertexCount + v.val]?).map Fin.val = some (ref.getTin v)
  tout : ∀ v : Fin g.vertexCount,
    (s.data[toutBase g.vertexCount + v.val]?).map Fin.val = some (ref.getTout v)
  stk : ∀ i : Nat, (hi_1 : i < ref.stack.length) →
    (s.data[stkBase g.vertexCount + i]?).map Fin.val =
      some (ref.stack[ref.stack.length - 1 - i]'(by omega)).val
  cur : ∀ u : Fin g.vertexCount, ref.getVis u = true →
    (s.data[curBase g.vertexCount + u.val]?).map Fin.val =
      some (outPrefix g u.val + ref.getCur u)
  frame : ∀ j, 5 * g.vertexCount ≤ j → s.data[j]? = origData[j]?

private theorem dfsPreamble_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : 5 * g.vertexCount + 1 ≤ workCap)
    {origData : Array (Word bits)} {ref : RefState g} {u : Fin g.vertexCount}
    {rest : List (Fin g.vertexCount)} (hstk : ref.stack = u :: rest)
    {s : State L16} (hm : DfsMatch r origData ref s) :
    let code : Program L16 := dfsLoopPhase.code
    let cur := outPrefix g u.val + ref.getCur u
    let stop := outPrefix g (u.val + 1)
    ∃ t : State L16,
      Steps code input 10 s t ∧
      t.pc = (if cur < stop then 10 else 28) ∧
      t.data = s.data ∧
      (∀ regIdx : Fin 16, regIdx ≠ r12 → regIdx ≠ r13 → regIdx ≠ r14 → regIdx ≠ r15 →
        reg t regIdx = reg s regIdx) ∧
      (reg t r12).val = u.val ∧
      (reg t r13).val = 4 * g.vertexCount + u.val ∧
      (reg t r14).val = cur ∧
      (reg t r15).val = stop := by
  intro code cur stop
  let n := g.vertexCount
  let m := g.arcCount
  have hSz : code.size = 33 := dfsLoopPhase_size
  have hCap := raw.cap_ge
  unfold rawDagInputCap at hCap
  have h5nLt : 5 * n + 1 ≤ workCap := workRoom
  have h5nBits : 5 * n + 1 ≤ 2 ^ bits := Nat.le_trans h5nLt hw
  have hnLt : n < 2 ^ bits := by omega
  have hmLt : m < 2 ^ bits := by omega
  have hUVis : ref.getVis u = true := hm.inv.stack_vis u (by rw [hstk]; exact List.mem_cons_self ..)
  have hSpPos : 0 < ref.stack.length := by rw [hstk]; simp
  have hSpLe : ref.stack.length ≤ n := hm.inv.stack_le
  have hCmp0 : ltb (reg s rZero) (reg s r5) = true :=
    branchLt_true (by rw [hm.consts.consts.zero, hm.r5]; exact hSpPos)
  let s1 : State L16 := { s with pc := 1 }
  have hs0 : step code input s = some (.next s1) := by
    have hf : code[s.pc]? = some (.branchLt rZero r5 1 32) := by rw [hm.pc]; rfl
    simpa only [s1, hCmp0, ite_true] using
      step_branchLt_at (input := input) hf (by rw [hSz, hCmp0]; decide)
  obtain ⟨s2, hs1, h2pc, h2v, h2o, h2d⟩ := step_sub16 (input := input)
    (s := s1) (code := code) rfl (by rw [hSz]; change 1 + 1 < 33; decide)
  have h2_12 : (reg s2 r12).val = ref.stack.length - 1 := by
    have hle : (reg s1 rOne).val ≤ (reg s1 r5).val := by
      change (reg s rOne).val ≤ (reg s r5).val
      rw [hm.consts.consts.one, hm.r5]; exact hSpPos
    rw [h2v, sub_exact _ _ hle]
    change (reg s r5).val - (reg s rOne).val = _
    rw [hm.r5, hm.consts.consts.one]
  obtain ⟨s3, hs2, h3pc, h3v, h3o, h3d⟩ := step_add16 (input := input)
    (s := s2) (code := code) (by rw [h2pc]; rfl) (by rw [hSz, h2pc]; change 2 + 1 < 33; decide)
  have h3_12 : (reg s3 r12).val = 3 * n + (ref.stack.length - 1) := by
    have hr7 : (reg s2 r7).val = 3 * n := by
      rw [h2o _ (by decide)]; exact hm.consts.stkBase_val
    rw [h3v, add_no_wrap _ _ (by rw [hr7, h2_12]; omega), hr7, h2_12]
  have hStkMem : s3.data[(reg s3 r12).val]? = some ⟨u.val, Nat.lt_trans u.isLt hnLt⟩ := by
    rw [h3d, h2d, h3_12]
    have hS := hm.stk (ref.stack.length - 1) (by omega)
    have hidxEq : ref.stack.length - 1 - (ref.stack.length - 1) = 0 := Nat.sub_self _
    have huAt : ref.stack[0]'(by rw [hstk]; simp) = u := by simp [hstk]
    simp only [stkBase_eq] at hS
    have hS' : (s.data[3 * n + (ref.stack.length - 1)]?).map Fin.val = some u.val := by
      simpa only [hidxEq, huAt] using hS
    exact word_val_eq_of_map hS' (Nat.lt_trans u.isLt hnLt)
  obtain ⟨s4, hs3, h4pc, h4v, h4o, h4d⟩ := step_loadData16 (input := input)
    (s := s3) (code := code) (by rw [h3pc, h2pc]; rfl) hStkMem
    (by rw [hSz, h3pc, h2pc]; change 3 + 1 < 33; decide)
  have h4_12 : (reg s4 r12).val = u.val := by rw [h4v]
  obtain ⟨s5, hs4, h5pc, h5v, h5o, h5d⟩ := step_add16 (input := input)
    (s := s4) (code := code) (by rw [h4pc, h3pc, h2pc]; rfl)
    (by rw [hSz, h4pc, h3pc, h2pc]; change 4 + 1 < 33; decide)
  have h5_13 : (reg s5 r13).val = 4 * n + u.val := by
    have hr8 : (reg s4 r8).val = 4 * n := by
      rw [h4o _ (by decide), h3o _ (by decide), h2o _ (by decide)]; exact hm.consts.curBase_val
    rw [h5v, add_no_wrap _ _ (by rw [hr8, h4_12]; have := u.isLt; omega), hr8, h4_12]
  have hCurLe : cur ≤ m := by
    have := hm.inv.cur_le u
    have hup := outPrefix_mono g (show u.val + 1 ≤ n by omega)
    rw [outPrefix_succ_lt g u, outPrefix_vertexCount] at hup
    omega
  have hCurMem : s5.data[(reg s5 r13).val]? = some ⟨cur, Nat.lt_of_le_of_lt hCurLe hmLt⟩ := by
    rw [h5d, h4d, h3d, h2d, h5_13]
    have hC := hm.cur u hUVis
    change (s.data[4 * n + u.val]?).map Fin.val = some cur at hC
    exact word_val_eq_of_map hC (Nat.lt_of_le_of_lt hCurLe hmLt)
  obtain ⟨s6, hs5, h6pc, h6v, h6o, h6d⟩ := step_loadData16 (input := input)
    (s := s5) (code := code) (by rw [h5pc, h4pc, h3pc, h2pc]; rfl) hCurMem
    (by rw [hSz, h5pc, h4pc, h3pc, h2pc]; change 5 + 1 < 33; decide)
  have h6_14 : (reg s6 r14).val = cur := by rw [h6v]
  have h6_12 : (reg s6 r12).val = u.val := by
    rw [h6o _ (by decide), h5o _ (by decide), h4_12]
  have h6_9 : (reg s6 r9).val = 3 := by
    rw [h6o _ (by decide), h5o _ (by decide), h4o _ (by decide), h3o _ (by decide),
      h2o _ (by decide)]; exact hm.consts.three_val
  obtain ⟨s7, hs6, h7pc, h7v, h7o, h7d⟩ := step_add16 (input := input)
    (s := s6) (code := code) (by rw [h6pc, h5pc, h4pc, h3pc, h2pc]; rfl)
    (by rw [hSz, h6pc, h5pc, h4pc, h3pc, h2pc]; change 6 + 1 < 33; decide)
  have h7_15 : (reg s7 r15).val = 3 + u.val := by
    rw [h7v, add_no_wrap _ _ (by rw [h6_9, h6_12]; have := u.isLt; omega), h6_9, h6_12]
  have h7_1 : (reg s7 rOne).val = 1 := by
    rw [h7o _ (by decide), h6o _ (by decide), h5o _ (by decide), h4o _ (by decide),
      h3o _ (by decide), h2o _ (by decide)]; exact hm.consts.consts.one
  obtain ⟨s8, hs7, h8pc, h8v, h8o, h8d⟩ := step_add16 (input := input)
    (s := s7) (code := code) (by rw [h7pc, h6pc, h5pc, h4pc, h3pc, h2pc]; rfl)
    (by rw [hSz, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc]; change 7 + 1 < 33; decide)
  have h8_15 : (reg s8 r15).val = 3 + (u.val + 1) := by
    rw [h8v, add_no_wrap _ _ (by rw [h7_15, h7_1]; have := u.isLt; omega), h7_15, h7_1]; omega
  have hStopLe : stop ≤ m := by
    have := outPrefix_mono g (show u.val + 1 ≤ n by have := u.isLt; omega)
    rw [outPrefix_vertexCount] at this
    exact this
  obtain ⟨s9, hs8, h9pc, h9v, h9o, h9d⟩ := step_loadInput16 (input := input)
    (s := s8) (code := code) (by rw [h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc]; rfl)
    (by rw [hSz, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc]; change 8 + 1 < 33; decide)
    (by rw [h8_15]; exact rawDagInput_outOff_eq raw (by have := u.isLt; omega) (Nat.lt_of_le_of_lt hStopLe hmLt))
  have h9_14 : (reg s9 r14).val = cur := by
    rw [h9o _ (by decide), h8o _ (by decide), h7o _ (by decide), h6_14]
  have h9_15 : (reg s9 r15).val = stop := by rw [h9v]
  let t : State L16 := { s9 with pc := if ltb (reg s9 r14) (reg s9 r15) then 10 else 28 }
  have hs9 : step code input s9 = some (.next t) := by
    have hf : code[s9.pc]? = some (.branchLt r14 r15 10 28) := by
      rw [h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc]; rfl
    exact step_branchLt_at (input := input) hf (by rw [hSz]; split <;> decide)
  have hSteps : Steps code input 10 s t :=
    Steps.cons hs0 (Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
      (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8
      (Steps.cons hs9 (Steps.zero t))))))))))
  have hKeep (regIdx : Fin 16) (hn12 : regIdx ≠ r12) (hn13 : regIdx ≠ r13)
      (hn14 : regIdx ≠ r14) (hn15 : regIdx ≠ r15) : reg t regIdx = reg s regIdx := by
    change reg s9 regIdx = reg s regIdx
    rw [h9o _ hn15, h8o _ hn15, h7o _ hn15, h6o _ hn14, h5o _ hn13, h4o _ hn12,
      h3o _ hn12, h2o _ hn12]; rfl
  have hData : t.data = s.data := by
    change s9.data = s.data
    rw [h9d, h8d, h7d, h6d, h5d, h4d, h3d, h2d]
  refine ⟨t, hSteps, ?_, hData, hKeep, ?_, ?_, ?_, ?_⟩
  · change (if ltb (reg s9 r14) (reg s9 r15) then 10 else 28) = _
    by_cases hlt : cur < stop
    · rw [ite_eq_left (branchLt_true (by rw [h9_14, h9_15]; exact hlt)), ite_eq_left hlt]
    · rw [ite_eq_right (by rw [branchLt_false (by rw [h9_14, h9_15]; omega)]; decide), ite_eq_right hlt]
  · change (reg s9 r12).val = u.val
    rw [h9o _ (by decide), h8o _ (by decide), h7o _ (by decide), h6_12]
  · change (reg s9 r13).val = 4 * n + u.val
    rw [h9o _ (by decide), h8o _ (by decide), h7o _ (by decide), h6o _ (by decide), h5_13]
  · exact h9_14
  · exact h9_15

private theorem dfsArcTest_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : 5 * g.vertexCount + 1 ≤ workCap)
    {origData : Array (Word bits)} {ref : RefState g} {u : Fin g.vertexCount}
    (hj : ref.getCur u < (g.outArcs u).length)
    {s : State L16} (hm : DfsMatch r origData ref s)
    {s10 : State L16} (hpc10 : s10.pc = 10) (hdata10 : s10.data = s.data)
    (hKeep10 : ∀ regIdx : Fin 16, regIdx ≠ r12 → regIdx ≠ r13 → regIdx ≠ r14 → regIdx ≠ r15 →
      reg s10 regIdx = reg s regIdx)
    (hr13 : (reg s10 r13).val = 4 * g.vertexCount + u.val)
    (hr14 : (reg s10 r14).val = outPrefix g u.val + ref.getCur u) :
    let code : Program L16 := dfsLoopPhase.code
    let v := (g.outArcs u)[ref.getCur u]'hj
    ∃ t : State L16,
      Steps code input 6 s10 t ∧
      t.pc = (if ref.getVis v then 0 else 16) ∧
      t.data = s.data.set (4 * g.vertexCount + u.val)
        ⟨outPrefix g u.val + ref.getCur u + 1, by
          have := raw.cap_ge; unfold rawDagInputCap at this
          have _h1 := outPrefix_mono g (Nat.le_of_lt u.isLt)
          have h2 : outPrefix g u.val + (g.outArcs u).length ≤ g.arcCount := by
            rw [← outPrefix_succ_lt g u]
            have h3 := outPrefix_mono g (show u.val + 1 ≤ g.vertexCount by have := u.isLt; omega)
            rwa [outPrefix_vertexCount] at h3
          omega⟩
        (by rw [s.data_size]; change 4 * g.vertexCount + u.val < workCap; have := u.isLt; omega) ∧
      (∀ regIdx : Fin 16, regIdx ≠ r12 → regIdx ≠ r13 → regIdx ≠ r14 → regIdx ≠ r15 →
        reg t regIdx = reg s regIdx) ∧
      (reg t r13).val = v.val := by
  intro code v
  let n := g.vertexCount
  let m := g.arcCount
  have hSz : code.size = 33 := dfsLoopPhase_size
  have hCap := raw.cap_ge
  unfold rawDagInputCap at hCap
  have h5nLt : 5 * n + 1 ≤ workCap := workRoom
  have h5nBits : 5 * n + 1 ≤ 2 ^ bits := Nat.le_trans h5nLt hw
  have hnLt : n < 2 ^ bits := by omega
  have hmLt : m < 2 ^ bits := by omega
  have hCurSuccLe : outPrefix g u.val + ref.getCur u + 1 ≤ m := by
    have h2 : outPrefix g u.val + (g.outArcs u).length ≤ m := by
      rw [← outPrefix_succ_lt g u]
      have h3 := outPrefix_mono g (show u.val + 1 ≤ n by have := u.isLt; omega)
      rwa [outPrefix_vertexCount] at h3
    omega
  have h10_1 : (reg s10 rOne).val = 1 := by
    rw [hKeep10 rOne (by decide) (by decide) (by decide) (by decide)]; exact hm.consts.consts.one
  obtain ⟨s11, hs10, h11pc, h11v, h11o, h11d⟩ := step_add16 (input := input)
    (s := s10) (code := code) (by rw [hpc10]; rfl) (by rw [hSz, hpc10]; change 10 + 1 < 33; decide)
  have h11_15 : (reg s11 r15).val = outPrefix g u.val + ref.getCur u + 1 := by
    rw [h11v, add_no_wrap _ _ (by rw [hr14, h10_1]; omega), hr14, h10_1]
  have hs11_13 : (reg s11 r13).val = 4 * n + u.val := by
    rw [h11o _ (by decide), hr13]
  have hs11Bound : (reg s11 r13).val < s11.data.size := by
    rw [s11.data_size, hs11_13]; change 4 * n + u.val < workCap; have := u.isLt; omega
  obtain ⟨s12, hs11, h12pc, h12regs, h12data⟩ := step_storeData16 (input := input)
    (s := s11) (code := code) (by rw [h11pc, hpc10]; rfl)
    (by rw [hSz, h11pc, hpc10]; change 11 + 1 < 33; decide) hs11Bound
  have h12_11 : (reg s12 r11).val = 4 + n := by
    rw [reg_eq_of_regs_eq h12regs r11, h11o _ (by decide),
      hKeep10 r11 (by decide) (by decide) (by decide) (by decide)]
    exact hm.consts.targetsBase_val
  have h12_14 : (reg s12 r14).val = outPrefix g u.val + ref.getCur u := by
    rw [reg_eq_of_regs_eq h12regs r14, h11o _ (by decide), hr14]
  obtain ⟨s13, hs12, h13pc, h13v, h13o, h13d⟩ := step_add16 (input := input)
    (s := s12) (code := code) (by rw [h12pc, h11pc, hpc10]; rfl)
    (by rw [hSz, h12pc, h11pc, hpc10]; change 12 + 1 < 33; decide)
  have h13_13 : (reg s13 r13).val = 4 + n + (outPrefix g u.val + ref.getCur u) := by
    rw [h13v, add_no_wrap _ _ (by rw [h12_11, h12_14]; omega), h12_11, h12_14]
  have hvWord : input.words[(reg s13 r13).val]? = some ⟨v.val, Nat.lt_trans v.isLt hnLt⟩ := by
    rw [h13_13, ← Nat.add_assoc]
    exact rawDagInput_outTarget_eq raw u (ref.getCur u) hj hnLt
  obtain ⟨s14, hs13, h14pc, h14v, h14o, h14d⟩ := step_loadInput16 (input := input)
    (s := s13) (code := code) (by rw [h13pc, h12pc, h11pc, hpc10]; rfl)
    (by rw [hSz, h13pc, h12pc, h11pc, hpc10]; change 13 + 1 < 33; decide) hvWord
  have h14_13 : (reg s14 r13).val = v.val := by rw [h14v]
  have hsDataEq : s14.data = s.data.set (4 * n + u.val)
      ⟨outPrefix g u.val + ref.getCur u + 1, Nat.lt_of_le_of_lt hCurSuccLe hmLt⟩
      (by rw [s.data_size]; change 4 * n + u.val < workCap; have := u.isLt; omega) := by
    have hVal : reg s11 r15 = ⟨outPrefix g u.val + ref.getCur u + 1, Nat.lt_of_le_of_lt hCurSuccLe hmLt⟩ :=
      Fin.ext h11_15
    simp only [h14d, h13d, h12data, h11d, hdata10, hs11_13, hVal]
  have hVisMem : s14.data[(reg s14 r13).val]? = some ⟨if ref.getVis v then 1 else 0, by split <;> omega⟩ := by
    rw [hsDataEq, h14_13, Array.getElem?_set_ne _ (by have := v.isLt; omega)]
    have hV := hm.vis v
    simp only [visBase_eq, Nat.zero_add] at hV
    exact word_val_eq_of_map hV (by split <;> omega)
  obtain ⟨s15, hs14, h15pc, h15v, h15o, h15d⟩ := step_loadData16 (input := input)
    (s := s14) (code := code) (by rw [h14pc, h13pc, h12pc, h11pc, hpc10]; rfl) hVisMem
    (by rw [hSz, h14pc, h13pc, h12pc, h11pc, hpc10]; change 14 + 1 < 33; decide)
  have h15_1 : (reg s15 rOne).val = 1 := by
    rw [h15o _ (by decide), h14o _ (by decide), h13o _ (by decide),
      reg_eq_of_regs_eq h12regs rOne, h11o _ (by decide), h10_1]
  let t : State L16 := { s15 with pc := if ltb (reg s15 r14) (reg s15 rOne) then 16 else 0 }
  have hs15 : step code input s15 = some (.next t) := by
    have hf : code[s15.pc]? = some (.branchLt r14 rOne 16 0) := by
      rw [h15pc, h14pc, h13pc, h12pc, h11pc, hpc10]; rfl
    exact step_branchLt_at (input := input) hf (by rw [hSz]; split <;> decide)
  have hSteps : Steps code input 6 s10 t :=
    Steps.cons hs10 (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13
      (Steps.cons hs14 (Steps.cons hs15 (Steps.zero t))))))
  have hKeep (regIdx : Fin 16) (hn12 : regIdx ≠ r12) (hn13 : regIdx ≠ r13)
      (hn14 : regIdx ≠ r14) (hn15 : regIdx ≠ r15) : reg t regIdx = reg s regIdx := by
    change reg s15 regIdx = reg s regIdx
    rw [h15o _ hn14, h14o _ hn13, h13o _ hn13, reg_eq_of_regs_eq h12regs regIdx,
      h11o _ hn15, hKeep10 regIdx hn12 hn13 hn14 hn15]
  refine ⟨t, hSteps, ?_, by change s15.data = _; rw [h15d, hsDataEq], hKeep, ?_⟩
  · change (if ltb (reg s15 r14) (reg s15 rOne) then 16 else 0) = _
    cases hvis : ref.getVis v
    · have hlt : (reg s15 r14).val < (reg s15 rOne).val := by rw [h15v, h15_1]; simp [hvis]
      rw [ite_eq_left (branchLt_true hlt)]; rfl
    · have hge : (reg s15 rOne).val ≤ (reg s15 r14).val := by rw [h15v, h15_1]; simp [hvis]
      rw [branchLt_false hge]; rfl
  · change (reg s15 r13).val = v.val
    rw [h15o _ (by decide), h14_13]

private theorem dfsPushTail_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : 5 * g.vertexCount + 1 ≤ workCap)
    {ref : RefState g} (hInv : RefState.Inv r ref)
    {u : Fin g.vertexCount} {rest : List (Fin g.vertexCount)} (hstk : ref.stack = u :: rest)
    (hj : ref.getCur u < (g.outArcs u).length)
    (hvis : ref.getVis ((g.outArcs u)[ref.getCur u]'hj) = false)
    {s16 : State L16} (hpc16 : s16.pc = 16)
    (hC16 : DfsLoopConsts g.vertexCount g.arcCount r.val s16)
    (hr5 : (reg s16 r5).val = ref.stack.length) (hr6 : (reg s16 r6).val = ref.clk)
    (hr13 : (reg s16 r13).val = ((g.outArcs u)[ref.getCur u]'hj).val) :
    let code : Program L16 := dfsLoopPhase.code
    let v := (g.outArcs u)[ref.getCur u]'hj
    let n := g.vertexCount
    ∃ t : State L16,
      Steps code input 12 s16 t ∧
      t.pc = 0 ∧
      DfsLoopConsts n g.arcCount r.val t ∧
      (reg t r5).val = ref.stack.length + 1 ∧
      (reg t r6).val = ref.clk + 1 ∧
      (t.data[v.val]?).map Fin.val = some 1 ∧
      (t.data[n + v.val]?).map Fin.val = some ref.clk ∧
      (t.data[4 * n + v.val]?).map Fin.val = some (outPrefix g v.val) ∧
      (t.data[3 * n + ref.stack.length]?).map Fin.val = some v.val ∧
      (∀ idx : Nat, idx ≠ v.val → idx ≠ n + v.val → idx ≠ 4 * n + v.val →
        idx ≠ 3 * n + ref.stack.length → t.data[idx]? = s16.data[idx]?) := by
  intro code v n
  let m := g.arcCount
  have hSz : code.size = 33 := dfsLoopPhase_size
  have hCap := raw.cap_ge
  unfold rawDagInputCap at hCap
  have h5nLt : 5 * n + 1 ≤ workCap := workRoom
  have h5nBits : 5 * n + 1 ≤ 2 ^ bits := Nat.le_trans h5nLt hw
  have hnLt : n < 2 ^ bits := by omega
  have hmLt : m < 2 ^ bits := by omega
  have h1Lt : 1 < 2 ^ bits := by omega
  have hStkLenLe : ref.stack.length + 1 ≤ n := by
    have hStep := hInv.step_push hstk hj hvis
    have hLe := hStep.1.stack_le
    rw [hStep.2.2] at hLe
    exact hLe
  have hClkLt : ref.clk < n := hInv.clk_lt_of_unvis hvis
  have hOutVLe : outPrefix g v.val ≤ m := by
    have h1 := outPrefix_mono g (Nat.le_of_lt v.isLt)
    rwa [outPrefix_vertexCount] at h1
  have hs16Bound : (reg s16 r13).val < s16.data.size := by
    rw [s16.data_size, hr13]; change v.val < workCap; have := v.isLt; omega
  obtain ⟨s17, hs16, h17pc, h17regs, h17data⟩ := step_storeData16 (input := input)
    (s := s16) (code := code) (by rw [hpc16]; rfl)
    (by rw [hSz, hpc16]; change 16 + 1 < 33; decide) hs16Bound
  have h17_n : (reg s17 rN).val = n := by rw [reg_eq_of_regs_eq h17regs rN, hC16.consts.nVal]
  have h17_13 : (reg s17 r13).val = v.val := by rw [reg_eq_of_regs_eq h17regs r13, hr13]
  obtain ⟨s18, hs17, h18pc, h18v, h18o, h18d⟩ := step_add16 (input := input)
    (s := s17) (code := code) (by rw [h17pc, hpc16]; rfl)
    (by rw [hSz, h17pc, hpc16]; change 17 + 1 < 33; decide)
  have h18_14 : (reg s18 r14).val = n + v.val := by
    rw [h18v, add_no_wrap _ _ (by rw [h17_n, h17_13]; have := v.isLt; omega), h17_n, h17_13]
  have hs18Bound : (reg s18 r14).val < s18.data.size := by
    rw [s18.data_size, h18_14]; change n + v.val < workCap; have := v.isLt; omega
  obtain ⟨s19, hs18, h19pc, h19regs, h19data⟩ := step_storeData16 (input := input)
    (s := s18) (code := code) (by rw [h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h18pc, h17pc, hpc16]; change 18 + 1 < 33; decide) hs18Bound
  have h19_6 : (reg s19 r6).val = ref.clk := by
    rw [reg_eq_of_regs_eq h19regs r6, h18o _ (by decide), reg_eq_of_regs_eq h17regs r6, hr6]
  have h19_1 : (reg s19 rOne).val = 1 := by
    rw [reg_eq_of_regs_eq h19regs rOne, h18o _ (by decide), reg_eq_of_regs_eq h17regs rOne, hC16.consts.one]
  obtain ⟨s20, hs19, h20pc, h20v, h20o, h20d⟩ := step_add16 (input := input)
    (s := s19) (code := code) (by rw [h19pc, h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h19pc, h18pc, h17pc, hpc16]; change 19 + 1 < 33; decide)
  have h20_6 : (reg s20 r6).val = ref.clk + 1 := by
    rw [h20v, add_no_wrap _ _ (by rw [h19_6, h19_1]; omega), h19_6, h19_1]
  have h20_9 : (reg s20 r9).val = 3 := by
    rw [h20o _ (by decide), reg_eq_of_regs_eq h19regs r9, h18o _ (by decide),
      reg_eq_of_regs_eq h17regs r9, hC16.three_val]
  have h20_13 : (reg s20 r13).val = v.val := by
    rw [h20o _ (by decide), reg_eq_of_regs_eq h19regs r13, h18o _ (by decide), h17_13]
  obtain ⟨s21, hs20, h21pc, h21v, h21o, h21d⟩ := step_add16 (input := input)
    (s := s20) (code := code) (by rw [h20pc, h19pc, h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h20pc, h19pc, h18pc, h17pc, hpc16]; change 20 + 1 < 33; decide)
  have h21_14 : (reg s21 r14).val = 3 + v.val := by
    rw [h21v, add_no_wrap _ _ (by rw [h20_9, h20_13]; have := v.isLt; omega), h20_9, h20_13]
  obtain ⟨s22, hs21, h22pc, h22v, h22o, h22d⟩ := step_loadInput16 (input := input)
    (s := s21) (code := code) (by rw [h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; change 21 + 1 < 33; decide)
    (by rw [h21_14]; exact rawDagInput_outOff_eq raw (Nat.le_of_lt v.isLt) (Nat.lt_of_le_of_lt hOutVLe hmLt))
  have h22_8 : (reg s22 r8).val = 4 * n := by
    rw [h22o _ (by decide), h21o _ (by decide), h20o _ (by decide),
      reg_eq_of_regs_eq h19regs r8, h18o _ (by decide), reg_eq_of_regs_eq h17regs r8, hC16.curBase_val]
  have h22_13 : (reg s22 r13).val = v.val := by
    rw [h22o _ (by decide), h21o _ (by decide), h20_13]
  obtain ⟨s23, hs22, h23pc, h23v, h23o, h23d⟩ := step_add16 (input := input)
    (s := s22) (code := code) (by rw [h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; change 22 + 1 < 33; decide)
  have h23_15 : (reg s23 r15).val = 4 * n + v.val := by
    rw [h23v, add_no_wrap _ _ (by rw [h22_8, h22_13]; have := v.isLt; omega), h22_8, h22_13]
  have hs23Bound : (reg s23 r15).val < s23.data.size := by
    rw [s23.data_size, h23_15]; change 4 * n + v.val < workCap; have := v.isLt; omega
  obtain ⟨s24, hs23, h24pc, h24regs, h24data⟩ := step_storeData16 (input := input)
    (s := s23) (code := code) (by rw [h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; change 23 + 1 < 33; decide)
    hs23Bound
  have h24_7 : (reg s24 r7).val = 3 * n := by
    rw [reg_eq_of_regs_eq h24regs r7, h23o _ (by decide), h22o _ (by decide), h21o _ (by decide),
      h20o _ (by decide), reg_eq_of_regs_eq h19regs r7, h18o _ (by decide),
      reg_eq_of_regs_eq h17regs r7, hC16.stkBase_val]
  have h24_5 : (reg s24 r5).val = ref.stack.length := by
    rw [reg_eq_of_regs_eq h24regs r5, h23o _ (by decide), h22o _ (by decide), h21o _ (by decide),
      h20o _ (by decide), reg_eq_of_regs_eq h19regs r5, h18o _ (by decide),
      reg_eq_of_regs_eq h17regs r5, hr5]
  obtain ⟨s25, hs24, h25pc, h25v, h25o, h25d⟩ := step_add16 (input := input)
    (s := s24) (code := code) (by rw [h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; change 24 + 1 < 33; decide)
  have h25_14 : (reg s25 r14).val = 3 * n + ref.stack.length := by
    rw [h25v, add_no_wrap _ _ (by rw [h24_7, h24_5]; omega), h24_7, h24_5]
  have hs25Bound : (reg s25 r14).val < s25.data.size := by
    rw [s25.data_size, h25_14]; change 3 * n + ref.stack.length < workCap; omega
  obtain ⟨s26, hs25, h26pc, h26regs, h26data⟩ := step_storeData16 (input := input)
    (s := s25) (code := code)
    (by rw [h25pc, h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h25pc, h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; change 25 + 1 < 33; decide)
    hs25Bound
  have h26_5 : (reg s26 r5).val = ref.stack.length := by
    rw [reg_eq_of_regs_eq h26regs r5, h25o _ (by decide), h24_5]
  have h26_1 : (reg s26 rOne).val = 1 := by
    rw [reg_eq_of_regs_eq h26regs rOne, h25o _ (by decide), reg_eq_of_regs_eq h24regs rOne,
      h23o _ (by decide), h22o _ (by decide), h21o _ (by decide), h20o _ (by decide), h19_1]
  obtain ⟨s27, hs26, h27pc, h27v, h27o, h27d⟩ := step_add16 (input := input)
    (s := s26) (code := code)
    (by rw [h26pc, h25pc, h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; rfl)
    (by rw [hSz, h26pc, h25pc, h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; change 26 + 1 < 33; decide)
  let t : State L16 := { s27 with pc := 0 }
  have hs27 : step code input s27 = some (.next t) :=
    step_goto_at (by rw [h27pc, h26pc, h25pc, h24pc, h23pc, h22pc, h21pc, h20pc, h19pc, h18pc, h17pc, hpc16]; rfl)
      (by rw [hSz]; decide)
  have hSteps : Steps code input 12 s16 t :=
    Steps.cons hs16 (Steps.cons hs17 (Steps.cons hs18 (Steps.cons hs19 (Steps.cons hs20
      (Steps.cons hs21 (Steps.cons hs22 (Steps.cons hs23 (Steps.cons hs24
      (Steps.cons hs25 (Steps.cons hs26 (Steps.cons hs27 (Steps.zero t))))))))))))
  have hKeep (regIdx : Fin 16) (hn5 : regIdx ≠ r5) (hn6 : regIdx ≠ r6)
      (hn13 : regIdx ≠ r13) (hn14 : regIdx ≠ r14) (hn15 : regIdx ≠ r15) :
      reg t regIdx = reg s16 regIdx := by
    change reg s27 regIdx = reg s16 regIdx
    rw [h27o _ hn5, reg_eq_of_regs_eq h26regs regIdx, h25o _ hn14,
      reg_eq_of_regs_eq h24regs regIdx, h23o _ hn15, h22o _ hn14, h21o _ hn14,
      h20o _ hn6, reg_eq_of_regs_eq h19regs regIdx, h18o _ hn14,
      reg_eq_of_regs_eq h17regs regIdx]
  have hDataT : t.data =
      (((s16.data.set v.val (reg s16 rOne) (by rw [← hr13]; exact hs16Bound)).set (n + v.val) (reg s18 r6)
        (by rw [Array.size_set, s16.data_size]; change n + v.val < workCap; have := v.isLt; omega)).set (4 * n + v.val) (reg s23 r14)
        (by rw [Array.size_set, Array.size_set, s16.data_size]; change 4 * n + v.val < workCap; have := v.isLt; omega)).set (3 * n + ref.stack.length) (reg s25 r13)
        (by rw [Array.size_set, Array.size_set, Array.size_set, s16.data_size]; change 3 * n + ref.stack.length < workCap; omega) := by
    change s27.data = _
    simp only [h27d, h26data, h25d, h24data, h23d, h22d, h21d, h20d, h19data, h18d, h17data,
      hr13, h18_14, h23_15, h25_14]
    rfl
  have hs18_6 : (reg s18 r6).val = ref.clk := by
    rw [h18o _ (by decide), reg_eq_of_regs_eq h17regs r6, hr6]
  have hs23_14 : (reg s23 r14).val = outPrefix g v.val := by
    rw [h23o _ (by decide), h22v]
  have hs25_13 : (reg s25 r13).val = v.val := by
    rw [h25o _ (by decide), reg_eq_of_regs_eq h24regs r13, h23o _ (by decide), h22_13]
  refine ⟨t, hSteps, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨(congrArg Fin.val (hKeep rZero (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.consts.zero,
      (congrArg Fin.val (hKeep rOne (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.consts.one,
      (congrArg Fin.val (hKeep rN (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.consts.nVal,
      (congrArg Fin.val (hKeep rM (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.consts.mVal,
      (congrArg Fin.val (hKeep rRoot (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.consts.rootVal⟩,
     (congrArg Fin.val (hKeep r7 (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.stkBase_val,
     (congrArg Fin.val (hKeep r8 (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.curBase_val,
     (congrArg Fin.val (hKeep r9 (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.three_val,
     (congrArg Fin.val (hKeep r10 (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.toutBase_val,
     (congrArg Fin.val (hKeep r11 (by decide) (by decide) (by decide) (by decide) (by decide))).trans hC16.targetsBase_val⟩
  · change (reg s27 r5).val = ref.stack.length + 1
    rw [h27v, add_no_wrap _ _ (by rw [h26_5, h26_1]; omega), h26_5, h26_1]
  · change (reg s27 r6).val = ref.clk + 1
    rw [h27o _ (by decide), reg_eq_of_regs_eq h26regs r6, h25o _ (by decide),
      reg_eq_of_regs_eq h24regs r6, h23o _ (by decide), h22o _ (by decide),
      h21o _ (by decide), h20_6]
  · rw [hDataT, Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_self, Option.map_some, hC16.consts.one]
  · rw [hDataT, Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_self, Option.map_some, hs18_6]
  · rw [hDataT, Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_self, Option.map_some, hs23_14]
  · rw [hDataT, Array.getElem?_set_self, Option.map_some, hs25_13]
  · intro idx h1 h2 h3 h4
    rw [hDataT, Array.getElem?_set_ne _ (Ne.symm h4),
      Array.getElem?_set_ne _ (Ne.symm h3),
      Array.getElem?_set_ne _ (Ne.symm h2),
      Array.getElem?_set_ne _ (Ne.symm h1)]

private theorem dfsPopTail_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (_raw : RawDagInput input g r) (workRoom : 5 * g.vertexCount + 1 ≤ workCap)
    {ref : RefState g} (_hInv : RefState.Inv r ref)
    {u : Fin g.vertexCount} {rest : List (Fin g.vertexCount)} (hstk : ref.stack = u :: rest)
    {s28 : State L16} (hpc28 : s28.pc = 28)
    (hC28 : DfsLoopConsts g.vertexCount g.arcCount r.val s28)
    (hr5 : (reg s28 r5).val = ref.stack.length) (hr6 : (reg s28 r6).val = ref.clk)
    (hr12 : (reg s28 r12).val = u.val) :
    let code : Program L16 := dfsLoopPhase.code
    let n := g.vertexCount
    ∃ t : State L16,
      Steps code input 4 s28 t ∧
      t.pc = 0 ∧
      DfsLoopConsts n g.arcCount r.val t ∧
      (reg t r5).val = rest.length ∧
      (reg t r6).val = ref.clk ∧
      (t.data[2 * n + u.val]?).map Fin.val = some ref.clk ∧
      (∀ idx : Nat, idx ≠ 2 * n + u.val → t.data[idx]? = s28.data[idx]?) := by
  intro code n
  have hSz : code.size = 33 := dfsLoopPhase_size
  have h5nLt : 5 * n + 1 ≤ workCap := workRoom
  have h5nBits : 5 * n + 1 ≤ 2 ^ bits := Nat.le_trans h5nLt hw
  have h28_10 : (reg s28 r10).val = 2 * n := hC28.toutBase_val
  obtain ⟨s29, hs28, h29pc, h29v, h29o, h29d⟩ := step_add16 (input := input)
    (s := s28) (code := code) (by rw [hpc28]; rfl)
    (by rw [hSz, hpc28]; change 28 + 1 < 33; decide)
  have h29_13 : (reg s29 r13).val = 2 * n + u.val := by
    rw [h29v, add_no_wrap _ _ (by rw [h28_10, hr12]; have := u.isLt; omega), h28_10, hr12]
  have hs29Bound : (reg s29 r13).val < s29.data.size := by
    rw [s29.data_size, h29_13]; change 2 * n + u.val < workCap; have := u.isLt; omega
  obtain ⟨s30, hs29, h30pc, h30regs, h30data⟩ := step_storeData16 (input := input)
    (s := s29) (code := code) (by rw [h29pc, hpc28]; rfl)
    (by rw [hSz, h29pc, hpc28]; change 29 + 1 < 33; decide) hs29Bound
  have h30_5 : (reg s30 r5).val = ref.stack.length := by
    rw [reg_eq_of_regs_eq h30regs r5, h29o _ (by decide), hr5]
  have h30_1 : (reg s30 rOne).val = 1 := by
    rw [reg_eq_of_regs_eq h30regs rOne, h29o _ (by decide), hC28.consts.one]
  have hLe5 : (reg s30 rOne).val ≤ (reg s30 r5).val := by
    rw [h30_1, h30_5, hstk]; simp
  obtain ⟨s31, hs30, h31pc, h31v, h31o, h31d⟩ := step_sub16 (input := input)
    (s := s30) (code := code) (by rw [h30pc, h29pc, hpc28]; rfl)
    (by rw [hSz, h30pc, h29pc, hpc28]; change 30 + 1 < 33; decide)
  let t : State L16 := { s31 with pc := 0 }
  have hs31 : step code input s31 = some (.next t) :=
    step_goto_at (by rw [h31pc, h30pc, h29pc, hpc28]; rfl) (by rw [hSz]; decide)
  have hSteps : Steps code input 4 s28 t :=
    Steps.cons hs28 (Steps.cons hs29 (Steps.cons hs30 (Steps.cons hs31 (Steps.zero t))))
  have hKeep (regIdx : Fin 16) (hn5 : regIdx ≠ r5) (hn13 : regIdx ≠ r13) :
      reg t regIdx = reg s28 regIdx := by
    change reg s31 regIdx = reg s28 regIdx
    rw [h31o _ hn5, reg_eq_of_regs_eq h30regs regIdx, h29o _ hn13]
  have hDataT : t.data = s28.data.set (2 * n + u.val) (reg s29 r6)
      (by rw [s28.data_size]; change 2 * n + u.val < workCap; have := u.isLt; omega) := by
    change s31.data = _
    simp only [h31d, h30data, h29d, h29_13]
  have hs29_6 : (reg s29 r6).val = ref.clk := by
    rw [h29o _ (by decide), hr6]
  refine ⟨t, hSteps, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨(congrArg Fin.val (hKeep rZero (by decide) (by decide))).trans hC28.consts.zero,
      (congrArg Fin.val (hKeep rOne (by decide) (by decide))).trans hC28.consts.one,
      (congrArg Fin.val (hKeep rN (by decide) (by decide))).trans hC28.consts.nVal,
      (congrArg Fin.val (hKeep rM (by decide) (by decide))).trans hC28.consts.mVal,
      (congrArg Fin.val (hKeep rRoot (by decide) (by decide))).trans hC28.consts.rootVal⟩,
     (congrArg Fin.val (hKeep r7 (by decide) (by decide))).trans hC28.stkBase_val,
     (congrArg Fin.val (hKeep r8 (by decide) (by decide))).trans hC28.curBase_val,
     (congrArg Fin.val (hKeep r9 (by decide) (by decide))).trans hC28.three_val,
     (congrArg Fin.val (hKeep r10 (by decide) (by decide))).trans hC28.toutBase_val,
     (congrArg Fin.val (hKeep r11 (by decide) (by decide))).trans hC28.targetsBase_val⟩
  · change (reg s31 r5).val = rest.length
    rw [h31v, sub_exact _ _ hLe5, h30_5, h30_1, hstk]; simp
  · exact (congrArg Fin.val (hKeep r6 (by decide) (by decide))).trans hr6
  · rw [hDataT, Array.getElem?_set_self, Option.map_some, hs29_6]
  · intro idx hne
    rw [hDataT, Array.getElem?_set_ne _ (Ne.symm hne)]

private def dfsMeas {g : Digraph} (s : RefState g) : Nat :=
  2 * (g.arcCount - s.totalCurIdx) + s.stack.length

private def dfsBudget {g : Digraph} (s : RefState g) : Nat :=
  28 * dfsMeas s + 2

theorem run_dfsLoopPhase (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : 5 * g.vertexCount + 1 ≤ workCap)
    (s₀ : State L16)
    (hConsts : DfsLoopConsts g.vertexCount g.arcCount r.val s₀)
    (hr5 : (reg s₀ r5).val = 1) (hr6 : (reg s₀ r6).val = 1)
    (hVis : ∀ v : Fin g.vertexCount, (s₀.data[visBase g.vertexCount + v.val]?).map Fin.val =
      some (if v = r then 1 else 0))
    (hTin : ∀ v : Fin g.vertexCount, (s₀.data[tinBase g.vertexCount + v.val]?).map Fin.val = some 0)
    (hTout : ∀ v : Fin g.vertexCount, (s₀.data[toutBase g.vertexCount + v.val]?).map Fin.val = some 0)
    (hStk : (s₀.data[stkBase g.vertexCount]?).map Fin.val = some r.val)
    (hCur : (s₀.data[curBase g.vertexCount + r.val]?).map Fin.val = some (outPrefix g r.val)) :
    let n := g.vertexCount
    let m := g.arcCount
    ∃ (t : State L16) (steps : Nat) (refEnd : RefState g),
      RefState.Inv r refEnd ∧
      refEnd.stack = [] ∧
      steps ≤ 56 * m + 30 ∧
      run dfsLoopPhase.code input steps (Phase.initial s₀) = some ⟨t, steps⟩ ∧
      ConstRegs n m r.val t ∧
      (∀ v : Fin n, (t.data[visBase n + v.val]?).map Fin.val =
        some (if refEnd.getVis v then 1 else 0)) ∧
      (∀ v : Fin n, (t.data[tinBase n + v.val]?).map Fin.val = some (refEnd.getTin v)) ∧
      (∀ v : Fin n, (t.data[toutBase n + v.val]?).map Fin.val = some (refEnd.getTout v)) ∧
      (∀ j, 5 * n ≤ j → t.data[j]? = s₀.data[j]?) := by
  intro n m
  let code : Program L16 := dfsLoopPhase.code
  have hSz : code.size = 33 := dfsLoopPhase_size
  let ref0 := RefState.initial g r
  have hInv0 : RefState.Inv r ref0 := RefState.Inv.initial r
  have hMatch0 : DfsMatch r s₀.data ref0 (Phase.initial s₀) := by
    refine ⟨hInv0, rfl, ⟨⟨hConsts.consts.zero, hConsts.consts.one, hConsts.consts.nVal,
      hConsts.consts.mVal, hConsts.consts.rootVal⟩, hConsts.stkBase_val, hConsts.curBase_val,
      hConsts.three_val, hConsts.toutBase_val, hConsts.targetsBase_val⟩,
      by simpa [Phase.initial, reg, readReg, ref0, RefState.initial] using hr5,
      by simpa [Phase.initial, reg, readReg, ref0, RefState.initial] using hr6, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · intro v
      have hvis : ref0.getVis v = if v = r then true else false := by
        simp only [ref0, RefState.getVis, RefState.initial]
        by_cases hvr : v = r
        · subst v; simp
        · simp [hvr, Array.getElem_set_ne _ _ (fun e => hvr (Fin.ext e.symm))]
      rw [hvis]
      simpa [ite_eq_left] using hVis v
    · intro v; simpa [ref0, RefState.getTin, RefState.initial] using hTin v
    · intro v; simpa [ref0, RefState.getTout, RefState.initial] using hTout v
    · intro i hi1
      have hi0 : i = 0 := by simp [ref0, RefState.initial] at hi1; omega
      subst i
      simpa [ref0, RefState.initial] using hStk
    · intro u hu
      have hur : u = r := by
        by_cases hur : u = r
        · exact hur
        · exfalso
          simp only [ref0, RefState.getVis, RefState.initial] at hu
          rw [Array.getElem_set_ne _ _ (fun e => hur (Fin.ext e.symm))] at hu
          · simp at hu
          · simp [u.isLt]
      subst u
      simpa [ref0, RefState.getCur, RefState.initial, Nat.add_zero] using hCur
  let Post := fun (ref : RefState g) (t : State L16) =>
    RefState.Inv r ref ∧ ref.stack = [] ∧ ConstRegs n m r.val t ∧
    (∀ v : Fin n, (t.data[visBase n + v.val]?).map Fin.val =
      some (if ref.getVis v then 1 else 0)) ∧
    (∀ v : Fin n, (t.data[tinBase n + v.val]?).map Fin.val = some (ref.getTin v)) ∧
    (∀ v : Fin n, (t.data[toutBase n + v.val]?).map Fin.val = some (ref.getTout v)) ∧
    (∀ j, 5 * n ≤ j → t.data[j]? = s₀.data[j]?)
  have hStep : ∀ (ref : RefState g) (s : State L16), DfsMatch r s₀.data ref s →
      (∃ t, Post ref t ∧ ∃ k, k ≤ dfsBudget ref ∧ run code input k s = some ⟨t, k⟩) ∨
      (∃ ref' s' k, dfsMeas ref' < dfsMeas ref ∧ k + dfsBudget ref' ≤ dfsBudget ref ∧
        Steps code input k s s' ∧ DfsMatch r s₀.data ref' s') := by
    intro ref s hm
    rcases hStkCase : ref.stack with _ | ⟨u, rest⟩
    · left
      have hCmp : ltb (reg s rZero) (reg s r5) = false :=
        branchLt_false (by rw [hm.consts.consts.zero, hm.r5, hStkCase]; exact Nat.le_refl _)
      let t : State L16 := { s with pc := 32 }
      have hs0 : step code input s = some (.next t) := by
        have hf : code[s.pc]? = some (.branchLt rZero r5 1 32) := by rw [hm.pc]; rfl
        simpa only [t, hCmp, Bool.false_eq_true, ite_false] using
          step_branchLt_at (input := input) hf (by rw [hSz, hCmp]; decide)
      have hHalt : step code input t = some (.halted t) := step_halt_at rfl
      have hRun2 : run code input 2 s = some ⟨t, 2⟩ := (Steps.cons hs0 (Steps.zero t)).halts hHalt
      refine ⟨t, ⟨hm.inv, hStkCase, ⟨hm.consts.consts.zero, hm.consts.consts.one,
        hm.consts.consts.nVal, hm.consts.consts.mVal, hm.consts.consts.rootVal⟩, hm.vis, hm.tin,
        hm.tout, hm.frame⟩, 2, by unfold dfsBudget; omega, hRun2⟩
    · right
      have hUVis : ref.getVis u = true :=
        hm.inv.stack_vis u (by rw [hStkCase]; exact List.mem_cons_self ..)
      have hCurTotLe : ref.totalCurIdx ≤ m := ref.totalCurIdx_le_arcCount hm.inv.cur_le
      obtain ⟨sMid, hPre, hMidPc, hMidData, hMidKeep, hr12, hr13, hr14, hr15⟩ :=
        dfsPreamble_steps input raw workRoom hStkCase hm
      by_cases hj : ref.getCur u < (g.outArcs u).length
      · have hLtStop : outPrefix g u.val + ref.getCur u < outPrefix g (u.val + 1) := by
          rw [outPrefix_succ_lt g u]; omega
        rw [ite_eq_left hLtStop] at hMidPc
        obtain ⟨s16, hTest, h16Pc, h16Data, h16Keep, h16r13⟩ :=
          dfsArcTest_steps input raw workRoom hj hm hMidPc hMidData hMidKeep hr13 hr14
        let v := (g.outArcs u)[ref.getCur u]'hj
        cases hvis : ref.getVis v
        · -- Push branch
          rw [ite_eq_right (by rw [hvis]; decide)] at h16Pc
          have hKeep16 : ∀ regIdx : Fin 16, regIdx ≠ r12 → regIdx ≠ r13 → regIdx ≠ r14 →
              regIdx ≠ r15 → reg s16 regIdx = reg s regIdx :=
            fun regIdx h12 h13 h14 h15 => h16Keep regIdx h12 h13 h14 h15
          have hC16 : DfsLoopConsts n m r.val s16 :=
            ⟨⟨(congrArg Fin.val (hKeep16 rZero (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.zero,
              (congrArg Fin.val (hKeep16 rOne (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.one,
              (congrArg Fin.val (hKeep16 rN (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.nVal,
              (congrArg Fin.val (hKeep16 rM (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.mVal,
              (congrArg Fin.val (hKeep16 rRoot (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.rootVal⟩,
             (congrArg Fin.val (hKeep16 r7 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.stkBase_val,
             (congrArg Fin.val (hKeep16 r8 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.curBase_val,
             (congrArg Fin.val (hKeep16 r9 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.three_val,
             (congrArg Fin.val (hKeep16 r10 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.toutBase_val,
             (congrArg Fin.val (hKeep16 r11 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.targetsBase_val⟩
          have hr5_16 : (reg s16 r5).val = ref.stack.length :=
            (congrArg Fin.val (hKeep16 r5 (by decide) (by decide) (by decide) (by decide))).trans hm.r5
          have hr6_16 : (reg s16 r6).val = ref.clk :=
            (congrArg Fin.val (hKeep16 r6 (by decide) (by decide) (by decide) (by decide))).trans hm.r6
          obtain ⟨t, hPush, htPc, htConsts, htr5, htr6, htVisV, htTinV, htCurV, htStkV, htFrame⟩ :=
            dfsPushTail_steps input raw workRoom hm.inv hStkCase hj hvis h16Pc hC16 hr5_16 hr6_16 h16r13
          obtain ⟨hInv', hTot', hStkLen'⟩ := hm.inv.step_push hStkCase hj hvis
          let ref' : RefState g :=
            { ref with
              stack := v :: u :: rest
              vis := ref.vis.set v.val true (by rw [ref.vis_size]; exact v.isLt)
              curIdx := ref.curIdx.set u.val (ref.getCur u + 1) (by rw [ref.curIdx_size]; exact u.isLt)
              tin := ref.tin.set v.val ref.clk (by rw [ref.tin_size]; exact v.isLt)
              clk := ref.clk + 1
              parent := ref.parent.set v.val (some u) (by rw [ref.parent_size]; exact v.isLt)
              depth := ref.depth.set v.val (ref.getDepth u + 1) (by rw [ref.depth_size]; exact v.isLt)
              vis_size := by simp [ref.vis_size]
              curIdx_size := by simp [ref.curIdx_size]
              tin_size := by simp [ref.tin_size]
              parent_size := by simp [ref.parent_size]
              depth_size := by simp [ref.depth_size] }
          have hTotLe' : ref.totalCurIdx + 1 ≤ m := by
            rw [← hTot']
            exact RefState.totalCurIdx_le_arcCount _ hInv'.cur_le
          have hMeas : dfsMeas ref' < dfsMeas ref := by
            unfold dfsMeas; dsimp only [ref']
            change 2 * (m - ({ ref with
              stack := v :: u :: rest
              vis := ref.vis.set v.val true (by rw [ref.vis_size]; exact v.isLt)
              curIdx := ref.curIdx.set u.val (ref.getCur u + 1) (by rw [ref.curIdx_size]; exact u.isLt)
              tin := ref.tin.set v.val ref.clk (by rw [ref.tin_size]; exact v.isLt)
              clk := ref.clk + 1
              parent := ref.parent.set v.val (some u) (by rw [ref.parent_size]; exact v.isLt)
              depth := ref.depth.set v.val (ref.getDepth u + 1) (by rw [ref.depth_size]; exact v.isLt)
              vis_size := by simp [ref.vis_size]
              curIdx_size := by simp [ref.curIdx_size]
              tin_size := by simp [ref.tin_size]
              parent_size := by simp [ref.parent_size]
              depth_size := by simp [ref.depth_size] } : RefState g).totalCurIdx) +
                (v :: u :: rest).length < 2 * (m - ref.totalCurIdx) + ref.stack.length
            rw [hTot', ← hStkCase]; simp; omega
          have hBud : 28 + dfsBudget ref' ≤ dfsBudget ref := by
            unfold dfsBudget dfsMeas at *
            rw [hTot', hStkLen'] at hMeas ⊢
            omega
          have huvNe : u ≠ v := fun e => by
            have hvs : ref.getVis v = true := e ▸ hUVis
            rw [hvis] at hvs; cases hvs
          have hDataPres : ∀ idx : Nat, idx ≠ v.val → idx ≠ n + v.val → idx ≠ 4 * n + v.val →
              idx ≠ 3 * n + ref.stack.length → idx ≠ 4 * n + u.val →
              t.data[idx]? = s.data[idx]? := by
            intro idx h1 h2 h3 h4 h5
            rw [htFrame idx h1 h2 h3 h4, h16Data, Array.getElem?_set_ne _ (Ne.symm h5)]
          refine ⟨ref', t, 28, hMeas, hBud, hPre.append (hTest.append hPush), ?_⟩
          refine ⟨hInv', htPc, htConsts, by simpa [ref', hStkCase] using htr5, htr6, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro w
            simp only [visBase_eq, Nat.zero_add]
            by_cases hwv : w = v
            · subst w
              rw [htVisV]
              have hVisW : ref'.getVis v = true := by simp [ref', RefState.getVis]
              rw [hVisW]; rfl
            · have hVisW : ref'.getVis w = ref.getVis w := by
                simp only [ref', RefState.getVis]
                exact Array.getElem_set_ne _ _ (fun e => hwv (Fin.ext e.symm))
              rw [hVisW, hDataPres w.val (fun e => hwv (Fin.ext e)) (by have := w.isLt; omega)
                (by have := w.isLt; omega) (by have := w.isLt; omega) (by have := w.isLt; omega)]
              simpa [visBase_eq] using hm.vis w
          · intro w
            simp only [tinBase_eq]
            by_cases hwv : w = v
            · subst w
              rw [htTinV]
              have hTinW : ref'.getTin v = ref.clk := by simp [ref', RefState.getTin]
              rw [hTinW]
            · have hTinW : ref'.getTin w = ref.getTin w := by
                simp only [ref', RefState.getTin]
                exact Array.getElem_set_ne _ _ (fun e => hwv (Fin.ext e.symm))
              rw [hTinW, hDataPres (n + w.val) (by have := w.isLt; omega)
                (fun e => hwv (Fin.ext (by omega))) (by have := w.isLt; omega)
                (by have := w.isLt; omega) (by have := w.isLt; omega)]
              simpa [tinBase_eq] using hm.tin w
          · intro w
            simp only [toutBase_eq]
            have hToutW : ref'.getTout w = ref.getTout w := rfl
            rw [hToutW, hDataPres (2 * n + w.val) (by have := w.isLt; omega) (by have := w.isLt; omega)
              (by have := w.isLt; omega) (by have := w.isLt; omega) (by have := w.isLt; omega)]
            simpa [toutBase_eq] using hm.tout w
          · intro i hi1
            simp only [stkBase_eq]
            have hLenEq : ref'.stack.length = ref.stack.length + 1 := by simp [ref', hStkCase]
            by_cases his : i = ref.stack.length
            · subst i
              rw [htStkV]
              have hTop : ref'.stack[ref'.stack.length - 1 - ref.stack.length]'(by omega) = v := by
                simp [ref', hStkCase]
              rw [hTop]
            · have hiOld : i < ref.stack.length := by omega
              rw [hDataPres (3 * n + i) (by have := v.isLt; have := hInv'.stack_le; omega)
                (by have := v.isLt; have := hInv'.stack_le; omega)
                (by have := v.isLt; have := hInv'.stack_le; omega) (by omega)
                (by have := u.isLt; have := hInv'.stack_le; omega)]
              have hOld := hm.stk i hiOld
              simp only [stkBase_eq] at hOld
              have h1 : ref'.stack = v :: ref.stack := by simp [ref', hStkCase]
              have hIdxEq : (v :: ref.stack).length - 1 - i = (ref.stack.length - 1 - i) + 1 := by simp; omega
              have hGetEq : ref'.stack[ref'.stack.length - 1 - i]'(by omega) =
                  ref.stack[ref.stack.length - 1 - i]'(by omega) := by
                simp only [h1, hIdxEq, List.getElem_cons_succ]
              rw [hGetEq]; exact hOld
          · intro w hwVis
            simp only [curBase_eq]
            by_cases hwv : w = v
            · subst w
              rw [htCurV]
              have hCurW : ref'.getCur v = 0 := by
                have h1 : ref'.getCur v = ref.getCur v := by
                  simp only [ref', RefState.getCur]
                  exact Array.getElem_set_ne _ _ (fun e => huvNe (Fin.ext e))
                rw [h1, hm.inv.unvis_cur v hvis]
              rw [hCurW, Nat.add_zero]
            · have hwOldVis : ref.getVis w = true := by
                simp only [ref', RefState.getVis] at hwVis
                rwa [Array.getElem_set_ne _ _ (fun e => hwv (Fin.ext e.symm))] at hwVis
              by_cases hwu : w = u
              · subst w
                rw [htFrame (4 * n + u.val) (by have := u.isLt; omega) (by have := u.isLt; omega)
                  (fun e => huvNe (Fin.ext (by omega))) (by have := hInv'.stack_le; rw [hStkLen'] at this; have := u.isLt; omega)]
                rw [h16Data, Array.getElem?_set_self, Option.map_some]
                have hCurW : ref'.getCur u = ref.getCur u + 1 := by simp [ref', RefState.getCur]
                rw [hCurW, ← Nat.add_assoc]
              · have hCurW : ref'.getCur w = ref.getCur w := by
                  simp only [ref', RefState.getCur]
                  exact Array.getElem_set_ne _ _ (fun e => hwu (Fin.ext e.symm))
                rw [hCurW, hDataPres (4 * n + w.val) (by have := w.isLt; omega) (by have := w.isLt; omega)
                  (fun e => hwv (Fin.ext (by omega))) (by have := hInv'.stack_le; rw [hStkLen'] at this; have := w.isLt; omega)
                  (fun e => hwu (Fin.ext (by omega)))]
                simpa [curBase_eq] using hm.cur w hwOldVis
          · intro j hj5
            rw [hDataPres j (by have := v.isLt; omega) (by have := v.isLt; omega)
              (by have := v.isLt; omega) (by have := hm.inv.stack_le; omega) (by have := u.isLt; omega)]
            exact hm.frame j hj5
        · -- Skip branch (`ref.getVis v = true`)
          rw [ite_eq_left hvis] at h16Pc
          obtain ⟨hInv', hTot', hStkLen'⟩ := hm.inv.step_skip hStkCase hj hvis
          let ref' : RefState g :=
            { ref with
              curIdx := ref.curIdx.set u.val (ref.getCur u + 1) (by rw [ref.curIdx_size]; exact u.isLt)
              curIdx_size := by simp [ref.curIdx_size] }
          have hTotLe' : ref.totalCurIdx + 1 ≤ m := by
            rw [← hTot']
            exact RefState.totalCurIdx_le_arcCount _ hInv'.cur_le
          have hMeas : dfsMeas ref' < dfsMeas ref := by
            unfold dfsMeas; dsimp only [ref']
            change 2 * (m - ({ ref with
              curIdx := ref.curIdx.set u.val (ref.getCur u + 1) (by rw [ref.curIdx_size]; exact u.isLt)
              curIdx_size := by simp [ref.curIdx_size] } : RefState g).totalCurIdx) +
                ref.stack.length < 2 * (m - ref.totalCurIdx) + ref.stack.length
            rw [hTot']; omega
          have hBud : 16 + dfsBudget ref' ≤ dfsBudget ref := by
            unfold dfsBudget dfsMeas at *
            rw [hTot', hStkLen'] at hMeas ⊢
            omega
          refine ⟨ref', s16, 16, hMeas, hBud, hPre.append hTest, ?_⟩
          refine ⟨hInv', h16Pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact ⟨⟨(congrArg Fin.val (h16Keep rZero (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.zero,
              (congrArg Fin.val (h16Keep rOne (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.one,
              (congrArg Fin.val (h16Keep rN (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.nVal,
              (congrArg Fin.val (h16Keep rM (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.mVal,
              (congrArg Fin.val (h16Keep rRoot (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.rootVal⟩,
             (congrArg Fin.val (h16Keep r7 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.stkBase_val,
             (congrArg Fin.val (h16Keep r8 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.curBase_val,
             (congrArg Fin.val (h16Keep r9 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.three_val,
             (congrArg Fin.val (h16Keep r10 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.toutBase_val,
             (congrArg Fin.val (h16Keep r11 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.targetsBase_val⟩
          · exact (congrArg Fin.val (h16Keep r5 (by decide) (by decide) (by decide) (by decide))).trans hm.r5
          · exact (congrArg Fin.val (h16Keep r6 (by decide) (by decide) (by decide) (by decide))).trans hm.r6
          · intro w
            rw [h16Data, Array.getElem?_set_ne _ (by simp [visBase_eq]; have := w.isLt; omega)]
            exact hm.vis w
          · intro w
            rw [h16Data, Array.getElem?_set_ne _ (by simp [tinBase_eq]; have := w.isLt; omega)]
            exact hm.tin w
          · intro w
            rw [h16Data, Array.getElem?_set_ne _ (by simp [toutBase_eq]; have := w.isLt; omega)]
            exact hm.tout w
          · intro i hi1
            rw [h16Data, Array.getElem?_set_ne _ (by simp [stkBase_eq]; have := hm.inv.stack_le; have := u.isLt; change i < ref.stack.length at hi1; omega)]
            exact hm.stk i hi1
          · intro w hwVis
            simp only [curBase_eq]
            rw [h16Data]
            by_cases hwu : w = u
            · subst w
              rw [Array.getElem?_set_self, Option.map_some]
              have hCurW : ref'.getCur u = ref.getCur u + 1 := by simp [ref', RefState.getCur]
              rw [hCurW, ← Nat.add_assoc]
            · rw [Array.getElem?_set_ne _ (by intro e; apply hwu; exact Fin.ext (by omega))]
              have hCurW : ref'.getCur w = ref.getCur w := by
                simp only [ref', RefState.getCur]
                exact Array.getElem_set_ne _ _ (fun e => hwu (Fin.ext e.symm))
              rw [hCurW]
              simpa [curBase_eq] using hm.cur w hwVis
          · intro j hj5
            rw [h16Data, Array.getElem?_set_ne _ (by have := u.isLt; omega)]
            exact hm.frame j hj5
      · -- Pop branch
        have hCurEqLen : ref.getCur u = (g.outArcs u).length := by
          have := hm.inv.cur_le u; omega
        have hNotLt : ¬ (outPrefix g u.val + ref.getCur u < outPrefix g (u.val + 1)) := by
          rw [outPrefix_succ_lt g u]; omega
        rw [ite_eq_right hNotLt] at hMidPc
        have hConsts28 : DfsLoopConsts n m r.val sMid :=
          ⟨⟨(congrArg Fin.val (hMidKeep rZero (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.zero,
            (congrArg Fin.val (hMidKeep rOne (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.one,
            (congrArg Fin.val (hMidKeep rN (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.nVal,
            (congrArg Fin.val (hMidKeep rM (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.mVal,
            (congrArg Fin.val (hMidKeep rRoot (by decide) (by decide) (by decide) (by decide))).trans hm.consts.consts.rootVal⟩,
           (congrArg Fin.val (hMidKeep r7 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.stkBase_val,
           (congrArg Fin.val (hMidKeep r8 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.curBase_val,
           (congrArg Fin.val (hMidKeep r9 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.three_val,
           (congrArg Fin.val (hMidKeep r10 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.toutBase_val,
           (congrArg Fin.val (hMidKeep r11 (by decide) (by decide) (by decide) (by decide))).trans hm.consts.targetsBase_val⟩
        have hr5_28 : (reg sMid r5).val = ref.stack.length :=
          (congrArg Fin.val (hMidKeep r5 (by decide) (by decide) (by decide) (by decide))).trans hm.r5
        have hr6_28 : (reg sMid r6).val = ref.clk :=
          (congrArg Fin.val (hMidKeep r6 (by decide) (by decide) (by decide) (by decide))).trans hm.r6
        obtain ⟨t, hPop, htPc, htConsts, htr5, htr6, htToutU, htFrame⟩ :=
          dfsPopTail_steps input raw workRoom hm.inv hStkCase hMidPc hConsts28 hr5_28 hr6_28 hr12
        obtain ⟨hInv', hTot', hStkLen'⟩ := hm.inv.step_pop hStkCase hCurEqLen
        let ref' : RefState g :=
          { ref with
            stack := rest
            tout := ref.tout.set u.val ref.clk (by rw [ref.tout_size]; exact u.isLt)
            tout_size := by simp [ref.tout_size] }
        have hMeas : dfsMeas ref' < dfsMeas ref := by
          unfold dfsMeas; dsimp only [ref']
          change 2 * (m - ref.totalCurIdx) + rest.length < 2 * (m - ref.totalCurIdx) + ref.stack.length
          rw [hStkCase]; simp
        have hBud : 14 + dfsBudget ref' ≤ dfsBudget ref := by
          unfold dfsBudget dfsMeas at *
          rw [hTot'] at hMeas ⊢
          omega
        refine ⟨ref', t, 14, hMeas, hBud, hPre.append hPop, ?_⟩
        refine ⟨hInv', htPc, htConsts, htr5, htr6, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro w
          rw [htFrame _ (by simp [visBase_eq]; have := u.isLt; omega), hMidData]
          exact hm.vis w
        · intro w
          rw [htFrame _ (by simp [tinBase_eq]; have := w.isLt; omega), hMidData]
          exact hm.tin w
        · intro w
          simp only [toutBase_eq]
          by_cases hwu : w = u
          · subst w
            rw [htToutU]
            have hToutW : ref'.getTout u = ref.clk := by simp [ref', RefState.getTout]
            rw [hToutW]
          · rw [htFrame _ (by intro e; apply hwu; exact Fin.ext (by omega)), hMidData]
            have hToutW : ref'.getTout w = ref.getTout w := by
              simp only [ref', RefState.getTout]
              exact Array.getElem_set_ne _ _ (fun e => hwu (Fin.ext e.symm))
            rw [hToutW]
            simpa [toutBase_eq] using hm.tout w
        · intro i hi1
          rw [htFrame _ (by simp [stkBase_eq]; have := u.isLt; omega), hMidData]
          change i < rest.length at hi1
          have hiOld : i < ref.stack.length := by rw [hStkCase]; simp; omega
          have hOld := hm.stk i hiOld
          have hIdxEq : (u :: rest).length - 1 - i = (rest.length - 1 - i) + 1 := by simp; omega
          have hGetEq : rest[rest.length - 1 - i]'(by omega) =
              ref.stack[ref.stack.length - 1 - i]'(by omega) := by
            simp only [hStkCase, hIdxEq, List.getElem_cons_succ]
          change (s.data[stkBase n + i]?).map Fin.val =
            some (ref'.stack[ref'.stack.length - 1 - i]'(by change rest.length - 1 - i < rest.length; omega)).val
          simpa [ref', hGetEq] using hOld
        · intro w hwVis
          rw [htFrame _ (by simp [curBase_eq]; have := u.isLt; omega), hMidData]
          exact hm.cur w hwVis
        · intro j hj5
          rw [htFrame _ (by have := u.isLt; omega), hMidData]
          exact hm.frame j hj5
  have hMeas0 : dfsMeas ref0 ≤ 2 * m + 1 := by
    unfold dfsMeas
    change 2 * (m - ref0.totalCurIdx) + 1 ≤ 2 * m + 1
    omega
  obtain ⟨refEnd, tEnd, steps, hStepsLe, hRun, hPost⟩ :=
    while_steps_budget (DfsMatch r s₀.data) dfsMeas dfsBudget Post hStep
      (2 * m + 1) ref0 (Phase.initial s₀) hMeas0 hMatch0
  rcases hPost with ⟨hInvEnd, hEmptyEnd, hConstsEnd, hVisEnd, hTinEnd, hToutEnd, hFrameEnd⟩
  have hBudBound : dfsBudget ref0 ≤ 56 * m + 30 := by
    unfold dfsBudget
    omega
  exact ⟨tEnd, steps, refEnd, hInvEnd, hEmptyEnd, Nat.le_trans hStepsLe hBudBound,
    hRun, hConstsEnd, hVisEnd, hTinEnd, hToutEnd, hFrameEnd⟩

def reducibleDfsPhases (h5 : 5 ≤ 2 ^ bits) : List (Phase L16) :=
  [dfsInitPhase h5, dfsLoopPhase]

def reducibleDfsPhase (h5 : 5 ≤ 2 ^ bits) : Phase L16 :=
  pipelinePhase (reducibleDfsPhases h5)

def reducibleDfsProgram (h5 : 5 ≤ 2 ^ bits) : Program L16 :=
  pipeline (reducibleDfsPhases h5)

theorem reducibleDfsPhase_code (h5 : 5 ≤ 2 ^ bits) :
    (reducibleDfsPhase (hi := hi) (hw := hw) h5).code = reducibleDfsProgram h5 :=
  pipelinePhase_code _

theorem run_reducibleDfsPhase (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : 5 * g.vertexCount + 1 ≤ workCap)
    (s₀ : State L16) :
    let n := g.vertexCount
    let m := g.arcCount
    let h5 : 5 ≤ 2 ^ bits := by
      have := Fin.pos r
      have := raw.cap_ge
      unfold rawDagInputCap at this
      omega
    ∃ (t : State L16) (states : List (State L16)) (steps : Nat)
      (T : RootedSearchTree g r) (vis : Fin n → Bool) (tin tout : Fin n → Nat),
      steps ≤ 12 * n + 56 * m + 60 ∧
      run (reducibleDfsProgram h5) input steps (Phase.initial s₀) = some ⟨t, steps⟩ ∧
      SuccessfulTrace (reducibleDfsProgram h5) input (Phase.initial s₀) states ⟨t, steps⟩ ∧
      tracePeakWords input states = inputCap + workCap + 16 ∧
      ConstRegs n m r.val t ∧
      (∀ v : Fin n, vis v = true ↔ g.InitiallyReachable r v) ∧
      (∀ v : Fin n, tin v < n ∧ tout v ≤ n) ∧
      (∀ v : Fin n, vis v = true → tin v < tout v) ∧
      (∀ u v : Fin n, g.InitiallyReachable r u → g.InitiallyReachable r v →
        (T.Ancestor v u ↔ tin v ≤ tin u ∧ tin u < tout v)) ∧
      (∀ v : Fin n, (t.data[visBase n + v.val]?).map Fin.val = some (if vis v then 1 else 0)) ∧
      (∀ v : Fin n, (t.data[tinBase n + v.val]?).map Fin.val = some (tin v)) ∧
      (∀ v : Fin n, (t.data[toutBase n + v.val]?).map Fin.val = some (tout v)) ∧
      (∀ j, 5 * n ≤ j → t.data[j]? = s₀.data[j]?) := by
  intro n m h5
  obtain ⟨s1, hr1, hc1, hr5_1, hr6_1, hvis1, htin1, htout1, hstk1, hcur1, hf1⟩ :=
    run_dfsInitPhase input raw workRoom s₀
  obtain ⟨s2, st2, refEnd, hInvEnd, hEmptyEnd, hst2, hr2, hc2, hvis2, htin2, htout2, hf2⟩ :=
    run_dfsLoopPhase input raw workRoom s1 hc1 hr5_1 hr6_1 hvis1 htin1 htout1 hstk1 hcur1
  have hPr : PhasesRun input (reducibleDfsPhases h5) s₀ (Phase.initial s2) ((12 * n + 23) + (st2 + 1)) :=
    .cons hr1 (.cons hr2 .nil)
  obtain ⟨tFinal, states, hRegsEq, hDataEq, hRunFinal, hTraceFinal, hPeakFinal⟩ := run_pipeline hPr
  have hKeepReg : ∀ regIdx : Fin 16, reg tFinal regIdx = reg s2 regIdx := fun regIdx => by
    change reg tFinal regIdx = reg (Phase.initial s2) regIdx
    exact reg_eq_of_regs_eq hRegsEq regIdx
  have hDataFinal : ∀ idx : Nat, tFinal.data[idx]? = s2.data[idx]? := fun idx => by
    change tFinal.data[idx]? = (Phase.initial s2).data[idx]?
    rw [hDataEq]
  let T := hInvEnd.toRootedSearchTree hEmptyEnd
  refine ⟨tFinal, states, (12 * n + 23) + (st2 + 1), T, refEnd.getVis, refEnd.getTin, refEnd.getTout,
    by omega, hRunFinal, hTraceFinal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [footprint, layout16] using hPeakFinal
  · exact ⟨(congrArg Fin.val (hKeepReg rZero)).trans hc2.zero,
      (congrArg Fin.val (hKeepReg rOne)).trans hc2.one,
      (congrArg Fin.val (hKeepReg rN)).trans hc2.nVal,
      (congrArg Fin.val (hKeepReg rM)).trans hc2.mVal,
      (congrArg Fin.val (hKeepReg rRoot)).trans hc2.rootVal⟩
  · exact hInvEnd.complete_vis_iff hEmptyEnd
  · intro v
    constructor
    · by_cases hv : refEnd.getVis v = true
      · exact Nat.lt_of_lt_of_le (hInvEnd.tin_lt_clk v hv) hInvEnd.clk_le
      · have hvf : refEnd.getVis v = false := by cases h : refEnd.getVis v <;> simp_all
        rw [hInvEnd.unvis_tin v hvf]; exact Fin.pos r
    · by_cases hv : refEnd.getVis v = true
      · have hvNot : v ∉ refEnd.stack := by rw [hEmptyEnd]; exact List.not_mem_nil
        exact Nat.le_trans (hInvEnd.tout_popped v hv hvNot).2 hInvEnd.clk_le
      · have hvf : refEnd.getVis v = false := by cases h : refEnd.getVis v <;> simp_all
        rw [hInvEnd.unvis_tout v hvf]; exact Nat.zero_le _
  · intro v hv
    have hvNot : v ∉ refEnd.stack := by rw [hEmptyEnd]; exact List.not_mem_nil
    exact (hInvEnd.tout_popped v hv hvNot).1
  · intro u v hu hv
    exact hInvEnd.ancestor_iff_intervals hEmptyEnd hu hv
  · intro v; rw [hDataFinal]; exact hvis2 v
  · intro v; rw [hDataFinal]; exact htin2 v
  · intro v; rw [hDataFinal]; exact htout2 v
  · intro j hj; rw [hDataFinal, hf2 j hj, hf1 j hj]

end DfsLoop

end PaperB.RamReducibleDFS
