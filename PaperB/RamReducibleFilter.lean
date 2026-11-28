module

public import PaperB.RamReducibleDFS
public import PaperB.OracleContract

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
M2b (Part 2): Deterministic Word-RAM retreat-arc filter (`reducibleFilterPhase`),
linked `reducibleDfsAndFilterProgram`, and reducible-flowgraph oracle lifting
for Paper B v1.4 Theorem 1.1.

Given `vis[0 .. n)`, `tin[0 .. n)`, `tout[0 .. n)` produced in `data[0 .. 3n)`
by `reducibleDfsPhase` and immutable `input.words` encoding `RawDagInput input g r`,
`reducibleFilterPhase` runs in `≤ 13 * n + 16 * m + 22` Word-RAM steps using only
workspace `[0 .. 6n + m + 5)`, emitting raw DAG CSR words for
`g' = g.filterArcs (keepOfIntervals vis tin tout)` into `data[5n .. 5n + 4 + n + g'.arcCount)`.

Linked with `reducibleDfsPhase`, `reducibleDfsAndFilterProgram` takes
`≤ 25 * n + 72 * m + 85` operations and `O(n + m)` peak live words, certifying
`g'.IsAcyclic`, `g'.arcCount ≤ g.arcCount`, `SurvivingPath` preservation for all
failure sets and targets, and `Dominates` preservation on any `g.IsReducibleFrom r`,
and lifts any `O((n + m) L)`-build / `O(1)`-query DAG oracle to reducible flowgraphs
(and hence to `g.IsAcyclic ∨ g.IsReducibleFrom r`).
-/

namespace PaperB.RamReducibleFilter

open PaperB
open PaperB.Machine (Word)
open PaperB.WordOps (add sub ltb add_no_wrap)
open PaperB.RamProgram
open PaperB.RamProgram.FixedROM
open PaperB.RamDagReach
open PaperB.RamReducibleDFS
open PaperB.Digraph

/-! ### 1. Pure Retreat-Arc Filter & CSR Correspondence -/

def keepOfIntervals {n : Nat} (vis : Fin n → Bool) (tin tout : Fin n → Nat)
    (u v : Fin n) : Bool :=
  decide (vis u = true ∧ ¬ (tin v ≤ tin u ∧ tin u < tout v))

theorem keepOfIntervals_correct {g : Digraph} {r : Fin g.vertexCount}
    (T : RootedSearchTree g r)
    (vis : Fin g.vertexCount → Bool) (tin tout : Fin g.vertexCount → Nat)
    (hVis : ∀ v, vis v = true ↔ g.InitiallyReachable r v)
    (hAnc : ∀ u v, g.InitiallyReachable r u → g.InitiallyReachable r v →
      (T.Ancestor v u ↔ tin v ≤ tin u ∧ tin u < tout v)) :
    ∀ u v : Fin g.vertexCount, g.HasArc u v →
      (keepOfIntervals vis tin tout u v = true ↔
        g.InitiallyReachable r u ∧ ¬ T.Ancestor v u) := by
  intro u v hArc
  simp only [keepOfIntervals, decide_eq_true_eq]
  constructor
  · rintro ⟨huVis, hNotInt⟩
    have huReach : g.InitiallyReachable r u := (hVis u).mp huVis
    have hvReach : g.InitiallyReachable r v := initiallyReachable_extend huReach hArc
    exact ⟨huReach, fun hAncVU => hNotInt ((hAnc u v huReach hvReach).mp hAncVU)⟩
  · rintro ⟨huReach, hNotAnc⟩
    have hvReach : g.InitiallyReachable r v := initiallyReachable_extend huReach hArc
    exact ⟨(hVis u).mpr huReach, fun hInt => hNotAnc ((hAnc u v huReach hvReach).mpr hInt)⟩

theorem filter_certifies_dag {g : Digraph} {r : Fin g.vertexCount}
    (T : RootedSearchTree g r) (red : g.IsReducibleFrom r)
    (vis : Fin g.vertexCount → Bool) (tin tout : Fin g.vertexCount → Nat)
    (hVis : ∀ v, vis v = true ↔ g.InitiallyReachable r v)
    (hAnc : ∀ u v, g.InitiallyReachable r u → g.InitiallyReachable r v →
      (T.Ancestor v u ↔ tin v ≤ tin u ∧ tin u < tout v)) :
    let keep := keepOfIntervals vis tin tout
    let g' := g.filterArcs keep
    g'.IsAcyclic ∧
    g'.arcCount ≤ g.arcCount ∧
    (∀ failed t, g'.SurvivingPath failed r t ↔ g.SurvivingPath failed r t) ∧
    (∀ d t, g'.Dominates r d t ↔ g.Dominates r d t) := by
  intro keep g'
  have hCorr := keepOfIntervals_correct T vis tin tout hVis hAnc
  have hMain := reduce_with_search_tree T red keep hCorr
  exact ⟨hMain.1, filterArcs_arcCount_le g keep, hMain.2,
    fun d t => reduce_with_search_tree_dominates T red keep hCorr d t⟩

theorem outArcs_filterArcs (g : Digraph) (keep : Fin g.vertexCount → Fin g.vertexCount → Bool)
    (u : Fin g.vertexCount) :
    (g.filterArcs keep).outArcs u = (g.outArcs u).filter (keep u) := by
  simp [Digraph.filterArcs, Digraph.outArcs]

theorem outPrefix_filterArcs_succ (g : Digraph)
    (keep : Fin g.vertexCount → Fin g.vertexCount → Bool) (u : Fin g.vertexCount) :
    outPrefix (g.filterArcs keep) (u.val + 1) =
      outPrefix (g.filterArcs keep) u.val + ((g.outArcs u).filter (keep u)).length := by
  rw [outPrefix_succ_lt (g.filterArcs keep) u, outArcs_filterArcs]; rfl

theorem list_take_filter_getElem? {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (cur j : Nat),
      j < ((xs.take cur).filter p).length →
      ((xs.take (cur + 1)).filter p)[j]? = ((xs.take cur).filter p)[j]?
  | xs, cur, j, hj => by
    by_cases hcur : cur < xs.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hcur, Option.toList_some, List.filter_append]
      rw [List.getElem?_append_left hj]
    · have hge : xs.length ≤ cur := Nat.le_of_not_lt hcur
      rw [List.take_of_length_le hge, List.take_of_length_le (by omega)]

theorem list_take_filter_step_true {α : Type} (p : α → Bool)
    (xs : List α) (cur : Nat) (hcur : cur < xs.length) (hp : p (xs[cur]'hcur) = true) :
    ((xs.take (cur + 1)).filter p).length = ((xs.take cur).filter p).length + 1 ∧
      ((xs.take (cur + 1)).filter p)[((xs.take cur).filter p).length]? = some (xs[cur]'hcur) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hcur, Option.toList_some, List.filter_append]
  simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil, List.length_append,
    List.length_cons, List.length_nil]
  refine ⟨trivial, ?_⟩
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem list_take_filter_step_false {α : Type} (p : α → Bool)
    (xs : List α) (cur : Nat) (hcur : cur < xs.length) (hp : p (xs[cur]'hcur) = false) :
    (xs.take (cur + 1)).filter p = (xs.take cur).filter p := by
  rw [List.take_add_one, List.getElem?_eq_getElem hcur, Option.toList_some, List.filter_append]
  simp [hp]

theorem list_filter_eq_nil_of_forall_false {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, hp => by
    simp [hp x, list_filter_eq_nil_of_forall_false p xs hp]

/-- Decode `k` vertex IDs starting at `data[base + start .. base + start + k)`. -/
def decodeTargetsAux {bits : Nat} (data : Array (Word bits)) (base n start : Nat) :
    Nat → Option (List (Fin n))
  | 0 => some []
  | k + 1 =>
    match data[base + start]? with
    | none => none
    | some w =>
      if hw : w.val < n then
        (decodeTargetsAux data base n (start + 1) k).map (⟨w.val, hw⟩ :: ·)
      else none

theorem decodeTargetsAux_eq_of_eq {bits : Nat} (data : Array (Word bits)) (base n : Nat)
    (xs : List (Fin n)) :
    ∀ (k start off : Nat) (hLen : off + k = xs.length),
      (∀ i : Nat, (hi : i < k) →
        (data[base + (start + i)]?).map Fin.val =
          some (xs[off + i]'(Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hi off) hLen)).val) →
      decodeTargetsAux data base n start k = some (xs.drop off)
  | 0, start, off, hLen, _ => by
    have hGe : xs.length ≤ off := by omega
    simp [decodeTargetsAux, List.drop_of_length_le hGe]
  | k + 1, start, off, hLen, hElems => by
    have h0 := hElems 0 (Nat.zero_lt_succ k)
    simp only [Nat.add_zero] at h0
    have hoffLt : off < xs.length := by omega
    let v : Fin n := xs[off]'hoffLt
    have hvLt : v.val < 2 ^ bits := by
      cases hget : data[base + start]? with
      | none => simp [hget] at h0
      | some w =>
        rw [hget, Option.map_some, Option.some.injEq] at h0
        dsimp only [v]; rw [← h0]; exact w.isLt
    have hWord : data[base + start]? = some ⟨v.val, hvLt⟩ := by
      cases hget : data[base + start]? with
      | none => simp [hget] at h0
      | some w =>
        rw [hget, Option.map_some, Option.some.injEq] at h0
        dsimp only [v]; congr 1; exact Fin.ext h0
    have hRec : decodeTargetsAux data base n (start + 1) k = some (xs.drop (off + 1)) := by
      apply decodeTargetsAux_eq_of_eq data base n xs k (start + 1) (off + 1) (by omega)
      intro i hi
      have h1 := hElems (i + 1) (by omega)
      have hIdx1 : start + (i + 1) = (start + 1) + i := by omega
      have hIdx2 : off + (i + 1) = (off + 1) + i := by omega
      simpa only [hIdx1, hIdx2] using h1
    simp only [decodeTargetsAux, hWord, dite_eq_left v.isLt, hRec, Option.map_some, Fin.eta]
    congr 1
    dsimp only [v]
    exact List.getElem_cons_drop hoffLt

/-- Reconstruct a `Digraph` directly from the filtered CSR slice in `data[5n ..)`. -/
def digraphOfRamData {bits : Nat} (data : Array (Word bits)) (n : Nat) : Option Digraph :=
  let rec buildList (u : Nat) : Option (List (Fin n)) :=
    if _hu : u < n then
      match data[5 * n + 3 + u]?, data[5 * n + 3 + (u + 1)]? with
      | some wStart, some wEnd =>
        if _hLe : wStart.val ≤ wEnd.val then
          decodeTargetsAux data (6 * n + 4) n wStart.val (wEnd.val - wStart.val)
        else none
      | _, _ => none
    else none
  let rec buildRows : Nat → Option (List (List (Fin n)))
    | 0 => some []
    | k + 1 =>
      match buildRows k, buildList k with
      | some rows, some row => some (rows ++ [row])
      | _, _ => none
  match buildRows n with
  | none => none
  | some rows =>
    if hSz : rows.toArray.size = n then
      some ⟨n, rows.toArray, hSz⟩
    else none

private theorem finRange_succ_last (k : Nat) :
    List.finRange (k + 1) =
      (List.finRange k).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨k, Nat.lt_succ_self k⟩] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.length_finRange] at hi1
    by_cases hik : i < k
    · simp [List.getElem_append_left, hik]
    · have hie : i = k := by omega
      subst hie
      simp

private theorem buildRows_eq {bits : Nat} (data : Array (Word bits)) (n : Nat)
    (outFn : Fin n → List (Fin n))
    (hRow : ∀ u : Fin n,
      (match data[5 * n + 3 + u.val]?, data[5 * n + 3 + (u.val + 1)]? with
       | some wStart, some wEnd =>
         if _hLe : wStart.val ≤ wEnd.val then
           decodeTargetsAux data (6 * n + 4) n wStart.val (wEnd.val - wStart.val)
         else none
       | _, _ => none) = some (outFn u)) :
    ∀ k : Nat, (hk : k ≤ n) →
      digraphOfRamData.buildRows data n k =
        some ((List.finRange k).map fun i => outFn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
  | 0, _ => rfl
  | k + 1, hk => by
    have hkLt : k < n := by omega
    have ih := buildRows_eq data n outFn hRow k (by omega)
    have hBuildList : digraphOfRamData.buildList data n k = some (outFn ⟨k, hkLt⟩) := by
      unfold digraphOfRamData.buildList
      rw [dite_eq_left hkLt]
      exact hRow ⟨k, hkLt⟩
    simp only [digraphOfRamData.buildRows, ih, hBuildList]
    congr 1
    rw [finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
    rfl

theorem digraphOfRamData_eq_of_csr {bits : Nat} (data : Array (Word bits)) (g' : Digraph)
    (hOff : ∀ u : Nat, u ≤ g'.vertexCount →
      (data[5 * g'.vertexCount + 3 + u]?).map Fin.val = some (outPrefix g' u))
    (hTarg : ∀ (u : Fin g'.vertexCount) (j : Nat) (hj : j < (g'.outArcs u).length),
      (data[6 * g'.vertexCount + 4 + outPrefix g' u.val + j]?).map Fin.val =
        some ((g'.outArcs u)[j]'hj).val) :
    digraphOfRamData data g'.vertexCount = some g' := by
  let n := g'.vertexCount
  have hRow : ∀ u : Fin n,
      (match data[5 * n + 3 + u.val]?, data[5 * n + 3 + (u.val + 1)]? with
       | some wStart, some wEnd =>
         if _hLe : wStart.val ≤ wEnd.val then
           decodeTargetsAux data (6 * n + 4) n wStart.val (wEnd.val - wStart.val)
         else none
       | _, _ => none) = some (g'.outArcs u) := by
    intro u
    have hs := hOff u.val (Nat.le_of_lt u.isLt)
    have he := hOff (u.val + 1) u.isLt
    cases hds : data[5 * n + 3 + u.val]? with
    | none => simp [n, hds] at hs
    | some ws =>
      cases hde : data[5 * n + 3 + (u.val + 1)]? with
      | none => simp [n, hde] at he
      | some we =>
        rw [hds, Option.map_some, Option.some.injEq] at hs
        rw [hde, Option.map_some, Option.some.injEq] at he
        have hDiff : we.val - ws.val = (g'.outArcs u).length := by
          rw [hs, he, outPrefix_succ_lt g' u]; omega
        have hLe : ws.val ≤ we.val := by
          rw [hs, he, outPrefix_succ_lt g' u]; omega
        simp only [dite_eq_left hLe, hDiff]
        have hDec := decodeTargetsAux_eq_of_eq data (6 * n + 4) n (g'.outArcs u)
          (g'.outArcs u).length ws.val 0 (Nat.zero_add _) (by
            intro i hi
            have hT := hTarg u i (by omega)
            simpa only [Nat.zero_add, hs, Nat.add_assoc] using hT)
        simpa [List.drop_zero] using hDec
  have hRows := buildRows_eq data n g'.outArcs hRow n (Nat.le_refl n)
  unfold digraphOfRamData
  dsimp only [n] at hRows
  rw [hRows]
  have hEqArr : ((List.finRange g'.vertexCount).map fun i => g'.outArcs ⟨i.val, i.isLt⟩).toArray = g'.adj := by
    apply Array.ext
    · simp [g'.adj_size]
    · intro i hi1 hi2
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_finRange]
      rfl
  dsimp only
  rw [dite_eq_left (by rw [hEqArr, g'.adj_size])]
  have hDigMk : ({ vertexCount := g'.vertexCount
                   adj := ((List.finRange g'.vertexCount).map fun i => g'.outArcs ⟨i.val, i.isLt⟩).toArray
                   adj_size := by rw [hEqArr, g'.adj_size] } : Digraph) = g' := by
    cases g'
    congr 1
  exact congrArg some hDigMk

/-! ### 2. Word-RAM Phase: `reducibleFilterPhase` -/

section FilterPhase

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L16" => layout16 bits inputCap workCap hi hw

def filterCode (h5 : 5 ≤ 2 ^ bits) : Program L16 :=
  #[.add r7 rN rN,
    .add r7 r7 r7,
    .add r7 r7 rN,
    .add r8 rN rN,
    .imm r13 ⟨4, by omega⟩,
    .add r9 r13 rN,
    .add r10 r7 rN,
    .add r10 r10 r13,
    .storeData r7 rN,
    .add r13 r7 rOne,
    .add r13 r13 rOne,
    .storeData r13 rRoot,
    .mov r5 rZero,
    .mov r6 rZero,
    .branchLt r5 rN 15 42,
    .imm r13 ⟨3, by omega⟩,
    .add r13 r13 r5,
    .add r14 r7 r13,
    .storeData r14 r6,
    .loadData r14 r5,
    .branchLt r14 rOne 40 21,
    .loadInput r11 r13,
    .add r13 r13 rOne,
    .loadInput r12 r13,
    .branchLt r11 r12 25 40,
    .add r13 r9 r11,
    .loadInput r13 r13,
    .add r14 rN r5,
    .loadData r14 r14,
    .add r15 rN r13,
    .loadData r15 r15,
    .branchLt r14 r15 35 32,
    .add r15 r8 r13,
    .loadData r15 r15,
    .branchLt r14 r15 38 35,
    .add r14 r10 r6,
    .storeData r14 r13,
    .add r6 r6 rOne,
    .add r11 r11 rOne,
    .goto 24,
    .add r5 r5 rOne,
    .goto 14,
    .imm r13 ⟨3, by omega⟩,
    .add r13 r13 r5,
    .add r13 r7 r13,
    .storeData r13 r6,
    .add r13 r7 rOne,
    .storeData r13 r6,
    .halt]

def reducibleFilterPhase (h5 : 5 ≤ 2 ^ bits) : Phase L16 :=
  Phase.ofLast (filterCode h5) 48 rfl rfl (by unfold filterCode; simp [nonHalt])

private theorem reducibleFilterPhase_size (h5 : 5 ≤ 2 ^ bits) :
    (reducibleFilterPhase (hi := hi) (hw := hw) h5).code.size = 49 := rfl

private structure FilterConsts (n m root : Nat) (s : State L16) : Prop where
  consts : ConstRegs n m root s
  outHdr : (reg s r7).val = 5 * n
  toutB : (reg s r8).val = 2 * n
  inTargB : (reg s r9).val = 4 + n
  outTargB : (reg s r10).val = 6 * n + 4

private structure FilterOuterInv (g : Digraph) (r : Fin g.vertexCount)
    (vis : Fin g.vertexCount → Bool) (tin tout : Fin g.vertexCount → Nat)
    (u : Nat) (s : State L16) : Prop where
  pc : s.pc = 14
  fc : FilterConsts g.vertexCount g.arcCount r.val s
  ule : u ≤ g.vertexCount
  r5_val : (reg s r5).val = u
  r6_val : (reg s r6).val = outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) u
  vis_mem : ∀ v : Fin g.vertexCount,
    (s.data[visBase g.vertexCount + v.val]?).map Fin.val = some (if vis v then 1 else 0)
  tin_mem : ∀ v : Fin g.vertexCount,
    (s.data[tinBase g.vertexCount + v.val]?).map Fin.val = some (tin v)
  tout_mem : ∀ v : Fin g.vertexCount,
    (s.data[toutBase g.vertexCount + v.val]?).map Fin.val = some (tout v)
  hdr_n : (s.data[5 * g.vertexCount + 0]?).map Fin.val = some g.vertexCount
  hdr_r : (s.data[5 * g.vertexCount + 2]?).map Fin.val = some r.val
  offs_done : ∀ x : Nat, x < u →
    (s.data[5 * g.vertexCount + 3 + x]?).map Fin.val =
      some (outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) x)
  targs_done : ∀ (x : Fin g.vertexCount), x.val < u →
    ∀ (j : Nat) (hj : j < ((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x).length),
      (s.data[6 * g.vertexCount + 4 +
        outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) x.val + j]?).map Fin.val =
        some (((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x)[j]'hj).val

private structure FilterInnerInv (g : Digraph) (r : Fin g.vertexCount)
    (vis : Fin g.vertexCount → Bool) (tin tout : Fin g.vertexCount → Nat)
    (u : Fin g.vertexCount) (cur : Nat) (s : State L16) : Prop where
  pc : s.pc = 24
  fc : FilterConsts g.vertexCount g.arcCount r.val s
  vis_u : vis u = true
  cur_le : cur ≤ (g.outArcs u).length
  r5_val : (reg s r5).val = u.val
  r11_val : (reg s r11).val = outPrefix g u.val + cur
  r12_val : (reg s r12).val = outPrefix g (u.val + 1)
  r6_val : (reg s r6).val =
    outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) u.val +
      (((g.outArcs u).take cur).filter (keepOfIntervals vis tin tout u)).length
  vis_mem : ∀ v : Fin g.vertexCount,
    (s.data[visBase g.vertexCount + v.val]?).map Fin.val = some (if vis v then 1 else 0)
  tin_mem : ∀ v : Fin g.vertexCount,
    (s.data[tinBase g.vertexCount + v.val]?).map Fin.val = some (tin v)
  tout_mem : ∀ v : Fin g.vertexCount,
    (s.data[toutBase g.vertexCount + v.val]?).map Fin.val = some (tout v)
  hdr_n : (s.data[5 * g.vertexCount + 0]?).map Fin.val = some g.vertexCount
  hdr_r : (s.data[5 * g.vertexCount + 2]?).map Fin.val = some r.val
  offs_done : ∀ x : Nat, x ≤ u.val →
    (s.data[5 * g.vertexCount + 3 + x]?).map Fin.val =
      some (outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) x)
  targs_prev : ∀ (x : Fin g.vertexCount), x.val < u.val →
    ∀ (j : Nat) (hj : j < ((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x).length),
      (s.data[6 * g.vertexCount + 4 +
        outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) x.val + j]?).map Fin.val =
        some (((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x)[j]'hj).val
  targs_cur :
    ∀ (j : Nat) (hj : j < (((g.outArcs u).take cur).filter (keepOfIntervals vis tin tout u)).length),
      (s.data[6 * g.vertexCount + 4 +
        outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) u.val + j]?).map Fin.val =
        some ((((g.outArcs u).take cur).filter (keepOfIntervals vis tin tout u))[j]'hj).val

private theorem filterConsts_of_keep {n m root : Nat} {s t : State L16}
    (hFC : FilterConsts n m root s)
    (hK : ∀ idx : Fin 16, idx = rZero ∨ idx = rOne ∨ idx = rN ∨ idx = rM ∨ idx = rRoot ∨
      idx = r7 ∨ idx = r8 ∨ idx = r9 ∨ idx = r10 → reg t idx = reg s idx) :
    FilterConsts n m root t :=
  ⟨⟨(congrArg Fin.val (hK rZero (Or.inl rfl))).trans hFC.consts.zero,
    (congrArg Fin.val (hK rOne (Or.inr (Or.inl rfl)))).trans hFC.consts.one,
    (congrArg Fin.val (hK rN (Or.inr (Or.inr (Or.inl rfl))))).trans hFC.consts.nVal,
    (congrArg Fin.val (hK rM (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hFC.consts.mVal,
    (congrArg Fin.val (hK rRoot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hFC.consts.rootVal⟩,
   (congrArg Fin.val (hK r7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans hFC.outHdr,
   (congrArg Fin.val (hK r8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))).trans hFC.toutB,
   (congrArg Fin.val (hK r9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))).trans hFC.inTargB,
   (congrArg Fin.val (hK r10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))).trans hFC.outTargB⟩

private theorem filterInit_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : reducibleWorkCap g.vertexCount g.arcCount ≤ workCap)
    (h5 : 5 ≤ 2 ^ bits) {vis : Fin g.vertexCount → Bool} {tin tout : Fin g.vertexCount → Nat}
    (s₀ : State L16) (hc0 : ConstRegs g.vertexCount g.arcCount r.val s₀)
    (hVis : ∀ v : Fin g.vertexCount,
      (s₀.data[visBase g.vertexCount + v.val]?).map Fin.val = some (if vis v then 1 else 0))
    (hTin : ∀ v : Fin g.vertexCount,
      (s₀.data[tinBase g.vertexCount + v.val]?).map Fin.val = some (tin v))
    (hTout : ∀ v : Fin g.vertexCount,
      (s₀.data[toutBase g.vertexCount + v.val]?).map Fin.val = some (tout v)) :
    let code : Program L16 := (reducibleFilterPhase h5).code
    ∃ t : State L16,
      Steps code input 14 (Phase.initial s₀) t ∧
      FilterOuterInv g r vis tin tout 0 t := by
  intro code
  let n := g.vertexCount
  let m := g.arcCount
  have hSz : code.size = 49 := reducibleFilterPhase_size h5
  have hCap := raw.cap_ge
  unfold rawDagInputCap reducibleWorkCap at *
  have hWrkBits : 6 * n + m + 5 ≤ 2 ^ bits := Nat.le_trans workRoom hw
  have hrPos : 0 < n := Fin.pos r
  let s := Phase.initial s₀
  have h0pc : s.pc = 0 := rfl
  have hcS : ConstRegs n m r.val s :=
    ⟨hc0.zero, hc0.one, hc0.nVal, hc0.mVal, hc0.rootVal⟩
  -- 0: add r7 rN rN
  obtain ⟨s1, hs0, h1pc, h1v, h1o, h1d⟩ := step_add16 (input := input)
    (s := s) (code := code) rfl (by rw [hSz, h0pc]; decide)
  have h1_7 : (reg s1 r7).val = 2 * n := by
    rw [h1v, add_no_wrap _ _ (by rw [hcS.nVal]; omega), hcS.nVal]; omega
  -- 1: add r7 r7 r7
  obtain ⟨s2, hs1, h2pc, h2v, h2o, h2d⟩ := step_add16 (input := input)
    (s := s1) (code := code) (by rw [h1pc, h0pc]; rfl) (by rw [hSz, h1pc, h0pc]; decide)
  have h2_7 : (reg s2 r7).val = 4 * n := by
    rw [h2v, add_no_wrap _ _ (by rw [h1_7]; omega), h1_7]; omega
  -- 2: add r7 r7 rN
  obtain ⟨s3, hs2, h3pc, h3v, h3o, h3d⟩ := step_add16 (input := input)
    (s := s2) (code := code) (by rw [h2pc, h1pc, h0pc]; rfl) (by rw [hSz, h2pc, h1pc, h0pc]; decide)
  have h3_n : (reg s2 rN).val = n := by rw [h2o _ (by decide), h1o _ (by decide)]; exact hcS.nVal
  have h3_7 : (reg s3 r7).val = 5 * n := by
    rw [h3v, add_no_wrap _ _ (by rw [h2_7, h3_n]; omega), h2_7, h3_n]; omega
  -- 3: add r8 rN rN
  obtain ⟨s4, hs3, h4pc, h4v, h4o, h4d⟩ := step_add16 (input := input)
    (s := s3) (code := code) (by rw [h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h3pc, h2pc, h1pc, h0pc]; decide)
  have h4_n : (reg s3 rN).val = n := by rw [h3o _ (by decide), h3_n]
  have h4_8 : (reg s4 r8).val = 2 * n := by
    rw [h4v, add_no_wrap _ _ (by rw [h4_n]; omega), h4_n]; omega
  -- 4: imm r13 4
  obtain ⟨s5, hs4, h5pc, h5v, h5o, h5d⟩ := step_imm16 (input := input)
    (s := s4) (code := code) (by rw [h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
  have h5_13 : (reg s5 r13).val = 4 := by rw [h5v]
  -- 5: add r9 r13 rN
  obtain ⟨s6, hs5, h6pc, h6v, h6o, h6d⟩ := step_add16 (input := input)
    (s := s5) (code := code) (by rw [h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
  have h5_n : (reg s5 rN).val = n := by
    rw [h5o _ (by decide), h4o _ (by decide), h4_n]
  have h6_9 : (reg s6 r9).val = 4 + n := by
    rw [h6v, add_no_wrap _ _ (by rw [h5_13, h5_n]; omega), h5_13, h5_n]
  -- 6: add r10 r7 rN
  obtain ⟨s7, hs6, h7pc, h7v, h7o, h7d⟩ := step_add16 (input := input)
    (s := s6) (code := code) (by rw [h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
  have h6_7 : (reg s6 r7).val = 5 * n := by
    rw [h6o _ (by decide), h5o _ (by decide), h4o _ (by decide), h3_7]
  have h6_n : (reg s6 rN).val = n := by rw [h6o _ (by decide), h5_n]
  have h7_10 : (reg s7 r10).val = 6 * n := by
    rw [h7v, add_no_wrap _ _ (by rw [h6_7, h6_n]; omega), h6_7, h6_n]; omega
  -- 7: add r10 r10 r13
  obtain ⟨s8, hs7, h8pc, h8v, h8o, h8d⟩ := step_add16 (input := input)
    (s := s7) (code := code) (by rw [h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
  have h7_13 : (reg s7 r13).val = 4 := by rw [h7o _ (by decide), h6o _ (by decide), h5_13]
  have h8_10 : (reg s8 r10).val = 6 * n + 4 := by
    rw [h8v, add_no_wrap _ _ (by rw [h7_10, h7_13]; omega), h7_10, h7_13]
  have h8_7 : (reg s8 r7).val = 5 * n := by
    rw [h8o _ (by decide), h7o _ (by decide), h6_7]
  have hs8Bound : (reg s8 r7).val < s8.data.size := by
    rw [s8.data_size, h8_7]; change 5 * n < workCap; omega
  -- 8: storeData r7 rN
  obtain ⟨s9, hs8, h9pc, h9regs, h9data⟩ := step_storeData16 (input := input)
    (s := s8) (code := code) (by rw [h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide) hs8Bound
  have h9_7 : (reg s9 r7).val = 5 * n := by rw [reg_eq_of_regs_eq h9regs r7, h8_7]
  have h9_1 : (reg s9 rOne).val = 1 := by
    rw [reg_eq_of_regs_eq h9regs rOne, h8o _ (by decide), h7o _ (by decide), h6o _ (by decide),
      h5o _ (by decide), h4o _ (by decide), h3o _ (by decide), h2o _ (by decide),
      h1o _ (by decide), hcS.one]
  -- 9: add r13 r7 rOne
  obtain ⟨s10, hs9, h10pc, h10v, h10o, h10d⟩ := step_add16 (input := input)
    (s := s9) (code := code) (by rw [h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
  have h10_13 : (reg s10 r13).val = 5 * n + 1 := by
    rw [h10v, add_no_wrap _ _ (by rw [h9_7, h9_1]; omega), h9_7, h9_1]
  have h10_1 : (reg s10 rOne).val = 1 := by rw [h10o _ (by decide), h9_1]
  -- 10: add r13 r13 rOne
  obtain ⟨s11, hs10, h11pc, h11v, h11o, h11d⟩ := step_add16 (input := input)
    (s := s10) (code := code) (by rw [h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
  have h11_13 : (reg s11 r13).val = 5 * n + 2 := by
    rw [h11v, add_no_wrap _ _ (by rw [h10_13, h10_1]; omega), h10_13, h10_1]
  have hs11Bound : (reg s11 r13).val < s11.data.size := by
    rw [s11.data_size, h11_13]; change 5 * n + 2 < workCap; omega
  -- 11: storeData r13 rRoot
  obtain ⟨s12, hs11, h12pc, h12regs, h12data⟩ := step_storeData16 (input := input)
    (s := s11) (code := code)
    (by rw [h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
    hs11Bound
  -- 12: mov r5 rZero
  obtain ⟨s13, hs12, h13pc, h13v, h13o, h13d⟩ := step_mov16 (input := input)
    (s := s12) (code := code)
    (by rw [h12pc, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h12pc, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
  -- 13: mov r6 rZero
  obtain ⟨s14, hs13, h14pc, h14v, h14o, h14d⟩ := step_mov16 (input := input)
    (s := s13) (code := code)
    (by rw [h13pc, h12pc, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; rfl)
    (by rw [hSz, h13pc, h12pc, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc, h0pc]; decide)
  have hSteps : Steps code input 14 s s14 :=
    Steps.cons hs0 (Steps.cons hs1 (Steps.cons hs2 (Steps.cons hs3 (Steps.cons hs4
      (Steps.cons hs5 (Steps.cons hs6 (Steps.cons hs7 (Steps.cons hs8 (Steps.cons hs9
      (Steps.cons hs10 (Steps.cons hs11 (Steps.cons hs12 (Steps.cons hs13 (Steps.zero s14))))))))))))))
  have hKeep (idx : Fin 16) (hn5 : idx ≠ r5) (hn6 : idx ≠ r6) (hn7 : idx ≠ r7)
      (hn8 : idx ≠ r8) (hn9 : idx ≠ r9) (hn10 : idx ≠ r10) (hn13 : idx ≠ r13) :
      reg s14 idx = reg s idx := by
    rw [h14o _ hn6, h13o _ hn5, reg_eq_of_regs_eq h12regs idx, h11o _ hn13, h10o _ hn13,
      reg_eq_of_regs_eq h9regs idx, h8o _ hn10, h7o _ hn10, h6o _ hn9, h5o _ hn13,
      h4o _ hn8, h3o _ hn7, h2o _ hn7, h1o _ hn7]
  have hFC : FilterConsts n m r.val s14 :=
    ⟨⟨(congrArg Fin.val (hKeep rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hcS.zero,
      (congrArg Fin.val (hKeep rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hcS.one,
      (congrArg Fin.val (hKeep rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hcS.nVal,
      (congrArg Fin.val (hKeep rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hcS.mVal,
      (congrArg Fin.val (hKeep rRoot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hcS.rootVal⟩,
     by rw [h14o _ (by decide), h13o _ (by decide), reg_eq_of_regs_eq h12regs r7,
          h11o _ (by decide), h10o _ (by decide), h9_7],
     by rw [h14o _ (by decide), h13o _ (by decide), reg_eq_of_regs_eq h12regs r8,
          h11o _ (by decide), h10o _ (by decide), reg_eq_of_regs_eq h9regs r8,
          h8o _ (by decide), h7o _ (by decide), h6o _ (by decide), h5o _ (by decide), h4_8],
     by rw [h14o _ (by decide), h13o _ (by decide), reg_eq_of_regs_eq h12regs r9,
          h11o _ (by decide), h10o _ (by decide), reg_eq_of_regs_eq h9regs r9,
          h8o _ (by decide), h7o _ (by decide), h6_9],
     by rw [h14o _ (by decide), h13o _ (by decide), reg_eq_of_regs_eq h12regs r10,
          h11o _ (by decide), h10o _ (by decide), reg_eq_of_regs_eq h9regs r10, h8_10]⟩
  have hs8_n : (reg s8 rN).val = n := by
    rw [h8o _ (by decide), h7o _ (by decide), h6_n]
  have hs11_rt : (reg s11 rRoot).val = r.val := by
    rw [h11o _ (by decide), h10o _ (by decide), reg_eq_of_regs_eq h9regs rRoot,
      h8o _ (by decide), h7o _ (by decide), h6o _ (by decide), h5o _ (by decide),
      h4o _ (by decide), h3o _ (by decide), h2o _ (by decide), h1o _ (by decide), hcS.rootVal]
  have hData14 : s14.data =
      (s₀.data.set (5 * n) (reg s8 rN) (by rw [s₀.data_size]; change 5 * n < workCap; omega)).set
        (5 * n + 2) (reg s11 rRoot)
        (by rw [Array.size_set, s₀.data_size]; change 5 * n + 2 < workCap; omega) := by
    simp only [h14d, h13d, h12data, h11d, h10d, h9data, h8d, h7d, h6d, h5d, h4d, h3d, h2d, h1d,
      h8_7, h11_13]
    rfl
  refine ⟨s14, hSteps, ?_⟩
  refine ⟨by rw [h14pc, h13pc, h12pc, h11pc, h10pc, h9pc, h8pc, h7pc, h6pc, h5pc, h4pc, h3pc, h2pc, h1pc]; rfl,
    hFC, Nat.zero_le n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h14o _ (by decide), h13v, reg_eq_of_regs_eq h12regs rZero, h11o _ (by decide),
      h10o _ (by decide), reg_eq_of_regs_eq h9regs rZero, h8o _ (by decide), h7o _ (by decide),
      h6o _ (by decide), h5o _ (by decide), h4o _ (by decide), h3o _ (by decide), h2o _ (by decide),
      h1o _ (by decide), hcS.zero]
  · rw [h14v, h13o _ (by decide), reg_eq_of_regs_eq h12regs rZero, h11o _ (by decide),
      h10o _ (by decide), reg_eq_of_regs_eq h9regs rZero, h8o _ (by decide), h7o _ (by decide),
      h6o _ (by decide), h5o _ (by decide), h4o _ (by decide), h3o _ (by decide), h2o _ (by decide),
      h1o _ (by decide), hcS.zero]
    rfl
  · intro v
    simp only [visBase_eq, Nat.zero_add, hData14]
    rw [Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_ne _ (by have := v.isLt; omega)]
    simpa [visBase_eq] using hVis v
  · intro v
    simp only [tinBase_eq, hData14]
    rw [Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_ne _ (by have := v.isLt; omega)]
    simpa [tinBase_eq] using hTin v
  · intro v
    simp only [toutBase_eq, hData14]
    rw [Array.getElem?_set_ne _ (by have := v.isLt; omega),
      Array.getElem?_set_ne _ (by have := v.isLt; omega)]
    simpa [toutBase_eq] using hTout v
  · rw [hData14, Array.getElem?_set_ne _ (by omega)]; dsimp only [n]; rw [Nat.add_zero, Array.getElem?_set_self, Option.map_some, hs8_n]
  · rw [hData14, Array.getElem?_set_self, Option.map_some, hs11_rt]
  · intro x hx; omega
  · intro x hx; omega

private theorem filterInnerAdvance_steps (input : Input L16) (h5 : 5 ≤ 2 ^ bits)
    {s38 : State L16} (hpc38 : s38.pc = 38) (hOne : (reg s38 rOne).val = 1)
    (hNoWrap : (reg s38 r11).val + 1 < 2 ^ bits) :
    let code : Program L16 := (reducibleFilterPhase h5).code
    ∃ t : State L16,
      Steps code input 2 s38 t ∧
      t.pc = 24 ∧
      (reg t r11).val = (reg s38 r11).val + 1 ∧
      (∀ idx : Fin 16, idx ≠ r11 → reg t idx = reg s38 idx) ∧
      t.data = s38.data := by
  intro code
  have hSz : code.size = 49 := reducibleFilterPhase_size h5
  obtain ⟨s39, hs38, h39pc, h39v, h39o, h39d⟩ := step_add16 (input := input)
    (s := s38) (code := code) (by rw [hpc38]; rfl)
    (by rw [hSz, hpc38]; change 38 + 1 < 49; decide)
  let t : State L16 := { s39 with pc := 24 }
  have hs39 : step code input s39 = some (.next t) :=
    step_goto_at (by rw [h39pc, hpc38]; rfl) (by rw [hSz]; decide)
  refine ⟨t, Steps.cons hs38 (Steps.cons hs39 (Steps.zero t)), rfl, ?_, ?_, h39d⟩
  · change (reg s39 r11).val = (reg s38 r11).val + 1
    rw [h39v, add_no_wrap _ _ (by rw [hOne]; exact hNoWrap), hOne]
  · intro idx hne
    change reg s39 idx = reg s38 idx
    exact h39o idx hne

private theorem filterInnerKeep_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (workRoom : reducibleWorkCap g.vertexCount g.arcCount ≤ workCap)
    (h5 : 5 ≤ 2 ^ bits) {vis : Fin g.vertexCount → Bool} {tin tout : Fin g.vertexCount → Nat}
    {u : Fin g.vertexCount} {cur : Nat} (hcur : cur < (g.outArcs u).length)
    (hKeepTrue : keepOfIntervals vis tin tout u ((g.outArcs u)[cur]'hcur) = true)
    {s : State L16} (hInv : FilterInnerInv g r vis tin tout u cur s)
    {s35 : State L16} (hpc35 : s35.pc = 35) (hData35 : s35.data = s.data)
    (hKeep35 : ∀ idx : Fin 16, idx ≠ r13 → idx ≠ r14 → idx ≠ r15 → reg s35 idx = reg s idx)
    (hr13_35 : (reg s35 r13).val = ((g.outArcs u)[cur]'hcur).val) :
    let code : Program L16 := (reducibleFilterPhase h5).code
    ∃ t : State L16,
      Steps code input 5 s35 t ∧
      FilterInnerInv g r vis tin tout u (cur + 1) t := by
  intro code
  let keep := keepOfIntervals vis tin tout
  let g' := g.filterArcs keep
  let n := g.vertexCount
  let m := g.arcCount
  let v := (g.outArcs u)[cur]'hcur
  have hSz : code.size = 49 := reducibleFilterPhase_size h5
  have hWrkBits : 6 * n + m + 5 ≤ 2 ^ bits := Nat.le_trans workRoom hw
  have hG'Arc : g'.arcCount ≤ m := filterArcs_arcCount_le g keep
  have hPrefStep := list_take_filter_step_true (keep u) (g.outArcs u) cur hcur hKeepTrue
  have hPrefLenLe : (((g.outArcs u).take (cur + 1)).filter (keep u)).length ≤ (g'.outArcs u).length := by
    rw [outArcs_filterArcs]
    exact List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist _ _))
  have hOutULe : outPrefix g' u.val + (g'.outArcs u).length ≤ g'.arcCount := by
    rw [← outPrefix_succ_lt g' u]
    have h1 : outPrefix g' (u.val + 1) ≤ outPrefix g' g'.vertexCount :=
      outPrefix_mono g' (show u.val + 1 ≤ n by exact u.isLt)
    rwa [outPrefix_vertexCount] at h1
  have hCursorLtM : (reg s r6).val < m := by
    rw [hInv.r6_val]; dsimp only [g', keep] at *; omega
  have h35_10 : (reg s35 r10).val = 6 * n + 4 := by
    rw [hKeep35 r10 (by decide) (by decide) (by decide)]; exact hInv.fc.outTargB
  have h35_6 : (reg s35 r6).val = (reg s r6).val := by
    rw [hKeep35 r6 (by decide) (by decide) (by decide)]
  -- 35: add r14 r10 r6
  obtain ⟨s36, hs35, h36pc, h36v, h36o, h36d⟩ := step_add16 (input := input)
    (s := s35) (code := code) (by rw [hpc35]; rfl)
    (by rw [hSz, hpc35]; change 35 + 1 < 49; decide)
  have h36_14 : (reg s36 r14).val = 6 * n + 4 + (reg s r6).val := by
    rw [h36v, add_no_wrap _ _ (by rw [h35_10, h35_6]; omega), h35_10, h35_6]
  have hs36Bound : (reg s36 r14).val < s36.data.size := by
    rw [s36.data_size, h36_14]; change 6 * n + 4 + (reg s r6).val < workCap
    unfold reducibleWorkCap at workRoom; omega
  -- 36: storeData r14 r13
  obtain ⟨s37, hs36, h37pc, h37regs, h37data⟩ := step_storeData16 (input := input)
    (s := s36) (code := code) (by rw [h36pc, hpc35]; rfl)
    (by rw [hSz, h36pc, hpc35]; change 36 + 1 < 49; decide) hs36Bound
  have h37_6 : (reg s37 r6).val = (reg s r6).val := by
    rw [reg_eq_of_regs_eq h37regs r6, h36o _ (by decide), h35_6]
  have h37_1 : (reg s37 rOne).val = 1 := by
    rw [reg_eq_of_regs_eq h37regs rOne, h36o _ (by decide),
      hKeep35 rOne (by decide) (by decide) (by decide), hInv.fc.consts.one]
  -- 37: add r6 r6 rOne
  obtain ⟨s38, hs37, h38pc, h38v, h38o, h38d⟩ := step_add16 (input := input)
    (s := s37) (code := code) (by rw [h37pc, h36pc, hpc35]; rfl)
    (by rw [hSz, h37pc, h36pc, hpc35]; change 37 + 1 < 49; decide)
  have h38_6 : (reg s38 r6).val = (reg s r6).val + 1 := by
    rw [h38v, add_no_wrap _ _ (by rw [h37_6, h37_1]; omega), h37_6, h37_1]
  have h38_1 : (reg s38 rOne).val = 1 := by rw [h38o _ (by decide), h37_1]
  have h38_11 : (reg s38 r11).val = outPrefix g u.val + cur := by
    rw [h38o _ (by decide), reg_eq_of_regs_eq h37regs r11, h36o _ (by decide),
      hKeep35 r11 (by decide) (by decide) (by decide), hInv.r11_val]
  have hStopLe : outPrefix g (u.val + 1) ≤ m := by
    have h1 := outPrefix_mono g (show u.val + 1 ≤ n by exact u.isLt)
    rwa [outPrefix_vertexCount] at h1
  have hCurLtStop : outPrefix g u.val + cur < outPrefix g (u.val + 1) := by
    rw [outPrefix_succ_lt g u]; omega
  obtain ⟨t, hAdv, htpc, htr11, htKeep, htdata⟩ :=
    filterInnerAdvance_steps input h5 (by rw [h38pc, h37pc, h36pc, hpc35]) h38_1
      (by rw [h38_11]; omega)
  have hSteps : Steps code input 5 s35 t :=
    Steps.cons hs35 (Steps.cons hs36 (Steps.cons hs37 hAdv))
  have hKeepAll (idx : Fin 16) (hn6 : idx ≠ r6) (hn11 : idx ≠ r11)
      (hn13 : idx ≠ r13) (hn14 : idx ≠ r14) (hn15 : idx ≠ r15) :
      reg t idx = reg s idx := by
    rw [htKeep idx hn11, h38o idx hn6, reg_eq_of_regs_eq h37regs idx, h36o idx hn14,
      hKeep35 idx hn13 hn14 hn15]
  have hDataT : t.data = s.data.set (6 * n + 4 + (reg s r6).val) (reg s36 r13)
      (by rw [s.data_size]; change 6 * n + 4 + (reg s r6).val < workCap; unfold reducibleWorkCap at workRoom; have := hCursorLtM; omega) := by
    simp only [htdata, h38d, h37data, h36d, hData35, h36_14]
  have hs36_13 : (reg s36 r13).val = v.val := by
    rw [h36o _ (by decide), hr13_35]
  refine ⟨t, hSteps, ?_⟩
  refine ⟨htpc, filterConsts_of_keep hInv.fc (fun idx h => by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hKeepAll _ (by decide) (by decide) (by decide) (by decide) (by decide)),
    hInv.vis_u, hcur, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hKeepAll r5 (by decide) (by decide) (by decide) (by decide) (by decide), hInv.r5_val]
  · rw [htr11, h38_11, Nat.add_assoc]
  · rw [hKeepAll r12 (by decide) (by decide) (by decide) (by decide) (by decide), hInv.r12_val]
  · rw [htKeep r6 (by decide), h38_6, hInv.r6_val]
    dsimp only [keep] at hPrefStep
    rw [hPrefStep.1, Nat.add_assoc]
  · intro w
    rw [hDataT, Array.getElem?_set_ne _ (by simp [visBase_eq]; have := w.isLt; omega)]
    exact hInv.vis_mem w
  · intro w
    rw [hDataT, Array.getElem?_set_ne _ (by simp [tinBase_eq]; have := w.isLt; omega)]
    exact hInv.tin_mem w
  · intro w
    rw [hDataT, Array.getElem?_set_ne _ (by simp [toutBase_eq]; have := w.isLt; omega)]
    exact hInv.tout_mem w
  · rw [hDataT, Array.getElem?_set_ne _ (by omega)]
    exact hInv.hdr_n
  · rw [hDataT, Array.getElem?_set_ne _ (by omega)]
    exact hInv.hdr_r
  · intro x hx
    rw [hDataT, Array.getElem?_set_ne _ (by omega)]
    exact hInv.offs_done x hx
  · intro x hx j hj
    have hxLe : outPrefix g' (x.val + 1) ≤ outPrefix g' u.val := outPrefix_mono g' hx
    have hj' : j < (g'.outArcs x).length := hj
    have hjLe : outPrefix g' x.val + j < outPrefix g' u.val := by
      rw [outPrefix_succ_lt g' x] at hxLe; omega
    rw [hDataT, Array.getElem?_set_ne _ (by rw [hInv.r6_val]; dsimp only [g', keep] at *; omega)]
    exact hInv.targs_prev x hx j hj
  · intro j hj
    dsimp only [keep] at hPrefStep
    have hjLen : j < (((g.outArcs u).take cur).filter (keepOfIntervals vis tin tout u)).length + 1 :=
      hPrefStep.1 ▸ hj
    by_cases hlast : j = (((g.outArcs u).take cur).filter (keepOfIntervals vis tin tout u)).length
    · subst hlast
      have hIdxEq : 6 * n + 4 + outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) u.val +
          (((g.outArcs u).take cur).filter (keepOfIntervals vis tin tout u)).length =
          6 * n + 4 + (reg s r6).val := by rw [hInv.r6_val]; omega
      rw [hDataT, hIdxEq, Array.getElem?_set_self, Option.map_some, hs36_13]
      have hElem := hPrefStep.2
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hElem
      exact congrArg some (congrArg Fin.val hElem).symm
    · have hjOld : j < (((g.outArcs u).take cur).filter (keepOfIntervals vis tin tout u)).length := by omega
      rw [hDataT, Array.getElem?_set_ne _ (by rw [hInv.r6_val]; dsimp only [g', keep] at *; omega)]
      have hPres := hInv.targs_cur j hjOld
      have hElemEq := list_take_filter_getElem? (keepOfIntervals vis tin tout u) (g.outArcs u) cur j hjOld
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjOld, Option.some.injEq] at hElemEq
      simpa only [← hElemEq] using hPres

private theorem filterInnerStep_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : reducibleWorkCap g.vertexCount g.arcCount ≤ workCap)
    (h5 : 5 ≤ 2 ^ bits) {vis : Fin g.vertexCount → Bool} {tin tout : Fin g.vertexCount → Nat}
    {u : Fin g.vertexCount} {cur : Nat} (hcur : cur < (g.outArcs u).length)
    {s : State L16} (hInv : FilterInnerInv g r vis tin tout u cur s) :
    let code : Program L16 := (reducibleFilterPhase h5).code
    ∃ (k : Nat) (t : State L16),
      k ≤ 16 ∧ Steps code input k s t ∧ FilterInnerInv g r vis tin tout u (cur + 1) t := by
  intro code
  let keep := keepOfIntervals vis tin tout
  let n := g.vertexCount
  let m := g.arcCount
  have hSz : code.size = 49 := reducibleFilterPhase_size h5
  have hCap := raw.cap_ge
  unfold rawDagInputCap reducibleWorkCap at *
  have hWrkBits : 6 * n + m + 5 ≤ 2 ^ bits := Nat.le_trans workRoom hw
  have hnLt : n < 2 ^ bits := by omega
  have hStopLe : outPrefix g (u.val + 1) ≤ m := by
    have h1 := outPrefix_mono g (show u.val + 1 ≤ n by exact u.isLt)
    rwa [outPrefix_vertexCount] at h1
  have hCurLtStop : outPrefix g u.val + cur < outPrefix g (u.val + 1) := by
    rw [outPrefix_succ_lt g u]; omega
  -- 24: branchLt r11 r12 25 40 (takes true branch 25)
  have hCmp24 : ltb (reg s r11) (reg s r12) = true :=
    branchLt_true (by rw [hInv.r11_val, hInv.r12_val]; exact hCurLtStop)
  let s25 : State L16 := { s with pc := 25 }
  have hs24 : step code input s = some (.next s25) := by
    have hf : code[s.pc]? = some (.branchLt r11 r12 25 40) := by rw [hInv.pc]; rfl
    simpa only [s25, hCmp24, ite_true] using
      step_branchLt_at (input := input) hf (by rw [hSz, hCmp24]; decide)
  -- 25: add r13 r9 r11
  obtain ⟨s26, hs25, h26pc, h26v, h26o, h26d⟩ := step_add16 (input := input)
    (s := s25) (code := code) rfl (by rw [hSz]; change 25 + 1 < 49; decide)
  have h26_13 : (reg s26 r13).val = 4 + n + (outPrefix g u.val + cur) := by
    have h9 : (reg s25 r9).val = 4 + n := hInv.fc.inTargB
    have h11 : (reg s25 r11).val = outPrefix g u.val + cur := hInv.r11_val
    rw [h26v, add_no_wrap _ _ (by rw [h9, h11]; omega), h9, h11]
  -- 26: loadInput r13 r13
  let v : Fin n := (g.outArcs u)[cur]'hcur
  have hvWord : input.words[(reg s26 r13).val]? = some ⟨v.val, Nat.lt_trans v.isLt hnLt⟩ := by
    rw [h26_13, ← Nat.add_assoc]
    exact rawDagInput_outTarget_eq raw u cur hcur hnLt
  obtain ⟨s27, hs26, h27pc, h27v, h27o, h27d⟩ := step_loadInput16 (input := input)
    (s := s26) (code := code) (by rw [h26pc]; rfl)
    (by rw [hSz, h26pc]; change 26 + 1 < 49; decide) hvWord
  have h27_13 : (reg s27 r13).val = v.val := by rw [h27v]
  -- 27: add r14 rN r5
  obtain ⟨s28, hs27, h28pc, h28v, h28o, h28d⟩ := step_add16 (input := input)
    (s := s27) (code := code) (by rw [h27pc, h26pc]; rfl)
    (by rw [hSz, h27pc, h26pc]; change 27 + 1 < 49; decide)
  have h27_n : (reg s27 rN).val = n := by
    rw [h27o _ (by decide), h26o _ (by decide)]; exact hInv.fc.consts.nVal
  have h27_5 : (reg s27 r5).val = u.val := by
    rw [h27o _ (by decide), h26o _ (by decide)]; exact hInv.r5_val
  have h28_14 : (reg s28 r14).val = n + u.val := by
    rw [h28v, add_no_wrap _ _ (by rw [h27_n, h27_5]; have := u.isLt; omega), h27_n, h27_5]
  -- 28: loadData r14 r14 (`tin[u]`)
  have hTinUBits : tin u < 2 ^ bits := by
    have ht := hInv.tin_mem u
    simp only [tinBase_eq] at ht
    cases hget : s.data[n + u.val]? with
    | none => rw [hget] at ht; cases ht
    | some w => rw [hget, Option.map_some, Option.some.injEq] at ht; rw [← ht]; exact w.isLt
  have hTinUMem : s28.data[(reg s28 r14).val]? = some ⟨tin u, hTinUBits⟩ := by
    rw [h28d, h27d, h26d, h28_14]
    exact word_val_eq_of_map (by simpa [tinBase_eq] using hInv.tin_mem u) _
  obtain ⟨s29, hs28, h29pc, h29v, h29o, h29d⟩ := step_loadData16 (input := input)
    (s := s28) (code := code) (by rw [h28pc, h27pc, h26pc]; rfl) hTinUMem
    (by rw [hSz, h28pc, h27pc, h26pc]; change 28 + 1 < 49; decide)
  have h29_14 : (reg s29 r14).val = tin u := by rw [h29v]
  -- 29: add r15 rN r13
  obtain ⟨s30, hs29, h30pc, h30v, h30o, h30d⟩ := step_add16 (input := input)
    (s := s29) (code := code) (by rw [h29pc, h28pc, h27pc, h26pc]; rfl)
    (by rw [hSz, h29pc, h28pc, h27pc, h26pc]; change 29 + 1 < 49; decide)
  have h29_n : (reg s29 rN).val = n := by rw [h29o _ (by decide), h28o _ (by decide), h27_n]
  have h29_13 : (reg s29 r13).val = v.val := by
    rw [h29o _ (by decide), h28o _ (by decide), h27_13]
  have h30_15 : (reg s30 r15).val = n + v.val := by
    rw [h30v, add_no_wrap _ _ (by rw [h29_n, h29_13]; have := v.isLt; omega), h29_n, h29_13]
  -- 30: loadData r15 r15 (`tin[v]`)
  have hTinVBits : tin v < 2 ^ bits := by
    have ht := hInv.tin_mem v
    simp only [tinBase_eq] at ht
    cases hget : s.data[n + v.val]? with
    | none => rw [hget] at ht; cases ht
    | some w => rw [hget, Option.map_some, Option.some.injEq] at ht; rw [← ht]; exact w.isLt
  have hTinVMem : s30.data[(reg s30 r15).val]? = some ⟨tin v, hTinVBits⟩ := by
    rw [h30d, h29d, h28d, h27d, h26d, h30_15]
    exact word_val_eq_of_map (by simpa [tinBase_eq] using hInv.tin_mem v) _
  obtain ⟨s31, hs30, h31pc, h31v, h31o, h31d⟩ := step_loadData16 (input := input)
    (s := s30) (code := code) (by rw [h30pc, h29pc, h28pc, h27pc, h26pc]; rfl) hTinVMem
    (by rw [hSz, h30pc, h29pc, h28pc, h27pc, h26pc]; change 30 + 1 < 49; decide)
  have h31_15 : (reg s31 r15).val = tin v := by rw [h31v]
  have h31_14 : (reg s31 r14).val = tin u := by rw [h31o _ (by decide), h30o _ (by decide), h29_14]
  have h31_13 : (reg s31 r13).val = v.val := by rw [h31o _ (by decide), h30o _ (by decide), h29_13]
  have hKeep31 (idx : Fin 16) (hn13 : idx ≠ r13) (hn14 : idx ≠ r14) (hn15 : idx ≠ r15) :
      reg s31 idx = reg s idx := by
    rw [h31o _ hn15, h30o _ hn15, h29o _ hn14, h28o _ hn14, h27o _ hn13, h26o _ hn13]
    rfl
  have hData31 : s31.data = s.data := by
    rw [h31d, h30d, h29d, h28d, h27d, h26d]
  have hPre7 : Steps code input 7 s s31 :=
    Steps.cons hs24 (Steps.cons hs25 (Steps.cons hs26 (Steps.cons hs27
      (Steps.cons hs28 (Steps.cons hs29 (Steps.cons hs30 (Steps.zero s31)))))))
  by_cases hltTin : tin u < tin v
  · -- 31: branchLt r14 r15 35 32 -> 35
    have hKeepTrue : keepOfIntervals vis tin tout u v = true := by
      simp [keepOfIntervals, hInv.vis_u]; omega
    have hCmp31 : ltb (reg s31 r14) (reg s31 r15) = true :=
      branchLt_true (by rw [h31_14, h31_15]; exact hltTin)
    let s35 : State L16 := { s31 with pc := 35 }
    have hs31 : step code input s31 = some (.next s35) := by
      have hf : code[s31.pc]? = some (.branchLt r14 r15 35 32) := by
        rw [h31pc, h30pc, h29pc, h28pc, h27pc, h26pc]; rfl
      simpa only [s35, hCmp31, ite_true] using
        step_branchLt_at (input := input) hf (by rw [hSz, hCmp31]; decide)
    obtain ⟨t, hTail, hInv'⟩ := filterInnerKeep_steps input workRoom h5 hcur hKeepTrue hInv
      (s35 := s35) rfl hData31 hKeep31 h31_13
    exact ⟨13, t, by omega, hPre7.append (Steps.cons hs31 hTail), hInv'⟩
  · -- 31: branchLt r14 r15 35 32 -> 32
    have hLeTin : tin v ≤ tin u := Nat.le_of_not_lt hltTin
    have hCmp31 : ltb (reg s31 r14) (reg s31 r15) = false :=
      branchLt_false (by rw [h31_14, h31_15]; exact hLeTin)
    let s32 : State L16 := { s31 with pc := 32 }
    have hs31 : step code input s31 = some (.next s32) := by
      have hf : code[s31.pc]? = some (.branchLt r14 r15 35 32) := by
        rw [h31pc, h30pc, h29pc, h28pc, h27pc, h26pc]; rfl
      simpa only [s32, hCmp31, Bool.false_eq_true, ite_false] using
        step_branchLt_at (input := input) hf (by rw [hSz, hCmp31]; decide)
    -- 32: add r15 r8 r13
    obtain ⟨s33, hs32, h33pc, h33v, h33o, h33d⟩ := step_add16 (input := input)
      (s := s32) (code := code) rfl (by rw [hSz]; change 32 + 1 < 49; decide)
    have h32_8 : (reg s32 r8).val = 2 * n := by
      change (reg s31 r8).val = 2 * n
      rw [hKeep31 r8 (by decide) (by decide) (by decide)]; exact hInv.fc.toutB
    have h32_13 : (reg s32 r13).val = v.val := h31_13
    have h33_15 : (reg s33 r15).val = 2 * n + v.val := by
      rw [h33v, add_no_wrap _ _ (by rw [h32_8, h32_13]; have := v.isLt; omega), h32_8, h32_13]
    -- 33: loadData r15 r15 (`tout[v]`)
    have hToutVBits : tout v < 2 ^ bits := by
      have ht := hInv.tout_mem v
      simp only [toutBase_eq] at ht
      cases hget : s.data[2 * n + v.val]? with
      | none => rw [hget] at ht; cases ht
      | some w => rw [hget, Option.map_some, Option.some.injEq] at ht; rw [← ht]; exact w.isLt
    have hToutVMem : s33.data[(reg s33 r15).val]? = some ⟨tout v, hToutVBits⟩ := by
      rw [h33d, show s32.data = s.data from hData31, h33_15]
      exact word_val_eq_of_map (by simpa [toutBase_eq] using hInv.tout_mem v) _
    obtain ⟨s34, hs33, h34pc, h34v, h34o, h34d⟩ := step_loadData16 (input := input)
      (s := s33) (code := code) (by rw [h33pc]; rfl) hToutVMem
      (by rw [hSz, h33pc]; change 33 + 1 < 49; decide)
    have h34_15 : (reg s34 r15).val = tout v := by rw [h34v]
    have h34_14 : (reg s34 r14).val = tin u := by
      rw [h34o _ (by decide), h33o _ (by decide)]; exact h31_14
    have h34_13 : (reg s34 r13).val = v.val := by
      rw [h34o _ (by decide), h33o _ (by decide)]; exact h31_13
    have hKeep34 (idx : Fin 16) (hn13 : idx ≠ r13) (hn14 : idx ≠ r14) (hn15 : idx ≠ r15) :
        reg s34 idx = reg s idx := by
      rw [h34o _ hn15, h33o _ hn15]
      exact hKeep31 idx hn13 hn14 hn15
    have hData34 : s34.data = s.data := by rw [h34d, h33d]; exact hData31
    have hPre10 : Steps code input 10 s s34 :=
      hPre7.append (Steps.cons hs31 (Steps.cons hs32 (Steps.cons hs33 (Steps.zero s34))))
    by_cases hltTout : tin u < tout v
    · -- 34: branchLt r14 r15 38 35 -> 38 (retreat arc: skip!)
      have hKeepFalse : keepOfIntervals vis tin tout u v = false := by
        simp [keepOfIntervals]; intro _; exact ⟨hLeTin, hltTout⟩
      have hCmp34 : ltb (reg s34 r14) (reg s34 r15) = true :=
        branchLt_true (by rw [h34_14, h34_15]; exact hltTout)
      let s38 : State L16 := { s34 with pc := 38 }
      have hs34 : step code input s34 = some (.next s38) := by
        have hf : code[s34.pc]? = some (.branchLt r14 r15 38 35) := by rw [h34pc, h33pc]; rfl
        simpa only [s38, hCmp34, ite_true] using
          step_branchLt_at (input := input) hf (by rw [hSz, hCmp34]; decide)
      have h38_1 : (reg s38 rOne).val = 1 := by
        change (reg s34 rOne).val = 1
        rw [hKeep34 rOne (by decide) (by decide) (by decide)]; exact hInv.fc.consts.one
      have h38_11 : (reg s38 r11).val = outPrefix g u.val + cur := by
        change (reg s34 r11).val = outPrefix g u.val + cur
        rw [hKeep34 r11 (by decide) (by decide) (by decide)]; exact hInv.r11_val
      obtain ⟨t, hAdv, htpc, htr11, htKeep, htdata⟩ :=
        filterInnerAdvance_steps input h5 rfl h38_1 (by rw [h38_11]; omega)
      have hKeepAll (idx : Fin 16) (hn11 : idx ≠ r11)
          (hn13 : idx ≠ r13) (hn14 : idx ≠ r14) (hn15 : idx ≠ r15) :
          reg t idx = reg s idx := by
        rw [htKeep idx hn11]
        exact hKeep34 idx hn13 hn14 hn15
      have hDataT : t.data = s.data := htdata.trans hData34
      have hPrefStep := list_take_filter_step_false (keepOfIntervals vis tin tout u)
        (g.outArcs u) cur hcur hKeepFalse
      refine ⟨13, t, by omega, hPre10.append (Steps.cons hs34 hAdv), ?_⟩
      refine ⟨htpc, filterConsts_of_keep hInv.fc (fun idx h => by
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hKeepAll _ (by decide) (by decide) (by decide) (by decide)),
        hInv.vis_u, hcur, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hKeepAll r5 (by decide) (by decide) (by decide) (by decide), hInv.r5_val]
      · rw [htr11, h38_11]; omega
      · rw [hKeepAll r12 (by decide) (by decide) (by decide) (by decide), hInv.r12_val]
      · rw [hKeepAll r6 (by decide) (by decide) (by decide) (by decide), hInv.r6_val, hPrefStep]
      · intro w; rw [hDataT]; exact hInv.vis_mem w
      · intro w; rw [hDataT]; exact hInv.tin_mem w
      · intro w; rw [hDataT]; exact hInv.tout_mem w
      · rw [hDataT]; exact hInv.hdr_n
      · rw [hDataT]; exact hInv.hdr_r
      · intro x hx; rw [hDataT]; exact hInv.offs_done x hx
      · intro x hx j hj; rw [hDataT]; exact hInv.targs_prev x hx j hj
      · intro j hj
        rw [hDataT]
        have hj' : j < (((g.outArcs u).take cur).filter (keepOfIntervals vis tin tout u)).length := by
          simpa only [hPrefStep] using hj
        simpa only [hPrefStep] using hInv.targs_cur j hj'
    · -- 34: branchLt r14 r15 38 35 -> 35 (tout[v] ≤ tin[u]: keep!)
      have hLeTout : tout v ≤ tin u := Nat.le_of_not_lt hltTout
      have hKeepTrue : keepOfIntervals vis tin tout u v = true := by
        simp [keepOfIntervals, hInv.vis_u]; omega
      have hCmp34 : ltb (reg s34 r14) (reg s34 r15) = false :=
        branchLt_false (by rw [h34_14, h34_15]; exact hLeTout)
      let s35 : State L16 := { s34 with pc := 35 }
      have hs34 : step code input s34 = some (.next s35) := by
        have hf : code[s34.pc]? = some (.branchLt r14 r15 38 35) := by rw [h34pc, h33pc]; rfl
        simpa only [s35, hCmp34, Bool.false_eq_true, ite_false] using
          step_branchLt_at (input := input) hf (by rw [hSz, hCmp34]; decide)
      obtain ⟨t, hTail, hInv'⟩ := filterInnerKeep_steps input workRoom h5 hcur hKeepTrue hInv
        (s35 := s35) rfl hData34 hKeep34 h34_13
      exact ⟨16, t, by omega, hPre10.append (Steps.cons hs34 hTail), hInv'⟩

private theorem filterInnerLoop_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : reducibleWorkCap g.vertexCount g.arcCount ≤ workCap)
    (h5 : 5 ≤ 2 ^ bits) {vis : Fin g.vertexCount → Bool} {tin tout : Fin g.vertexCount → Nat}
    {u : Fin g.vertexCount} :
    ∀ (rem cur : Nat), cur + rem = (g.outArcs u).length →
      ∀ {s : State L16}, FilterInnerInv g r vis tin tout u cur s →
      let code : Program L16 := (reducibleFilterPhase h5).code
      ∃ (k : Nat) (t : State L16),
        k ≤ 16 * rem + 1 ∧
        Steps code input k s t ∧
        t.pc = 40 ∧
        FilterConsts g.vertexCount g.arcCount r.val t ∧
        (reg t r5).val = u.val ∧
        (reg t r6).val = outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) (u.val + 1) ∧
        (∀ v : Fin g.vertexCount,
          (t.data[visBase g.vertexCount + v.val]?).map Fin.val = some (if vis v then 1 else 0)) ∧
        (∀ v : Fin g.vertexCount,
          (t.data[tinBase g.vertexCount + v.val]?).map Fin.val = some (tin v)) ∧
        (∀ v : Fin g.vertexCount,
          (t.data[toutBase g.vertexCount + v.val]?).map Fin.val = some (tout v)) ∧
        (t.data[5 * g.vertexCount + 0]?).map Fin.val = some g.vertexCount ∧
        (t.data[5 * g.vertexCount + 2]?).map Fin.val = some r.val ∧
        (∀ x : Nat, x ≤ u.val →
          (t.data[5 * g.vertexCount + 3 + x]?).map Fin.val =
            some (outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) x)) ∧
        (∀ (x : Fin g.vertexCount), x.val ≤ u.val →
          ∀ (j : Nat) (hj : j < ((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x).length),
            (t.data[6 * g.vertexCount + 4 +
              outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) x.val + j]?).map Fin.val =
              some (((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x)[j]'hj).val)
  | 0, cur, hLen, s, hInv => by
    intro code
    have hEqLen : cur = (g.outArcs u).length := by omega
    have hSz : code.size = 49 := reducibleFilterPhase_size h5
    have hCmp24 : ltb (reg s r11) (reg s r12) = false := by
      apply branchLt_false
      have h1 := outPrefix_succ_lt g u
      rw [hInv.r11_val, hInv.r12_val, hEqLen, h1]
      exact Nat.le_refl _
    let t : State L16 := { s with pc := 40 }
    have hs24 : step code input s = some (.next t) := by
      have hf : code[s.pc]? = some (.branchLt r11 r12 25 40) := by rw [hInv.pc]; rfl
      simpa only [t, hCmp24, Bool.false_eq_true, ite_false] using
        step_branchLt_at (input := input) hf (by rw [hSz, hCmp24]; decide)
    refine ⟨1, t, by omega, Steps.cons hs24 (Steps.zero t), rfl,
      filterConsts_of_keep hInv.fc (fun _ _ => rfl), hInv.r5_val, ?_,
      hInv.vis_mem, hInv.tin_mem, hInv.tout_mem, hInv.hdr_n, hInv.hdr_r, hInv.offs_done, ?_⟩
    · change (reg s r6).val = outPrefix (g.filterArcs (keepOfIntervals vis tin tout)) (u.val + 1)
      rw [hInv.r6_val, hEqLen, List.take_length, ← outPrefix_filterArcs_succ]
    · intro x hx j hj
      by_cases hxu : x.val < u.val
      · exact hInv.targs_prev x hxu j hj
      · have hEqX : x = u := Fin.ext (by omega)
        subst hEqX
        have hTakeEq : (g.outArcs x).take cur = g.outArcs x := by rw [hEqLen, List.take_length]
        have hj' : j < (((g.outArcs x).take cur).filter (keepOfIntervals vis tin tout x)).length := by
          rw [hTakeEq, ← outArcs_filterArcs]; exact hj
        have hInvTarg := hInv.targs_cur j hj'
        have hGet1 : ((((g.outArcs x).take cur).filter (keepOfIntervals vis tin tout x))[j]'hj') =
            ((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x)[j]'hj := by
          have hListEq : ((g.outArcs x).take cur).filter (keepOfIntervals vis tin tout x) =
              (g.filterArcs (keepOfIntervals vis tin tout)).outArcs x := by
            rw [hTakeEq, outArcs_filterArcs]
          have hOpt : (((g.outArcs x).take cur).filter (keepOfIntervals vis tin tout x))[j]? =
              ((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x)[j]? :=
            congrArg (·[j]?) hListEq
          have hL : (((g.outArcs x).take cur).filter (keepOfIntervals vis tin tout x))[j]? =
              some ((((g.outArcs x).take cur).filter (keepOfIntervals vis tin tout x))[j]'hj') :=
            List.getElem?_eq_getElem hj'
          have hR : ((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x)[j]? =
              some (((g.filterArcs (keepOfIntervals vis tin tout)).outArcs x)[j]'hj) :=
            List.getElem?_eq_getElem hj
          rw [hL, hR] at hOpt
          exact Option.some.inj hOpt
        simpa only [hGet1] using hInvTarg
  | rem + 1, cur, hLen, s, hInv => by
    have hcur : cur < (g.outArcs u).length := by omega
    obtain ⟨k1, s1, hk1, hSt1, hInv1⟩ := filterInnerStep_steps input raw workRoom h5 hcur hInv
    obtain ⟨k2, t, hk2, hSt2, htpc, hfc, hr5, hr6, hvis, htin, htout, hn, hr, hoffs, htargs⟩ :=
      filterInnerLoop_steps input raw workRoom h5 rem (cur + 1) (by omega) hInv1
    exact ⟨k1 + k2, t, by omega, hSt1.append hSt2, htpc, hfc, hr5, hr6,
      hvis, htin, htout, hn, hr, hoffs, htargs⟩

private theorem filterOuterStep_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : reducibleWorkCap g.vertexCount g.arcCount ≤ workCap)
    (h5 : 5 ≤ 2 ^ bits) {vis : Fin g.vertexCount → Bool} {tin tout : Fin g.vertexCount → Nat}
    {u : Nat} (hu : u < g.vertexCount)
    {s : State L16} (hInv : FilterOuterInv g r vis tin tout u s) :
    let code : Program L16 := (reducibleFilterPhase h5).code
    ∃ (k : Nat) (t : State L16),
      k ≤ 13 + 16 * (g.outArcs ⟨u, hu⟩).length ∧
      Steps code input k s t ∧
      FilterOuterInv g r vis tin tout (u + 1) t := by
  intro code
  let keep := keepOfIntervals vis tin tout
  let g' := g.filterArcs keep
  let n := g.vertexCount
  let m := g.arcCount
  let uFin : Fin n := ⟨u, hu⟩
  have hSz : code.size = 49 := reducibleFilterPhase_size h5
  have hCap := raw.cap_ge
  unfold rawDagInputCap reducibleWorkCap at *
  have hWrkBits : 6 * n + m + 5 ≤ 2 ^ bits := Nat.le_trans workRoom hw
  have hnLt : n < 2 ^ bits := by omega
  have hmLt : m < 2 ^ bits := by omega
  have hOutG'U : outPrefix g' u ≤ m := by
    have h1 : outPrefix g' u ≤ outPrefix g' g'.vertexCount :=
      outPrefix_mono g' (Nat.le_of_lt hu)
    rw [outPrefix_vertexCount] at h1
    exact Nat.le_trans h1 (filterArcs_arcCount_le g keep)
  -- 14: branchLt r5 rN 15 42 -> 15
  have hCmp14 : ltb (reg s r5) (reg s rN) = true :=
    branchLt_true (by rw [hInv.r5_val, hInv.fc.consts.nVal]; exact hu)
  let s15 : State L16 := { s with pc := 15 }
  have hs14 : step code input s = some (.next s15) := by
    have hf : code[s.pc]? = some (.branchLt r5 rN 15 42) := by rw [hInv.pc]; rfl
    simpa only [s15, hCmp14, ite_true] using
      step_branchLt_at (input := input) hf (by rw [hSz, hCmp14]; decide)
  -- 15: imm r13 3
  obtain ⟨s16, hs15, h16pc, h16v, h16o, h16d⟩ := step_imm16 (input := input)
    (s := s15) (code := code) rfl (by rw [hSz]; change 15 + 1 < 49; decide)
  have h16_13 : (reg s16 r13).val = 3 := by rw [h16v]
  have h16_5 : (reg s16 r5).val = u := by rw [h16o _ (by decide)]; exact hInv.r5_val
  -- 16: add r13 r13 r5
  obtain ⟨s17, hs16, h17pc, h17v, h17o, h17d⟩ := step_add16 (input := input)
    (s := s16) (code := code) (by rw [h16pc]; rfl)
    (by rw [hSz, h16pc]; change 16 + 1 < 49; decide)
  have h17_13 : (reg s17 r13).val = 3 + u := by
    rw [h17v, add_no_wrap _ _ (by rw [h16_13, h16_5]; omega), h16_13, h16_5]
  have h17_7 : (reg s17 r7).val = 5 * n := by
    rw [h17o _ (by decide), h16o _ (by decide)]; exact hInv.fc.outHdr
  -- 17: add r14 r7 r13
  obtain ⟨s18, hs17, h18pc, h18v, h18o, h18d⟩ := step_add16 (input := input)
    (s := s17) (code := code) (by rw [h17pc, h16pc]; rfl)
    (by rw [hSz, h17pc, h16pc]; change 17 + 1 < 49; decide)
  have h18_14 : (reg s18 r14).val = 5 * n + (3 + u) := by
    rw [h18v, add_no_wrap _ _ (by rw [h17_7, h17_13]; omega), h17_7, h17_13]
  have hs18Bound : (reg s18 r14).val < s18.data.size := by
    rw [s18.data_size, h18_14]; change 5 * n + (3 + u) < workCap; omega
  -- 18: storeData r14 r6
  obtain ⟨s19, hs18, h19pc, h19regs, h19data⟩ := step_storeData16 (input := input)
    (s := s18) (code := code) (by rw [h18pc, h17pc, h16pc]; rfl)
    (by rw [hSz, h18pc, h17pc, h16pc]; change 18 + 1 < 49; decide) hs18Bound
  have h19_5 : (reg s19 r5).val = u := by
    rw [reg_eq_of_regs_eq h19regs r5, h18o _ (by decide), h17o _ (by decide), h16_5]
  have hData19 : s19.data = s.data.set (5 * n + 3 + u) (reg s18 r6)
      (by rw [s.data_size]; change 5 * n + 3 + u < workCap; omega) := by
    simp only [h19data, h18d, h17d, h16d, show s15.data = s.data from rfl, h18_14, Nat.add_assoc]
  have hVisMem : s19.data[(reg s19 r5).val]? = some ⟨if vis uFin then 1 else 0, by split <;> omega⟩ := by
    rw [hData19, h19_5, Array.getElem?_set_ne _ (by omega)]
    exact word_val_eq_of_map (by simpa [visBase_eq] using hInv.vis_mem uFin) _
  -- 19: loadData r14 r5
  obtain ⟨s20, hs19, h20pc, h20v, h20o, h20d⟩ := step_loadData16 (input := input)
    (s := s19) (code := code) (by rw [h19pc, h18pc, h17pc, h16pc]; rfl) hVisMem
    (by rw [hSz, h19pc, h18pc, h17pc, h16pc]; change 19 + 1 < 49; decide)
  have h20_1 : (reg s20 rOne).val = 1 := by
    rw [h20o _ (by decide), reg_eq_of_regs_eq h19regs rOne, h18o _ (by decide),
      h17o _ (by decide), h16o _ (by decide)]; exact hInv.fc.consts.one
  have hKeep20 (idx : Fin 16) (hn13 : idx ≠ r13) (hn14 : idx ≠ r14) :
      reg s20 idx = reg s idx := by
    rw [h20o _ hn14, reg_eq_of_regs_eq h19regs idx, h18o _ hn14, h17o _ hn13, h16o _ hn13]
    rfl
  have hData20 : s20.data = s19.data := h20d
  have h19_6 : (reg s18 r6).val = outPrefix g' u := by
    rw [h18o _ (by decide), h17o _ (by decide), h16o _ (by decide)]; exact hInv.r6_val
  have hVisPres : ∀ w : Fin n, (s20.data[visBase n + w.val]?).map Fin.val = some (if vis w then 1 else 0) := by
    intro w; rw [hData20, hData19, Array.getElem?_set_ne _ (by simp [visBase_eq]; have := w.isLt; omega)]
    exact hInv.vis_mem w
  have hTinPres : ∀ w : Fin n, (s20.data[tinBase n + w.val]?).map Fin.val = some (tin w) := by
    intro w; rw [hData20, hData19, Array.getElem?_set_ne _ (by simp [tinBase_eq]; have := w.isLt; omega)]
    exact hInv.tin_mem w
  have hToutPres : ∀ w : Fin n, (s20.data[toutBase n + w.val]?).map Fin.val = some (tout w) := by
    intro w; rw [hData20, hData19, Array.getElem?_set_ne _ (by simp [toutBase_eq]; have := w.isLt; omega)]
    exact hInv.tout_mem w
  have hHdrN : (s20.data[5 * n + 0]?).map Fin.val = some n := by
    rw [hData20, hData19, Array.getElem?_set_ne _ (by omega)]; exact hInv.hdr_n
  have hHdrR : (s20.data[5 * n + 2]?).map Fin.val = some r.val := by
    rw [hData20, hData19, Array.getElem?_set_ne _ (by omega)]; exact hInv.hdr_r
  have hOffsLe : ∀ x : Nat, x ≤ u → (s20.data[5 * n + 3 + x]?).map Fin.val = some (outPrefix g' x) := by
    intro x hx
    rw [hData20, hData19]
    by_cases hxu : x = u
    · subst hxu; rw [Array.getElem?_set_self, Option.map_some, h19_6]
    · rw [Array.getElem?_set_ne _ (by omega)]
      exact hInv.offs_done x (by omega)
  have hTargsPrev : ∀ x : Fin n, x.val < u →
      ∀ (j : Nat) (hj : j < (g'.outArcs x).length),
        (s20.data[6 * n + 4 + outPrefix g' x.val + j]?).map Fin.val = some ((g'.outArcs x)[j]'hj).val := by
    intro x hx j hj
    rw [hData20, hData19, Array.getElem?_set_ne _ (by omega)]
    exact hInv.targs_done x hx j hj
  have hPre6 : Steps code input 6 s s20 :=
    Steps.cons hs14 (Steps.cons hs15 (Steps.cons hs16 (Steps.cons hs17
      (Steps.cons hs18 (Steps.cons hs19 (Steps.zero s20))))))
  -- Branch at 20: branchLt r14 rOne 40 21
  cases hvu : vis uFin
  · -- vis uFin = false -> jumps to 40, skips inner loop
    have hCmp20 : ltb (reg s20 r14) (reg s20 rOne) = true :=
      branchLt_true (by rw [h20v, h20_1]; simp [hvu])
    let s40 : State L16 := { s20 with pc := 40 }
    have hs20 : step code input s20 = some (.next s40) := by
      have hf : code[s20.pc]? = some (.branchLt r14 rOne 40 21) := by
        rw [h20pc, h19pc, h18pc, h17pc, h16pc]; rfl
      simpa only [s40, hCmp20, ite_true] using
        step_branchLt_at (input := input) hf (by rw [hSz, hCmp20]; decide)
    -- 40: add r5 r5 rOne
    obtain ⟨s41, hs40, h41pc, h41v, h41o, h41d⟩ := step_add16 (input := input)
      (s := s40) (code := code) rfl (by rw [hSz]; change 40 + 1 < 49; decide)
    have h40_5 : (reg s40 r5).val = u := by
      change (reg s20 r5).val = u
      rw [hKeep20 r5 (by decide) (by decide)]; exact hInv.r5_val
    have h40_1 : (reg s40 rOne).val = 1 := h20_1
    let t : State L16 := { s41 with pc := 14 }
    have hs41 : step code input s41 = some (.next t) :=
      step_goto_at (by rw [h41pc]; rfl) (by rw [hSz]; decide)
    have hNilFilt : (g.outArcs uFin).filter (keep uFin) = [] :=
      list_filter_eq_nil_of_forall_false _ _ (fun w => by simp [keep, keepOfIntervals, hvu])
    have hOutSuccEq : outPrefix g' (u + 1) = outPrefix g' u := by
      change outPrefix g' (uFin.val + 1) = outPrefix g' uFin.val
      rw [outPrefix_filterArcs_succ, hNilFilt, List.length_nil, Nat.add_zero]
    have hKeepFin (idx : Fin 16) (hn5 : idx ≠ r5) (hn13 : idx ≠ r13) (hn14 : idx ≠ r14) :
        reg t idx = reg s idx := by
      change reg s41 idx = reg s idx
      rw [h41o idx hn5]
      exact hKeep20 idx hn13 hn14
    refine ⟨9, t, by omega, hPre6.append (Steps.cons hs20 (Steps.cons hs40 (Steps.cons hs41 (Steps.zero t)))), ?_⟩
    refine ⟨rfl, filterConsts_of_keep hInv.fc (fun idx h => by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hKeepFin _ (by decide) (by decide) (by decide)),
      by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (reg s41 r5).val = u + 1
      rw [h41v, add_no_wrap _ _ (by rw [h40_5, h40_1]; omega), h40_5, h40_1]
    · rw [hKeepFin r6 (by decide) (by decide) (by decide), hInv.r6_val, hOutSuccEq]
    · intro w; dsimp only [t]; rw [h41d]; exact hVisPres w
    · intro w; dsimp only [t]; rw [h41d]; exact hTinPres w
    · intro w; dsimp only [t]; rw [h41d]; exact hToutPres w
    · dsimp only [t]; rw [h41d]; exact hHdrN
    · dsimp only [t]; rw [h41d]; exact hHdrR
    · intro x hx; dsimp only [t]; rw [h41d]; exact hOffsLe x (by omega)
    · intro x hx j hj
      by_cases hxu : x.val < u
      · dsimp only [t]; rw [h41d]; exact hTargsPrev x hxu j hj
      · have hEqX : x = uFin := Fin.ext (by dsimp only [uFin]; omega)
        subst hEqX
        have hLen0 : ((g.filterArcs (keepOfIntervals vis tin tout)).outArcs uFin).length = 0 := by
          change (g'.outArcs uFin).length = 0
          dsimp only [g', keep]
          rw [outArcs_filterArcs, hNilFilt]; rfl
        omega
  · -- vis uFin = true -> runs inner loop then 40..41
    have hCmp20 : ltb (reg s20 r14) (reg s20 rOne) = false :=
      branchLt_false (by rw [h20v, h20_1]; simp [hvu])
    let s21 : State L16 := { s20 with pc := 21 }
    have hs20 : step code input s20 = some (.next s21) := by
      have hf : code[s20.pc]? = some (.branchLt r14 rOne 40 21) := by
        rw [h20pc, h19pc, h18pc, h17pc, h16pc]; rfl
      simpa only [s21, hCmp20, Bool.false_eq_true, ite_false] using
        step_branchLt_at (input := input) hf (by rw [hSz, hCmp20]; decide)
    -- 21: loadInput r11 r13
    have h21_13 : (reg s21 r13).val = 3 + u := by
      change (reg s20 r13).val = 3 + u
      rw [h20o _ (by decide), reg_eq_of_regs_eq h19regs r13, h18o _ (by decide), h17_13]
    have hOutULeM : outPrefix g u ≤ m := by
      have := outPrefix_mono g (Nat.le_of_lt hu); rwa [outPrefix_vertexCount] at this
    obtain ⟨s22, hs21, h22pc, h22v, h22o, h22d⟩ := step_loadInput16 (input := input)
      (s := s21) (code := code) rfl (by rw [hSz]; change 21 + 1 < 49; decide)
      (by rw [h21_13]; exact rawDagInput_outOff_eq raw (Nat.le_of_lt hu) (Nat.lt_of_le_of_lt hOutULeM hmLt))
    have h22_13 : (reg s22 r13).val = 3 + u := by rw [h22o _ (by decide), h21_13]
    have h22_1 : (reg s22 rOne).val = 1 := by
      rw [h22o _ (by decide)]
      change (reg s20 rOne).val = 1; exact h20_1
    -- 22: add r13 r13 rOne
    obtain ⟨s23, hs22, h23pc, h23v, h23o, h23d⟩ := step_add16 (input := input)
      (s := s22) (code := code) (by rw [h22pc]; rfl)
      (by rw [hSz, h22pc]; change 22 + 1 < 49; decide)
    have h23_13 : (reg s23 r13).val = 3 + (u + 1) := by
      rw [h23v, add_no_wrap _ _ (by rw [h22_13, h22_1]; omega), h22_13, h22_1]; omega
    have hOutSuccLeM : outPrefix g (u + 1) ≤ m := by
      have := outPrefix_mono g hu; rwa [outPrefix_vertexCount] at this
    -- 23: loadInput r12 r13
    obtain ⟨s24, hs23, h24pc, h24v, h24o, h24d⟩ := step_loadInput16 (input := input)
      (s := s23) (code := code) (by rw [h23pc, h22pc]; rfl)
      (by rw [hSz, h23pc, h22pc]; change 23 + 1 < 49; decide)
      (by rw [h23_13]; exact rawDagInput_outOff_eq raw hu (Nat.lt_of_le_of_lt hOutSuccLeM hmLt))
    have hKeep24 (idx : Fin 16) (hn11 : idx ≠ r11) (hn12 : idx ≠ r12)
        (hn13 : idx ≠ r13) (hn14 : idx ≠ r14) : reg s24 idx = reg s idx := by
      rw [h24o idx hn12, h23o idx hn13, h22o idx hn11]
      exact hKeep20 idx hn13 hn14
    have hData24 : s24.data = s20.data := by rw [h24d, h23d, h22d]
    have hInner0 : FilterInnerInv g r vis tin tout uFin 0 s24 := by
      refine ⟨by rw [h24pc, h23pc, h22pc], filterConsts_of_keep hInv.fc (fun idx h => by
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hKeep24 _ (by decide) (by decide) (by decide) (by decide)),
        hvu, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hKeep24 r5 (by decide) (by decide) (by decide) (by decide), hInv.r5_val]
      · rw [h24o _ (by decide), h23o _ (by decide), h22v]; simp [uFin]
      · rw [h24v]
      · rw [hKeep24 r6 (by decide) (by decide) (by decide) (by decide), hInv.r6_val]; simp [uFin]
      · intro w; rw [hData24]; exact hVisPres w
      · intro w; rw [hData24]; exact hTinPres w
      · intro w; rw [hData24]; exact hToutPres w
      · rw [hData24]; exact hHdrN
      · rw [hData24]; exact hHdrR
      · intro x hx; rw [hData24]; exact hOffsLe x hx
      · intro x hx j hj; rw [hData24]; exact hTargsPrev x hx j hj
      · intro j hj; simp at hj
    obtain ⟨kIn, s40, hkIn, hIn, h40pc, hFC40, h40_5, h40_6, h40vis, h40tin, h40tout,
        h40n, h40r, h40offs, h40targs⟩ :=
      filterInnerLoop_steps input raw workRoom h5 (g.outArcs uFin).length 0 (Nat.zero_add _) hInner0
    -- 40: add r5 r5 rOne; 41: goto 14
    obtain ⟨s41, hs40, h41pc, h41v, h41o, h41d⟩ := step_add16 (input := input)
      (s := s40) (code := code) (by rw [h40pc]; rfl) (by rw [hSz, h40pc]; change 40 + 1 < 49; decide)
    let t : State L16 := { s41 with pc := 14 }
    have hs41 : step code input s41 = some (.next t) :=
      step_goto_at (by rw [h41pc, h40pc]; rfl) (by rw [hSz]; decide)
    have hKeepFin (idx : Fin 16) (hn5 : idx ≠ r5) : reg t idx = reg s40 idx := by
      change reg s41 idx = reg s40 idx; exact h41o idx hn5
    dsimp only [uFin] at hkIn
    have hStepsRaw :=
      (hPre6.append (Steps.cons hs20 (Steps.cons hs21 (Steps.cons hs22 (Steps.cons hs23 hIn))))).append
        (Steps.cons hs40 (Steps.cons hs41 (Steps.zero t)))
    have hStepsAll : Steps code input (6 + (4 + kIn) + 2) s t :=
      (show 6 + Nat.succ (Nat.succ (Nat.succ (Nat.succ kIn))) + 2 = 6 + (4 + kIn) + 2 by omega) ▸
        hStepsRaw
    refine ⟨6 + (4 + kIn) + 2, t, by omega, hStepsAll, ?_⟩
    refine ⟨rfl, filterConsts_of_keep hFC40 (fun idx h => by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hKeepFin _ (by decide)),
      by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (reg s41 r5).val = u + 1
      rw [h41v, add_no_wrap _ _ (by rw [h40_5, hFC40.consts.one]; omega), h40_5, hFC40.consts.one]
    · rw [hKeepFin r6 (by decide), h40_6]
    · intro w; dsimp only [t]; rw [h41d]; exact h40vis w
    · intro w; dsimp only [t]; rw [h41d]; exact h40tin w
    · intro w; dsimp only [t]; rw [h41d]; exact h40tout w
    · dsimp only [t]; rw [h41d]; exact h40n
    · dsimp only [t]; rw [h41d]; exact h40r
    · intro x hx; dsimp only [t]; rw [h41d]; exact h40offs x (by dsimp only [uFin]; omega)
    · intro x hx j hj; dsimp only [t]; rw [h41d]; exact h40targs x (by dsimp only [uFin]; omega) j hj

private theorem filterOuterLoop_steps (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : reducibleWorkCap g.vertexCount g.arcCount ≤ workCap)
    (h5 : 5 ≤ 2 ^ bits) {vis : Fin g.vertexCount → Bool} {tin tout : Fin g.vertexCount → Nat} :
    ∀ (rem u : Nat), u + rem = g.vertexCount →
      ∀ {s : State L16}, FilterOuterInv g r vis tin tout u s →
      let code : Program L16 := (reducibleFilterPhase h5).code
      let g' := g.filterArcs (keepOfIntervals vis tin tout)
      ∃ (k : Nat) (t : State L16),
        k ≤ 13 * rem + 16 * (g.arcCount - outPrefix g u) + 8 ∧
        run code input k s = some ⟨t, k⟩ ∧
        (∀ v : Fin g.vertexCount,
          (t.data[visBase g.vertexCount + v.val]?).map Fin.val = some (if vis v then 1 else 0)) ∧
        (∀ v : Fin g.vertexCount,
          (t.data[tinBase g.vertexCount + v.val]?).map Fin.val = some (tin v)) ∧
        (∀ v : Fin g.vertexCount,
          (t.data[toutBase g.vertexCount + v.val]?).map Fin.val = some (tout v)) ∧
        (t.data[5 * g.vertexCount + 0]?).map Fin.val = some g.vertexCount ∧
        (t.data[5 * g.vertexCount + 1]?).map Fin.val = some g'.arcCount ∧
        (t.data[5 * g.vertexCount + 2]?).map Fin.val = some r.val ∧
        (∀ x : Nat, x ≤ g.vertexCount →
          (t.data[5 * g.vertexCount + 3 + x]?).map Fin.val = some (outPrefix g' x)) ∧
        (∀ (x : Fin g.vertexCount) (j : Nat) (hj : j < (g'.outArcs x).length),
          (t.data[6 * g.vertexCount + 4 + outPrefix g' x.val + j]?).map Fin.val =
            some ((g'.outArcs x)[j]'hj).val)
  | 0, u, hLen, s, hInv => by
    have hEqN : u = g.vertexCount := by omega
    let code : Program L16 := (reducibleFilterPhase h5).code
    let keep := keepOfIntervals vis tin tout
    let g' := g.filterArcs keep
    let n := g.vertexCount
    let m := g.arcCount
    have hSz : code.size = 49 := reducibleFilterPhase_size h5
    have hWrkBits : 6 * n + m + 5 ≤ 2 ^ bits := Nat.le_trans workRoom hw
    have hG'Arc : g'.arcCount ≤ m := filterArcs_arcCount_le g keep
    -- 14: branchLt r5 rN 15 42 -> 42
    have hCmp14 : ltb (reg s r5) (reg s rN) = false := by
      apply branchLt_false
      rw [hInv.r5_val, hInv.fc.consts.nVal, hEqN]
      exact Nat.le_refl _
    let s42 : State L16 := { s with pc := 42 }
    have hs14 : step code input s = some (.next s42) := by
      have hf : code[s.pc]? = some (.branchLt r5 rN 15 42) := by rw [hInv.pc]; rfl
      simpa only [s42, hCmp14, Bool.false_eq_true, ite_false] using
        step_branchLt_at (input := input) hf (by rw [hSz, hCmp14]; decide)
    -- 42: imm r13 3
    obtain ⟨s43, hs42, h43pc, h43v, h43o, h43d⟩ := step_imm16 (input := input)
      (s := s42) (code := code) rfl (by rw [hSz]; change 42 + 1 < 49; decide)
    have h43_13 : (reg s43 r13).val = 3 := by rw [h43v]
    have h43_5 : (reg s43 r5).val = n := by
      rw [h43o _ (by decide)]; change (reg s r5).val = n; rw [hInv.r5_val, hEqN]
    -- 43: add r13 r13 r5
    obtain ⟨s44, hs43, h44pc, h44v, h44o, h44d⟩ := step_add16 (input := input)
      (s := s43) (code := code) (by rw [h43pc]; rfl) (by rw [hSz, h43pc]; change 43 + 1 < 49; decide)
    have h44_13 : (reg s44 r13).val = 3 + n := by
      rw [h44v, add_no_wrap _ _ (by rw [h43_13, h43_5]; omega), h43_13, h43_5]
    have h44_7 : (reg s44 r7).val = 5 * n := by
      rw [h44o _ (by decide), h43o _ (by decide)]; exact hInv.fc.outHdr
    -- 44: add r13 r7 r13
    obtain ⟨s45, hs44, h45pc, h45v, h45o, h45d⟩ := step_add16 (input := input)
      (s := s44) (code := code) (by rw [h44pc, h43pc]; rfl)
      (by rw [hSz, h44pc, h43pc]; change 44 + 1 < 49; decide)
    have h45_13 : (reg s45 r13).val = 5 * n + (3 + n) := by
      rw [h45v, add_no_wrap _ _ (by rw [h44_7, h44_13]; omega), h44_7, h44_13]
    have hs45Bound : (reg s45 r13).val < s45.data.size := by
      rw [s45.data_size, h45_13]; change 5 * n + (3 + n) < workCap
      unfold reducibleWorkCap at workRoom; omega
    -- 45: storeData r13 r6
    obtain ⟨s46, hs45, h46pc, h46regs, h46data⟩ := step_storeData16 (input := input)
      (s := s45) (code := code) (by rw [h45pc, h44pc, h43pc]; rfl)
      (by rw [hSz, h45pc, h44pc, h43pc]; change 45 + 1 < 49; decide) hs45Bound
    have h46_7 : (reg s46 r7).val = 5 * n := by
      rw [reg_eq_of_regs_eq h46regs r7, h45o _ (by decide), h44_7]
    have h46_1 : (reg s46 rOne).val = 1 := by
      rw [reg_eq_of_regs_eq h46regs rOne, h45o _ (by decide), h44o _ (by decide), h43o _ (by decide)]
      exact hInv.fc.consts.one
    -- 46: add r13 r7 rOne
    obtain ⟨s47, hs46, h47pc, h47v, h47o, h47d⟩ := step_add16 (input := input)
      (s := s46) (code := code) (by rw [h46pc, h45pc, h44pc, h43pc]; rfl)
      (by rw [hSz, h46pc, h45pc, h44pc, h43pc]; change 46 + 1 < 49; decide)
    have h47_13 : (reg s47 r13).val = 5 * n + 1 := by
      rw [h47v, add_no_wrap _ _ (by rw [h46_7, h46_1]; omega), h46_7, h46_1]
    have hs47Bound : (reg s47 r13).val < s47.data.size := by
      rw [s47.data_size, h47_13]; change 5 * n + 1 < workCap
      unfold reducibleWorkCap at workRoom; omega
    -- 47: storeData r13 r6
    obtain ⟨s48, hs47, h48pc, h48regs, h48data⟩ := step_storeData16 (input := input)
      (s := s47) (code := code) (by rw [h47pc, h46pc, h45pc, h44pc, h43pc]; rfl)
      (by rw [hSz, h47pc, h46pc, h45pc, h44pc, h43pc]; change 47 + 1 < 49; decide) hs47Bound
    have hHalt : step code input s48 = some (.halted s48) :=
      step_halt_at (by rw [h48pc, h47pc, h46pc, h45pc, h44pc, h43pc]; rfl)
    have hSteps : Steps code input 7 s s48 :=
      Steps.cons hs14 (Steps.cons hs42 (Steps.cons hs43 (Steps.cons hs44
        (Steps.cons hs45 (Steps.cons hs46 (Steps.cons hs47 (Steps.zero s48)))))))
    have h45_6 : (reg s45 r6).val = g'.arcCount := by
      rw [h45o _ (by decide), h44o _ (by decide), h43o _ (by decide)]
      change (reg s r6).val = g'.arcCount
      rw [hInv.r6_val, hEqN]; exact outPrefix_vertexCount g'
    have h47_6 : (reg s47 r6).val = g'.arcCount := by
      rw [h47o _ (by decide), reg_eq_of_regs_eq h46regs r6, h45_6]
    have hData48 : s48.data =
        (s.data.set (5 * n + 3 + n) (reg s45 r6)
          (by rw [s.data_size]; change 5 * n + 3 + n < workCap; unfold reducibleWorkCap at workRoom; omega)).set
          (5 * n + 1) (reg s47 r6)
          (by rw [Array.size_set, s.data_size]; change 5 * n + 1 < workCap; unfold reducibleWorkCap at workRoom; omega) := by
      simp only [h48data, h47d, h46data, h45d, h44d, h43d, show s42.data = s.data from rfl,
        h45_13, h47_13, Nat.add_assoc]
    refine ⟨8, s48, by omega, hSteps.halts hHalt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      rw [hData48, Array.getElem?_set_ne _ (by simp [visBase_eq]; have := w.isLt; omega),
        Array.getElem?_set_ne _ (by simp [visBase_eq]; have := w.isLt; omega)]
      exact hInv.vis_mem w
    · intro w
      rw [hData48, Array.getElem?_set_ne _ (by simp [tinBase_eq]; have := w.isLt; omega),
        Array.getElem?_set_ne _ (by simp [tinBase_eq]; have := w.isLt; omega)]
      exact hInv.tin_mem w
    · intro w
      rw [hData48, Array.getElem?_set_ne _ (by simp [toutBase_eq]; have := w.isLt; omega),
        Array.getElem?_set_ne _ (by simp [toutBase_eq]; have := w.isLt; omega)]
      exact hInv.tout_mem w
    · rw [hData48, Array.getElem?_set_ne _ (by omega), Array.getElem?_set_ne _ (by omega)]
      exact hInv.hdr_n
    · rw [hData48, Array.getElem?_set_self, Option.map_some, h47_6]
    · rw [hData48, Array.getElem?_set_ne _ (by omega), Array.getElem?_set_ne _ (by omega)]
      exact hInv.hdr_r
    · intro x hx
      rw [hData48, Array.getElem?_set_ne _ (by omega)]
      by_cases hxn : x = n
      · subst hxn
        rw [Array.getElem?_set_self, Option.map_some, h45_6]
        exact congrArg some (outPrefix_vertexCount g').symm
      · rw [Array.getElem?_set_ne _ (by omega)]
        exact hInv.offs_done x (by omega)
    · intro x j hj
      have h1 : outPrefix g' (x.val + 1) ≤ g'.arcCount := by
        have hle := outPrefix_mono g' (show x.val + 1 ≤ g'.vertexCount by exact x.isLt)
        rwa [outPrefix_vertexCount] at hle
      have hj' : j < (g'.outArcs x).length := hj
      have hjLt : outPrefix g' x.val + j < g'.arcCount := by
        have hSucc := outPrefix_succ_lt g' x
        rw [hSucc] at h1
        omega
      have hGt : 5 * n + 3 + n < 6 * n + 4 + outPrefix g' x.val + j := by omega
      rw [hData48, Array.getElem?_set_ne _ (by omega), Array.getElem?_set_ne _ (by omega)]
      exact hInv.targs_done x (by rw [hEqN]; exact x.isLt) j hj
  | rem + 1, u, hLen, s, hInv => by
    have hu : u < g.vertexCount := by omega
    obtain ⟨k1, s1, hk1, hSt1, hInv1⟩ := filterOuterStep_steps input raw workRoom h5 hu hInv
    obtain ⟨k2, t, hk2, hRun2, hvis, htin, htout, hn, hm', hr, hoffs, htargs⟩ :=
      filterOuterLoop_steps input raw workRoom h5 rem (u + 1) (by omega) hInv1
    have hOutSucc : outPrefix g (u + 1) = outPrefix g u + (g.outArcs ⟨u, hu⟩).length := by
      simp [outPrefix, hu]
    have hOutLe : outPrefix g (u + 1) ≤ g.arcCount := by
      have := outPrefix_mono g (show u + 1 ≤ g.vertexCount by omega)
      rwa [outPrefix_vertexCount] at this
    refine ⟨k1 + k2, t, by omega, hSt1.thenRun hRun2, hvis, htin, htout, hn, hm', hr, hoffs, htargs⟩

theorem run_reducibleFilterPhase (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : reducibleWorkCap g.vertexCount g.arcCount ≤ workCap)
    (h5 : 5 ≤ 2 ^ bits) {vis : Fin g.vertexCount → Bool} {tin tout : Fin g.vertexCount → Nat}
    (s₀ : State L16) (hc0 : ConstRegs g.vertexCount g.arcCount r.val s₀)
    (hVis : ∀ v : Fin g.vertexCount,
      (s₀.data[visBase g.vertexCount + v.val]?).map Fin.val = some (if vis v then 1 else 0))
    (hTin : ∀ v : Fin g.vertexCount,
      (s₀.data[tinBase g.vertexCount + v.val]?).map Fin.val = some (tin v))
    (hTout : ∀ v : Fin g.vertexCount,
      (s₀.data[toutBase g.vertexCount + v.val]?).map Fin.val = some (tout v)) :
    let n := g.vertexCount
    let m := g.arcCount
    let g' := g.filterArcs (keepOfIntervals vis tin tout)
    ∃ (t : State L16) (steps : Nat),
      steps ≤ 13 * n + 16 * m + 22 ∧
      run (reducibleFilterPhase h5).code input steps (Phase.initial s₀) = some ⟨t, steps⟩ ∧
      (∀ v : Fin n, (t.data[visBase n + v.val]?).map Fin.val = some (if vis v then 1 else 0)) ∧
      (∀ v : Fin n, (t.data[tinBase n + v.val]?).map Fin.val = some (tin v)) ∧
      (∀ v : Fin n, (t.data[toutBase n + v.val]?).map Fin.val = some (tout v)) ∧
      digraphOfRamData t.data n = some g' ∧
      (t.data[5 * n + 0]?).map Fin.val = some n ∧
      (t.data[5 * n + 1]?).map Fin.val = some g'.arcCount ∧
      (t.data[5 * n + 2]?).map Fin.val = some r.val ∧
      (∀ u : Nat, u ≤ n → (t.data[5 * n + 3 + u]?).map Fin.val = some (outPrefix g' u)) ∧
      (∀ (u : Fin n) (j : Nat) (hj : j < (g'.outArcs u).length),
        (t.data[6 * n + 4 + outPrefix g' u.val + j]?).map Fin.val =
          some ((g'.outArcs u)[j]'hj).val) := by
  intro n m g'
  obtain ⟨s1, hSt1, hInv1⟩ := filterInit_steps input raw workRoom h5 s₀ hc0 hVis hTin hTout
  obtain ⟨k2, t, hk2, hRun2, hvis, htin, htout, hn, hm', hr, hoffs, htargs⟩ :=
    filterOuterLoop_steps input raw workRoom h5 n 0 (Nat.zero_add n) hInv1
  refine ⟨t, 14 + k2, by simp [outPrefix] at hk2; omega, hSt1.thenRun hRun2,
    hvis, htin, htout, digraphOfRamData_eq_of_csr t.data g' hoffs htargs,
    hn, hm', hr, hoffs, htargs⟩

end FilterPhase

/-! ### 3. Linked `reducibleDfsAndFilterProgram` & Filtered Raw-DAG Extraction -/

section LinkedDfsAndFilter

variable {bits inputCap workCap : Nat}
variable {hi : inputCap ≤ 2 ^ bits} {hw : workCap ≤ 2 ^ bits}
local notation "L16" => layout16 bits inputCap workCap hi hw

def reducibleDfsAndFilterPhases (h5 : 5 ≤ 2 ^ bits) : List (Phase L16) :=
  [dfsInitPhase h5, dfsLoopPhase, reducibleFilterPhase h5]

def reducibleDfsAndFilterPhase (h5 : 5 ≤ 2 ^ bits) : Phase L16 :=
  pipelinePhase (reducibleDfsAndFilterPhases h5)

def reducibleDfsAndFilterProgram (h5 : 5 ≤ 2 ^ bits) : Program L16 :=
  pipeline (reducibleDfsAndFilterPhases h5)

theorem reducibleDfsAndFilterPhase_code (h5 : 5 ≤ 2 ^ bits) :
    (reducibleDfsAndFilterPhase (hi := hi) (hw := hw) h5).code =
      reducibleDfsAndFilterProgram h5 :=
  pipelinePhase_code _

/-- Extract the filtered outgoing-CSR input array from `t.data[5n .. 5n + 4 + n + m')`. -/
def extractFilteredInput {outWorkCap : Nat} (t : State L16)
    (n m' : Nat) (hwOut : outWorkCap ≤ 2 ^ bits)
    (hHiOut : rawDagInputCap n m' ≤ 2 ^ bits)
    (hBound : 5 * n + rawDagInputCap n m' ≤ workCap) :
    Input (layout16 bits (rawDagInputCap n m') outWorkCap hHiOut hwOut) where
  words := Array.ofFn fun i : Fin (rawDagInputCap n m') =>
    t.data[5 * n + i.val]'(by rw [t.data_size]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) hBound)
  size_eq := by simp

theorem extractFilteredInput_valid {outWorkCap : Nat} (t : State L16)
    (g' : Digraph) (r : Fin g'.vertexCount)
    (hwOut : outWorkCap ≤ 2 ^ bits)
    (hHiOut : rawDagInputCap g'.vertexCount g'.arcCount ≤ 2 ^ bits)
    (hBound : 5 * g'.vertexCount + rawDagInputCap g'.vertexCount g'.arcCount ≤ workCap)
    (hn : (t.data[5 * g'.vertexCount + 0]?).map Fin.val = some g'.vertexCount)
    (hm : (t.data[5 * g'.vertexCount + 1]?).map Fin.val = some g'.arcCount)
    (hr : (t.data[5 * g'.vertexCount + 2]?).map Fin.val = some r.val)
    (hOff : ∀ u : Nat, u ≤ g'.vertexCount →
      (t.data[5 * g'.vertexCount + 3 + u]?).map Fin.val = some (outPrefix g' u))
    (hTarg : ∀ (u : Fin g'.vertexCount) (j : Nat) (hj : j < (g'.outArcs u).length),
      (t.data[6 * g'.vertexCount + 4 + outPrefix g' u.val + j]?).map Fin.val =
        some ((g'.outArcs u)[j]'hj).val) :
    RawDagInput (extractFilteredInput t g'.vertexCount g'.arcCount hwOut hHiOut hBound) g' r := by
  let n := g'.vertexCount
  let m' := g'.arcCount
  have hElem : ∀ (idx : Nat) (hidx : idx < rawDagInputCap n m'),
      ((extractFilteredInput t n m' hwOut hHiOut hBound).words[idx]?).map Fin.val =
        (t.data[5 * n + idx]?).map Fin.val := by
    intro idx hidx
    simp only [extractFilteredInput, Array.getElem?_ofFn, dite_eq_left hidx]
    have hD : 5 * n + idx < t.data.size := by
      rw [t.data_size]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx _) hBound
    rw [Array.getElem?_eq_getElem hD]
  refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hElem 0 (by unfold rawDagInputCap; omega)]; exact hn
  · rw [hElem 1 (by unfold rawDagInputCap; omega)]; exact hm
  · rw [hElem 2 (by unfold rawDagInputCap; omega)]; exact hr
  · intro u hu
    rw [hElem (3 + u) (by unfold rawDagInputCap; omega), ← Nat.add_assoc]
    exact hOff u hu
  · intro u j hj
    have hOutU : outPrefix g' u.val + j < m' := by
      have h1 := outPrefix_mono g' (show u.val + 1 ≤ n by exact u.isLt)
      rw [outPrefix_vertexCount, outPrefix_succ_lt g' u] at h1
      omega
    rw [hElem (4 + n + outPrefix g' u.val + j) (by unfold rawDagInputCap; omega)]
    have hIdxEq : 5 * n + (4 + n + outPrefix g' u.val + j) = 6 * n + 4 + outPrefix g' u.val + j := by
      omega
    rw [hIdxEq]
    exact hTarg u j hj

theorem run_reducibleDfsAndFilter (input : Input L16) {g : Digraph} {r : Fin g.vertexCount}
    (raw : RawDagInput input g r) (workRoom : reducibleWorkCap g.vertexCount g.arcCount ≤ workCap)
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
      let keep := keepOfIntervals vis tin tout
      let g' := g.filterArcs keep
      steps ≤ 25 * n + 72 * m + 85 ∧
      run (reducibleDfsAndFilterProgram h5) input steps (Phase.initial s₀) = some ⟨t, steps⟩ ∧
      SuccessfulTrace (reducibleDfsAndFilterProgram h5) input (Phase.initial s₀) states ⟨t, steps⟩ ∧
      tracePeakWords input states = inputCap + workCap + 16 ∧
      g'.arcCount ≤ m ∧
      digraphOfRamData t.data n = some g' ∧
      (∀ v : Fin n, vis v = true ↔ g.InitiallyReachable r v) ∧
      (∀ u v : Fin n, g.InitiallyReachable r u → g.InitiallyReachable r v →
        (T.Ancestor v u ↔ tin v ≤ tin u ∧ tin u < tout v)) ∧
      (g.IsReducibleFrom r →
        g'.IsAcyclic ∧
        (∀ failed target, g'.SurvivingPath failed r target ↔ g.SurvivingPath failed r target) ∧
        (∀ d target, g'.Dominates r d target ↔ g.Dominates r d target)) ∧
      (∀ {outWorkCap : Nat} (hwOut : outWorkCap ≤ 2 ^ bits)
          (hHiOut : rawDagInputCap n g'.arcCount ≤ 2 ^ bits)
          (hBound : 5 * n + rawDagInputCap n g'.arcCount ≤ workCap),
        RawDagInput (extractFilteredInput t n g'.arcCount hwOut hHiOut hBound) g'
          ⟨r.val, r.isLt⟩) := by
  intro n m h5
  have hRoom5 : 5 * n + 1 ≤ workCap := Nat.le_trans (reducibleWorkCap_ge_5n n m) workRoom
  obtain ⟨s1, hr1, hc1, hr5_1, hr6_1, hvis1, htin1, htout1, hstk1, hcur1, _⟩ :=
    run_dfsInitPhase input raw hRoom5 s₀
  obtain ⟨s2, st2, refEnd, hInvEnd, hEmptyEnd, hst2, hr2, hc2, hvis2, htin2, htout2, _⟩ :=
    run_dfsLoopPhase input raw hRoom5 s1 hc1 hr5_1 hr6_1 hvis1 htin1 htout1 hstk1 hcur1
  obtain ⟨s3, st3, hst3, hr3, hvis3, htin3, htout3, hDig3, hn3, hm'3, hr3_mem, hoffs3, htargs3⟩ :=
    run_reducibleFilterPhase input raw workRoom h5 s2 hc2 hvis2 htin2 htout2
  have hPr : PhasesRun input (reducibleDfsAndFilterPhases h5) s₀ (Phase.initial s3)
      ((12 * n + 23) + (st2 + (st3 + 1))) :=
    .cons hr1 (.cons hr2 (.cons hr3 .nil))
  obtain ⟨tFinal, states, _, hDataEq, hRunFinal, hTraceFinal, hPeakFinal⟩ := run_pipeline hPr
  have hDataFinal : ∀ idx : Nat, tFinal.data[idx]? = s3.data[idx]? := fun idx => by
    change tFinal.data[idx]? = (Phase.initial s3).data[idx]?
    rw [hDataEq]
  let T := hInvEnd.toRootedSearchTree hEmptyEnd
  let vis := refEnd.getVis
  let tin := refEnd.getTin
  let tout := refEnd.getTout
  let g' := g.filterArcs (keepOfIntervals vis tin tout)
  have hVisIff : ∀ v : Fin n, vis v = true ↔ g.InitiallyReachable r v :=
    hInvEnd.complete_vis_iff hEmptyEnd
  have hAncIff : ∀ u v : Fin n, g.InitiallyReachable r u → g.InitiallyReachable r v →
      (T.Ancestor v u ↔ tin v ≤ tin u ∧ tin u < tout v) :=
    fun u v hu hv => hInvEnd.ancestor_iff_intervals hEmptyEnd hu hv
  have hDigFinal : digraphOfRamData tFinal.data n = some g' := by
    apply digraphOfRamData_eq_of_csr tFinal.data g'
    · intro u hu; rw [hDataFinal]; exact hoffs3 u hu
    · intro u j hj; rw [hDataFinal]; exact htargs3 u j hj
  refine ⟨tFinal, states, (12 * n + 23) + (st2 + (st3 + 1)), T, vis, tin, tout,
    by omega, hRunFinal, hTraceFinal, ?_, filterArcs_arcCount_le g _, hDigFinal,
    hVisIff, hAncIff, ?_, ?_⟩
  · simpa [footprint, layout16] using hPeakFinal
  · intro red
    have hCert := filter_certifies_dag T red vis tin tout hVisIff hAncIff
    exact ⟨hCert.1, hCert.2.2.1, hCert.2.2.2⟩
  · intro outWorkCap hwOut hHiOut hBound
    apply extractFilteredInput_valid tFinal g' ⟨r.val, r.isLt⟩ hwOut hHiOut hBound
    · rw [hDataFinal]; exact hn3
    · rw [hDataFinal]; exact hm'3
    · rw [hDataFinal]; exact hr3_mem
    · intro u hu; rw [hDataFinal]; exact hoffs3 u hu
    · intro u j hj; rw [hDataFinal]; exact htargs3 u j hj

end LinkedDfsAndFilter

/-! ### 4. Lifting `O((n + m) L)`-Build / `O(1)`-Query DAG Oracles to Reducible Flowgraphs -/

section ReducibleOracleLifting

open PaperB.OracleContract

/-- Reducible-flowgraph oracle contract replacing `g.IsAcyclic` with `g.IsReducibleFrom r`.
`CandidateReducible M 1 0` captures Paper B v1.4 Theorem 1.1: `O((n+m)L)` build ops,
`O(n+m)` peak words, `O(n)` retained words, and `O(1)` query ops. -/
def CandidateReducible {wordSlack : Nat} (M : CandidateInterface wordSlack)
    (buildExp queryExp : Nat) : Prop :=
  ∃ (build : M.BuildProgram) (query : M.QueryProgram) (C : Nat),
    0 < C ∧
    ∀ (g : Digraph) (r : Fin g.vertexCount),
      g.IsReducibleFrom r →
      ∃ b : BuildObservation (wordBits wordSlack g.vertexCount g.arcCount),
        M.observeBuild build g r = some b ∧
        b.operations ≤ C * ((g.vertexCount + g.arcCount) * L g.vertexCount ^ buildExp) ∧
        b.peakLiveWords ≤ C * (g.vertexCount + g.arcCount) ∧
        b.words.size ≤ b.retainedWords ∧
        b.retainedWords ≤ C * g.vertexCount ∧
        ∀ (F : FailureSet g.vertexCount) (t : Fin g.vertexCount),
          ∃ q : QueryObservation,
            M.observeQuery query (b.index g.vertexCount) F t = some q ∧
            q.operations ≤ C * L g.vertexCount ^ queryExp ∧
            (q.answer = true ↔ g.ReachableAvoiding F r t)

def CandidateReducibleV14 {wordSlack : Nat} (M : CandidateInterface wordSlack) : Prop :=
  CandidateReducible M 1 0

private theorem nat_log2_mono_aux : ∀ k a b : Nat, b ≤ k → a ≤ b → Nat.log2 a ≤ Nat.log2 b
  | 0, a, b, hbk, hab => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; exact Nat.le_refl _
  | k + 1, a, b, hbk, hab => by
    rw [Nat.log2_def a, Nat.log2_def b]
    split
    · split
      · exact Nat.succ_le_succ
          (nat_log2_mono_aux k (a / 2) (b / 2) (by omega) (Nat.div_le_div_right hab))
      · omega
    · exact Nat.zero_le _

private theorem nat_log2_mono (a b : Nat) (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b :=
  nat_log2_mono_aux b a b (Nat.le_refl _) h

private theorem wordBits_mono (wordSlack n m1 m2 : Nat) (h : m1 ≤ m2) :
    wordBits wordSlack n m1 ≤ wordBits wordSlack n m2 := by
  unfold wordBits L
  have hLog : Nat.log2 (n + m1 + 1) ≤ Nat.log2 (n + m2 + 1) :=
    nat_log2_mono (n + m1 + 1) (n + m2 + 1) (by omega)
  omega

private theorem reducibleWordBits_ge5 (wordSlack n m : Nat) (hSlack : 3 ≤ wordSlack) (hn : 0 < n) :
    5 ≤ 2 ^ wordBits wordSlack n m := by
  have hFit := reducibleWordBits_fit wordSlack n m hSlack
  dsimp only at hFit
  have hCap := hFit.1
  unfold rawDagInputCap at hCap
  omega

private def unpackWordList {bits : Nat} (bits' : Nat) :
    List (Word bits) → Option (List (Word bits'))
  | [] => some []
  | w :: ws =>
    if hw : w.val < 2 ^ bits' then
      (unpackWordList bits' ws).map (⟨w.val, hw⟩ :: ·)
    else none

private theorem unpackWordList_map {bits bits' : Nat} (hPow : 2 ^ bits' ≤ 2 ^ bits) :
    ∀ xs : List (Word bits'),
      unpackWordList bits' (xs.map fun w : Word bits' =>
        (⟨w.val, Nat.lt_of_lt_of_le w.isLt hPow⟩ : Word bits)) = some xs
  | [] => rfl
  | x :: xs => by
    have hxLt : x.val < 2 ^ bits' := x.isLt
    simp only [List.map_cons, unpackWordList, dite_eq_left hxLt, unpackWordList_map hPow xs,
      Option.map_some]

private def liftRunDfsFilterAux {wordSlack : Nat}
    (g : Digraph) (r : Fin g.vertexCount)
    (hi : rawDagInputCap g.vertexCount g.arcCount ≤ 2 ^ wordBits wordSlack g.vertexCount g.arcCount)
    (hw : reducibleWorkCap g.vertexCount g.arcCount ≤ 2 ^ wordBits wordSlack g.vertexCount g.arcCount)
    (h5 : 5 ≤ 2 ^ wordBits wordSlack g.vertexCount g.arcCount) : Option (Nat × Digraph) :=
  (run (reducibleDfsAndFilterProgram (hi := hi) (hw := hw) h5)
      (rawInputOfDigraph g r hi hw)
      (25 * g.vertexCount + 72 * g.arcCount + 85)
      (SealedBuild.initialState (layout16 (wordBits wordSlack g.vertexCount g.arcCount)
        (rawDagInputCap g.vertexCount g.arcCount)
        (reducibleWorkCap g.vertexCount g.arcCount) hi hw))).bind fun res =>
    (digraphOfRamData res.finalState.data g.vertexCount).map fun g' => (res.executed, g')

private def liftRunDfsFilter {wordSlack : Nat} (hSlack : 3 ≤ wordSlack)
    (g : Digraph) (r : Fin g.vertexCount) : Option (Nat × Digraph) :=
  liftRunDfsFilterAux g r
    (reducibleWordBits_fit wordSlack g.vertexCount g.arcCount hSlack).1
    (reducibleWordBits_fit wordSlack g.vertexCount g.arcCount hSlack).2
    (reducibleWordBits_ge5 wordSlack g.vertexCount g.arcCount hSlack (Fin.pos r))

private def liftObserveBuildStep {wordSlack : Nat} (M : CandidateInterface wordSlack)
    (build : M.BuildProgram) (g : Digraph) (r : Fin g.vertexCount)
    (dfsOps : Nat) (g' : Digraph) :
    Option (BuildObservation (wordBits wordSlack g.vertexCount g.arcCount)) :=
  let n := g.vertexCount
  let m := g.arcCount
  let bits := wordBits wordSlack n m
  if hSizeEq : g'.vertexCount = n then
    if hmLe : g'.arcCount ≤ m then
      (M.observeBuild build g' ⟨r.val, by rw [hSizeEq]; exact r.isLt⟩).map fun b' =>
        let bits' := wordBits wordSlack g'.vertexCount g'.arcCount
        have hBitsLe : bits' ≤ bits := by
          have hBitsEq : bits' = wordBits wordSlack n g'.arcCount := by simp [bits', hSizeEq]
          rw [hBitsEq]
          exact wordBits_mono wordSlack n g'.arcCount m hmLe
        have hBitsFit : bits' < 2 ^ bits :=
          Nat.lt_of_le_of_lt hBitsLe (Nat.lt_pow_self (by decide : 1 < 2))
        have hPowLe : 2 ^ bits' ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) hBitsLe
        let hdr : Word bits := ⟨bits', hBitsFit⟩
        let payload : Array (Word bits) :=
          b'.words.map fun w => ⟨w.val, Nat.lt_of_lt_of_le w.isLt hPowLe⟩
        let dfsPeak := rawDagInputCap n m + reducibleWorkCap n m + 16
        { words := #[hdr] ++ payload
          operations := dfsOps + b'.operations
          peakLiveWords := max dfsPeak b'.peakLiveWords
          retainedWords := b'.retainedWords + 1 }
    else none
  else none

private def liftObserveBuildBody {wordSlack : Nat} (M : CandidateInterface wordSlack)
    (build : M.BuildProgram) (g : Digraph) (r : Fin g.vertexCount)
    (res : Option (Nat × Digraph)) :
    Option (BuildObservation (wordBits wordSlack g.vertexCount g.arcCount)) :=
  res.bind fun p => liftObserveBuildStep M build g r p.1 p.2

private def liftObserveQuery {wordSlack : Nat} (M : CandidateInterface wordSlack)
    (query : M.QueryProgram) (I : WordIndex) (F : FailureSet I.vertices) (t : Fin I.vertices) :
    Option QueryObservation :=
  match I.words.toList with
  | [] => none
  | wHdr :: rest =>
    match unpackWordList wHdr.val rest with
    | none => none
    | some ws' =>
      let I' : WordIndex := ⟨I.vertices, wHdr.val, ws'.toArray⟩
      (M.observeQuery query I' F t).map fun q => ⟨q.answer, q.operations + 1⟩

private theorem liftObserveQuery_cons {wordSlack : Nat} (M : CandidateInterface wordSlack)
    (query : M.QueryProgram) (I : WordIndex) (F : FailureSet I.vertices) (t : Fin I.vertices)
    (wHdr : Word I.bits) (rest : List (Word I.bits)) (ws' : List (Word wHdr.val))
    (hList : I.words.toList = wHdr :: rest)
    (hUnpack : unpackWordList wHdr.val rest = some ws') :
    liftObserveQuery M query I F t =
      (M.observeQuery query ⟨I.vertices, wHdr.val, ws'.toArray⟩ F t).map
        fun q => ⟨q.answer, q.operations + 1⟩ := by
  unfold liftObserveQuery
  rw [hList]
  dsimp only
  rw [hUnpack]

/-- Constructive reducible-flowgraph wrapper around any DAG `CandidateInterface`:
on build, executes the Word-RAM DFS + retreat-arc filter bytecode on `rawInputOfDigraph g r`,
decodes the certified DAG `g'` via `digraphOfRamData`, runs `M.observeBuild build g' r`,
and prepends the narrower index bit-width word `bits'` so queries decode in `O(1)` time. -/
def liftCandidateInterface {wordSlack : Nat} (hSlack : 3 ≤ wordSlack)
    (M : CandidateInterface wordSlack) : CandidateInterface wordSlack where
  BuildProgram := M.BuildProgram
  QueryProgram := M.QueryProgram
  observeBuild build g r := liftObserveBuildBody M build g r (liftRunDfsFilter hSlack g r)
  observeQuery query I F t := liftObserveQuery M query I F t

private theorem run_mono_fuel {bits : Nat} {L : Layout bits} {code : Program L} {input : Input L} :
    ∀ {k fuel : Nat} {s t : State L}, k ≤ fuel → run code input k s = some ⟨t, k⟩ →
      run code input fuel s = some ⟨t, k⟩
  | 0, _, _, _, _, h => by simp [run] at h
  | _ + 1, 0, _, _, hk, _ => by omega
  | k + 1, fuel + 1, s, t, hk, h => by
    unfold run at h ⊢
    cases hst : step code input s with
    | none => simp [hst] at h
    | some tr =>
      cases tr with
      | halted t' =>
        simp only [hst, Option.some.injEq] at h
        cases h; rfl
      | next s' =>
        simp only [hst] at h
        cases hRec : run code input k s' with
        | none => simp [hRec] at h
        | some r =>
          simp only [hRec, Option.some.injEq] at h
          have hStEq : r.finalState = t := by cases h; rfl
          have hExEq : r.executed = k := by cases h; rfl
          have hRec' : run code input k s' = some ⟨t, k⟩ := by
            rw [hRec, ← hStEq, ← hExEq]
          have hSub := run_mono_fuel (k := k) (fuel := fuel) (by omega) hRec'
          simp [hSub]

private theorem option_match_some {α β : Type} (a : α) (f : α → Option β) :
    (match (some a : Option α) with | none => none | some x => f x) = f a := rfl

private theorem liftRunDfsFilter_sound {wordSlack : Nat} (hSlack : 3 ≤ wordSlack)
    (g : Digraph) (r : Fin g.vertexCount) (hRed : g.IsReducibleFrom r) :
    ∃ (steps : Nat) (vis : Fin g.vertexCount → Bool) (tin tout : Fin g.vertexCount → Nat),
      let g' := g.filterArcs (keepOfIntervals vis tin tout)
      steps ≤ 25 * g.vertexCount + 72 * g.arcCount + 85 ∧
      liftRunDfsFilter hSlack g r = some (steps, g') ∧
      g'.arcCount ≤ g.arcCount ∧
      g'.IsAcyclic ∧
      (∀ failed target, g'.SurvivingPath failed r target ↔ g.SurvivingPath failed r target) ∧
      (∀ d target, g'.Dominates r d target ↔ g.Dominates r d target) := by
  let hi := (reducibleWordBits_fit wordSlack g.vertexCount g.arcCount hSlack).1
  let hw := (reducibleWordBits_fit wordSlack g.vertexCount g.arcCount hSlack).2
  let L16 := layout16 (wordBits wordSlack g.vertexCount g.arcCount)
    (rawDagInputCap g.vertexCount g.arcCount) (reducibleWorkCap g.vertexCount g.arcCount) hi hw
  let h5 : 5 ≤ 2 ^ wordBits wordSlack g.vertexCount g.arcCount :=
    reducibleWordBits_ge5 wordSlack g.vertexCount g.arcCount hSlack (Fin.pos r)
  let input := rawInputOfDigraph g r hi hw
  have raw : RawDagInput input g r := rawInputOfDigraph_valid g r hi hw
  let s₀ := SealedBuild.initialState L16
  obtain ⟨tFinal, states, steps, T, vis, tin, tout, hStepsLe, hRunSteps, _, _,
      hmLe, hDig, hVisIff, hAncIff, hRedCert, _⟩ :=
    run_reducibleDfsAndFilter input raw (Nat.le_refl _) s₀
  have hPhaseInit : Phase.initial s₀ = s₀ := rfl
  rw [hPhaseInit] at hRunSteps
  have hProgEq : reducibleDfsAndFilterProgram (hi := hi) (hw := hw)
      (by have := Fin.pos r; have := raw.cap_ge; unfold rawDagInputCap at this; omega) =
      reducibleDfsAndFilterProgram h5 :=
    congrArg reducibleDfsAndFilterProgram (Subsingleton.elim _ _)
  rw [hProgEq] at hRunSteps
  have hRunFuel : run (reducibleDfsAndFilterProgram h5) input
      (25 * g.vertexCount + 72 * g.arcCount + 85) s₀ = some ⟨tFinal, steps⟩ :=
    run_mono_fuel hStepsLe hRunSteps
  have hCert := hRedCert hRed
  refine ⟨steps, vis, tin, tout, hStepsLe, ?_, hmLe, hCert.1, hCert.2.1, hCert.2.2⟩
  unfold liftRunDfsFilter liftRunDfsFilterAux
  rw [hRunFuel, Option.bind_some, hDig, Option.map_some]

theorem liftCandidateInterface_sound {wordSlack : Nat} (hSlack : 3 ≤ wordSlack)
    (M : CandidateInterface wordSlack) (buildExp queryExp : Nat) :
    Candidate M buildExp queryExp →
    CandidateReducible (liftCandidateInterface hSlack M) buildExp queryExp := by
  intro hDag
  rcases hDag with ⟨build, query, C, hC, hDagSpec⟩
  refine ⟨build, query, C + 110, by omega, ?_⟩
  intro g r hRed
  let n := g.vertexCount
  let m := g.arcCount
  let bits := wordBits wordSlack n m
  have hL := liftRunDfsFilter_sound hSlack g r hRed
  apply hL.elim; intro steps hL1
  apply hL1.elim; intro vis hL2
  apply hL2.elim; intro tin hL3
  apply hL3.elim; intro tout hRest
  have hStepsLe := hRest.1
  have hRunFilter := hRest.2.1
  have hmLe := hRest.2.2.1
  have hAcyc := hRest.2.2.2.1
  have hSurv := hRest.2.2.2.2.1
  let g' := g.filterArcs (keepOfIntervals vis tin tout)
  have hSizeEq : g'.vertexCount = n := rfl
  let r' : Fin g'.vertexCount := ⟨r.val, r.isLt⟩
  apply (hDagSpec g' r' hAcyc).elim; intro b' hb'Rest
  have hb'Obs := hb'Rest.1
  have hb'Ops := hb'Rest.2.1
  have hb'Peak := hb'Rest.2.2.1
  have hb'Pay := hb'Rest.2.2.2.1
  have hb'Ret := hb'Rest.2.2.2.2.1
  have hb'Q := hb'Rest.2.2.2.2.2
  let bits' := wordBits wordSlack g'.vertexCount g'.arcCount
  have hBitsLe : bits' ≤ bits := wordBits_mono wordSlack n g'.arcCount m hmLe
  have hBitsFit : bits' < 2 ^ bits :=
    Nat.lt_of_le_of_lt hBitsLe (Nat.lt_pow_self (by decide : 1 < 2))
  have hPowLe : 2 ^ bits' ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) hBitsLe
  let hdr : Word bits := ⟨bits', hBitsFit⟩
  let payload : Array (Word bits) :=
    b'.words.map fun w => ⟨w.val, Nat.lt_of_lt_of_le w.isLt hPowLe⟩
  let dfsPeak := rawDagInputCap n m + reducibleWorkCap n m + 16
  let b : BuildObservation bits :=
    { words := #[hdr] ++ payload
      operations := steps + b'.operations
      peakLiveWords := max dfsPeak b'.peakLiveWords
      retainedWords := b'.retainedWords + 1 }
  have hObs : (liftCandidateInterface hSlack M).observeBuild build g r = some b := by
    change liftObserveBuildBody M build g r (liftRunDfsFilter hSlack g r) = some b
    rw [hRunFilter]
    unfold liftObserveBuildBody
    rw [Option.bind_some]
    unfold liftObserveBuildStep
    dsimp only
    rw [dite_eq_left hSizeEq, dite_eq_left hmLe, hb'Obs, Option.map_some]
  have hnPos : 1 ≤ n := Fin.pos r
  have hOneLeLPow : 1 ≤ L n ^ buildExp := Nat.one_le_pow _ _ (one_le_L n)
  have hDfsOpsBound : steps ≤ 110 * ((n + m) * L n ^ buildExp) := by
    calc
      steps ≤ 25 * n + 72 * m + 85 := hStepsLe
      _ ≤ 110 * (n + m) := by omega
      _ = 110 * ((n + m) * 1) := by rw [Nat.mul_one]
      _ ≤ 110 * ((n + m) * L n ^ buildExp) :=
        Nat.mul_le_mul_left 110 (Nat.mul_le_mul_left (n + m) hOneLeLPow)
  have hb'OpsBound : b'.operations ≤ C * ((n + m) * L n ^ buildExp) := by
    calc
      b'.operations ≤ C * ((n + g'.arcCount) * L n ^ buildExp) := hb'Ops
      _ ≤ C * ((n + m) * L n ^ buildExp) :=
        Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ (Nat.add_le_add_left hmLe n))
  have hDfsPeakBound : dfsPeak ≤ 110 * (n + m) := by
    unfold dfsPeak rawDagInputCap reducibleWorkCap
    omega
  have hb'PeakBound : b'.peakLiveWords ≤ C * (n + m) :=
    Nat.le_trans hb'Peak (Nat.mul_le_mul_left C (Nat.add_le_add_left hmLe n))
  refine ⟨b, hObs, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      b.operations = steps + b'.operations := rfl
      _ ≤ 110 * ((n + m) * L n ^ buildExp) + C * ((n + m) * L n ^ buildExp) :=
        Nat.add_le_add hDfsOpsBound hb'OpsBound
      _ = (C + 110) * ((n + m) * L n ^ buildExp) := by rw [← Nat.add_mul, Nat.add_comm 110 C]
  · change max dfsPeak b'.peakLiveWords ≤ (C + 110) * (n + m)
    exact Nat.max_le.mpr
      ⟨Nat.le_trans hDfsPeakBound (Nat.mul_le_mul_right _ (by omega)),
       Nat.le_trans hb'PeakBound (Nat.mul_le_mul_right _ (by omega))⟩
  · change (#[hdr] ++ payload).size ≤ b'.retainedWords + 1
    simp only [Array.size_append, List.size_toArray, List.length_singleton, payload, Array.size_map]
    omega
  · change b'.retainedWords + 1 ≤ (C + 110) * n
    have hRet : b'.retainedWords + 1 ≤ C * n + n := Nat.add_le_add hb'Ret hnPos
    have hMul : C * n + n = (C + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    calc
      b'.retainedWords + 1 ≤ (C + 1) * n := hMul ▸ hRet
      _ ≤ (C + 110) * n := Nat.mul_le_mul_right n (by omega)
  · intro F t
    apply (hb'Q F t).elim; intro q' hq'Rest
    have hq'Obs := hq'Rest.1
    have hq'Ops := hq'Rest.2.1
    have hq'Ans := hq'Rest.2.2
    refine ⟨⟨q'.answer, q'.operations + 1⟩, ?_, ?_, ?_⟩
    · change liftObserveQuery M query (b.index n) F t = some ⟨q'.answer, q'.operations + 1⟩
      have hList : (b.index n).words.toList = hdr :: payload.toList := by
        simp [BuildObservation.index, b]
      have hPayloadList : payload.toList =
          b'.words.toList.map fun w => ⟨w.val, Nat.lt_of_lt_of_le w.isLt hPowLe⟩ := by
        simp [payload]
      have hUnpack : unpackWordList hdr.val payload.toList = some b'.words.toList := by
        rw [hPayloadList]
        exact unpackWordList_map hPowLe b'.words.toList
      rw [liftObserveQuery_cons M query (b.index n) F t hdr payload.toList b'.words.toList hList hUnpack]
      dsimp only [BuildObservation.index]
      have hArr : b'.words.toList.toArray = b'.words := by simp
      rw [hArr]
      change Option.map (fun q : QueryObservation => (⟨q.answer, q.operations + 1⟩ : QueryObservation))
          (M.observeQuery query (b'.index g'.vertexCount) F t) =
        some ⟨q'.answer, q'.operations + 1⟩
      rw [hq'Obs, Option.map_some]
    · have hOneLeQ : 1 ≤ L n ^ queryExp := Nat.one_le_pow _ _ (one_le_L n)
      calc
        q'.operations + 1 ≤ C * L n ^ queryExp + L n ^ queryExp :=
          Nat.add_le_add hq'Ops hOneLeQ
        _ = (C + 1) * L n ^ queryExp := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (C + 110) * L n ^ queryExp := Nat.mul_le_mul_right _ (by omega)
    · rw [hq'Ans]
      exact hSurv F.Mem t

/-- Specialization to Paper B v1.4 Theorem 1.1 (`O((n+m)L)` build / `O(1)` query). -/
theorem liftCandidateInterface_v14 {wordSlack : Nat} (hSlack : 3 ≤ wordSlack)
    (M : CandidateInterface wordSlack) :
    Candidate M 1 0 →
    CandidateReducibleV14 (liftCandidateInterface hSlack M) :=
  liftCandidateInterface_sound hSlack M 1 0

/-- Since every acyclic digraph is reducible (`Digraph.reducible_of_acyclic`),
the lifted oracle handles every graph that is acyclic or reducible from `r`. -/
theorem liftCandidateInterface_acyclic_or_reducible {wordSlack : Nat} (hSlack : 3 ≤ wordSlack)
    (M : CandidateInterface wordSlack) :
    Candidate M 1 0 →
    ∃ (build : (liftCandidateInterface hSlack M).BuildProgram)
      (query : (liftCandidateInterface hSlack M).QueryProgram) (C : Nat),
      0 < C ∧
      ∀ (g : Digraph) (r : Fin g.vertexCount),
        (g.IsAcyclic ∨ g.IsReducibleFrom r) →
        ∃ b : BuildObservation (wordBits wordSlack g.vertexCount g.arcCount),
          (liftCandidateInterface hSlack M).observeBuild build g r = some b ∧
          b.operations ≤ C * ((g.vertexCount + g.arcCount) * L g.vertexCount ^ 1) ∧
          b.peakLiveWords ≤ C * (g.vertexCount + g.arcCount) ∧
          b.words.size ≤ b.retainedWords ∧
          b.retainedWords ≤ C * g.vertexCount ∧
          ∀ (F : FailureSet g.vertexCount) (t : Fin g.vertexCount),
            ∃ q : QueryObservation,
              (liftCandidateInterface hSlack M).observeQuery query (b.index g.vertexCount) F t = some q ∧
              q.operations ≤ C * L g.vertexCount ^ 0 ∧
              (q.answer = true ↔ g.ReachableAvoiding F r t) := by
  intro hDag
  obtain ⟨build, query, C, hC, hRed⟩ := liftCandidateInterface_v14 hSlack M hDag
  refine ⟨build, query, C, hC, fun g r hOr => ?_⟩
  rcases hOr with hAcyc | hRedG
  · exact hRed g r (Digraph.reducible_of_acyclic r hAcyc)
  · exact hRed g r hRedG

/-- Direct Word-RAM composition theorem: given ANY Word-RAM DAG builder + query oracle
taking raw DAG CSR input for acyclic `g'` in `O((n + m') L)` build ops, `O(n + m')` peak
words, `O(n)` retained index words, and `O(1)` query ops, executing `reducibleDfsAndFilterProgram`
before it handles any reducible flowgraph `(g, r)` with `g.IsReducibleFrom r` within
`O((n + m) L)` build ops, `O(n + m)` peak live words, `O(n)` retained words, and `O(1)` queries. -/
theorem ramReducibleOracleComposition {wordSlack : Nat} (hSlack : 3 ≤ wordSlack)
    (IndexState : Type)
    (dagBuild : ∀ {bits : Nat} (g' : Digraph) (_r' : Fin g'.vertexCount)
      (hi' : rawDagInputCap g'.vertexCount g'.arcCount ≤ 2 ^ bits)
      (hw' : reducibleWorkCap g'.vertexCount g'.arcCount ≤ 2 ^ bits),
      Input (layout16 bits (rawDagInputCap g'.vertexCount g'.arcCount)
        (reducibleWorkCap g'.vertexCount g'.arcCount) hi' hw') →
      Option (IndexState × Nat × Nat × Nat))
    (dagQuery : IndexState → {n : Nat} → FailureSet n → Fin n → Bool × Nat)
    (C : Nat) (hC : 0 < C)
    (hDagBuild : ∀ {bits : Nat} (g' : Digraph) (r' : Fin g'.vertexCount)
      (hi' : rawDagInputCap g'.vertexCount g'.arcCount ≤ 2 ^ bits)
      (hw' : reducibleWorkCap g'.vertexCount g'.arcCount ≤ 2 ^ bits)
      (in' : Input (layout16 bits (rawDagInputCap g'.vertexCount g'.arcCount)
        (reducibleWorkCap g'.vertexCount g'.arcCount) hi' hw')),
      RawDagInput in' g' r' → g'.IsAcyclic →
      ∃ (idx : IndexState) (ops peak retained : Nat),
        dagBuild g' r' hi' hw' in' = some (idx, ops, peak, retained) ∧
        ops ≤ C * ((g'.vertexCount + g'.arcCount) * OracleContract.L g'.vertexCount) ∧
        peak ≤ C * (g'.vertexCount + g'.arcCount) ∧
        retained ≤ C * g'.vertexCount ∧
        ∀ (F : FailureSet g'.vertexCount) (t : Fin g'.vertexCount),
          let q := dagQuery idx F t
          q.2 ≤ C ∧ (q.1 = true ↔ g'.ReachableAvoiding F r' t)) :
    ∀ (g : Digraph) (r : Fin g.vertexCount), g.IsReducibleFrom r →
      let n := g.vertexCount
      let m := g.arcCount
      let bits := OracleContract.wordBits wordSlack n m
      have hFit := reducibleWordBits_fit wordSlack n m hSlack
      let L16 := layout16 bits (rawDagInputCap n m) (reducibleWorkCap n m) hFit.1 hFit.2
      let h5 : 5 ≤ 2 ^ bits := reducibleWordBits_ge5 wordSlack n m hSlack (Fin.pos r)
      ∃ (tRam : State L16) (states : List (State L16)) (dfsFilterSteps : Nat)
        (g' : Digraph) (hV : g'.vertexCount = n) (idx : IndexState) (dagOps dagPeak retained : Nat),
        run (reducibleDfsAndFilterProgram h5) (rawInputOfDigraph g r hFit.1 hFit.2)
          dfsFilterSteps (SealedBuild.initialState L16) = some ⟨tRam, dfsFilterSteps⟩ ∧
        SuccessfulTrace (reducibleDfsAndFilterProgram h5) (rawInputOfDigraph g r hFit.1 hFit.2)
          (SealedBuild.initialState L16) states ⟨tRam, dfsFilterSteps⟩ ∧
        g'.arcCount ≤ m ∧
        g'.IsAcyclic ∧
        (∃ (hi' : rawDagInputCap g'.vertexCount g'.arcCount ≤ 2 ^ bits)
           (hw' : reducibleWorkCap g'.vertexCount g'.arcCount ≤ 2 ^ bits)
           (in' : Input (layout16 bits (rawDagInputCap g'.vertexCount g'.arcCount)
             (reducibleWorkCap g'.vertexCount g'.arcCount) hi' hw')),
          RawDagInput in' g' ⟨r.val, hV ▸ r.isLt⟩ ∧
          dagBuild g' ⟨r.val, hV ▸ r.isLt⟩ hi' hw' in' = some (idx, dagOps, dagPeak, retained)) ∧
        dfsFilterSteps + dagOps ≤ (C + 110) * ((n + m) * OracleContract.L n) ∧
        max (tracePeakWords (rawInputOfDigraph g r hFit.1 hFit.2) states) dagPeak ≤ (C + 32) * (n + m) ∧
        retained ≤ C * n ∧
        (∀ (F : FailureSet n) (t : Fin n),
          let q := dagQuery idx F t
          q.2 ≤ C ∧ (q.1 = true ↔ g.ReachableAvoiding F r t)) := by
  intro g r hRed
  dsimp only
  let n := g.vertexCount
  let m := g.arcCount
  let bits := OracleContract.wordBits wordSlack n m
  have hFit := reducibleWordBits_fit wordSlack n m hSlack
  let L16 := layout16 bits (rawDagInputCap n m) (reducibleWorkCap n m) hFit.1 hFit.2
  let h5 : 5 ≤ 2 ^ bits := reducibleWordBits_ge5 wordSlack n m hSlack (Fin.pos r)
  let input := rawInputOfDigraph g r hFit.1 hFit.2
  have raw : RawDagInput input g r := rawInputOfDigraph_valid g r hFit.1 hFit.2
  obtain ⟨tFinal, states, steps, T, vis, tin, tout, hStepsLe, hRunSteps, hTrace, hPeak,
      hmLe, _, _, _, hRedCert, hExtract⟩ :=
    run_reducibleDfsAndFilter input raw (Nat.le_refl _) (SealedBuild.initialState L16)
  let g' := g.filterArcs (keepOfIntervals vis tin tout)
  have hmLe' : g'.arcCount ≤ m := hmLe
  have hCert := hRedCert hRed
  have hFit1 : rawDagInputCap n m ≤ 2 ^ bits := hFit.1
  have hFit2 : reducibleWorkCap n m ≤ 2 ^ bits := hFit.2
  have hi' : rawDagInputCap g'.vertexCount g'.arcCount ≤ 2 ^ bits := by
    unfold rawDagInputCap at hFit1 ⊢; change 4 + n + g'.arcCount ≤ 2 ^ bits; dsimp only [g', n, m] at hmLe' ⊢; omega
  have hw' : reducibleWorkCap g'.vertexCount g'.arcCount ≤ 2 ^ bits := by
    unfold reducibleWorkCap at hFit2 ⊢; change 6 * n + g'.arcCount + 5 ≤ 2 ^ bits; dsimp only [g', n, m] at hmLe' ⊢; omega
  have hBound : 5 * n + rawDagInputCap n g'.arcCount ≤ reducibleWorkCap n m := by
    unfold rawDagInputCap reducibleWorkCap; dsimp only [g', n, m] at hmLe' ⊢; omega
  let in' := extractFilteredInput tFinal n g'.arcCount hw' hi' hBound
  have raw' : RawDagInput in' g' ⟨r.val, r.isLt⟩ := hExtract hw' hi' hBound
  obtain ⟨idx, dagOps, dagPeak, retained, hBuildEq, hOps, hDagPeak, hRet, hQ⟩ :=
    hDagBuild g' ⟨r.val, r.isLt⟩ hi' hw' in' raw' hCert.1
  have hnPos : 1 ≤ n := Fin.pos r
  have hOneLeL : 1 ≤ OracleContract.L n := OracleContract.one_le_L n
  have hStepsBound : steps ≤ 110 * ((n + m) * OracleContract.L n) := by
    calc
      steps ≤ 25 * n + 72 * m + 85 := hStepsLe
      _ ≤ 110 * (n + m) := by omega
      _ = 110 * ((n + m) * 1) := by omega
      _ ≤ 110 * ((n + m) * OracleContract.L n) :=
        Nat.mul_le_mul_left 110 (Nat.mul_le_mul_left (n + m) hOneLeL)
  have hDagOpsBound : dagOps ≤ C * ((n + m) * OracleContract.L n) :=
    Nat.le_trans hOps (Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ (Nat.add_le_add_left hmLe' n)))
  have hRamPeakBound : tracePeakWords input states ≤ 32 * (n + m) := by
    rw [hPeak]
    unfold rawDagInputCap reducibleWorkCap
    dsimp only [n, m] at hnPos ⊢
    omega
  have hDagPeakBound : dagPeak ≤ C * (n + m) :=
    Nat.le_trans hDagPeak (Nat.mul_le_mul_left C (Nat.add_le_add_left hmLe' n))
  refine ⟨tFinal, states, steps, g', rfl, idx, dagOps, dagPeak, retained,
    hRunSteps, hTrace, hmLe', hCert.1, ⟨hi', hw', in', raw', hBuildEq⟩,
    ?_, ?_, hRet, ?_⟩
  · calc
      steps + dagOps ≤ 110 * ((n + m) * OracleContract.L n) + C * ((n + m) * OracleContract.L n) :=
        Nat.add_le_add hStepsBound hDagOpsBound
      _ = (C + 110) * ((n + m) * OracleContract.L n) := by rw [← Nat.add_mul, Nat.add_comm 110 C]
  · exact Nat.max_le.mpr
      ⟨Nat.le_trans hRamPeakBound (Nat.mul_le_mul_right _ (by omega)),
       Nat.le_trans hDagPeakBound (Nat.mul_le_mul_right _ (by omega))⟩
  · intro F t
    obtain ⟨hq2, hq1⟩ := hQ F t
    exact ⟨hq2, hq1.trans (hCert.2.1 F.Mem t)⟩

end ReducibleOracleLifting

end PaperB.RamReducibleFilter
