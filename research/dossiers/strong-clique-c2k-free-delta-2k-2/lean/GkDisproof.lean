/- v2 (2026-11-28): family renamed H_k -> G_k (Lean `Hk`->`Gk`, `hk*`->`gk*`) to avoid collision with the hairy-clique H_k of Cames van Batenburg 2018 thesis; mathematically identical to partA_snapshot (VERIFY_A.md PASS-WITH-CONDITIONS).

  Candidate Disproof of Conjecture 7 (Cames van Batenburg–Kang–Pirot, arXiv:1903.06087 / Indag. Math. 2020)
  and Conjecture 5 (Cho–Choi–Kim–Park, arXiv:2003.10139 / JGT 2021) at Δ = 2k - 2 for all k ≥ 3.

  Notation note: Following `STRC6/BRIEF_PRIOR.md` and `STRC6/PLAN.md`, this file names the
  counterexample family `Gk` (on `4k - 4` vertices). Note that Wouter Cames van Batenburg's
  2018 PhD thesis uses `H_k` to denote the hairy clique; any external publication should rename
  this counterexample family (e.g. `X_k`) to avoid collision.

  Proof hygiene:
  - Zero `sorry`, zero `native_decide`, zero custom axioms, zero `Classical.choice`.
  - Independent kernel `decide` checks for `k = 3` and `k = 4`, plus general theorem for all `k ≥ 3`.
  - Fidelity bridge to Mathlib's `SimpleGraph.degree`, `SimpleGraph.maxDegree`,
    `SimpleGraph.lineGraph` (distance ≤ 2), and `SimpleGraph.Walk.IsCycle` is in `GkBridge.lean`.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card

set_option Elab.async false

namespace STRC6

/-! ### Core Definitions -/

/-- Two edges `e₁, e₂ : Sym2 V` are adjacent in `L(G)²` (pairwise distance ≤ 2 in the line graph):
    some endpoint of `e₁` equals (distance ≤ 1) or is adjacent in `G` to (distance 2) some endpoint of `e₂`. -/
def StrongAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b : V, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)

/-- A finite set of edges `C : Finset (Sym2 V)` is a strong clique of size at least `T` in `G`:
    `|C| ≥ T`, every element of `C` is an edge of `G`, and every pair in `C` is `StrongAdj`. -/
structure IsStrongClique {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ) : Prop where
  card_ge : T ≤ C.card
  subset_edges : ∀ e ∈ C.val, ∃ a b : V, e = s(a, b) ∧ G.Adj a b
  pairwise_strong : ∀ e₁ ∈ C.val, ∀ e₂ ∈ C.val, StrongAdj G e₁ e₂

/-- Constructive degree on `Fin n` with decidable adjacency (proved equal to `G.degree v` in `GkBridge.lean`). -/
def finDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  ((List.finRange n).filter fun w => decide (G.Adj v w)).length

/-- Maximum degree of `G` on `Fin n` is at most `Δ` (proved equivalent to `∀ v, G.degree v ≤ Δ` in `GkBridge.lean`). -/
def MaxDegreeLe {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) : Prop :=
  ∀ v : Fin n, finDeg G v ≤ Δ

/-- Subgraph cycle containment: `G` contains a simple cycle `C_L` of length `L ≥ 3`.
    Equivalence with Mathlib's `SimpleGraph.Walk.IsCycle` is proved in `GkBridge.lean`. -/
def HasCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → V, Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩)

/-- `F`-freeness (subgraph `C_L`-free): `G` contains no `L`-cycle as a subgraph. -/
def CycleFree {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ¬ HasCycle G L

/-! ### Constructive List Combinatorics Helpers (No `Finset.univ`, No `Classical.choice`) -/

private def listErase {α : Type*} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: bs => if b = a then bs else b :: listErase a bs

private lemma listErase_length_of_mem {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ l → (listErase a l).length = l.length - 1
  | [], h => by cases h
  | b :: bs, h => by
    dsimp [listErase]
    by_cases hba : b = a
    · simp [hba]
    · simp only [hba, ↓reduceIte, List.length_cons]
      have ha : a ∈ bs := by rcases List.mem_cons.mp h with rfl | h'; exact absurd rfl hba; exact h'
      have ih := listErase_length_of_mem a bs ha
      have hpos : 0 < bs.length := List.length_pos_of_mem ha
      omega

private lemma listErase_mem_of_ne {α : Type*} [DecidableEq α] {a x : α}
    (hne : x ≠ a) : ∀ l : List α, x ∈ listErase a l ↔ x ∈ l
  | [] => by simp [listErase]
  | b :: bs => by
    dsimp [listErase]
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte, List.mem_cons]
      exact ⟨Or.inr, fun hx => by rcases hx with rfl | hx; exact absurd rfl hne; exact hx⟩
    · simp only [hba, ↓reduceIte, List.mem_cons, listErase_mem_of_ne hne bs]

private lemma listErase_mem_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {a x : α}, x ∈ listErase a l ↔ x ≠ a ∧ x ∈ l
  | [], _, a, x => by simp [listErase]
  | b :: bs, hnd, a, x => by
    rcases List.nodup_cons.mp hnd with ⟨hb, hbs⟩
    dsimp [listErase]
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte, List.mem_cons]
      exact ⟨fun hx => ⟨fun h => by subst h; exact hb hx, Or.inr hx⟩,
             fun ⟨hne, hx⟩ => by rcases hx with rfl | hx; exact absurd rfl hne; exact hx⟩
    · simp only [hba, ↓reduceIte, List.mem_cons, listErase_mem_of_nodup hbs]
      constructor
      · rintro (rfl | ⟨h1, h2⟩); exact ⟨hba, Or.inl rfl⟩; exact ⟨h1, Or.inr h2⟩
      · rintro ⟨hne, rfl | hx⟩; exact Or.inl rfl; exact Or.inr ⟨hne, hx⟩

private lemma listErase_nodup {α : Type*} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → (listErase a l).Nodup
  | [], hnd => by simp [listErase]
  | b :: bs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hb, hbs⟩
    dsimp [listErase]
    by_cases hba : b = a
    · simp [hba, hbs]
    · simp only [hba, ↓reduceIte, List.nodup_cons]
      refine ⟨fun h => hb ((listErase_mem_of_nodup hbs).mp h).2, listErase_nodup a hbs⟩

private lemma list_length_le_of_nodup_subset {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    have ha : a ∈ l₂ := hsub a (by simp)
    have hnd_cons := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ as, x ∈ listErase a l₂ := fun x hx =>
      (listErase_mem_of_ne (fun h => by subst h; exact hnd_cons.1 hx) l₂).mpr (hsub x (by simp [hx]))
    have hle := ih hnd_cons.2 hsub'
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    have hlen := listErase_length_of_mem a l₂ ha
    simp only [List.length_cons]
    omega

private lemma list_length_eq_of_nodup_iff {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (list_length_le_of_nodup_subset h1 fun x hx => (hiff x).mp hx)
    (list_length_le_of_nodup_subset h2 fun x hx => (hiff x).mpr hx)

private lemma list_surj_of_nodup_length {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (h1 : l₁.Nodup) (hlen : l₂.length ≤ l₁.length)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : ∀ y ∈ l₂, y ∈ l₁ := by
  intro y hy
  by_contra hnot
  have hnd' : (y :: l₁).Nodup := List.nodup_cons.mpr ⟨hnot, h1⟩
  have hsub' : ∀ x ∈ y :: l₁, x ∈ l₂ := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hsub x hx
  have hle := list_length_le_of_nodup_subset hnd' hsub'
  simp only [List.length_cons] at hle
  omega

private lemma sym2_mk_injOn_lt {n : ℕ} :
    Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) {p | p.1.1 < p.2.1} := by
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
  dsimp at h1 h2 heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · omega

/-! ### Construction of `Gk k` on `Fin (4 * k - 4)` -/

/-- Computable boolean adjacency for `G_k` on `4k - 4` vertices:
    - `U = {0, 1}`, `W = {2 .. 2k - 3}`: `K_{2k-2} - {0, 1}` (`E_core`)
    - `T = {2k - 2, 2k - 1}`: degree-2 twins attached only to `{0, 1}` (`E_twin`)
    - `L = {2k .. 4k - 5}`: degree-1 leaves `2k + idx` attached to `2 + idx ∈ W` (`E_leaf`). -/
def gkAdjOrd (k a b : ℕ) : Bool :=
  if b < 2 * k - 2 then !(a == 0 && b == 1)
  else if b < 2 * k then decide (a < 2)
  else a + (2 * k - 2) == b

def gkAdjBool (k : ℕ) (u v : Fin (4 * k - 4)) : Bool :=
  if u.1 < v.1 then gkAdjOrd k u.1 v.1
  else if v.1 < u.1 then gkAdjOrd k v.1 u.1
  else false

lemma gkAdjBool_symm (k : ℕ) (u v : Fin (4 * k - 4)) :
    gkAdjBool k u v = gkAdjBool k v u := by
  dsimp only [gkAdjBool]
  rcases Nat.lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · rw [if_pos hlt, if_neg (Nat.lt_asymm hlt), if_pos hlt]
  · rw [heq, if_neg (Nat.lt_irrefl v.1)]
  · rw [if_neg (Nat.lt_asymm hgt), if_pos hgt, if_pos hgt]

lemma gkAdjBool_self (k : ℕ) (u : Fin (4 * k - 4)) :
    gkAdjBool k u u = false := by
  dsimp only [gkAdjBool]
  rw [if_neg (Nat.lt_irrefl u.1), if_neg (Nat.lt_irrefl u.1)]

private lemma gkAdjBool_eq_of_lt {k : ℕ} {a b : Fin (4 * k - 4)} (hab : a.1 < b.1) :
    gkAdjBool k a b =
      if b.1 < 2 * k - 2 then !(a.1 == 0 && b.1 == 1)
      else if b.1 < 2 * k then decide (a.1 < 2)
      else a.1 + (2 * k - 2) == b.1 := by
  dsimp only [gkAdjBool, gkAdjOrd]
  rw [if_pos hab]

private lemma not_and01_of_not_zero_one {a b : ℕ} (h : ¬ (a = 0 ∧ b = 1)) :
    (!(a == 0 && b == 1)) = true := by
  cases a with
  | succ _ => rfl
  | zero =>
    cases b with
    | zero => rfl
    | succ b' =>
      cases b' with
      | zero => exact absurd ⟨rfl, rfl⟩ h
      | succ _ => rfl

/-- The candidate counterexample graph `G_k` on `Fin (4 * k - 4)`. -/
def Gk (k : ℕ) : SimpleGraph (Fin (4 * k - 4)) where
  Adj u v := gkAdjBool k u v = true
  symm := ⟨fun _ _ h => (gkAdjBool_symm k _ _).trans h⟩
  loopless := ⟨fun u h => by
    have hs := gkAdjBool_self k u
    change gkAdjBool k u u = true at h
    rw [hs] at h
    exact Bool.false_ne_true h⟩

instance (k : ℕ) : DecidableRel (Gk k).Adj :=
  fun u v => Bool.decEq (gkAdjBool k u v) true

lemma gk_adj_iff (k : ℕ) (u v : Fin (4 * k - 4)) :
    (Gk k).Adj u v ↔ gkAdjBool k u v = true := Iff.rfl

/-- Explicit ordered-pair list of `E(G_k)`. -/
def gkPairsList (k : ℕ) : List (Fin (4 * k - 4) × Fin (4 * k - 4)) :=
  (List.finRange (4 * k - 4)).flatMap fun a =>
    (List.finRange (4 * k - 4)).filterMap fun b =>
      if a.1 < b.1 && gkAdjBool k a b then some (a, b) else none

lemma mem_gkPairsList_iff (k : ℕ) (p : Fin (4 * k - 4) × Fin (4 * k - 4)) :
    p ∈ gkPairsList k ↔ p.1.1 < p.2.1 ∧ gkAdjBool k p.1 p.2 = true := by
  unfold gkPairsList
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, ⟨h1, h2⟩, heq⟩
    cases heq
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, p.2, ⟨h1, h2⟩, rfl⟩

lemma gkPairsList_nodup (k : ℕ) : (gkPairsList k).Nodup := by
  unfold gkPairsList
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · refine List.Nodup.filterMap (f := fun b =>
        if a.1 < b.1 && gkAdjBool k a b then some (a, b) else none) ?_
      (List.nodup_finRange (4 * k - 4))
    intro b₁ b₂ p h1 h2
    split_ifs at h1 h2
    · injection h1 with h1'; injection h2 with h2'
      exact (congrArg Prod.snd h1').trans (congrArg Prod.snd h2').symm
    · cases h2
    · cases h1
    · cases h1
  · refine (List.nodup_finRange (4 * k - 4)).imp ?_
    intro a₁ a₂ hne p hp1 hp2
    simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.ite_none_right_eq_some,
      Option.some.injEq] at hp1 hp2
    rcases hp1 with ⟨b₁, _, heq1⟩
    rcases hp2 with ⟨b₂, _, heq2⟩
    have ha : a₁ = a₂ := (congrArg Prod.fst heq1).trans (congrArg Prod.fst heq2).symm
    exact hne ha

/-- Explicit nodup edge list of `G_k`. -/
def gkEdgesList (k : ℕ) : List (Sym2 (Fin (4 * k - 4))) :=
  (gkPairsList k).map fun p => s(p.1, p.2)

lemma gkEdgesList_nodup (k : ℕ) : (gkEdgesList k).Nodup := by
  unfold gkEdgesList
  refine List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq => ?_) (gkPairsList_nodup k)
  exact sym2_mk_injOn_lt
    ((mem_gkPairsList_iff k p₁).mp hp₁).1
    ((mem_gkPairsList_iff k p₂).mp hp₂).1 heq

/-- Explicit `Finset` of all edges `gkEdges k` of `G_k` (constructed without `Classical.choice`). -/
def gkEdges (k : ℕ) : Finset (Sym2 (Fin (4 * k - 4))) :=
  ⟨Multiset.ofList (gkEdgesList k), gkEdgesList_nodup k⟩

lemma gkEdges_card_eq (k : ℕ) : (gkEdges k).card = (gkPairsList k).length := by
  simp [gkEdges, gkEdgesList]

lemma mem_gkEdges_val_iff (k : ℕ) (e : Sym2 (Fin (4 * k - 4))) :
    e ∈ (gkEdges k).val ↔ ∃ p ∈ gkPairsList k, s(p.1, p.2) = e :=
  Multiset.mem_coe.trans List.mem_map

/-! ### Constructive Boolean Checkers for Kernel `decide` (`k = 3, 4`) -/

private lemma maxDeg_of_all_true {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : (List.finRange n).all (fun v => decide (finDeg G v ≤ Δ)) = true) :
    MaxDegreeLe G Δ := by
  intro v
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h v (List.mem_finRange v))

/-- Computable strong-clique checker on an explicit ordered-pair list. -/
def checkAllStrongPairs {n : ℕ} (adj : Fin n → Fin n → Bool)
    (pairs : List (Fin n × Fin n)) : Bool :=
  pairs.all fun p₁ =>
    pairs.all fun p₂ =>
      (p₁.1.1 == p₂.1.1) || (p₁.1.1 == p₂.2.1) || (p₁.2.1 == p₂.1.1) || (p₁.2.1 == p₂.2.1) ||
      adj p₁.1 p₂.1 || adj p₁.1 p₂.2 || adj p₁.2 p₂.1 || adj p₁.2 p₂.2

private lemma gk_strongClique_of_check {k T : ℕ}
    (hcard : T ≤ (gkPairsList k).length)
    (hchk : checkAllStrongPairs (gkAdjBool k) (gkPairsList k) = true) :
    IsStrongClique (Gk k) (gkEdges k) T := by
  refine ⟨by rw [gkEdges_card_eq]; exact hcard, ?_, ?_⟩
  · intro e he
    rcases (mem_gkEdges_val_iff k e).mp he with ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨a, b, rfl, ((mem_gkPairsList_iff k (a, b)).mp hp).2⟩
  · intro e₁ he₁ e₂ he₂
    rcases (mem_gkEdges_val_iff k e₁).mp he₁ with ⟨⟨a₁, b₁⟩, hp₁, rfl⟩
    rcases (mem_gkEdges_val_iff k e₂).mp he₂ with ⟨⟨a₂, b₂⟩, hp₂, rfl⟩
    unfold checkAllStrongPairs at hchk
    rw [List.all_eq_true] at hchk
    have h1 := hchk (a₁, b₁) hp₁
    rw [List.all_eq_true] at h1
    have h2 := h1 (a₂, b₂) hp₂
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨a₁, a₂, by simp, by simp, Or.inl (Fin.ext h)⟩
    · exact ⟨a₁, b₂, by simp, by simp, Or.inl (Fin.ext h)⟩
    · exact ⟨b₁, a₂, by simp, by simp, Or.inl (Fin.ext h)⟩
    · exact ⟨b₁, b₂, by simp, by simp, Or.inl (Fin.ext h)⟩
    · exact ⟨a₁, a₂, by simp, by simp, Or.inr h⟩
    · exact ⟨a₁, b₂, by simp, by simp, Or.inr h⟩
    · exact ⟨b₁, a₂, by simp, by simp, Or.inr h⟩
    · exact ⟨b₁, b₂, by simp, by simp, Or.inr h⟩

/-- Whether vertex `v` has degree at least 2 under boolean adjacency `adj`. -/
def hasDegAtLeast2 (n : ℕ) (adj : Fin n → Fin n → Bool) (v : Fin n) : Bool :=
  2 ≤ ((List.finRange n).filter (adj v)).length

/-- Simple-path DFS along `deg2` vertices `> start`. -/
def dfsCycle (n : ℕ) (adj : Fin n → Fin n → Bool) (deg2 : List (Fin n))
    (start cur : Fin n) (rem : ℕ) (visited : List (Fin n)) : Bool :=
  match rem with
  | 0 => adj cur start
  | rem' + 1 =>
    deg2.any fun nxt =>
      (start.1 < nxt.1) && adj cur nxt && (visited.all fun y => y.1 != nxt.1) &&
        dfsCycle n adj deg2 start nxt rem' (nxt :: visited)

/-- Computable cycle detector for length `L ≥ 3` on `Fin n`. -/
def hasCycleBool (n L : ℕ) (adj : Fin n → Fin n → Bool) : Bool :=
  if L < 3 then false
  else
    let deg2 := (List.finRange n).filter (hasDegAtLeast2 n adj)
    deg2.any fun start =>
      (L - 1 ≤ (deg2.filter fun v => start.1 < v.1).length) &&
        dfsCycle n adj deg2 start start (L - 1) [start]

private def findMinIdx {n L : ℕ} (f : Fin L → Fin n) : ∀ (k : ℕ), k < L →
    {m : Fin L // ∀ i : Fin L, i.1 ≤ k → (f m).1 ≤ (f i).1}
  | 0, gk => ⟨⟨0, gk⟩, fun i hi => by
      have hiz : i.1 = 0 := by omega
      have : i = ⟨0, gk⟩ := Fin.ext hiz
      subst this; exact le_rfl⟩
  | k + 1, gk =>
    let ⟨m, hm⟩ := findMinIdx f k (by omega)
    if h : (f ⟨k + 1, gk⟩).1 < (f m).1 then
      ⟨⟨k + 1, gk⟩, fun i hi => by
        by_cases hik : i.1 = k + 1
        · have : i = ⟨k + 1, gk⟩ := Fin.ext hik; subst this; exact le_rfl
        · have := hm i (by omega); omega⟩
    else
      ⟨m, fun i hi => by
        by_cases hik : i.1 = k + 1
        · have : i = ⟨k + 1, gk⟩ := Fin.ext hik; subst this; omega
        · exact hm i (by omega)⟩

private lemma hasDegAtLeast2_of_two_nbrs {n : ℕ} {adj : Fin n → Fin n → Bool}
    {v a b : Fin n} (hab : a ≠ b) (ha : adj v a = true) (hb : adj v b = true) :
    hasDegAtLeast2 n adj v = true := by
  unfold hasDegAtLeast2
  rw [decide_eq_true_eq]
  let l := (List.finRange n).filter (adj v)
  have ha_mem : a ∈ l := List.mem_filter.mpr ⟨List.mem_finRange a, ha⟩
  have hb_mem : b ∈ l := List.mem_filter.mpr ⟨List.mem_finRange b, hb⟩
  have hb_erase : b ∈ listErase a l := (listErase_mem_of_ne hab.symm l).mpr hb_mem
  have hpos_l : 0 < l.length := List.length_pos_of_mem ha_mem
  have hpos_e : 0 < (listErase a l).length := List.length_pos_of_mem hb_erase
  have hlen := listErase_length_of_mem a l ha_mem
  change 2 ≤ l.length
  omega

private lemma dfsCycle_sound {n L : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hadj_iff : ∀ u v, adj u v = true ↔ G.Adj u v)
    (hL : 3 ≤ L) (g : Fin L → Fin n) (hg_inj : Function.Injective g)
    (hg_adj : ∀ i : Fin L, G.Adj (g i) (g ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩))
    (hmin : ∀ i : Fin L, i.1 ≠ 0 → (g ⟨0, by omega⟩).1 < (g i).1)
    {deg2 : List (Fin n)}
    (hdeg2 : ∀ i : Fin L, g i ∈ deg2) :
    ∀ (rem j : ℕ) (hj : j + rem = L - 1) (visited : List (Fin n)),
      (∀ t : Fin L, j < t.1 → (visited.all fun y => y.1 != (g t).1) = true) →
      dfsCycle n adj deg2 (g ⟨0, by omega⟩) (g ⟨j, by omega⟩) rem visited = true := by
  intro rem
  induction rem with
  | zero =>
    intro j hj visited _
    unfold dfsCycle
    rw [hadj_iff]
    have hj_eq : j = L - 1 := by omega
    have hstep := hg_adj ⟨j, by omega⟩
    have hmod : (j + 1) % L = 0 := by rw [show j + 1 = L by omega, Nat.mod_self]
    have hidx : (⟨(j + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext hmod
    simpa [hidx] using hstep
  | succ rem' ih =>
    intro j hj visited hvis
    unfold dfsCycle
    rw [List.any_eq_true]
    have hj1_lt : j + 1 < L := by omega
    let nxtIdx : Fin L := ⟨j + 1, hj1_lt⟩
    refine ⟨g nxtIdx, hdeg2 nxtIdx, ?_⟩
    have hlt : (g ⟨0, by omega⟩).1 < (g nxtIdx).1 := hmin nxtIdx (by dsimp [nxtIdx]; omega)
    have hadj_step : adj (g ⟨j, by omega⟩) (g nxtIdx) = true := by
      rw [hadj_iff]
      have hmod : (j + 1) % L = j + 1 := Nat.mod_eq_of_lt hj1_lt
      have hidx : (⟨(j + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = nxtIdx := Fin.ext hmod
      simpa [hidx] using hg_adj ⟨j, by omega⟩
    have hnotvis : (visited.all fun y => y.1 != (g nxtIdx).1) = true :=
      hvis nxtIdx (by dsimp [nxtIdx]; omega)
    have hrec := ih (j + 1) (by omega) (g nxtIdx :: visited) (fun t ht => by
      have htv : t ≠ nxtIdx := fun heq => by
        have hval := congrArg Fin.val heq
        change t.1 = j + 1 at hval
        omega
      have hne : (g nxtIdx).1 ≠ (g t).1 := fun heq => htv (hg_inj (Fin.ext heq.symm))
      have hprev := hvis t (by change j + 1 < t.1 at ht; omega)
      simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne]
      exact ⟨hne, hprev⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlt, hadj_step⟩, hnotvis⟩, hrec⟩

/-- Soundness of `hasCycleBool`: `hasCycleBool n L adj = false → ¬ HasCycle G L`. -/
theorem hasCycleBool_false_imp {n L : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hadj_iff : ∀ u v, adj u v = true ↔ G.Adj u v)
    (hfalse : hasCycleBool n L adj = false) :
    ¬ HasCycle G L := by
  intro ⟨hL, f, hf_inj, hf_adj⟩
  have hnot3 : ¬ (L < 3) := by omega
  unfold hasCycleBool at hfalse
  rw [if_neg hnot3] at hfalse
  dsimp only at hfalse
  let deg2 := (List.finRange n).filter (hasDegAtLeast2 n adj)
  obtain ⟨m₀, hm₀_min⟩ := findMinIdx f (L - 1) (by omega)
  have hm₀ : ∀ i : Fin L, (f m₀).1 ≤ (f i).1 := fun i => hm₀_min i (by have := i.2; omega)
  let g : Fin L → Fin n := fun i => f ⟨(m₀.1 + i.1) % L, Nat.mod_lt _ (Fin.pos i)⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hval := congrArg Fin.val (hf_inj hab)
    dsimp only at hval
    have ha : a.1 < L := a.2
    have hb : b.1 < L := b.2
    have hm : m₀.1 < L := m₀.2
    rcases lt_or_ge (m₀.1 + a.1) L with haL | haL <;>
    rcases lt_or_ge (m₀.1 + b.1) L with hbL | hbL
    · rw [Nat.mod_eq_of_lt haL, Nat.mod_eq_of_lt hbL] at hval; exact Fin.ext (by omega)
    · have hb_sub : (m₀.1 + b.1) % L = m₀.1 + b.1 - L := by
        rw [Nat.mod_eq_sub_mod hbL, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt haL, hb_sub] at hval; omega
    · have ha_sub : (m₀.1 + a.1) % L = m₀.1 + a.1 - L := by
        rw [Nat.mod_eq_sub_mod haL, Nat.mod_eq_of_lt (by omega)]
      rw [ha_sub, Nat.mod_eq_of_lt hbL] at hval; omega
    · have ha_sub : (m₀.1 + a.1) % L = m₀.1 + a.1 - L := by
        rw [Nat.mod_eq_sub_mod haL, Nat.mod_eq_of_lt (by omega)]
      have hb_sub : (m₀.1 + b.1) % L = m₀.1 + b.1 - L := by
        rw [Nat.mod_eq_sub_mod hbL, Nat.mod_eq_of_lt (by omega)]
      rw [ha_sub, hb_sub] at hval; exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin L, G.Adj (g i) (g ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩) := by
    intro i
    dsimp only [g]
    have hstep := hf_adj ⟨(m₀.1 + i.1) % L, Nat.mod_lt _ (Fin.pos i)⟩
    dsimp only at hstep
    have hmod_eq : ((m₀.1 + i.1) % L + 1) % L = (m₀.1 + (i.1 + 1) % L) % L := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hidx : (⟨((m₀.1 + i.1) % L + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩ : Fin L) =
        ⟨(m₀.1 + (i.1 + 1) % L) % L, Nat.mod_lt _ (Fin.pos i)⟩ := Fin.ext hmod_eq
    rw [hidx] at hstep
    exact hstep
  have hg0 : g ⟨0, by omega⟩ = f m₀ := by
    dsimp only [g]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt m₀.2])
  have hmin : ∀ i : Fin L, i.1 ≠ 0 → (g ⟨0, by omega⟩).1 < (g i).1 := by
    intro i hi0
    have hgi_ne : g i ≠ g ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val (hg_inj h))
    have hval_ne : (g i).1 ≠ (g ⟨0, by omega⟩).1 := fun h => hgi_ne (Fin.ext h)
    have hle : (g ⟨0, by omega⟩).1 ≤ (g i).1 := by
      rw [hg0]; exact hm₀ ⟨(m₀.1 + i.1) % L, Nat.mod_lt _ (Fin.pos i)⟩
    omega
  have hdeg2 : ∀ i : Fin L, g i ∈ deg2 := by
    intro i
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    let prev : Fin L := ⟨(i.1 + (L - 1)) % L, Nat.mod_lt _ (Fin.pos i)⟩
    let next : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩
    have hpn_ne : prev ≠ next := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [prev, next] at hval
      have hi : i.1 < L := i.2
      rcases lt_or_ge (i.1 + (L - 1)) L with hpL | hpL <;>
      rcases lt_or_ge (i.1 + 1) L with hnL | hnL
      · rw [Nat.mod_eq_of_lt hpL, Nat.mod_eq_of_lt hnL] at hval; omega
      · have hn_sub : (i.1 + 1) % L = 0 := by rw [show i.1 + 1 = L by omega, Nat.mod_self]
        rw [Nat.mod_eq_of_lt hpL, hn_sub] at hval; omega
      · have hp_sub : (i.1 + (L - 1)) % L = i.1 - 1 := by
          rw [Nat.mod_eq_sub_mod hpL, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hp_sub, Nat.mod_eq_of_lt hnL] at hval; omega
      · have hp_sub : (i.1 + (L - 1)) % L = i.1 - 1 := by
          rw [Nat.mod_eq_sub_mod hpL, Nat.mod_eq_of_lt (by omega)]; omega
        have hn_sub : (i.1 + 1) % L = 0 := by rw [show i.1 + 1 = L by omega, Nat.mod_self]
        rw [hp_sub, hn_sub] at hval; omega
    have hp_adj : adj (g i) (g prev) = true := by
      rw [hadj_iff]
      have hstep := hg_adj prev
      have hmod : (prev.1 + 1) % L = i.1 := by
        dsimp only [prev]
        rw [Nat.mod_add_mod, show i.1 + (L - 1) + 1 = i.1 + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hidx : (⟨(prev.1 + 1) % L, Nat.mod_lt _ (Fin.pos prev)⟩ : Fin L) = i := Fin.ext hmod
      rw [hidx] at hstep
      exact hstep.symm
    have hn_adj : adj (g i) (g next) = true := (hadj_iff _ _).mpr (hg_adj i)
    exact hasDegAtLeast2_of_two_nbrs (fun h => hpn_ne (hg_inj h)) hp_adj hn_adj
  have hcnt : L - 1 ≤ (deg2.filter fun v => decide ((g ⟨0, by omega⟩).1 < v.1)).length := by
    let tailIdx : List (Fin L) := (List.finRange L).filter fun i => decide (i.1 ≠ 0)
    have htail_nodup : tailIdx.Nodup := (List.nodup_finRange L).filter _
    have htail_erase : tailIdx.length = (listErase ⟨0, by omega⟩ (List.finRange L)).length := by
      refine list_length_eq_of_nodup_iff htail_nodup
        (listErase_nodup _ (List.nodup_finRange L)) fun i => ?_
      rw [listErase_mem_of_nodup (List.nodup_finRange L)]
      simp only [tailIdx, List.mem_filter, List.mem_finRange, true_and, and_true, decide_eq_true_eq,
        ne_eq, Fin.ext_iff]
    have htail_len : tailIdx.length = L - 1 := by
      rw [htail_erase]
      have hpos : 0 < (List.finRange L).length := by simp; omega
      have hlen := listErase_length_of_mem (⟨0, by omega⟩ : Fin L) (List.finRange L)
        (List.mem_finRange _)
      have hfr : (List.finRange L).length = L := List.length_finRange
      omega
    have hmap_nodup : (tailIdx.map g).Nodup := htail_nodup.map hg_inj
    have hsub : ∀ v ∈ tailIdx.map g, v ∈ deg2.filter fun v => decide ((g ⟨0, by omega⟩).1 < v.1) := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
      have hi0 : i.1 ≠ 0 := of_decide_eq_true (List.mem_filter.mp hi).2
      exact List.mem_filter.mpr ⟨hdeg2 i, decide_eq_true (hmin i hi0)⟩
    have hle := list_length_le_of_nodup_subset hmap_nodup hsub
    rw [List.length_map, htail_len] at hle
    exact hle
  have hdfs := dfsCycle_sound hadj_iff hL g hg_inj hg_adj hmin hdeg2 (L - 1) 0 (by omega)
    [g ⟨0, by omega⟩] (fun t ht => by
      have ht0 : t ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; change t.1 = 0 at this; omega
      have hne : (g ⟨0, by omega⟩).1 ≠ (g t).1 := fun h => ht0 (hg_inj (Fin.ext h.symm))
      simp [hne])
  have hany : deg2.any (fun start =>
      (L - 1 ≤ (deg2.filter fun v => start.1 < v.1).length) &&
        dfsCycle n adj deg2 start start (L - 1) [start]) = true := by
    rw [List.any_eq_true]
    refine ⟨g ⟨0, by omega⟩, hdeg2 ⟨0, by omega⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hcnt, hdfs⟩
  rw [hany] at hfalse
  exact Bool.false_ne_true hfalse.symm

/-! ### Concrete Kernel `decide` Certificates for `k = 3` and `k = 4` -/

theorem gk3_card_edges : (gkEdges 3).card = 11 := by
  rw [gkEdges_card_eq]
  decide

theorem gk3_maxDeg_bool :
    (List.finRange 8).all (fun v => decide (finDeg (Gk 3) v ≤ 4)) = true := by decide

theorem gk3_maxDeg : MaxDegreeLe (Gk 3) 4 :=
  maxDeg_of_all_true (Gk 3) gk3_maxDeg_bool

theorem gk3_deg_attained : finDeg (Gk 3) ⟨0, by decide⟩ = 4 := by decide

theorem gk3_strongPairs_bool :
    checkAllStrongPairs (gkAdjBool 3) (gkPairsList 3) = true := by decide

theorem gk3_strongClique : IsStrongClique (Gk 3) (gkEdges 3) 11 :=
  gk_strongClique_of_check (by decide) gk3_strongPairs_bool

theorem gk3_c6_free_bool : hasCycleBool 8 6 (gkAdjBool 3) = false := by decide

theorem gk3_c6_free : CycleFree (Gk 3) 6 :=
  hasCycleBool_false_imp (gk_adj_iff 3) gk3_c6_free_bool

theorem gk3_refutes_conj7 : (2 * 3 - 1) * ((2 * 3 - 2) - 3 + 1) < (gkEdges 3).card := by
  rw [gkEdges_card_eq]
  decide

theorem gk4_card_edges : (gkEdges 4).card = 22 := by
  rw [gkEdges_card_eq]
  decide

theorem gk4_maxDeg_bool :
    (List.finRange 12).all (fun v => decide (finDeg (Gk 4) v ≤ 6)) = true := by decide

theorem gk4_maxDeg : MaxDegreeLe (Gk 4) 6 :=
  maxDeg_of_all_true (Gk 4) gk4_maxDeg_bool

theorem gk4_deg_attained : finDeg (Gk 4) ⟨0, by decide⟩ = 6 := by decide

theorem gk4_strongPairs_bool :
    checkAllStrongPairs (gkAdjBool 4) (gkPairsList 4) = true := by decide

theorem gk4_strongClique : IsStrongClique (Gk 4) (gkEdges 4) 22 :=
  gk_strongClique_of_check (by decide) gk4_strongPairs_bool

theorem gk4_c8_free_bool : hasCycleBool 12 8 (gkAdjBool 4) = false := by decide

theorem gk4_c8_free : CycleFree (Gk 4) 8 :=
  hasCycleBool_false_imp (gk_adj_iff 4) gk4_c8_free_bool

theorem gk4_refutes_conj7 : (2 * 4 - 1) * ((2 * 4 - 2) - 4 + 1) < (gkEdges 4).card := by
  rw [gkEdges_card_eq]
  decide

/-! ### General Structural Proof for All `k ≥ 3` -/

private def pairsLtList (n : ℕ) : ∀ m : ℕ, m ≤ n → List (Fin n × Fin n)
  | 0, _ => []
  | m + 1, hm =>
    pairsLtList n m (by omega) ++
      ((List.finRange m).map fun a => (⟨a.1, by have ha := a.2; omega⟩, ⟨m, hm⟩))

private lemma mem_pairsLtList_iff {n : ℕ} :
    ∀ {m : ℕ} (hm : m ≤ n) (p : Fin n × Fin n),
      p ∈ pairsLtList n m hm ↔ p.1.1 < p.2.1 ∧ p.2.1 < m
  | 0, hm, p => by simp [pairsLtList]
  | m + 1, hm, p => by
    unfold pairsLtList
    rw [List.mem_append, mem_pairsLtList_iff (by omega), List.mem_map]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨a, _, rfl⟩)
      · exact ⟨h1, by omega⟩
      · have ha := a.2; exact ⟨ha, by dsimp; omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : p.2.1 < m
      · exact Or.inl ⟨h1, hlt⟩
      · right
        have hpm : p.2.1 = m := by omega
        refine ⟨⟨p.1.1, by omega⟩, List.mem_finRange _, ?_⟩
        exact Prod.ext (Fin.ext rfl) (Fin.ext hpm.symm)

private lemma pairsLtList_nodup {n : ℕ} :
    ∀ {m : ℕ} (hm : m ≤ n), (pairsLtList n m hm).Nodup
  | 0, _ => by simp [pairsLtList]
  | m + 1, hm => by
    unfold pairsLtList
    rw [List.nodup_append]
    refine ⟨pairsLtList_nodup (by omega), ?_, ?_⟩
    · refine (List.nodup_finRange m).map ?_
      intro a₁ a₂ h
      exact Fin.ext (congrArg (fun p : Fin n × Fin n => p.1.1) h)
    · intro p hp1 q hp2 heq
      subst heq
      have h1 := ((mem_pairsLtList_iff (by omega) p).mp hp1).2
      rcases List.mem_map.mp hp2 with ⟨a, _, rfl⟩
      dsimp at h1
      omega

private lemma pairsLtList_length {n : ℕ} :
    ∀ {m : ℕ} (hm : m ≤ n), (pairsLtList n m hm).length = m * (m - 1) / 2
  | 0, _ => by simp [pairsLtList]
  | m + 1, hm => by
    unfold pairsLtList
    rw [List.length_append, pairsLtList_length (by omega), List.length_map, List.length_finRange]
    cases m with
    | zero => simp
    | succ m' =>
      have h1 : (m' + 2) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
        simp only [Nat.mul_one, Nat.one_mul]
      have hs1 : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
      have hs2 : m' + 1 + 1 - 1 = m' + 1 := Nat.add_sub_cancel (m' + 1) 1
      have ha : m' + 1 + 1 = m' + 2 := rfl
      rw [hs1, hs2, ha, h1, Nat.add_mul_div_left _ _ (by omega)]

lemma gk_card_edges {k : ℕ} (gk : 3 ≤ k) :
    (gkEdges k).card = 2 * k ^ 2 - 3 * k + 2 := by
  rw [gkEdges_card_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' gk
  have h2k : 2 * (m + 3) - 2 = 2 * m + 4 := by omega
  have h4k : 4 * (m + 3) - 4 = 4 * m + 8 := by omega
  let coreAll := pairsLtList (4 * (m + 3) - 4) (2 * (m + 3) - 2) (by omega)
  let p01 : Fin (4 * (m + 3) - 4) × Fin (4 * (m + 3) - 4) :=
    (⟨0, by omega⟩, ⟨1, by omega⟩)
  let L_core := listErase p01 coreAll
  let L_twin : List (Fin (4 * (m + 3) - 4) × Fin (4 * (m + 3) - 4)) :=
    [(⟨0, by omega⟩, ⟨2 * m + 4, by omega⟩),
     (⟨0, by omega⟩, ⟨2 * m + 5, by omega⟩),
     (⟨1, by omega⟩, ⟨2 * m + 4, by omega⟩),
     (⟨1, by omega⟩, ⟨2 * m + 5, by omega⟩)]
  let L_leaf : List (Fin (4 * (m + 3) - 4) × Fin (4 * (m + 3) - 4)) :=
    (List.finRange (2 * m + 2)).map fun i =>
      (⟨2 + i.1, by have hi := i.2; omega⟩, ⟨2 * (m + 3) + i.1, by have hi := i.2; omega⟩)
  have hnd_core : L_core.Nodup := listErase_nodup p01 (pairsLtList_nodup _)
  have hnd_twin : L_twin.Nodup := by
    simp only [L_twin, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.ext_iff, Fin.ext_iff, not_and, not_or]
    repeat' constructor <;> simp
  have hnd_leaf : L_leaf.Nodup := by
    refine (List.nodup_finRange _).map ?_
    intro a b h
    have hv := congrArg (fun p : Fin (4 * (m + 3) - 4) × Fin (4 * (m + 3) - 4) => p.1.1) h
    dsimp at hv
    exact Fin.ext (by omega)
  have hd_ct : List.Disjoint L_core L_twin := by
    intro p hp1 hp2
    have h1 := ((mem_pairsLtList_iff _ p).mp ((listErase_mem_of_nodup (pairsLtList_nodup _)).mp hp1).2).2
    simp only [L_twin, List.mem_cons, List.not_mem_nil, or_false] at hp2
    rcases hp2 with rfl | rfl | rfl | rfl <;> dsimp at h1 <;> omega
  have hd_ctl : List.Disjoint (L_core ++ L_twin) L_leaf := by
    intro p hp1 hp2
    rcases List.mem_map.mp hp2 with ⟨i, _, rfl⟩
    rcases List.mem_append.mp hp1 with hp1 | hp1
    · have h1 := ((mem_pairsLtList_iff _ _).mp ((listErase_mem_of_nodup (pairsLtList_nodup _)).mp hp1).2).2
      dsimp at h1; omega
    · simp only [L_twin, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff,
        Fin.ext_iff] at hp1
      omega
  have hnd_all : (L_core ++ L_twin ++ L_leaf).Nodup :=
    ((hnd_core.append hnd_twin hd_ct).append hnd_leaf hd_ctl)
  have hiff : ∀ p : Fin (4 * (m + 3) - 4) × Fin (4 * (m + 3) - 4),
      p ∈ gkPairsList (m + 3) ↔ p ∈ L_core ++ L_twin ++ L_leaf := by
    intro ⟨u, v⟩
    rw [mem_gkPairsList_iff]
    simp only [List.mem_append]
    dsimp only [L_core]
    rw [listErase_mem_of_nodup (pairsLtList_nodup _), mem_pairsLtList_iff]
    simp only [L_twin, L_leaf, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_finRange, true_and, ne_eq, Prod.ext_iff, Fin.ext_iff, p01]
    constructor
    · rintro ⟨huv, hadj⟩
      rw [gkAdjBool_eq_of_lt huv] at hadj
      split_ifs at hadj with h1 h2
      · left; left
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hadj
        exact ⟨by omega, huv, h1⟩
      · left; right
        simp only [decide_eq_true_eq] at hadj
        have hv_val : v.1 = 2 * m + 4 ∨ v.1 = 2 * m + 5 :=
          if hv4 : v.1 = 2 * m + 4 then Or.inl hv4 else Or.inr (by omega)
        have hu_val : u.1 = 0 ∨ u.1 = 1 :=
          if hu0 : u.1 = 0 then Or.inl hu0 else Or.inr (by omega)
        rcases hu_val with hu0 | hu1 <;> rcases hv_val with hv4 | hv5
        · left; exact ⟨hu0, hv4⟩
        · right; left; exact ⟨hu0, hv5⟩
        · right; right; left; exact ⟨hu1, hv4⟩
        · right; right; right; exact ⟨hu1, hv5⟩
      · right
        simp only [beq_iff_eq] at hadj
        have hv_lt : v.1 < 4 * m + 8 := by have := v.2; omega
        refine ⟨⟨v.1 - (2 * m + 6), by omega⟩, ?_⟩
        dsimp; exact ⟨by omega, by omega⟩
    · rintro ((⟨h01, huv, h1⟩ | (h | h | h | h)) | ⟨i, h⟩)
      · refine ⟨huv, ?_⟩
        rw [gkAdjBool_eq_of_lt huv, if_pos h1]
        exact not_and01_of_not_zero_one h01
      · rcases h with ⟨hu, hv⟩
        have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [gkAdjBool_eq_of_lt huv, if_neg (by omega), if_pos (by omega)]
        exact decide_eq_true (by omega)
      · rcases h with ⟨hu, hv⟩
        have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [gkAdjBool_eq_of_lt huv, if_neg (by omega), if_pos (by omega)]
        exact decide_eq_true (by omega)
      · rcases h with ⟨hu, hv⟩
        have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [gkAdjBool_eq_of_lt huv, if_neg (by omega), if_pos (by omega)]
        exact decide_eq_true (by omega)
      · rcases h with ⟨hu, hv⟩
        have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [gkAdjBool_eq_of_lt huv, if_neg (by omega), if_pos (by omega)]
        exact decide_eq_true (by omega)
      · have hi := i.2
        have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [gkAdjBool_eq_of_lt huv, if_neg (by omega), if_neg (by omega)]
        exact beq_iff_eq.mpr (by omega)
  have hlen_eq := list_length_eq_of_nodup_iff (gkPairsList_nodup _) hnd_all hiff
  rw [hlen_eq, List.length_append, List.length_append]
  have hp01_mem : p01 ∈ coreAll :=
    (mem_pairsLtList_iff _ _).mpr ⟨by dsimp only [p01]; omega, by dsimp only [p01]; omega⟩
  have hcore_pos : 0 < coreAll.length := List.length_pos_of_mem hp01_mem
  have hcore_er : L_core.length = coreAll.length - 1 := listErase_length_of_mem p01 coreAll hp01_mem
  have hcore_len : coreAll.length = (2 * m + 4) * (2 * m + 3) / 2 := by
    have := pairsLtList_length (n := 4 * (m + 3) - 4) (m := 2 * (m + 3) - 2) (by omega)
    simpa [coreAll, h2k] using this
  have hdiv : (2 * m + 4) * (2 * m + 3) / 2 = (m + 2) * (2 * m + 3) := by
    have heq : (2 * m + 4) * (2 * m + 3) = 2 * ((m + 2) * (2 * m + 3)) := by
      rw [show 2 * m + 4 = 2 * (m + 2) by omega, Nat.mul_assoc]
    rw [heq, Nat.mul_div_right _ (by omega)]
  have htwin_len : L_twin.length = 4 := rfl
  have hleaf_len : L_leaf.length = 2 * m + 2 := by simp [L_leaf]
  have hpoly1 : (m + 2) * (2 * m + 3) = 2 * (m * m) + 7 * m + 6 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm m 2 m]
    omega
  have hpoly2 : 2 * (m + 3) ^ 2 - 3 * (m + 3) + 2 = 2 * (m * m) + 9 * m + 11 := by
    rw [Nat.pow_two, show (m + 3) * (m + 3) = m * m + 6 * m + 9 by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega]
    omega
  rw [hcore_er, hcore_len, hdiv, hpoly1, htwin_len, hleaf_len, hpoly2]
  omega

private lemma gk_degree_U {k : ℕ} (gk : 3 ≤ k) {v : Fin (4 * k - 4)} (hv : v.1 < 2) :
    finDeg (Gk k) v = 2 * k - 2 := by
  unfold finDeg
  let L_nbrs : List (Fin (4 * k - 4)) :=
    (List.finRange (2 * k - 2)).map fun i => ⟨2 + i.1, by have hi := i.2; omega⟩
  have hnd1 : ((List.finRange (4 * k - 4)).filter fun w => decide ((Gk k).Adj v w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hnd2 : L_nbrs.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hiff : ∀ w : Fin (4 * k - 4),
      w ∈ (List.finRange (4 * k - 4)).filter (fun w => decide ((Gk k).Adj v w)) ↔ w ∈ L_nbrs := by
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, gk_adj_iff,
      L_nbrs, List.mem_map]
    constructor
    · intro hadj
      rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
      · rw [gkAdjBool_eq_of_lt hlt] at hadj
        split_ifs at hadj with h1 h2
        · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hadj
          have hw_ge2 : 2 ≤ w.1 := by omega
          exact ⟨⟨w.1 - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · exact ⟨⟨w.1 - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · simp only [beq_iff_eq] at hadj; omega
      · rw [Fin.ext heq, gkAdjBool_self] at hadj
        exact absurd hadj Bool.false_ne_true
      · rw [gkAdjBool_symm, gkAdjBool_eq_of_lt hgt] at hadj
        split_ifs at hadj with h1 h2
        · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hadj
          omega
        · simp only [decide_eq_true_eq] at hadj; omega
        · simp only [beq_iff_eq] at hadj; omega
    · rintro ⟨i, rfl⟩
      have hi := i.2
      have hlt : v.1 < 2 + i.1 := by omega
      rw [gkAdjBool_eq_of_lt hlt]
      split_ifs with h1 h2
      · exact not_and01_of_not_zero_one (by dsimp; omega)
      · exact decide_eq_true hv
      · dsimp at h1 h2; omega
  rw [list_length_eq_of_nodup_iff hnd1 hnd2 hiff]
  simp [L_nbrs]

private lemma gk_degree_W {k : ℕ} (gk : 3 ≤ k) {v : Fin (4 * k - 4)}
    (hv_lo : 2 ≤ v.1) (hv_hi : v.1 < 2 * k - 2) :
    finDeg (Gk k) v = 2 * k - 2 := by
  unfold finDeg
  let coreFin : List (Fin (4 * k - 4)) :=
    (List.finRange (2 * k - 2)).map fun i => ⟨i.1, by have hi := i.2; omega⟩
  have hcore_nd : coreFin.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (congrArg (fun x : Fin (4 * k - 4) => x.1) h)
  let l : Fin (4 * k - 4) := ⟨v.1 + (2 * k - 2), by omega⟩
  let L_nbrs : List (Fin (4 * k - 4)) := l :: listErase v coreFin
  have hl_not : l ∉ listErase v coreFin := by
    intro h
    rcases List.mem_map.mp ((listErase_mem_of_nodup hcore_nd).mp h).2 with ⟨i, _, hi⟩
    have hv_lt : l.1 < 2 * k - 2 := by
      have := congrArg Fin.val hi
      dsimp at this
      have hi2 := i.2
      omega
    dsimp [l] at hv_lt; omega
  have hnd1 : ((List.finRange (4 * k - 4)).filter fun w => decide ((Gk k).Adj v w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hnd2 : L_nbrs.Nodup := List.nodup_cons.mpr ⟨hl_not, listErase_nodup v hcore_nd⟩
  have hiff : ∀ w : Fin (4 * k - 4),
      w ∈ (List.finRange (4 * k - 4)).filter (fun w => decide ((Gk k).Adj v w)) ↔ w ∈ L_nbrs := by
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, gk_adj_iff,
      L_nbrs, List.mem_cons]
    rw [listErase_mem_of_nodup hcore_nd]
    simp only [coreFin, List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro hadj
      rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
      · rw [gkAdjBool_eq_of_lt hlt] at hadj
        split_ifs at hadj with h1 h2
        · right; exact ⟨Fin.ne_of_val_ne hlt.ne.symm, ⟨⟨w.1, h1⟩, Fin.ext rfl⟩⟩
        · simp only [decide_eq_true_eq] at hadj; omega
        · simp only [beq_iff_eq] at hadj
          left; exact Fin.ext (by dsimp [l]; omega)
      · rw [Fin.ext heq, gkAdjBool_self] at hadj
        exact absurd hadj Bool.false_ne_true
      · rw [gkAdjBool_symm, gkAdjBool_eq_of_lt hgt, if_pos hv_hi] at hadj
        right; exact ⟨Fin.ne_of_val_ne hgt.ne, ⟨⟨w.1, by omega⟩, Fin.ext rfl⟩⟩
    · rintro (rfl | ⟨hne, ⟨i, rfl⟩⟩)
      · have hlt : v.1 < l.1 := by dsimp [l]; omega
        rw [gkAdjBool_eq_of_lt hlt, if_neg (by dsimp [l]; omega), if_neg (by dsimp [l]; omega)]
        exact beq_iff_eq.mpr rfl
      · have hi := i.2
        have hne_val : v.1 ≠ i.1 := fun h => hne (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · rw [gkAdjBool_eq_of_lt hlt, if_pos (by dsimp; omega)]
          exact not_and01_of_not_zero_one (by omega)
        · rw [gkAdjBool_symm, gkAdjBool_eq_of_lt hgt, if_pos hv_hi]
          exact not_and01_of_not_zero_one (by omega)
  rw [list_length_eq_of_nodup_iff hnd1 hnd2 hiff]
  have hv_mem : v ∈ coreFin := List.mem_map.mpr ⟨⟨v.1, hv_hi⟩, List.mem_finRange _, Fin.ext rfl⟩
  have hpos : 0 < coreFin.length := List.length_pos_of_mem hv_mem
  have hlen := listErase_length_of_mem v coreFin hv_mem
  have hclen : coreFin.length = 2 * k - 2 := by simp [coreFin]
  simp only [L_nbrs, List.length_cons]
  omega

private lemma gk_degree_T {k : ℕ} (gk : 3 ≤ k) {v : Fin (4 * k - 4)}
    (hv_lo : 2 * k - 2 ≤ v.1) (hv_hi : v.1 < 2 * k) :
    finDeg (Gk k) v = 2 := by
  unfold finDeg
  let L_nbrs : List (Fin (4 * k - 4)) := [⟨0, by omega⟩, ⟨1, by omega⟩]
  have hnd1 : ((List.finRange (4 * k - 4)).filter fun w => decide ((Gk k).Adj v w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hnd2 : L_nbrs.Nodup := by simp [L_nbrs, Fin.ext_iff]
  have hiff : ∀ w : Fin (4 * k - 4),
      w ∈ (List.finRange (4 * k - 4)).filter (fun w => decide ((Gk k).Adj v w)) ↔ w ∈ L_nbrs := by
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, gk_adj_iff,
      L_nbrs, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hadj
      rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
      · rw [gkAdjBool_eq_of_lt hlt] at hadj
        split_ifs at hadj with h1 h2
        · omega
        · simp only [decide_eq_true_eq] at hadj; omega
        · simp only [beq_iff_eq] at hadj; have := w.2; omega
      · rw [Fin.ext heq, gkAdjBool_self] at hadj
        exact absurd hadj Bool.false_ne_true
      · rw [gkAdjBool_symm, gkAdjBool_eq_of_lt hgt, if_neg (by omega), if_pos hv_hi] at hadj
        simp only [decide_eq_true_eq] at hadj
        by_cases hw0 : w.1 = 0
        · exact Or.inl (Fin.ext hw0)
        · exact Or.inr (Fin.ext (by dsimp; omega))
    · rintro (rfl | rfl)
      · rw [gkAdjBool_symm, gkAdjBool_eq_of_lt (by dsimp; omega),
          if_neg (by omega), if_pos hv_hi]
        simp
      · rw [gkAdjBool_symm, gkAdjBool_eq_of_lt (by dsimp; omega),
          if_neg (by omega), if_pos hv_hi]
        simp
  rw [list_length_eq_of_nodup_iff hnd1 hnd2 hiff]
  rfl

private lemma gk_degree_L {k : ℕ} (gk : 3 ≤ k) {v : Fin (4 * k - 4)}
    (hv_lo : 2 * k ≤ v.1) :
    finDeg (Gk k) v = 1 := by
  unfold finDeg
  let w0 : Fin (4 * k - 4) := ⟨v.1 - (2 * k - 2), by omega⟩
  have hnd1 : ((List.finRange (4 * k - 4)).filter fun w => decide ((Gk k).Adj v w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hnd2 : ([w0] : List (Fin (4 * k - 4))).Nodup := List.nodup_singleton w0
  have hiff : ∀ w : Fin (4 * k - 4),
      w ∈ (List.finRange (4 * k - 4)).filter (fun w => decide ((Gk k).Adj v w)) ↔ w ∈ [w0] := by
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, gk_adj_iff,
      List.mem_singleton]
    constructor
    · intro hadj
      rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
      · rw [gkAdjBool_eq_of_lt hlt] at hadj
        split_ifs at hadj with h1 h2
        · omega
        · omega
        · simp only [beq_iff_eq] at hadj; have := w.2; omega
      · rw [Fin.ext heq, gkAdjBool_self] at hadj
        exact absurd hadj Bool.false_ne_true
      · rw [gkAdjBool_symm, gkAdjBool_eq_of_lt hgt] at hadj
        split_ifs at hadj with h1 h2
        · omega
        · omega
        · simp only [beq_iff_eq] at hadj
          exact Fin.ext (by dsimp [w0]; omega)
    · rintro rfl
      rw [gkAdjBool_symm, gkAdjBool_eq_of_lt (by dsimp [w0]; omega),
        if_neg (by omega), if_neg (by omega)]
      exact beq_iff_eq.mpr (by dsimp [w0]; omega)
  rw [list_length_eq_of_nodup_iff hnd1 hnd2 hiff]
  rfl

/-- Maximum degree of `G_k` is at most `2k - 2` for all `k ≥ 3`. -/
theorem gk_maxDeg {k : ℕ} (gk : 3 ≤ k) : MaxDegreeLe (Gk k) (2 * k - 2) := by
  intro v
  by_cases h1 : v.1 < 2
  · rw [gk_degree_U gk h1]
  · by_cases h2 : v.1 < 2 * k - 2
    · rw [gk_degree_W gk (by omega) h2]
    · by_cases h3 : v.1 < 2 * k
      · rw [gk_degree_T gk (by omega) h3]; omega
      · rw [gk_degree_L gk (by omega)]; omega

/-- Maximum degree `2k - 2` is attained in `G_k` (e.g. at vertex `0`). -/
theorem gk_deg_attained {k : ℕ} (gk : 3 ≤ k) :
    ∃ v : Fin (4 * k - 4), finDeg (Gk k) v = 2 * k - 2 :=
  ⟨⟨0, by omega⟩, gk_degree_U gk (by dsimp; omega)⟩

private lemma gk_adj_core_or_W {k : ℕ} (a b : Fin (4 * k - 4))
    (ha : a.1 < 2 * k - 2) (hb : b.1 < 2 * k - 2) (hab : a ≠ b)
    (h01 : ¬ (a.1 = 0 ∧ b.1 = 1) ∧ ¬ (b.1 = 0 ∧ a.1 = 1)) :
    (Gk k).Adj a b := by
  rw [gk_adj_iff]
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [gkAdjBool_eq_of_lt hlt, if_pos hb]
    exact not_and01_of_not_zero_one (fun h => h01.1 h)
  · rw [gkAdjBool_symm, gkAdjBool_eq_of_lt hgt, if_pos ha]
    exact not_and01_of_not_zero_one (fun h => h01.2 h)

private lemma gk_adj_UT {k : ℕ} {u t : Fin (4 * k - 4)}
    (hu : u.1 < 2) (ht1 : 2 * k - 2 ≤ t.1) (ht2 : t.1 < 2 * k) (gk : 3 ≤ k) :
    (Gk k).Adj u t := by
  rw [gk_adj_iff, gkAdjBool_eq_of_lt (by omega), if_neg (by omega), if_pos ht2]
  exact decide_eq_true hu

private lemma gk_edge_structure {k : ℕ} (gk : 3 ≤ k) {a b : Fin (4 * k - 4)}
    (hab : a.1 < b.1) (hadj : (Gk k).Adj a b) :
    (2 ≤ b.1 ∧ b.1 < 2 * k - 2) ∨
    (a.1 < 2 ∧ 2 * k - 2 ≤ b.1 ∧ b.1 < 2 * k) ∨
    (2 ≤ a.1 ∧ a.1 < 2 * k - 2 ∧ 2 * k ≤ b.1) := by
  rw [gk_adj_iff, gkAdjBool_eq_of_lt hab] at hadj
  split_ifs at hadj with h1 h2
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hadj
    left; exact ⟨by omega, h1⟩
  · simp only [decide_eq_true_eq] at hadj
    right; left; exact ⟨hadj, by omega, h2⟩
  · simp only [beq_iff_eq] at hadj
    right; right; have := b.2; exact ⟨by omega, by omega, by omega⟩

/-- Every pair of edges in `G_k` is strongly adjacent, and `gkEdges k` has cardinality
    `2k² - 3k + 2`. -/
theorem gk_strongClique {k : ℕ} (gk : 3 ≤ k) :
    IsStrongClique (Gk k) (gkEdges k) (2 * k ^ 2 - 3 * k + 2) := by
  refine ⟨by rw [gk_card_edges gk], ?_, ?_⟩
  · intro e he
    rcases (mem_gkEdges_val_iff k e).mp he with ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨a, b, rfl, ((mem_gkPairsList_iff k (a, b)).mp hp).2⟩
  · intro e₁ he₁ e₂ he₂
    rcases (mem_gkEdges_val_iff k e₁).mp he₁ with ⟨⟨a₁, b₁⟩, hp₁, rfl⟩
    rcases (mem_gkEdges_val_iff k e₂).mp he₂ with ⟨⟨a₂, b₂⟩, hp₂, rfl⟩
    have ⟨h1_lt, h1_adj⟩ := (mem_gkPairsList_iff k (a₁, b₁)).mp hp₁
    have ⟨h2_lt, h2_adj⟩ := (mem_gkPairsList_iff k (a₂, b₂)).mp hp₂
    have hW_or_twin : ∀ (a b : Fin (4 * k - 4)), a.1 < b.1 → (Gk k).Adj a b →
        (∃ w : Fin (4 * k - 4), w ∈ s(a, b) ∧ 2 ≤ w.1 ∧ w.1 < 2 * k - 2) ∨
        (a.1 < 2 ∧ 2 * k - 2 ≤ b.1 ∧ b.1 < 2 * k) := by
      intro a b hlt hadj
      rcases gk_edge_structure gk hlt hadj with ⟨hb2, hb⟩ | ht | ⟨ha2, ha, _⟩
      · exact Or.inl ⟨b, by simp, hb2, hb⟩
      · exact Or.inr ht
      · exact Or.inl ⟨a, by simp, ha2, ha⟩
    rcases hW_or_twin a₁ b₁ h1_lt h1_adj with ⟨w₁, hw₁, hw1_lo, hw1_hi⟩ | ⟨hu1, ht1_lo, ht1_hi⟩
    · rcases hW_or_twin a₂ b₂ h2_lt h2_adj with ⟨w₂, hw₂, hw2_lo, hw2_hi⟩ | ⟨hu2, _, _⟩
      · refine ⟨w₁, w₂, hw₁, hw₂, ?_⟩
        by_cases heq : w₁ = w₂
        · exact Or.inl heq
        · exact Or.inr (gk_adj_core_or_W w₁ w₂ hw1_hi hw2_hi heq ⟨by omega, by omega⟩)
      · refine ⟨w₁, a₂, hw₁, by simp, Or.inr ?_⟩
        exact gk_adj_core_or_W w₁ a₂ hw1_hi (by omega)
          (Fin.ne_of_val_ne (by omega)) ⟨by omega, by omega⟩
    · rcases hW_or_twin a₂ b₂ h2_lt h2_adj with ⟨w₂, hw₂, hw2_lo, hw2_hi⟩ | ⟨_, ht2_lo, ht2_hi⟩
      · refine ⟨a₁, w₂, by simp, hw₂, Or.inr ?_⟩
        exact gk_adj_core_or_W a₁ w₂ (by omega) hw2_hi
          (Fin.ne_of_val_ne (by omega)) ⟨by omega, by omega⟩
      · exact ⟨a₁, b₂, by simp, by simp, Or.inr (gk_adj_UT hu1 ht2_lo ht2_hi gk)⟩

private lemma gk_leaf_unique_nbr {k : ℕ} (gk : 3 ≤ k) {v a b : Fin (4 * k - 4)}
    (hv : 2 * k ≤ v.1) (ha : (Gk k).Adj v a) (hb : (Gk k).Adj v b) : a = b := by
  have hget : ∀ w : Fin (4 * k - 4), (Gk k).Adj v w → w.1 + (2 * k - 2) = v.1 := by
    intro w hw
    rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
    · rw [gk_adj_iff, gkAdjBool_eq_of_lt hlt] at hw
      split_ifs at hw with h1 h2
      · omega
      · omega
      · simp only [beq_iff_eq] at hw; have := w.2; omega
    · exact absurd ((Gk k).ne_of_adj hw) (fun h => h (Fin.ext heq))
    · rw [gk_adj_iff, gkAdjBool_symm, gkAdjBool_eq_of_lt hgt] at hw
      split_ifs at hw with h1 h2
      · omega
      · omega
      · simp only [beq_iff_eq] at hw; exact hw
  have ha' := hget a ha
  have hb' := hget b hb
  exact Fin.ext (by omega)

private lemma gk_twin_nbr_lt2 {k : ℕ} (gk : 3 ≤ k) {t w : Fin (4 * k - 4)}
    (ht1 : 2 * k - 2 ≤ t.1) (ht2 : t.1 < 2 * k) (hw : w.1 < 2 * k) (hadj : (Gk k).Adj t w) :
    w.1 < 2 := by
  rcases lt_trichotomy t.1 w.1 with hlt | heq | hgt
  · rw [gk_adj_iff, gkAdjBool_eq_of_lt hlt, if_neg (by omega), if_pos hw] at hadj
    simp only [decide_eq_true_eq] at hadj; omega
  · exact absurd ((Gk k).ne_of_adj hadj) (fun h => h (Fin.ext heq))
  · rw [gk_adj_iff, gkAdjBool_symm, gkAdjBool_eq_of_lt hgt, if_neg (by omega), if_pos ht2] at hadj
    simp only [decide_eq_true_eq] at hadj; exact hadj

/-- `G_k` contains no simple cycle of length `L ≥ 2k` (in particular, `G_k` is `C_{2k}`-free). -/
theorem gk_cge_free {k L : ℕ} (gk : 3 ≤ k) (hL : 2 * k ≤ L) : CycleFree (Gk k) L := by
  intro ⟨_, f, hf_inj, hf_adj⟩
  have hL3 : 3 ≤ L := by omega
  let prev (i : Fin L) : Fin L := ⟨(i.1 + (L - 1)) % L, Nat.mod_lt _ (Fin.pos i)⟩
  let next (i : Fin L) : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩
  have hprev_ne_next : ∀ i : Fin L, prev i ≠ next i := by
    intro i heq
    have hval := congrArg Fin.val heq
    dsimp only [prev, next] at hval
    have hi : i.1 < L := i.2
    rcases lt_or_ge (i.1 + (L - 1)) L with hpL | hpL <;>
    rcases lt_or_ge (i.1 + 1) L with hnL | hnL
    · rw [Nat.mod_eq_of_lt hpL, Nat.mod_eq_of_lt hnL] at hval; omega
    · have hn0 : (i.1 + 1) % L = 0 := by rw [show i.1 + 1 = L by omega, Nat.mod_self]
      rw [Nat.mod_eq_of_lt hpL, hn0] at hval; omega
    · have hp_sub : (i.1 + (L - 1)) % L = i.1 - 1 := by
        rw [Nat.mod_eq_sub_mod hpL, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hp_sub, Nat.mod_eq_of_lt hnL] at hval; omega
    · have hp_sub : (i.1 + (L - 1)) % L = i.1 - 1 := by
        rw [Nat.mod_eq_sub_mod hpL, Nat.mod_eq_of_lt (by omega)]; omega
      have hn0 : (i.1 + 1) % L = 0 := by rw [show i.1 + 1 = L by omega, Nat.mod_self]
      rw [hp_sub, hn0] at hval; omega
  have hprev_adj : ∀ i : Fin L, (Gk k).Adj (f i) (f (prev i)) := by
    intro i
    have h := hf_adj (prev i)
    have hmod : ((prev i).1 + 1) % L = i.1 := by
      dsimp only [prev]
      rw [Nat.mod_add_mod, show i.1 + (L - 1) + 1 = i.1 + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hidx : (⟨((prev i).1 + 1) % L, Nat.mod_lt _ (Fin.pos (prev i))⟩ : Fin L) = i := Fin.ext hmod
    rw [hidx] at h
    exact h.symm
  have hlt2k : ∀ i : Fin L, (f i).1 < 2 * k := by
    intro i
    by_contra hge
    have h1 := hprev_adj i
    have h2 := hf_adj i
    have heq := gk_leaf_unique_nbr gk (by omega) h1 h2
    exact hprev_ne_next i (hf_inj heq)
  let g : Fin L → Fin (2 * k) := fun i => ⟨(f i).1, hlt2k i⟩
  have hg_inj : Function.Injective g := fun a b h => by
    have hv : (g a).1 = (g b).1 := congrArg Fin.val h
    change (f a).1 = (f b).1 at hv
    exact hf_inj (Fin.ext hv)
  have hL_le : L ≤ 2 * k := by
    have hnd : ((List.finRange L).map g).Nodup := (List.nodup_finRange L).map hg_inj
    have hsub : ∀ y ∈ (List.finRange L).map g, y ∈ List.finRange (2 * k) :=
      fun y _ => List.mem_finRange y
    have hle := list_length_le_of_nodup_subset hnd hsub
    simpa using hle
  have hL_eq : L = 2 * k := by omega
  subst hL_eq
  have hg_surj : Function.Surjective g := by
    intro y
    have hnd : ((List.finRange (2 * k)).map g).Nodup := (List.nodup_finRange (2 * k)).map hg_inj
    have hlen : (List.finRange (2 * k)).length ≤ ((List.finRange (2 * k)).map g).length := by simp
    have hy := list_surj_of_nodup_length hnd hlen (fun x _ => List.mem_finRange x) y (List.mem_finRange y)
    rcases List.mem_map.mp hy with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  obtain ⟨ix, hix⟩ := hg_surj ⟨2 * k - 2, by omega⟩
  obtain ⟨iy, hiy⟩ := hg_surj ⟨2 * k - 1, by omega⟩
  have hix_val : (f ix).1 = 2 * k - 2 := congrArg Fin.val hix
  have hiy_val : (f iy).1 = 2 * k - 1 := congrArg Fin.val hiy
  have hix_ne_iy : ix ≠ iy := fun h => by rw [h] at hix_val; omega
  have hpx_lt2 : (f (prev ix)).1 < 2 :=
    gk_twin_nbr_lt2 gk (by omega) (by omega) (hlt2k _) (hprev_adj ix)
  have hnx_lt2 : (f (next ix)).1 < 2 :=
    gk_twin_nbr_lt2 gk (by omega) (by omega) (hlt2k _) (hf_adj ix)
  have hpy_lt2 : (f (prev iy)).1 < 2 :=
    gk_twin_nbr_lt2 gk (by omega) (by omega) (hlt2k _) (hprev_adj iy)
  have hny_lt2 : (f (next iy)).1 < 2 :=
    gk_twin_nbr_lt2 gk (by omega) (by omega) (hlt2k _) (hf_adj iy)
  have hpx_ne_nx : (f (prev ix)).1 ≠ (f (next ix)).1 := fun h =>
    hprev_ne_next ix (hf_inj (Fin.ext h))
  have hpy_ne_ny : (f (prev iy)).1 ≠ (f (next iy)).1 := fun h =>
    hprev_ne_next iy (hf_inj (Fin.ext h))
  have hmatch : (prev ix = prev iy ∧ next ix = next iy) ∨
      (prev ix = next iy ∧ next ix = prev iy) := by
    have hor : (f (prev ix)).1 = (f (prev iy)).1 ∨ (f (prev ix)).1 = (f (next iy)).1 := by omega
    rcases hor with h1 | h1
    · have h2 : (f (next ix)).1 = (f (next iy)).1 := by omega
      exact Or.inl ⟨hf_inj (Fin.ext h1), hf_inj (Fin.ext h2)⟩
    · have h2 : (f (next ix)).1 = (f (prev iy)).1 := by omega
      exact Or.inr ⟨hf_inj (Fin.ext h1), hf_inj (Fin.ext h2)⟩
  rcases hmatch with ⟨hp, _⟩ | ⟨hp, hn⟩
  · have hval := congrArg Fin.val hp
    dsimp only [prev] at hval
    have hix2 := ix.2; have hiy2 := iy.2
    rcases lt_or_ge (ix.1 + (2 * k - 1)) (2 * k) with hxL | hxL <;>
    rcases lt_or_ge (iy.1 + (2 * k - 1)) (2 * k) with hyL | hyL
    · rw [Nat.mod_eq_of_lt hxL, Nat.mod_eq_of_lt hyL] at hval
      exact hix_ne_iy (Fin.ext (by omega))
    · have hy_sub : (iy.1 + (2 * k - 1)) % (2 * k) = iy.1 - 1 := by
        rw [Nat.mod_eq_sub_mod hyL, Nat.mod_eq_of_lt (by omega)]; omega
      rw [Nat.mod_eq_of_lt hxL, hy_sub] at hval; omega
    · have hx_sub : (ix.1 + (2 * k - 1)) % (2 * k) = ix.1 - 1 := by
        rw [Nat.mod_eq_sub_mod hxL, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hx_sub, Nat.mod_eq_of_lt hyL] at hval; omega
    · have hx_sub : (ix.1 + (2 * k - 1)) % (2 * k) = ix.1 - 1 := by
        rw [Nat.mod_eq_sub_mod hxL, Nat.mod_eq_of_lt (by omega)]; omega
      have hy_sub : (iy.1 + (2 * k - 1)) % (2 * k) = iy.1 - 1 := by
        rw [Nat.mod_eq_sub_mod hyL, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hx_sub, hy_sub] at hval
      exact hix_ne_iy (Fin.ext (by omega))
  · have hpv := congrArg Fin.val hp
    have hnv := congrArg Fin.val hn
    dsimp only [prev, next] at hpv hnv
    have hix2 := ix.2; have hiy2 := iy.2
    have hmod_pred : ∀ a : ℕ, a < 2 * k →
        (a + (2 * k - 1)) % (2 * k) = if a = 0 then 2 * k - 1 else a - 1 := by
      intro a ha
      by_cases ha0 : a = 0
      · subst ha0; simp [Nat.mod_eq_of_lt (by omega : 2 * k - 1 < 2 * k)]
      · rw [if_neg ha0, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hmod_succ : ∀ a : ℕ, a < 2 * k →
        (a + 1) % (2 * k) = if a + 1 = 2 * k then 0 else a + 1 := by
      intro a ha
      by_cases ha1 : a + 1 = 2 * k
      · simp [ha1]
      · rw [if_neg ha1, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_pred ix.1 hix2, hmod_succ iy.1 hiy2] at hpv
    rw [hmod_succ ix.1 hix2, hmod_pred iy.1 hiy2] at hnv
    split_ifs at hpv hnv <;> omega

/-- `G_k` is `C_{2k}`-free for every `k ≥ 3`. -/
theorem gk_c2k_free {k : ℕ} (gk : 3 ≤ k) : CycleFree (Gk k) (2 * k) :=
  gk_cge_free gk le_rfl

/-- `G_k` strictly beats Conjecture 7 / Conjecture 5's bound `(2k - 1)(Δ - k + 1)` at `Δ = 2k - 2`. -/
theorem gk_refutes_conj7 {k : ℕ} (gk : 3 ≤ k) :
    (gkEdges k).card = 2 * k ^ 2 - 3 * k + 2 ∧
    (2 * k - 1) * ((2 * k - 2) - k + 1) = 2 * k ^ 2 - 3 * k + 1 ∧
    (2 * k - 1) * ((2 * k - 2) - k + 1) < (gkEdges k).card := by
  have hc := gk_card_edges gk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' gk
  have hid : (2 * (m + 3) - 1) * ((2 * (m + 3) - 2) - (m + 3) + 1) =
      2 * (m + 3) ^ 2 - 3 * (m + 3) + 1 := by
    have h1 : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
    have h2a : 2 * (m + 3) - 2 = 2 * m + 4 := by omega
    have h2 : (2 * (m + 3) - 2) - (m + 3) + 1 = m + 2 := by rw [h2a]; omega
    have h3 : (2 * m + 5) * (m + 2) = 2 * (m * m) + 9 * m + 10 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2 m m]
      omega
    have h4 : 2 * (m + 3) ^ 2 - 3 * (m + 3) + 1 = 2 * (m * m) + 9 * m + 10 := by
      rw [Nat.pow_two, show (m + 3) * (m + 3) = m * m + 6 * m + 9 by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega]
      omega
    rw [h1, h2, h3, h4]
  refine ⟨hc, hid, ?_⟩
  omega

/-- Bundled general disproof of Conjecture 7 / Conjecture 5 / Cranston DS25 Conjecture
    at `Δ = 2k - 2` for every `k ≥ 3` (zero `sorry`, zero `native_decide`, zero `Classical.choice`). -/
theorem conj7_false_all_k_ge_3 {k : ℕ} (gk : 3 ≤ k) :
    ∃ (G : SimpleGraph (Fin (4 * k - 4))) (_ : DecidableRel G.Adj)
      (C : Finset (Sym2 (Fin (4 * k - 4)))),
      MaxDegreeLe G (2 * k - 2) ∧
      (∃ v, finDeg G v = 2 * k - 2) ∧
      CycleFree G (2 * k) ∧
      IsStrongClique G C (2 * k ^ 2 - 3 * k + 2) ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) < C.card := by
  refine ⟨Gk k, inferInstance, gkEdges k, gk_maxDeg gk, gk_deg_attained gk, gk_c2k_free gk,
    gk_strongClique gk, ?_⟩
  exact (gk_refutes_conj7 gk).2.2

#print axioms gk_card_edges
#print axioms gk3_card_edges
#print axioms gk3_maxDeg
#print axioms gk3_deg_attained
#print axioms gk3_strongClique
#print axioms gk3_c6_free
#print axioms gk3_refutes_conj7
#print axioms gk4_card_edges
#print axioms gk4_maxDeg
#print axioms gk4_deg_attained
#print axioms gk4_strongClique
#print axioms gk4_c8_free
#print axioms gk4_refutes_conj7
#print axioms gk_maxDeg
#print axioms gk_deg_attained
#print axioms gk_strongClique
#print axioms gk_c2k_free
#print axioms gk_cge_free
#print axioms gk_refutes_conj7
#print axioms conj7_false_all_k_ge_3

end STRC6
