/-
  Family F_k = F_{k, k-1, 2k-2} beating the conjectured strong-clique bound
  (2k - 1)(Δ - k + 1) at Δ = 2k - 2 by k - 2 for every k ≥ 3
  (strengthening Part A's G_k gap of +1 by k - 3).

  Vertex set: `Fin (5 * k - 7)` partitioned into:
  - `W = {0, 1}`: clique of size 2
  - `A = {2 .. k}`: independent set of size `k - 1`, complete to `W` and `X`
  - `X = {k + 1 .. 3k - 4}`: independent set of size `2k - 4`, complete to `A`
  - `L₀ = {3k - 3 .. 4k - 6}`: `k - 2` pendant leaves attached to `0`
  - `L₁ = {4k - 5 .. 5k - 8}`: `k - 2` pendant leaves attached to `1`.

  Proof hygiene:
  - Zero `sorry`, zero `native_decide`, zero custom axioms, zero `Classical.choice`.
  - Independent kernel `decide` sanity checks for `k = 3, 4` (and `k = 5`),
    plus full general proofs for all `k ≥ 3`.
  - Fidelity bridge to Mathlib (`SimpleGraph.maxDegree`, `SimpleGraph.lineGraph.edist ≤ 2`,
    `SimpleGraph.Walk.IsCycle`) is in `FkBridge.lean`.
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

/-- Constructive degree on `Fin n` with decidable adjacency (proved equal to `G.degree v` in `FkBridge.lean`). -/
def finDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  ((List.finRange n).filter fun w => decide (G.Adj v w)).length

/-- Maximum degree of `G` on `Fin n` is at most `Δ` (proved equivalent to `∀ v, G.degree v ≤ Δ` in `FkBridge.lean`). -/
def MaxDegreeLe {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) : Prop :=
  ∀ v : Fin n, finDeg G v ≤ Δ

/-- Subgraph cycle containment: `G` contains a simple cycle `C_L` of length `L ≥ 3`.
    Equivalence with Mathlib's `SimpleGraph.Walk.IsCycle` is proved in `FkBridge.lean`. -/
def HasCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → V, Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩)

/-- `C_L`-freeness: `G` contains no `L`-cycle as a subgraph. -/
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
  | [], _ => by simp [listErase]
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

private lemma sym2_mk_injOn_lt {n : ℕ} :
    Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) {p | p.1.1 < p.2.1} := by
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
  dsimp at h1 h2 heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · omega

/-! ### Construction of `Fk k` on `Fin (5 * k - 7)` -/

/-- Computable boolean adjacency for `F_k` (`a < b`) on `5k - 7` vertices:
    - `W = {0, 1}`: clique `K_2`
    - `A = {2 .. k}`: independent set of size `k - 1`, complete to `W`
    - `X = {k + 1 .. 3k - 4}`: independent set of size `2k - 4`, complete to `A`
    - `L₀ = {3k - 3 .. 4k - 6}`: `k - 2` pendant leaves at vertex `0`
    - `L₁ = {4k - 5 .. 5k - 8}`: `k - 2` pendant leaves at vertex `1`. -/
def fkAdjOrd (k a b : ℕ) : Bool :=
  if b < 2 then true
  else if b < k + 1 then decide (a < 2)
  else if b < 3 * k - 3 then decide (2 ≤ a && a < k + 1)
  else if b < 4 * k - 5 then a == 0
  else a == 1

def fkAdjBool (k : ℕ) (u v : Fin (5 * k - 7)) : Bool :=
  if u.1 < v.1 then fkAdjOrd k u.1 v.1
  else if v.1 < u.1 then fkAdjOrd k v.1 u.1
  else false

lemma fkAdjBool_symm (k : ℕ) (u v : Fin (5 * k - 7)) :
    fkAdjBool k u v = fkAdjBool k v u := by
  dsimp only [fkAdjBool]
  rcases Nat.lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · rw [if_pos hlt, if_neg (Nat.lt_asymm hlt), if_pos hlt]
  · rw [heq, if_neg (Nat.lt_irrefl v.1)]
  · rw [if_neg (Nat.lt_asymm hgt), if_pos hgt, if_pos hgt]

lemma fkAdjBool_self (k : ℕ) (u : Fin (5 * k - 7)) :
    fkAdjBool k u u = false := by
  dsimp only [fkAdjBool]
  rw [if_neg (Nat.lt_irrefl u.1), if_neg (Nat.lt_irrefl u.1)]

private lemma fkAdjBool_eq_of_lt {k : ℕ} {a b : Fin (5 * k - 7)} (hab : a.1 < b.1) :
    fkAdjBool k a b = fkAdjOrd k a.1 b.1 := by
  dsimp only [fkAdjBool]
  rw [if_pos hab]

/-- The candidate counterexample graph `F_k` on `Fin (5 * k - 7)`. -/
def Fk (k : ℕ) : SimpleGraph (Fin (5 * k - 7)) where
  Adj u v := fkAdjBool k u v = true
  symm := ⟨fun _ _ h => (fkAdjBool_symm k _ _).trans h⟩
  loopless := ⟨fun u h => by
    have hs := fkAdjBool_self k u
    change fkAdjBool k u u = true at h
    rw [hs] at h
    exact Bool.false_ne_true h⟩

instance (k : ℕ) : DecidableRel (Fk k).Adj :=
  fun u v => Bool.decEq (fkAdjBool k u v) true

lemma fk_adj_iff (k : ℕ) (u v : Fin (5 * k - 7)) :
    (Fk k).Adj u v ↔ fkAdjBool k u v = true := Iff.rfl

/-- Explicit ordered-pair list of `E(F_k)`. -/
def fkPairsList (k : ℕ) : List (Fin (5 * k - 7) × Fin (5 * k - 7)) :=
  (List.finRange (5 * k - 7)).flatMap fun a =>
    (List.finRange (5 * k - 7)).filterMap fun b =>
      if a.1 < b.1 && fkAdjBool k a b then some (a, b) else none

lemma mem_fkPairsList_iff (k : ℕ) (p : Fin (5 * k - 7) × Fin (5 * k - 7)) :
    p ∈ fkPairsList k ↔ p.1.1 < p.2.1 ∧ fkAdjBool k p.1 p.2 = true := by
  unfold fkPairsList
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, ⟨h1, h2⟩, heq⟩
    cases heq
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, p.2, ⟨h1, h2⟩, rfl⟩

lemma fkPairsList_nodup (k : ℕ) : (fkPairsList k).Nodup := by
  unfold fkPairsList
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · refine List.Nodup.filterMap (f := fun b =>
        if a.1 < b.1 && fkAdjBool k a b then some (a, b) else none) ?_
      (List.nodup_finRange (5 * k - 7))
    intro b₁ b₂ p h1 h2
    split_ifs at h1 h2
    · injection h1 with h1'; injection h2 with h2'
      exact (congrArg Prod.snd h1').trans (congrArg Prod.snd h2').symm
    · cases h2
    · cases h1
    · cases h1
  · refine (List.nodup_finRange (5 * k - 7)).imp ?_
    intro a₁ a₂ hne p hp1 hp2
    simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.ite_none_right_eq_some,
      Option.some.injEq] at hp1 hp2
    rcases hp1 with ⟨b₁, _, heq1⟩
    rcases hp2 with ⟨b₂, _, heq2⟩
    have ha : a₁ = a₂ := (congrArg Prod.fst heq1).trans (congrArg Prod.fst heq2).symm
    exact hne ha

/-- Explicit nodup edge list of `F_k`. -/
def fkEdgesList (k : ℕ) : List (Sym2 (Fin (5 * k - 7))) :=
  (fkPairsList k).map fun p => s(p.1, p.2)

lemma fkEdgesList_nodup (k : ℕ) : (fkEdgesList k).Nodup := by
  unfold fkEdgesList
  refine List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fkPairsList_nodup k)
  exact sym2_mk_injOn_lt
    ((mem_fkPairsList_iff k p₁).mp hp₁).1
    ((mem_fkPairsList_iff k p₂).mp hp₂).1 heq

/-- Explicit `Finset` of all edges `fkEdges k` of `F_k` (constructed without `Classical.choice`). -/
def fkEdges (k : ℕ) : Finset (Sym2 (Fin (5 * k - 7))) :=
  ⟨Multiset.ofList (fkEdgesList k), fkEdgesList_nodup k⟩

lemma fkEdges_card_eq (k : ℕ) : (fkEdges k).card = (fkPairsList k).length := by
  simp [fkEdges, fkEdgesList]

lemma mem_fkEdges_val_iff (k : ℕ) (e : Sym2 (Fin (5 * k - 7))) :
    e ∈ (fkEdges k).val ↔ ∃ p ∈ fkPairsList k, s(p.1, p.2) = e :=
  Multiset.mem_coe.trans List.mem_map

/-! ### Constructive Boolean Checkers for Kernel `decide` -/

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

private lemma fk_strongClique_of_check {k T : ℕ}
    (hcard : T ≤ (fkPairsList k).length)
    (hchk : checkAllStrongPairs (fkAdjBool k) (fkPairsList k) = true) :
    IsStrongClique (Fk k) (fkEdges k) T := by
  refine ⟨by rw [fkEdges_card_eq]; exact hcard, ?_, ?_⟩
  · intro e he
    rcases (mem_fkEdges_val_iff k e).mp he with ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨a, b, rfl, ((mem_fkPairsList_iff k (a, b)).mp hp).2⟩
  · intro e₁ he₁ e₂ he₂
    rcases (mem_fkEdges_val_iff k e₁).mp he₁ with ⟨⟨a₁, b₁⟩, hp₁, rfl⟩
    rcases (mem_fkEdges_val_iff k e₂).mp he₂ with ⟨⟨a₂, b₂⟩, hp₂, rfl⟩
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
  | 0, hk => ⟨⟨0, hk⟩, fun i hi => by
      have hiz : i.1 = 0 := by omega
      have : i = ⟨0, hk⟩ := Fin.ext hiz
      subst this; exact le_rfl⟩
  | k + 1, hk =>
    let ⟨m, hm⟩ := findMinIdx f k (by omega)
    if h : (f ⟨k + 1, hk⟩).1 < (f m).1 then
      ⟨⟨k + 1, hk⟩, fun i hi => by
        by_cases hik : i.1 = k + 1
        · have : i = ⟨k + 1, hk⟩ := Fin.ext hik; subst this; exact le_rfl
        · have := hm i (by omega); omega⟩
    else
      ⟨m, fun i hi => by
        by_cases hik : i.1 = k + 1
        · have : i = ⟨k + 1, hk⟩ := Fin.ext hik; subst this; omega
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

/-! ### Concrete Kernel `decide` Certificates for `k = 3`, `k = 4`, and `k = 5` -/

theorem fk3_card_edges : (fkEdges 3).card = 11 := by
  rw [fkEdges_card_eq]
  decide

theorem fk3_maxDeg_bool :
    (List.finRange 8).all (fun v => decide (finDeg (Fk 3) v ≤ 4)) = true := by decide

theorem fk3_maxDeg : MaxDegreeLe (Fk 3) 4 :=
  maxDeg_of_all_true (Fk 3) fk3_maxDeg_bool

theorem fk3_deg_attained : finDeg (Fk 3) ⟨0, by decide⟩ = 4 := by decide

theorem fk3_strongPairs_bool :
    checkAllStrongPairs (fkAdjBool 3) (fkPairsList 3) = true := by decide

theorem fk3_strongClique : IsStrongClique (Fk 3) (fkEdges 3) 11 :=
  fk_strongClique_of_check (by decide) fk3_strongPairs_bool

theorem fk3_c6_free_bool : hasCycleBool 8 6 (fkAdjBool 3) = false := by decide

theorem fk3_c6_free : CycleFree (Fk 3) 6 :=
  hasCycleBool_false_imp (fk_adj_iff 3) fk3_c6_free_bool

theorem fk3_refutes_conj7 :
    (2 * 3 - 1) * ((2 * 3 - 2) - 3 + 1) + (3 - 2) = (fkEdges 3).card ∧
    (2 * 3 - 1) * ((2 * 3 - 2) - 3 + 1) < (fkEdges 3).card := by
  rw [fkEdges_card_eq]
  decide

theorem fk4_card_edges : (fkEdges 4).card = 23 := by
  rw [fkEdges_card_eq]
  decide

theorem fk4_maxDeg_bool :
    (List.finRange 13).all (fun v => decide (finDeg (Fk 4) v ≤ 6)) = true := by decide

theorem fk4_maxDeg : MaxDegreeLe (Fk 4) 6 :=
  maxDeg_of_all_true (Fk 4) fk4_maxDeg_bool

theorem fk4_deg_attained : finDeg (Fk 4) ⟨0, by decide⟩ = 6 := by decide

theorem fk4_strongPairs_bool :
    checkAllStrongPairs (fkAdjBool 4) (fkPairsList 4) = true := by decide

theorem fk4_strongClique : IsStrongClique (Fk 4) (fkEdges 4) 23 :=
  fk_strongClique_of_check (by decide) fk4_strongPairs_bool

theorem fk4_c8_free_bool : hasCycleBool 13 8 (fkAdjBool 4) = false := by decide

theorem fk4_c8_free : CycleFree (Fk 4) 8 :=
  hasCycleBool_false_imp (fk_adj_iff 4) fk4_c8_free_bool

theorem fk4_refutes_conj7 :
    (2 * 4 - 1) * ((2 * 4 - 2) - 4 + 1) + (4 - 2) = (fkEdges 4).card ∧
    (2 * 4 - 1) * ((2 * 4 - 2) - 4 + 1) < (fkEdges 4).card := by
  rw [fkEdges_card_eq]
  decide

theorem fk5_card_edges : (fkEdges 5).card = 39 := by
  rw [fkEdges_card_eq]
  decide

theorem fk5_maxDeg_bool :
    (List.finRange 18).all (fun v => decide (finDeg (Fk 5) v ≤ 8)) = true := by decide

theorem fk5_maxDeg : MaxDegreeLe (Fk 5) 8 :=
  maxDeg_of_all_true (Fk 5) fk5_maxDeg_bool

theorem fk5_deg_attained : finDeg (Fk 5) ⟨0, by decide⟩ = 8 := by decide

theorem fk5_strongPairs_bool :
    checkAllStrongPairs (fkAdjBool 5) (fkPairsList 5) = true := by decide

theorem fk5_strongClique : IsStrongClique (Fk 5) (fkEdges 5) 39 :=
  fk_strongClique_of_check (by decide) fk5_strongPairs_bool

theorem fk5_refutes_conj7 :
    (2 * 5 - 1) * ((2 * 5 - 2) - 5 + 1) + (5 - 2) = (fkEdges 5).card ∧
    (2 * 5 - 1) * ((2 * 5 - 2) - 5 + 1) < (fkEdges 5).card := by
  rw [fkEdges_card_eq]
  decide

/-! ### General Structural Proof for All `k ≥ 3` -/

private lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.succ_mul]
    omega

/-- Exact edge count `|E(F_k)| = 2k² - 2k - 1` for every `k ≥ 3`. -/
lemma fk_card_edges {k : ℕ} (hk : 3 ≤ k) :
    (fkEdges k).card = 2 * k ^ 2 - 2 * k - 1 := by
  rw [fkEdges_card_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let N := 5 * (m + 3) - 7
  let L_W : List (Fin N × Fin N) := [(⟨0, by omega⟩, ⟨1, by omega⟩)]
  let L_WA0 : List (Fin N × Fin N) :=
    (List.finRange (m + 2)).map fun j =>
      (⟨0, by omega⟩, ⟨2 + j.1, by have hj := j.2; omega⟩)
  let L_WA1 : List (Fin N × Fin N) :=
    (List.finRange (m + 2)).map fun j =>
      (⟨1, by omega⟩, ⟨2 + j.1, by have hj := j.2; omega⟩)
  let L_AX : List (Fin N × Fin N) :=
    (List.finRange (m + 2)).flatMap fun i =>
      (List.finRange (2 * m + 2)).map fun j =>
        (⟨2 + i.1, by have hi := i.2; omega⟩, ⟨m + 4 + j.1, by have hj := j.2; omega⟩)
  let L_0L : List (Fin N × Fin N) :=
    (List.finRange (m + 1)).map fun j =>
      (⟨0, by omega⟩, ⟨3 * m + 6 + j.1, by have hj := j.2; omega⟩)
  let L_1L : List (Fin N × Fin N) :=
    (List.finRange (m + 1)).map fun j =>
      (⟨1, by omega⟩, ⟨4 * m + 7 + j.1, by have hj := j.2; omega⟩)
  have hmem_W : ∀ p : Fin N × Fin N, p ∈ L_W ↔ p.1.1 = 0 ∧ p.2.1 = 1 := by
    intro ⟨u, v⟩
    simp only [L_W, List.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  have hmem_WA0 : ∀ p : Fin N × Fin N,
      p ∈ L_WA0 ↔ p.1.1 = 0 ∧ 2 ≤ p.2.1 ∧ p.2.1 < m + 4 := by
    intro ⟨u, v⟩
    simp only [L_WA0, List.mem_map, List.mem_finRange, true_and, Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨j, hu, hv⟩; have hj := j.2; exact ⟨hu.symm, by omega, by omega⟩
    · rintro ⟨hu, hv1, hv2⟩; exact ⟨⟨v.1 - 2, by omega⟩, hu.symm, by dsimp; omega⟩
  have hmem_WA1 : ∀ p : Fin N × Fin N,
      p ∈ L_WA1 ↔ p.1.1 = 1 ∧ 2 ≤ p.2.1 ∧ p.2.1 < m + 4 := by
    intro ⟨u, v⟩
    simp only [L_WA1, List.mem_map, List.mem_finRange, true_and, Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨j, hu, hv⟩; have hj := j.2; exact ⟨hu.symm, by omega, by omega⟩
    · rintro ⟨hu, hv1, hv2⟩; exact ⟨⟨v.1 - 2, by omega⟩, hu.symm, by dsimp; omega⟩
  have hmem_AX : ∀ p : Fin N × Fin N,
      p ∈ L_AX ↔ (2 ≤ p.1.1 ∧ p.1.1 < m + 4) ∧ (m + 4 ≤ p.2.1 ∧ p.2.1 < 3 * m + 6) := by
    intro ⟨u, v⟩
    simp only [L_AX, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨i, j, hu, hv⟩
      have hi := i.2; have hj := j.2
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      exact ⟨⟨u.1 - 2, by omega⟩, ⟨v.1 - (m + 4), by omega⟩, by dsimp; omega, by dsimp; omega⟩
  have hmem_0L : ∀ p : Fin N × Fin N,
      p ∈ L_0L ↔ p.1.1 = 0 ∧ 3 * m + 6 ≤ p.2.1 ∧ p.2.1 < 4 * m + 7 := by
    intro ⟨u, v⟩
    simp only [L_0L, List.mem_map, List.mem_finRange, true_and, Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨j, hu, hv⟩; have hj := j.2; exact ⟨hu.symm, by omega, by omega⟩
    · rintro ⟨hu, hv1, hv2⟩; exact ⟨⟨v.1 - (3 * m + 6), by omega⟩, hu.symm, by dsimp; omega⟩
  have hmem_1L : ∀ p : Fin N × Fin N,
      p ∈ L_1L ↔ p.1.1 = 1 ∧ 4 * m + 7 ≤ p.2.1 ∧ p.2.1 < 5 * m + 8 := by
    intro ⟨u, v⟩
    simp only [L_1L, List.mem_map, List.mem_finRange, true_and, Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨j, hu, hv⟩; have hj := j.2; exact ⟨hu.symm, by omega, by omega⟩
    · rintro ⟨hu, hv1, hv2⟩; exact ⟨⟨v.1 - (4 * m + 7), by omega⟩, hu.symm, by dsimp; omega⟩
  have hnd_W : L_W.Nodup := by simp [L_W]
  have hnd_WA0 : L_WA0.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg (fun p : Fin N × Fin N => p.2.1) h; dsimp at this; omega)
  have hnd_WA1 : L_WA1.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg (fun p : Fin N × Fin N => p.2.1) h; dsimp at this; omega)
  have hnd_AX : L_AX.Nodup := by
    unfold L_AX
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange _).map fun a b h =>
        Fin.ext (by have := congrArg (fun p : Fin N × Fin N => p.2.1) h; dsimp at this; omega), ?_⟩
    refine (List.nodup_finRange (m + 2)).imp ?_
    intro i₁ i₂ hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨j₁, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨j₂, _, heq⟩
    have hv := congrArg (fun q : Fin N × Fin N => q.1.1) heq
    dsimp at hv
    exact hne (Fin.ext (by omega))
  have hnd_0L : L_0L.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg (fun p : Fin N × Fin N => p.2.1) h; dsimp at this; omega)
  have hnd_1L : L_1L.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg (fun p : Fin N × Fin N => p.2.1) h; dsimp at this; omega)
  have hnd_all : (L_W ++ L_WA0 ++ L_WA1 ++ L_AX ++ L_0L ++ L_1L).Nodup := by
    refine (((((hnd_W.append hnd_WA0 ?_).append hnd_WA1 ?_).append hnd_AX ?_).append hnd_0L ?_).append hnd_1L ?_)
    · intro p hp1 hp2
      rw [hmem_W] at hp1; rw [hmem_WA0] at hp2; omega
    · intro p hp1 hp2
      simp only [List.mem_append, hmem_W, hmem_WA0] at hp1
      rw [hmem_WA1] at hp2; omega
    · intro p hp1 hp2
      simp only [List.mem_append, hmem_W, hmem_WA0, hmem_WA1] at hp1
      rw [hmem_AX] at hp2; omega
    · intro p hp1 hp2
      simp only [List.mem_append, hmem_W, hmem_WA0, hmem_WA1, hmem_AX] at hp1
      rw [hmem_0L] at hp2; omega
    · intro p hp1 hp2
      simp only [List.mem_append, hmem_W, hmem_WA0, hmem_WA1, hmem_AX, hmem_0L] at hp1
      rw [hmem_1L] at hp2; omega
  have hiff : ∀ p : Fin N × Fin N,
      p ∈ fkPairsList (m + 3) ↔ p ∈ L_W ++ L_WA0 ++ L_WA1 ++ L_AX ++ L_0L ++ L_1L := by
    intro ⟨u, v⟩
    rw [mem_fkPairsList_iff]
    simp only [List.mem_append, hmem_W, hmem_WA0, hmem_WA1, hmem_AX, hmem_0L, hmem_1L]
    have hv_lt : v.1 < 5 * m + 8 := by have := v.2; omega
    constructor
    · rintro ⟨huv, hadj⟩
      rw [fkAdjBool_eq_of_lt huv, fkAdjOrd] at hadj
      split_ifs at hadj with h1 h2 h3 h4
      · left; left; left; left; left; exact ⟨by omega, by omega⟩
      · simp only [decide_eq_true_eq] at hadj
        rcases (show u.1 = 0 ∨ u.1 = 1 by omega) with hu0 | hu1
        · left; left; left; left; right; exact ⟨hu0, by omega, by omega⟩
        · left; left; left; right; exact ⟨hu1, by omega, by omega⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
        left; left; right; exact ⟨⟨hadj.1, hadj.2⟩, ⟨by omega, by omega⟩⟩
      · simp only [beq_iff_eq] at hadj
        left; right; exact ⟨hadj, by omega, by omega⟩
      · simp only [beq_iff_eq] at hadj
        right; exact ⟨hadj, by omega, by omega⟩
    · rintro (((((⟨hu, hv⟩ | ⟨hu, hv1, hv2⟩) | ⟨hu, hv1, hv2⟩) | ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩) | ⟨hu, hv1, hv2⟩) | ⟨hu, hv1, hv2⟩)
      · have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [fkAdjBool_eq_of_lt huv, fkAdjOrd, if_pos (by omega)]
      · have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [fkAdjBool_eq_of_lt huv, fkAdjOrd, if_neg (by omega), if_pos (by omega)]
        exact decide_eq_true (by omega)
      · have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [fkAdjBool_eq_of_lt huv, fkAdjOrd, if_neg (by omega), if_pos (by omega)]
        exact decide_eq_true (by omega)
      · have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [fkAdjBool_eq_of_lt huv, fkAdjOrd, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp [hu1, hu2]
      · have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [fkAdjBool_eq_of_lt huv, fkAdjOrd, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
        exact beq_iff_eq.mpr hu
      · have huv : u.1 < v.1 := by omega
        refine ⟨huv, ?_⟩
        rw [fkAdjBool_eq_of_lt huv, fkAdjOrd, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
        exact beq_iff_eq.mpr hu
  have hlen_eq := list_length_eq_of_nodup_iff (fkPairsList_nodup _) hnd_all hiff
  rw [hlen_eq]
  simp only [List.length_append]
  have hW : L_W.length = 1 := rfl
  have hWA0 : L_WA0.length = m + 2 := by simp [L_WA0]
  have hWA1 : L_WA1.length = m + 2 := by simp [L_WA1]
  have hAX : L_AX.length = (m + 2) * (2 * m + 2) := by
    dsimp [L_AX]
    rw [length_flatMap_const _ _ (2 * m + 2) (fun _ _ => by simp), List.length_finRange]
  have h0L : L_0L.length = m + 1 := by simp [L_0L]
  have h1L : L_1L.length = m + 1 := by simp [L_1L]
  have hmul : (m + 2) * (2 * m + 2) = 2 * (m * m) + 6 * m + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm m 2 m]
    omega
  have hpoly : 2 * (m + 3) ^ 2 - 2 * (m + 3) - 1 = 2 * (m * m) + 10 * m + 11 := by
    rw [Nat.pow_two, show (m + 3) * (m + 3) = m * m + 6 * m + 9 by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega]
    omega
  rw [hW, hWA0, hWA1, hAX, h0L, h1L, hmul, hpoly]
  omega

private lemma fk_degree_W {k : ℕ} (hk : 3 ≤ k) {v : Fin (5 * k - 7)} (hv : v.1 < 2) :
    finDeg (Fk k) v = 2 * k - 2 := by
  unfold finDeg
  let leafBase := if v.1 = 0 then 3 * k - 3 else 4 * k - 5
  let other : Fin (5 * k - 7) := ⟨1 - v.1, by omega⟩
  let nbrA : List (Fin (5 * k - 7)) :=
    (List.finRange (k - 1)).map fun j => ⟨2 + j.1, by have hj := j.2; omega⟩
  let nbrL : List (Fin (5 * k - 7)) :=
    (List.finRange (k - 2)).map fun j =>
      ⟨leafBase + j.1, by have hj := j.2; dsimp [leafBase]; split_ifs <;> omega⟩
  let L_nbrs : List (Fin (5 * k - 7)) := other :: (nbrA ++ nbrL)
  have hmem_A : ∀ w : Fin (5 * k - 7), w ∈ nbrA ↔ 2 ≤ w.1 ∧ w.1 < k + 1 := by
    intro w
    simp only [nbrA, List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
    constructor
    · rintro ⟨j, hj⟩; have hj2 := j.2; exact ⟨by omega, by omega⟩
    · rintro ⟨hw1, hw2⟩; exact ⟨⟨w.1 - 2, by omega⟩, by dsimp; omega⟩
  have hmem_L : ∀ w : Fin (5 * k - 7),
      w ∈ nbrL ↔ leafBase ≤ w.1 ∧ w.1 < leafBase + (k - 2) := by
    intro w
    simp only [nbrL, List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
    constructor
    · rintro ⟨j, hj⟩; have hj2 := j.2; exact ⟨by omega, by omega⟩
    · rintro ⟨hw1, hw2⟩; exact ⟨⟨w.1 - leafBase, by omega⟩, by dsimp; omega⟩
  have hnd1 : ((List.finRange (5 * k - 7)).filter fun w => decide ((Fk k).Adj v w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hndA : nbrA.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hndL : nbrL.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hndAL : (nbrA ++ nbrL).Nodup := by
    refine hndA.append hndL fun w hw1 hw2 => ?_
    rw [hmem_A] at hw1; rw [hmem_L] at hw2
    dsimp [leafBase] at hw2; split_ifs at hw2 <;> omega
  have hnot_other : other ∉ nbrA ++ nbrL := by
    intro h
    rcases List.mem_append.mp h with h | h
    · rw [hmem_A] at h; dsimp [other] at h; omega
    · rw [hmem_L] at h; dsimp [other, leafBase] at h; split_ifs at h <;> omega
  have hnd2 : L_nbrs.Nodup := List.nodup_cons.mpr ⟨hnot_other, hndAL⟩
  have hiff : ∀ w : Fin (5 * k - 7),
      w ∈ (List.finRange (5 * k - 7)).filter (fun w => decide ((Fk k).Adj v w)) ↔ w ∈ L_nbrs := by
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, fk_adj_iff,
      L_nbrs, List.mem_cons, List.mem_append, hmem_A, hmem_L]
    have hw_lt : w.1 < 5 * k - 7 := w.2
    constructor
    · intro hadj
      rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
      · rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd] at hadj
        split_ifs at hadj with h1 h2 h3 h4
        · left; exact Fin.ext (by dsimp [other]; omega)
        · simp only [decide_eq_true_eq] at hadj
          right; left; exact ⟨by omega, h2⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj; omega
        · simp only [beq_iff_eq] at hadj
          right; right; dsimp [leafBase]; rw [if_pos hadj]; exact ⟨by omega, by omega⟩
        · simp only [beq_iff_eq] at hadj
          right; right; dsimp [leafBase]; rw [if_neg (by omega)]; exact ⟨by omega, by omega⟩
      · rw [Fin.ext heq, fkAdjBool_self] at hadj
        exact absurd hadj Bool.false_ne_true
      · rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hgt, fkAdjOrd, if_pos (by omega)] at hadj
        left; exact Fin.ext (by dsimp [other]; omega)
    · rintro (rfl | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩)
      · rcases (show v.1 = 0 ∨ v.1 = 1 by omega) with hv0 | hv1
        · have hlt : v.1 < other.1 := by dsimp [other]; omega
          rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_pos (by dsimp [other]; omega)]
        · have hlt : other.1 < v.1 := by dsimp [other]; omega
          rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_pos hv]
      · have hlt : v.1 < w.1 := by omega
        rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega), if_pos hw2]
        exact decide_eq_true hv
      · dsimp [leafBase] at hw1 hw2
        rcases (show v.1 = 0 ∨ v.1 = 1 by omega) with hv0 | hv1
        · rw [if_pos hv0] at hw1 hw2
          have hlt : v.1 < w.1 := by omega
          rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
          exact beq_iff_eq.mpr hv0
        · rw [if_neg (by omega)] at hw1 hw2
          have hlt : v.1 < w.1 := by omega
          rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
          exact beq_iff_eq.mpr hv1
  rw [list_length_eq_of_nodup_iff hnd1 hnd2 hiff]
  simp [L_nbrs, nbrA, nbrL]
  omega

private lemma fk_degree_A {k : ℕ} (hk : 3 ≤ k) {v : Fin (5 * k - 7)}
    (hv1 : 2 ≤ v.1) (hv2 : v.1 < k + 1) :
    finDeg (Fk k) v = 2 * k - 2 := by
  unfold finDeg
  let w0 : Fin (5 * k - 7) := ⟨0, by omega⟩
  let w1 : Fin (5 * k - 7) := ⟨1, by omega⟩
  let nbrX : List (Fin (5 * k - 7)) :=
    (List.finRange (2 * k - 4)).map fun j => ⟨k + 1 + j.1, by have hj := j.2; omega⟩
  let L_nbrs : List (Fin (5 * k - 7)) := w0 :: w1 :: nbrX
  have hmem_X : ∀ w : Fin (5 * k - 7), w ∈ nbrX ↔ k + 1 ≤ w.1 ∧ w.1 < 3 * k - 3 := by
    intro w
    simp only [nbrX, List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
    constructor
    · rintro ⟨j, hj⟩; have hj2 := j.2; exact ⟨by omega, by omega⟩
    · rintro ⟨hw1, hw2⟩; exact ⟨⟨w.1 - (k + 1), by omega⟩, by dsimp; omega⟩
  have hnd1 : ((List.finRange (5 * k - 7)).filter fun w => decide ((Fk k).Adj v w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hndX : nbrX.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hnd2 : L_nbrs.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hndX⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h01 | hx
      · have := congrArg Fin.val h01; dsimp [w0, w1] at this; omega
      · rw [hmem_X] at hx; dsimp [w0] at hx; omega
    · intro hx; rw [hmem_X] at hx; dsimp [w1] at hx; omega
  have hiff : ∀ w : Fin (5 * k - 7),
      w ∈ (List.finRange (5 * k - 7)).filter (fun w => decide ((Fk k).Adj v w)) ↔ w ∈ L_nbrs := by
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, fk_adj_iff,
      L_nbrs, List.mem_cons, hmem_X]
    constructor
    · intro hadj
      rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
      · rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd] at hadj
        split_ifs at hadj with h1 h2 h3 h4
        · omega
        · simp only [decide_eq_true_eq] at hadj; omega
        · right; right; exact ⟨by omega, h3⟩
        · simp only [beq_iff_eq] at hadj; omega
        · simp only [beq_iff_eq] at hadj; omega
      · rw [Fin.ext heq, fkAdjBool_self] at hadj
        exact absurd hadj Bool.false_ne_true
      · rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hgt, fkAdjOrd, if_neg (by omega), if_pos hv2] at hadj
        simp only [decide_eq_true_eq] at hadj
        rcases (show w.1 = 0 ∨ w.1 = 1 by omega) with hw0 | hw1
        · left; exact Fin.ext hw0
        · right; left; exact Fin.ext hw1
    · rintro (rfl | rfl | ⟨hw1, hw2⟩)
      · have hlt : w0.1 < v.1 := by dsimp [w0]; omega
        rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega), if_pos hv2]
        exact decide_eq_true (by dsimp [w0]; omega)
      · have hlt : w1.1 < v.1 := by dsimp [w1]; omega
        rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega), if_pos hv2]
        exact decide_eq_true (by dsimp [w1]; omega)
      · have hlt : v.1 < w.1 := by omega
        rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega), if_neg (by omega), if_pos hw2]
        simp [hv1, hv2]
  rw [list_length_eq_of_nodup_iff hnd1 hnd2 hiff]
  simp [L_nbrs, nbrX]
  omega

private lemma fk_degree_X {k : ℕ} (hk : 3 ≤ k) {v : Fin (5 * k - 7)}
    (hv1 : k + 1 ≤ v.1) (hv2 : v.1 < 3 * k - 3) :
    finDeg (Fk k) v = k - 1 := by
  unfold finDeg
  let L_nbrs : List (Fin (5 * k - 7)) :=
    (List.finRange (k - 1)).map fun j => ⟨2 + j.1, by have hj := j.2; omega⟩
  have hnd1 : ((List.finRange (5 * k - 7)).filter fun w => decide ((Fk k).Adj v w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hnd2 : L_nbrs.Nodup := (List.nodup_finRange _).map fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hiff : ∀ w : Fin (5 * k - 7),
      w ∈ (List.finRange (5 * k - 7)).filter (fun w => decide ((Fk k).Adj v w)) ↔ w ∈ L_nbrs := by
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, fk_adj_iff,
      L_nbrs, List.mem_map, Fin.ext_iff]
    constructor
    · intro hadj
      rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
      · rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd] at hadj
        split_ifs at hadj with h1 h2 h3 h4
        · omega
        · omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj; omega
        · simp only [beq_iff_eq] at hadj; omega
        · simp only [beq_iff_eq] at hadj; omega
      · rw [Fin.ext heq, fkAdjBool_self] at hadj
        exact absurd hadj Bool.false_ne_true
      · rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hgt, fkAdjOrd, if_neg (by omega),
          if_neg (by omega), if_pos hv2] at hadj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact ⟨⟨w.1 - 2, by omega⟩, by dsimp; omega⟩
    · rintro ⟨j, hj⟩
      have hj2 := j.2
      have hw : w.1 = 2 + j.1 := hj.symm
      have hlt : w.1 < v.1 := by omega
      rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega),
        if_neg (by omega), if_pos hv2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
  rw [list_length_eq_of_nodup_iff hnd1 hnd2 hiff]
  simp [L_nbrs]

private lemma fk_degree_L {k : ℕ} (hk : 3 ≤ k) {v : Fin (5 * k - 7)} (hv : 3 * k - 3 ≤ v.1) :
    finDeg (Fk k) v = 1 := by
  unfold finDeg
  let w0 : Fin (5 * k - 7) := ⟨if v.1 < 4 * k - 5 then 0 else 1, by
    by_cases h4 : v.1 < 4 * k - 5
    · rw [if_pos h4]; omega
    · rw [if_neg h4]; omega⟩
  have hnd1 : ((List.finRange (5 * k - 7)).filter fun w => decide ((Fk k).Adj v w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hnd2 : ([w0] : List (Fin (5 * k - 7))).Nodup := List.nodup_singleton w0
  have hiff : ∀ w : Fin (5 * k - 7),
      w ∈ (List.finRange (5 * k - 7)).filter (fun w => decide ((Fk k).Adj v w)) ↔ w ∈ [w0] := by
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, fk_adj_iff,
      List.mem_singleton]
    constructor
    · intro hadj
      rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
      · exfalso
        rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd] at hadj
        split_ifs at hadj with h1 h2 h3 h4 <;>
          simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hadj <;> omega
      · rw [Fin.ext heq, fkAdjBool_self] at hadj
        exact absurd hadj Bool.false_ne_true
      · rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hgt, fkAdjOrd,
          if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hadj
        by_cases h4 : v.1 < 4 * k - 5
        · rw [if_pos h4] at hadj
          simp only [beq_iff_eq] at hadj
          exact Fin.ext (by dsimp [w0]; rw [if_pos h4]; exact hadj)
        · rw [if_neg h4] at hadj
          simp only [beq_iff_eq] at hadj
          exact Fin.ext (by dsimp [w0]; rw [if_neg h4]; exact hadj)
    · rintro rfl
      by_cases h4 : v.1 < 4 * k - 5
      · have hlt : w0.1 < v.1 := by dsimp [w0]; rw [if_pos h4]; omega
        rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos h4]
        dsimp [w0]; rw [if_pos h4]; rfl
      · have hlt : w0.1 < v.1 := by dsimp [w0]; rw [if_neg h4]; omega
        rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hlt, fkAdjOrd, if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg h4]
        dsimp [w0]; rw [if_neg h4]; rfl
  rw [list_length_eq_of_nodup_iff hnd1 hnd2 hiff]
  rfl

/-- Maximum degree of `F_k` is at most `2k - 2` for every `k ≥ 3`. -/
theorem fk_maxDeg {k : ℕ} (hk : 3 ≤ k) : MaxDegreeLe (Fk k) (2 * k - 2) := by
  intro v
  by_cases h1 : v.1 < 2
  · rw [fk_degree_W hk h1]
  · by_cases h2 : v.1 < k + 1
    · rw [fk_degree_A hk (by omega) h2]
    · by_cases h3 : v.1 < 3 * k - 3
      · rw [fk_degree_X hk (by omega) h3]; omega
      · rw [fk_degree_L hk (by omega)]; omega

/-- Maximum degree `2k - 2` is attained in `F_k` (e.g. at vertex `0`). -/
theorem fk_deg_attained {k : ℕ} (hk : 3 ≤ k) :
    ∃ v : Fin (5 * k - 7), finDeg (Fk k) v = 2 * k - 2 :=
  ⟨⟨0, by omega⟩, fk_degree_W hk (by dsimp; omega)⟩

private lemma fk_adj_WA_or_WW {k : ℕ} {a b : Fin (5 * k - 7)}
    (ha : a.1 < 2) (hb : b.1 < k + 1) (hab : a ≠ b) :
    (Fk k).Adj a b := by
  rw [fk_adj_iff]
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [fkAdjBool_eq_of_lt hlt, fkAdjOrd]
    by_cases hb2 : b.1 < 2
    · rw [if_pos hb2]
    · rw [if_neg hb2, if_pos hb]
      exact decide_eq_true ha
  · rw [fkAdjBool_symm, fkAdjBool_eq_of_lt hgt, fkAdjOrd, if_pos ha]

private lemma fk_adj_AX {k : ℕ} {a b : Fin (5 * k - 7)}
    (ha1 : 2 ≤ a.1) (ha2 : a.1 < k + 1) (hb1 : k + 1 ≤ b.1) (hb2 : b.1 < 3 * k - 3) :
    (Fk k).Adj a b := by
  rw [fk_adj_iff, fkAdjBool_eq_of_lt (by omega), fkAdjOrd,
    if_neg (by omega), if_neg (by omega), if_pos hb2]
  simp [ha1, ha2]

private lemma fk_edge_classify {k : ℕ} {a b : Fin (5 * k - 7)}
    (hab : a.1 < b.1) (hadj : (Fk k).Adj a b) :
    a.1 < 2 ∨ (2 ≤ a.1 ∧ a.1 < k + 1 ∧ k + 1 ≤ b.1 ∧ b.1 < 3 * k - 3) := by
  rw [fk_adj_iff, fkAdjBool_eq_of_lt hab, fkAdjOrd] at hadj
  split_ifs at hadj with h1 h2 h3 h4
  · left; omega
  · simp only [decide_eq_true_eq] at hadj; left; exact hadj
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
    right; exact ⟨hadj.1, hadj.2, by omega, h3⟩
  · simp only [beq_iff_eq] at hadj; left; omega
  · simp only [beq_iff_eq] at hadj; left; omega

/-- Every pair of edges in `F_k` is strongly adjacent, and `fkEdges k` has cardinality
    `2k² - 2k - 1`. -/
theorem fk_strongClique {k : ℕ} (hk : 3 ≤ k) :
    IsStrongClique (Fk k) (fkEdges k) (2 * k ^ 2 - 2 * k - 1) := by
  refine ⟨by rw [fk_card_edges hk], ?_, ?_⟩
  · intro e he
    rcases (mem_fkEdges_val_iff k e).mp he with ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨a, b, rfl, ((mem_fkPairsList_iff k (a, b)).mp hp).2⟩
  · intro e₁ he₁ e₂ he₂
    rcases (mem_fkEdges_val_iff k e₁).mp he₁ with ⟨⟨a₁, b₁⟩, hp₁, rfl⟩
    rcases (mem_fkEdges_val_iff k e₂).mp he₂ with ⟨⟨a₂, b₂⟩, hp₂, rfl⟩
    have ⟨h1_lt, h1_adj⟩ := (mem_fkPairsList_iff k (a₁, b₁)).mp hp₁
    have ⟨h2_lt, h2_adj⟩ := (mem_fkPairsList_iff k (a₂, b₂)).mp hp₂
    dsimp only at h1_lt h1_adj h2_lt h2_adj
    rcases fk_edge_classify h1_lt h1_adj with hw1 | ⟨ha1_lo, ha1_hi, _, _⟩
    · rcases fk_edge_classify h2_lt h2_adj with hw2 | ⟨ha2_lo, ha2_hi, _, _⟩
      · refine ⟨a₁, a₂, by simp, by simp, ?_⟩
        by_cases heq : a₁ = a₂
        · exact Or.inl heq
        · exact Or.inr (fk_adj_WA_or_WW hw1 (by omega) heq)
      · refine ⟨a₁, a₂, by simp, by simp, Or.inr ?_⟩
        exact fk_adj_WA_or_WW hw1 ha2_hi (Fin.ne_of_val_ne (by omega))
    · rcases fk_edge_classify h2_lt h2_adj with hw2 | ⟨_, _, hb2_lo, hb2_hi⟩
      · refine ⟨a₁, a₂, by simp, by simp, Or.inr ?_⟩
        exact (fk_adj_WA_or_WW hw2 ha1_hi (Fin.ne_of_val_ne (by omega))).symm
      · refine ⟨a₁, b₂, by simp, by simp, Or.inr ?_⟩
        exact fk_adj_AX ha1_lo ha1_hi hb2_lo hb2_hi

private lemma fk_leaf_unique_nbr {k : ℕ} (hk : 3 ≤ k) {v a b : Fin (5 * k - 7)}
    (hv : 3 * k - 3 ≤ v.1) (ha : (Fk k).Adj v a) (hb : (Fk k).Adj v b) : a = b := by
  have hget : ∀ w : Fin (5 * k - 7), (Fk k).Adj v w →
      w.1 = if v.1 < 4 * k - 5 then 0 else 1 := by
    intro w hw
    rcases lt_trichotomy v.1 w.1 with hlt | heq | hgt
    · rw [fk_adj_iff, fkAdjBool_eq_of_lt hlt, fkAdjOrd] at hw
      split_ifs at hw with h1 h2 h3 h4 <;> simp at hw <;> omega
    · exact absurd ((Fk k).ne_of_adj hw) (fun h => h (Fin.ext heq))
    · rw [fk_adj_iff, fkAdjBool_symm, fkAdjBool_eq_of_lt hgt, fkAdjOrd] at hw
      split_ifs at hw with h1 h2 h3 h4 <;> simp at hw
      · omega
      · omega
      · omega
      · rw [if_pos h4]; exact hw
      · rw [if_neg h4]; exact hw
  exact Fin.ext ((hget a ha).trans (hget b hb).symm)

private lemma fk_wx_adj_imp_W {k : ℕ} {u v : Fin (5 * k - 7)}
    (hu : u.1 < 3 * k - 3) (hv : v.1 < 3 * k - 3)
    (huA : ¬ (2 ≤ u.1 ∧ u.1 < k + 1)) (hvA : ¬ (2 ≤ v.1 ∧ v.1 < k + 1))
    (hadj : (Fk k).Adj u v) : u.1 < 2 ∧ v.1 < 2 := by
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · rw [fk_adj_iff, fkAdjBool_eq_of_lt hlt, fkAdjOrd] at hadj
    by_cases h1 : v.1 < 2
    · exact ⟨by omega, h1⟩
    · by_cases h2 : v.1 < k + 1
      · exact absurd ⟨by omega, h2⟩ hvA
      · rw [if_neg h1, if_neg h2, if_pos hv] at hadj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact absurd hadj huA
  · exact absurd ((Fk k).ne_of_adj hadj) (fun h => h (Fin.ext heq))
  · rw [fk_adj_iff, fkAdjBool_symm, fkAdjBool_eq_of_lt hgt, fkAdjOrd] at hadj
    by_cases h1 : u.1 < 2
    · exact ⟨h1, by omega⟩
    · by_cases h2 : u.1 < k + 1
      · exact absurd ⟨by omega, h2⟩ huA
      · rw [if_neg h1, if_neg h2, if_pos hu] at hadj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact absurd hadj hvA

/-- `F_k` contains no simple cycle of length `L ≥ 2k` (in particular, `F_k` is `C_{2k}`-free). -/
theorem fk_cge_free {k L : ℕ} (hk : 3 ≤ k) (hL : 2 * k ≤ L) : CycleFree (Fk k) L := by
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
  have hprev_adj : ∀ i : Fin L, (Fk k).Adj (f i) (f (prev i)) := by
    intro i
    have h := hf_adj (prev i)
    have hmod : ((prev i).1 + 1) % L = i.1 := by
      dsimp only [prev]
      rw [Nat.mod_add_mod, show i.1 + (L - 1) + 1 = i.1 + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hidx : (⟨((prev i).1 + 1) % L, Nat.mod_lt _ (Fin.pos (prev i))⟩ : Fin L) = i := Fin.ext hmod
    rw [hidx] at h
    exact h.symm
  have hlt3k : ∀ i : Fin L, (f i).1 < 3 * k - 3 := by
    intro i
    by_contra hge
    have heq := fk_leaf_unique_nbr hk (by omega) (hprev_adj i) (hf_adj i)
    exact hprev_ne_next i (hf_inj heq)
  let inA (v : Fin (5 * k - 7)) : Bool := decide (2 ≤ v.1 && v.1 < k + 1)
  have hinA_iff : ∀ v : Fin (5 * k - 7), inA v = true ↔ 2 ≤ v.1 ∧ v.1 < k + 1 := by
    intro v; simp [inA]
  let L_A := (List.finRange L).filter fun i => inA (f i)
  let L_WX1 := (List.finRange L).filter fun i => !inA (f i) && inA (f (next i))
  let L_WX2 := (List.finRange L).filter fun i => !inA (f i) && !inA (f (next i))
  have hcover : ∀ i ∈ List.finRange L, i ∈ L_A ++ L_WX1 ++ L_WX2 := by
    intro i _
    simp only [List.mem_append, L_A, L_WX1, L_WX2, List.mem_filter, List.mem_finRange,
      true_and, Bool.and_eq_true, Bool.not_eq_true']
    cases inA (f i) <;> cases inA (f (next i)) <;> simp
  have hL_le_sum := list_length_le_of_nodup_subset (List.nodup_finRange L) hcover
  simp only [List.length_finRange, List.length_append] at hL_le_sum
  have hA_le : L_A.length ≤ k - 1 := by
    let valsA := L_A.map fun i => (f i).1
    let targetA := (List.finRange (k - 1)).map fun j => 2 + j.1
    have hndA : valsA.Nodup := ((List.nodup_finRange L).filter _).map fun a b h =>
      hf_inj (Fin.ext h)
    have hsubA : ∀ x ∈ valsA, x ∈ targetA := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hiA := (hinA_iff (f i)).mp (List.mem_filter.mp hi).2
      exact List.mem_map.mpr ⟨⟨(f i).1 - 2, by omega⟩, List.mem_finRange _, by dsimp; omega⟩
    have hle := list_length_le_of_nodup_subset hndA hsubA
    simpa [valsA, targetA] using hle
  have hnext_inj : Function.Injective next := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [next] at hval
    have ha := a.2; have hb := b.2
    rcases lt_or_ge (a.1 + 1) L with haL | haL <;>
    rcases lt_or_ge (b.1 + 1) L with hbL | hbL
    · rw [Nat.mod_eq_of_lt haL, Nat.mod_eq_of_lt hbL] at hval; exact Fin.ext (by omega)
    · have hb0 : (b.1 + 1) % L = 0 := by rw [show b.1 + 1 = L by omega, Nat.mod_self]
      rw [Nat.mod_eq_of_lt haL, hb0] at hval; omega
    · have ha0 : (a.1 + 1) % L = 0 := by rw [show a.1 + 1 = L by omega, Nat.mod_self]
      rw [ha0, Nat.mod_eq_of_lt hbL] at hval; omega
    · exact Fin.ext (by omega)
  have hWX1_le : L_WX1.length ≤ L_A.length := by
    let nxtList := L_WX1.map next
    have hnd1 : nxtList.Nodup := ((List.nodup_finRange L).filter _).map hnext_inj
    have hsub1 : ∀ j ∈ nxtList, j ∈ L_A := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
      have hi_f := (List.mem_filter.mp hi).2
      simp only [Bool.and_eq_true] at hi_f
      exact List.mem_filter.mpr ⟨List.mem_finRange _, hi_f.2⟩
    have hle := list_length_le_of_nodup_subset hnd1 hsub1
    simpa [nxtList] using hle
  have hnext_ne : ∀ i : Fin L, next i ≠ i := by
    intro i heq
    have hval := congrArg Fin.val heq
    dsimp only [next] at hval
    have hi := i.2
    by_cases hlt : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have h0 : (i.1 + 1) % L = 0 := by rw [show i.1 + 1 = L by omega, Nat.mod_self]
      rw [h0] at hval; omega
  have hnext_next_ne : ∀ i : Fin L, next (next i) ≠ i := by
    intro i heq
    have hval := congrArg Fin.val heq
    dsimp only [next] at hval
    rw [Nat.mod_add_mod] at hval
    have hi := i.2
    by_cases hlt : i.1 + 2 < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : (i.1 + 2) % L = i.1 + 2 - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hval; omega
  have hWX2_uniq : ∀ i ∈ L_WX2, ∀ j ∈ L_WX2, i = j := by
    intro i hi j hj
    by_contra hne
    have hW_mem : ∀ t ∈ L_WX2, (f t).1 < 2 ∧ (f (next t)).1 < 2 := by
      intro t ht
      have ht_f := (List.mem_filter.mp ht).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht_f
      have ht1 : ¬ (2 ≤ (f t).1 ∧ (f t).1 < k + 1) := by
        intro h; rw [(hinA_iff _).mpr h] at ht_f; cases ht_f.1
      have ht2 : ¬ (2 ≤ (f (next t)).1 ∧ (f (next t)).1 < k + 1) := by
        intro h; rw [(hinA_iff _).mpr h] at ht_f; cases ht_f.2
      exact fk_wx_adj_imp_W (hlt3k t) (hlt3k (next t)) ht1 ht2 (hf_adj t)
    obtain ⟨hi0, hi1⟩ := hW_mem i hi
    obtain ⟨hj0, hj1⟩ := hW_mem j hj
    have hfi_ne_j : (f i).1 ≠ (f j).1 := fun h => hne (hf_inj (Fin.ext h))
    have hfi_ne_ni : (f i).1 ≠ (f (next i)).1 := fun h => hnext_ne i (hf_inj (Fin.ext h)).symm
    have hfj_ne_nj : (f j).1 ≠ (f (next j)).1 := fun h => hnext_ne j (hf_inj (Fin.ext h)).symm
    have hfj_eq : j = next i := hf_inj (Fin.ext (by omega))
    have hnj_eq : next j = i := hf_inj (Fin.ext (by omega))
    rw [hfj_eq] at hnj_eq
    exact hnext_next_ne i hnj_eq
  have hWX2_le : L_WX2.length ≤ 1 := by
    have hnd2 : L_WX2.Nodup := (List.nodup_finRange L).filter _
    cases hL2 : L_WX2 with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b rest =>
        rw [hL2] at hnd2
        have ha : a ∈ L_WX2 := by rw [hL2]; simp
        have hb : b ∈ L_WX2 := by rw [hL2]; simp
        have heq : a = b := hWX2_uniq a ha b hb
        subst heq
        simp at hnd2
  omega

/-- `F_k` is `C_{2k}`-free for every `k ≥ 3`. -/
theorem fk_c2k_free {k : ℕ} (hk : 3 ≤ k) : CycleFree (Fk k) (2 * k) :=
  fk_cge_free hk le_rfl

/-- `F_k` exceeds Conjecture 7 / Conjecture 5's bound `(2k - 1)(Δ - k + 1)` at `Δ = 2k - 2` by `k - 2`,
    and exceeds `G_k`'s `2k² - 3k + 2` by `k - 3`. -/
theorem fk_refutes_conj7 {k : ℕ} (hk : 3 ≤ k) :
    (fkEdges k).card = 2 * k ^ 2 - 2 * k - 1 ∧
    (2 * k - 1) * ((2 * k - 2) - k + 1) = 2 * k ^ 2 - 3 * k + 1 ∧
    (2 * k - 1) * ((2 * k - 2) - k + 1) + (k - 2) = (fkEdges k).card ∧
    (2 * k ^ 2 - 3 * k + 2) + (k - 3) = (fkEdges k).card ∧
    (2 * k - 1) * ((2 * k - 2) - k + 1) < (fkEdges k).card := by
  have hc := fk_card_edges hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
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
  have hpoly_f : 2 * (m + 3) ^ 2 - 2 * (m + 3) - 1 = 2 * (m * m) + 10 * m + 11 := by
    rw [Nat.pow_two, show (m + 3) * (m + 3) = m * m + 6 * m + 9 by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega]
    omega
  have hpoly_g : 2 * (m + 3) ^ 2 - 3 * (m + 3) + 2 = 2 * (m * m) + 9 * m + 11 := by
    rw [Nat.pow_two, show (m + 3) * (m + 3) = m * m + 6 * m + 9 by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega]
    omega
  refine ⟨hc, hid, ?_, ?_, ?_⟩ <;> omega

/-- Bundled general gap theorem for `F_k` at `Δ = 2k - 2` for every `k ≥ 3`
    (zero `sorry`, zero `native_decide`, zero `Classical.choice`). -/
theorem fk_conj7_gap_all_k_ge_3 {k : ℕ} (hk : 3 ≤ k) :
    ∃ (G : SimpleGraph (Fin (5 * k - 7))) (_ : DecidableRel G.Adj)
      (C : Finset (Sym2 (Fin (5 * k - 7)))),
      MaxDegreeLe G (2 * k - 2) ∧
      (∃ v, finDeg G v = 2 * k - 2) ∧
      (∀ L, 2 * k ≤ L → CycleFree G L) ∧
      CycleFree G (2 * k) ∧
      IsStrongClique G C (2 * k ^ 2 - 2 * k - 1) ∧
      C.card = 2 * k ^ 2 - 2 * k - 1 ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) + (k - 2) = C.card ∧
      (2 * k ^ 2 - 3 * k + 2) + (k - 3) = C.card ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) < C.card := by
  refine ⟨Fk k, inferInstance, fkEdges k, fk_maxDeg hk, fk_deg_attained hk,
    fun L hL => fk_cge_free hk hL, fk_c2k_free hk, fk_strongClique hk, ?_⟩
  rcases fk_refutes_conj7 hk with ⟨h1, _, h3, h4, h5⟩
  exact ⟨h1, h3, h4, h5⟩

#print axioms fk_card_edges
#print axioms fk3_card_edges
#print axioms fk3_maxDeg
#print axioms fk3_deg_attained
#print axioms fk3_strongClique
#print axioms fk3_c6_free
#print axioms fk3_refutes_conj7
#print axioms fk4_card_edges
#print axioms fk4_maxDeg
#print axioms fk4_deg_attained
#print axioms fk4_strongClique
#print axioms fk4_c8_free
#print axioms fk4_refutes_conj7
#print axioms fk5_card_edges
#print axioms fk5_maxDeg
#print axioms fk5_deg_attained
#print axioms fk5_strongClique
#print axioms fk5_refutes_conj7
#print axioms fk_maxDeg
#print axioms fk_deg_attained
#print axioms fk_strongClique
#print axioms fk_cge_free
#print axioms fk_c2k_free
#print axioms fk_refutes_conj7
#print axioms fk_conj7_gap_all_k_ge_3

end STRC6
