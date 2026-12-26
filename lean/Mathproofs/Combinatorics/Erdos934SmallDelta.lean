/-
Erdős #934, elementary small-Δ bound (round 16).

For a finite simple graph `G` with maximum degree `≤ Δ`, a set `E` of edges whose members are
pairwise at line-graph distance `≤ t` (the `t`-strong-clique condition; for edges `e ≠ f` the
line-graph distance is `1 + min_{x∈e, y∈f} d_G(x,y)`) satisfies
  `|E| ≤ 1 + 2 * Σ_{k<t} (Δ-1)^(k+1)`.
Consequently at `t = 4` no such `E` has `|E| > Δ^4` when `Δ ≤ 4` (ratio `> 1` impossible).
We only need the condition relative to one fixed edge `e = s(a,b) ∈ E`.

Round 17 adds the single-root bound (Theorem R6.1 / R6.2 of the dossier,
`notes/SMALLDELTA_16.md` addendum): for a root `v` of maximum `H`-degree `j` and any weight
certificate `(y, α, γ)`,
  `|E| ≤ j + Δ Σ_{r=1}^{t-1} (Δ-1)^r + α j (Δ-1)^(t-1)`   (`e934_root_bound`),
and at `t = 4`, `Δ ≤ 5`: `|E| ≤ 585` with the R6.1 weights (`e934_t4_le_585`) and `|E| ≤ 572`
with the LP certificates of R6.2 (`e934_t4_le_572`), so `|E| < Δ^4` for `2 ≤ Δ ≤ 5`.
-/
import Mathlib

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `e934Ball s k`: vertices reachable from `s` by a walk of length `≤ k` (recursive form). -/
def e934Ball (s : Finset V) : ℕ → Finset V
  | 0 => s
  | k + 1 => e934Ball s k ∪ (e934Ball s k).biUnion (fun u => G.neighborFinset u)

variable {G}

lemma e934Ball_succ_sub (s : Finset V) (k : ℕ) : G.e934Ball s k ⊆ G.e934Ball s (k + 1) := by
  intro x hx; simp only [e934Ball]; exact mem_union_left _ hx

lemma e934Ball_mono (s : Finset V) {k m : ℕ} (h : k ≤ m) : G.e934Ball s k ⊆ G.e934Ball s m := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (e934Ball_succ_sub s _)

lemma mem_e934Ball_succ (s : Finset V) (k : ℕ) (w : V) :
    w ∈ G.e934Ball s (k + 1) ↔ w ∈ G.e934Ball s k ∨ ∃ u ∈ G.e934Ball s k, G.Adj u w := by
  simp [e934Ball, mem_union, mem_biUnion, SimpleGraph.mem_neighborFinset]

lemma mem_e934Ball_of_walk (s : Finset V) :
    ∀ {x z : V} (p : G.Walk x z) (k : ℕ), x ∈ G.e934Ball s k → z ∈ G.e934Ball s (k + p.length)
  | _, _, .nil, k, hx => by simpa using hx
  | _, _, .cons h p, k, hx => by
      have hy : _ ∈ G.e934Ball s (k + 1) := (mem_e934Ball_succ s k _).2 (Or.inr ⟨_, hx, h⟩)
      have := mem_e934Ball_of_walk s p (k + 1) hy
      simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using this

/-- Every vertex of e934Layer `k` (in `e934Ball k` but not `e934Ball (k-1)`, with `e934Ball (0-1) = e934Ball 0`) has a
neighbour in `e934Ball (k-1)`, provided the base set is `{a,b}` with `a ~ b`. -/
lemma e934_exists_nbr_prev {a b : V} (hab : G.Adj a b) (k : ℕ) (v : V)
    (hv : v ∈ G.e934Ball {a, b} k) (hv' : 0 < k → v ∉ G.e934Ball {a, b} (k - 1)) :
    ∃ u ∈ G.e934Ball {a, b} (k - 1), G.Adj v u := by
  cases k with
  | zero =>
    simp only [e934Ball, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, by simp [e934Ball], hab⟩
    · exact ⟨a, by simp [e934Ball], hab.symm⟩
  | succ k =>
    have hv'' := hv' (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hv'' ⊢
    rcases (mem_e934Ball_succ _ k v).1 hv with h | ⟨u, hu, huv⟩
    · exact absurd h hv''
    · exact ⟨u, hu, huv.symm⟩

lemma e934_card_out_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (B : Finset V) (v u : V)
    (hu : u ∈ B) (hvu : G.Adj v u) : (G.neighborFinset v \ B).card ≤ Δ - 1 := by
  have hsub : G.neighborFinset v \ B ⊆ (G.neighborFinset v).erase u := by
    intro w hw
    rw [mem_sdiff] at hw
    exact mem_erase.2 ⟨fun h => hw.2 (h ▸ hu), hw.1⟩
  calc (G.neighborFinset v \ B).card ≤ ((G.neighborFinset v).erase u).card := card_le_card hsub
    _ = G.degree v - 1 := by
        rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hvu),
          SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ Δ - 1 := Nat.sub_le_sub_right (hΔ v) 1

/-- e934Layer `k`: `e934Ball k \ e934Ball (k-1)` for `k ≥ 1`, and `e934Ball 0` for `k = 0`. -/
def e934Layer (s : Finset V) : ℕ → Finset V
  | 0 => G.e934Ball s 0
  | k + 1 => G.e934Ball s (k + 1) \ G.e934Ball s k

lemma mem_e934Layer {s : Finset V} {k : ℕ} {v : V} (h : v ∈ G.e934Layer s k) :
    v ∈ G.e934Ball s k ∧ (0 < k → v ∉ G.e934Ball s (k - 1)) := by
  cases k with
  | zero => exact ⟨h, fun h0 => absurd h0 (lt_irrefl 0)⟩
  | succ k =>
    simp only [e934Layer, mem_sdiff] at h
    exact ⟨h.1, fun _ => by simpa using h.2⟩

lemma e934Layer_succ_sub {s : Finset V} (k : ℕ) :
    G.e934Layer s (k + 1) ⊆ (G.e934Layer s k).biUnion (fun v => G.neighborFinset v \ G.e934Ball s (k - 1)) := by
  intro w hw
  simp only [e934Layer, mem_sdiff] at hw
  obtain ⟨hw1, hw2⟩ := hw
  rcases (mem_e934Ball_succ s k w).1 hw1 with h | ⟨u, hu, huw⟩
  · exact absurd h hw2
  · rw [mem_biUnion]
    have hwprev : w ∉ G.e934Ball s (k - 1) := fun h => hw2 (e934Ball_mono s (Nat.sub_le k 1) h)
    cases k with
    | zero =>
      exact ⟨u, hu, mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 huw, hwprev⟩⟩
    | succ k =>
      refine ⟨u, ?_, mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 huw, hwprev⟩⟩
      simp only [e934Layer, mem_sdiff]
      refine ⟨hu, fun hu' => hw2 ?_⟩
      exact (mem_e934Ball_succ s k w).2 (Or.inr ⟨u, hu', huw⟩)

theorem card_e934Layer_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {a b : V} (hab : G.Adj a b) :
    ∀ k, (G.e934Layer {a, b} k).card ≤ 2 * (Δ - 1) ^ k
  | 0 => by
      simp only [e934Layer, e934Ball, pow_zero, mul_one]
      exact (card_insert_le _ _).trans (by simp)
  | k + 1 => by
      calc (G.e934Layer {a, b} (k + 1)).card
          ≤ ((G.e934Layer {a, b} k).biUnion
              (fun v => G.neighborFinset v \ G.e934Ball {a, b} (k - 1))).card :=
            card_le_card (e934Layer_succ_sub k)
        _ ≤ ∑ v ∈ G.e934Layer {a, b} k, (G.neighborFinset v \ G.e934Ball {a, b} (k - 1)).card :=
            card_biUnion_le
        _ ≤ ∑ _v ∈ G.e934Layer {a, b} k, (Δ - 1) := by
            apply sum_le_sum
            intro v hv
            obtain ⟨hv1, hv2⟩ := mem_e934Layer hv
            obtain ⟨u, hu, hvu⟩ := e934_exists_nbr_prev hab k v hv1 hv2
            exact e934_card_out_le hΔ _ v u hu hvu
        _ = (G.e934Layer {a, b} k).card * (Δ - 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 * (Δ - 1) ^ k * (Δ - 1) := Nat.mul_le_mul_right _ (card_e934Layer_le hΔ hab k)
        _ = 2 * (Δ - 1) ^ (k + 1) := by ring

/-- Main counting theorem. `E` is a set of edges of `G` containing `e = s(a,b)`, every member of
which is at line-graph distance `≤ t` from `e` (some endpoint of `f` is joined to `a` or `b` by a
walk of length `≤ t - 1`). Then `|E| ≤ 1 + 2 Σ_{k<t} (Δ-1)^(k+1)`. -/
theorem e934_card_le_of_near {Δ t : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {a b : V} (hab : G.Adj a b)
    (E : Finset (Sym2 V)) (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (hnear : ∀ f ∈ E, f ≠ s(a, b) →
      ∃ x ∈ ({a, b} : Finset V), ∃ y ∈ f, ∃ p : G.Walk x y, p.length + 1 ≤ t) :
    E.card ≤ 1 + 2 * ∑ k ∈ range t, (Δ - 1) ^ (k + 1) := by
  classical
  -- the "out-edge" set at e934Layer k
  let Out : ℕ → Finset (Sym2 V) := fun k =>
    (G.e934Layer {a, b} k).biUnion (fun v =>
      (G.neighborFinset v \ G.e934Ball {a, b} (k - 1)).image (fun w => s(v, w)))
  have hcover : E ⊆ insert s(a, b) ((range t).biUnion Out) := by
    intro f hf
    by_cases hfe : f = s(a, b)
    · exact mem_insert.2 (Or.inl hfe)
    refine mem_insert.2 (Or.inr ?_)
    obtain ⟨x, hx, y, hy, p, hp⟩ := hnear f hf hfe
    have hyB : y ∈ G.e934Ball {a, b} (t - 1) := by
      have := mem_e934Ball_of_walk (G := G) {a, b} p 0 (by simpa [e934Ball] using hx)
      exact e934Ball_mono _ (show 0 + p.length ≤ t - 1 by omega) this
    -- write f = s(y, w)
    obtain ⟨w, rfl⟩ : ∃ w, f = s(y, w) := by
      induction f using Sym2.ind with
      | h p q =>
        rcases Sym2.mem_iff.1 hy with rfl | rfl
        · exact ⟨q, rfl⟩
        · exact ⟨p, Sym2.eq_swap⟩
    have hyw : G.Adj y w := (SimpleGraph.mem_edgeSet _).1 (hE _ hf)
    -- minimal layer containing an endpoint
    have hex : ∃ k, y ∈ G.e934Ball {a, b} k ∨ w ∈ G.e934Ball {a, b} k := ⟨t - 1, Or.inl hyB⟩
    have hkex : ∃ k, k < t ∧ (y ∈ G.e934Ball {a, b} k ∨ w ∈ G.e934Ball {a, b} k) ∧
        (0 < k → y ∉ G.e934Ball {a, b} (k - 1) ∧ w ∉ G.e934Ball {a, b} (k - 1)) := by
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
      · have hkt : Nat.find hex ≤ t - 1 := Nat.find_min' hex (Or.inl hyB)
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0; simp at hp
        · omega
      · intro hk0
        have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
    obtain ⟨k, ht, hk, hmin⟩ := hkex
    rw [mem_biUnion]
    refine ⟨k, mem_range.2 ht, ?_⟩
    -- choose the endpoint v in e934Ball k and the other endpoint u
    have key : ∀ v u : V, G.Adj v u → s(y, w) = s(v, u) → v ∈ G.e934Ball {a, b} k →
        (0 < k → v ∉ G.e934Ball {a, b} (k - 1) ∧ u ∉ G.e934Ball {a, b} (k - 1)) →
        s(y, w) ∈ Out k := by
      intro v u hvu heq hv hm
      rw [heq]
      simp only [Out, mem_biUnion, mem_image]
      refine ⟨v, ?_, u, ?_, rfl⟩
      · cases k with
        | zero => simpa [e934Layer] using hv
        | succ k' => simp only [e934Layer, mem_sdiff]; exact ⟨hv, by simpa using (hm (Nat.succ_pos _)).1⟩
      · refine mem_sdiff.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hvu, ?_⟩
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · -- e934Layer 0: u ∉ {a,b}, else f = s(a,b)
          intro hu
          have hk0 : k - 1 = 0 := by omega
          rw [hk0] at hu
          simp only [e934Ball, mem_insert, mem_singleton] at hu
          have hv0 : v ∈ ({a, b} : Finset V) := by
            have : G.e934Ball {a, b} k = G.e934Ball {a, b} 0 := by rw [h0]
            rw [this] at hv; simpa [e934Ball] using hv
          simp only [mem_insert, mem_singleton] at hv0
          apply hfe
          rw [heq]
          rcases hv0 with rfl | rfl <;> rcases hu with rfl | rfl
          · exact (G.irrefl hvu).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (G.irrefl hvu).elim
        · exact (hm h0).2
    rcases hk with hk | hk
    · exact key y w hyw rfl hk (fun h => hmin h)
    · exact key w y hyw.symm Sym2.eq_swap hk (fun h => ⟨(hmin h).2, (hmin h).1⟩)
  calc E.card ≤ (insert s(a, b) ((range t).biUnion Out)).card := card_le_card hcover
    _ ≤ 1 + ((range t).biUnion Out).card := by
        rw [add_comm]; exact card_insert_le _ _
    _ ≤ 1 + ∑ k ∈ range t, (Out k).card := Nat.add_le_add_left card_biUnion_le 1
    _ ≤ 1 + ∑ k ∈ range t, 2 * (Δ - 1) ^ (k + 1) := by
        apply Nat.add_le_add_left
        apply sum_le_sum
        intro k _
        calc (Out k).card
            ≤ ∑ v ∈ G.e934Layer {a, b} k,
                ((G.neighborFinset v \ G.e934Ball {a, b} (k - 1)).image (fun w => s(v, w))).card :=
              card_biUnion_le
          _ ≤ ∑ _v ∈ G.e934Layer {a, b} k, (Δ - 1) := by
              apply sum_le_sum
              intro v hv
              obtain ⟨hv1, hv2⟩ := mem_e934Layer hv
              obtain ⟨u, hu, hvu⟩ := e934_exists_nbr_prev hab k v hv1 hv2
              exact card_image_le.trans (e934_card_out_le hΔ _ v u hu hvu)
          _ = (G.e934Layer {a, b} k).card * (Δ - 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ 2 * (Δ - 1) ^ k * (Δ - 1) := Nat.mul_le_mul_right _ (card_e934Layer_le hΔ hab k)
          _ = 2 * (Δ - 1) ^ (k + 1) := by ring
    _ = 1 + 2 * ∑ k ∈ range t, (Δ - 1) ^ (k + 1) := by rw [mul_sum]

/-- Arithmetic: at `t = 4`, `1 + 2 Σ_{k<4} (Δ-1)^(k+1) < Δ^4` for `2 ≤ Δ ≤ 4`,
and `≤ Δ^4` for `Δ = 1`. -/
lemma e934_arith_t4 : ∀ Δ, 1 ≤ Δ → Δ ≤ 4 → 1 + 2 * ∑ k ∈ range 4, (Δ - 1) ^ (k + 1) ≤ Δ ^ 4 := by
  decide

lemma e934_arith_t4_strict : ∀ Δ, 2 ≤ Δ → Δ ≤ 4 → 1 + 2 * ∑ k ∈ range 4, (Δ - 1) ^ (k + 1) < Δ ^ 4 := by
  decide

/-- **Ratio > 1 is impossible at `t = 4` for `Δ ≤ 4`**: every edge set that is a clique in
`L(G)^4` (stated relative to any one of its edges) has at most `Δ^4` edges, strictly fewer when
`2 ≤ Δ ≤ 4`. -/
theorem e934_t4_small_delta {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ4 : Δ ≤ 4) {a b : V}
    (hab : G.Adj a b) (E : Finset (Sym2 V)) (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (hnear : ∀ f ∈ E, f ≠ s(a, b) →
      ∃ x ∈ ({a, b} : Finset V), ∃ y ∈ f, ∃ p : G.Walk x y, p.length + 1 ≤ 4) :
    E.card ≤ Δ ^ 4 ∧ (2 ≤ Δ → E.card < Δ ^ 4) := by
  have h := e934_card_le_of_near hΔ hab E hE hnear
  have h1 : 1 ≤ Δ := by
    have := hΔ a
    have : 0 < G.degree a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_pos.2 ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).2 hab⟩
    omega
  exact ⟨h.trans (e934_arith_t4 Δ h1 hΔ4), fun h2 => lt_of_le_of_lt h (e934_arith_t4_strict Δ h2 hΔ4)⟩


/-! ## Round 17: the single-root bound (Theorem R6.1 / R6.2)

Root `v`, BFS layers `e934Layer {v} r`, geodesic counts `e934P`, and per-`u` rising counts
`e934W` (walks `u = x₁, …, x_{r+1}` with `x_i` in layer `i`). -/

section R6

variable (G)

/-- `H`-neighbourhood of `x` for an edge set `E`. -/
def e934NH (E : Finset (Sym2 V)) (x : V) : Finset V := univ.filter (fun y => s(x, y) ∈ E)

/-- Number of layered walks from `v` to `x` (geodesics). -/
def e934P (v : V) : ℕ → V → ℕ
  | 0, x => if x = v then 1 else 0
  | r + 1, x => if x ∈ G.e934Layer {v} (r + 1) then ∑ z ∈ G.neighborFinset x, e934P v r z else 0

/-- Number of layered walks `u = x₁, …, x_{r+1} = x` with `x_i ∈ e934Layer {v} i`. -/
def e934W (v u : V) : ℕ → V → ℕ
  | 0, x => if x = u then 1 else 0
  | r + 1, x => if x ∈ G.e934Layer {v} (r + 2) then ∑ z ∈ G.neighborFinset x, e934W v u r z else 0

variable {G}

lemma mem_e934Layer_succ {v x : V} {r : ℕ} :
    x ∈ G.e934Layer {v} (r + 1) ↔ x ∈ G.e934Ball {v} (r + 1) ∧ x ∉ G.e934Ball {v} r := by
  simp [e934Layer]

lemma e934_parent {v x : V} {r : ℕ} (hx : x ∈ G.e934Layer {v} (r + 1)) :
    ∃ z ∈ G.e934Ball {v} r, G.Adj x z := by
  rw [mem_e934Layer_succ] at hx
  rcases (mem_e934Ball_succ _ r x).1 hx.1 with h | ⟨u, hu, hux⟩
  · exact absurd h hx.2
  · exact ⟨u, hu, hux.symm⟩

/-- Out-degree: at most `Δ - 1` neighbours outside `ball r` for `x ∈ layer (r+1)`. -/
lemma e934_out_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {v x : V} {r : ℕ}
    (hx : x ∈ G.e934Layer {v} (r + 1)) (P : V → Prop) [DecidablePred P]
    (hP : ∀ y, P y → y ∉ G.e934Ball {v} r) :
    ((G.neighborFinset x).filter P).card ≤ Δ - 1 := by
  obtain ⟨z, hz, hxz⟩ := e934_parent hx
  refine le_trans (card_le_card ?_) (e934_card_out_le hΔ (G.e934Ball {v} r) x z hz hxz)
  intro y hy
  rw [mem_filter] at hy
  exact mem_sdiff.2 ⟨hy.1, hP y hy.2⟩

/-- Swap lemma for neighbour sums. -/
lemma e934_sum_swap (S : V → Prop) [DecidablePred S] (g : V → ℕ) :
    ∑ x, (if S x then ∑ z ∈ G.neighborFinset x, g z else 0)
      = ∑ z, g z * ((G.neighborFinset z).filter S).card := by
  have h1 : ∀ x, (if S x then ∑ z ∈ G.neighborFinset x, g z else 0)
      = ∑ z, if G.Adj x z ∧ S x then g z else 0 := by
    intro x
    split_ifs with hs
    · rw [← sum_filter]; congr 1; ext z; simp [hs]
    · simp [hs]
  have h2 : ∀ z, g z * ((G.neighborFinset z).filter S).card
      = ∑ x, if G.Adj x z ∧ S x then g z else 0 := by
    intro z
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    congr 2; ext x; simp [G.adj_comm]
  simp_rw [h1, h2]
  exact sum_comm

lemma e934P_support {v x : V} : ∀ {r : ℕ}, G.e934P v r x ≠ 0 → x ∈ G.e934Layer {v} r
  | 0, h => by
      simp only [e934P] at h
      split_ifs at h with hx
      · simp [e934Layer, e934Ball, hx]
      · exact absurd rfl h
  | r + 1, h => by
      simp only [e934P] at h
      split_ifs at h with hx
      · exact hx
      · exact absurd rfl h

lemma e934P_pos {v : V} : ∀ {r : ℕ} {x : V}, x ∈ G.e934Layer {v} r → 1 ≤ G.e934P v r x
  | 0, x, hx => by
      simp [e934Layer, e934Ball] at hx
      simp [e934P, hx]
  | r + 1, x, hx => by
      rw [e934P, if_pos hx]
      obtain ⟨z, hz, hxz⟩ := e934_parent hx
      have hzl : z ∈ G.e934Layer {v} r := by
        cases r with
        | zero => simpa [e934Layer] using hz
        | succ r =>
          rw [mem_e934Layer_succ]
          refine ⟨hz, fun hz' => ?_⟩
          rw [mem_e934Layer_succ] at hx
          exact hx.2 ((mem_e934Ball_succ _ r x).2 (Or.inr ⟨z, hz', hxz.symm⟩))
      have := e934P_pos hzl
      calc 1 ≤ G.e934P v r z := this
        _ ≤ ∑ z ∈ G.neighborFinset x, G.e934P v r z :=
            single_le_sum (fun _ _ => Nat.zero_le _) ((G.mem_neighborFinset _ _).2 hxz)

lemma e934P_sum_one {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) :
    ∑ x, G.e934P v 1 x ≤ Δ := by
  have : ∀ x, G.e934P v 1 x = if x ∈ G.e934Layer {v} 1 then
      ∑ z ∈ G.neighborFinset x, (if z = v then 1 else 0) else 0 := by
    intro x; rfl
  simp_rw [this]
  rw [e934_sum_swap]
  calc ∑ z, (if z = v then 1 else 0) * ((G.neighborFinset z).filter (· ∈ G.e934Layer {v} 1)).card
      = ((G.neighborFinset v).filter (· ∈ G.e934Layer {v} 1)).card := by simp
    _ ≤ (G.neighborFinset v).card := card_filter_le _ _
    _ ≤ Δ := by rw [card_neighborFinset_eq_degree]; exact hΔ v

lemma e934P_sum_succ {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) (r : ℕ) :
    ∑ x, G.e934P v (r + 2) x ≤ (Δ - 1) * ∑ x, G.e934P v (r + 1) x := by
  have : ∀ x, G.e934P v (r + 2) x = if x ∈ G.e934Layer {v} (r + 2) then
      ∑ z ∈ G.neighborFinset x, G.e934P v (r + 1) z else 0 := by
    intro x; rfl
  simp_rw [this]
  rw [e934_sum_swap, mul_sum]
  apply sum_le_sum
  intro z _
  by_cases hz : G.e934P v (r + 1) z = 0
  · simp [hz]
  · rw [mul_comm (Δ - 1)]
    apply Nat.mul_le_mul_left
    apply e934_out_le hΔ (e934P_support hz)
    intro y hy hyb
    rw [mem_e934Layer_succ] at hy
    exact hy.2 (e934Ball_succ_sub _ _ hyb)

lemma e934P_sum_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) :
    ∀ r, ∑ x, G.e934P v (r + 1) x ≤ Δ * (Δ - 1) ^ r
  | 0 => by simpa using e934P_sum_one hΔ v
  | r + 1 => by
      calc ∑ x, G.e934P v (r + 2) x ≤ (Δ - 1) * ∑ x, G.e934P v (r + 1) x := e934P_sum_succ hΔ v r
        _ ≤ (Δ - 1) * (Δ * (Δ - 1) ^ r) := Nat.mul_le_mul_left _ (e934P_sum_le hΔ v r)
        _ = Δ * (Δ - 1) ^ (r + 1) := by ring

lemma e934W_support {v u x : V} (hu : u ∈ G.e934Layer {v} 1) :
    ∀ {r : ℕ}, G.e934W v u r x ≠ 0 → x ∈ G.e934Layer {v} (r + 1)
  | 0, h => by
      simp only [e934W] at h
      split_ifs at h with hx
      · exact hx ▸ hu
      · exact absurd rfl h
  | r + 1, h => by
      simp only [e934W] at h
      split_ifs at h with hx
      · exact hx
      · exact absurd rfl h

lemma e934W_sum_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {v u : V} (hu : u ∈ G.e934Layer {v} 1) :
    ∀ r, ∑ x, G.e934W v u r x ≤ (Δ - 1) ^ r
  | 0 => by simp [e934W]
  | r + 1 => by
      have : ∀ x, G.e934W v u (r + 1) x = if x ∈ G.e934Layer {v} (r + 2) then
          ∑ z ∈ G.neighborFinset x, G.e934W v u r z else 0 := by
        intro x; rfl
      simp_rw [this]
      rw [e934_sum_swap]
      calc ∑ z, G.e934W v u r z * ((G.neighborFinset z).filter (· ∈ G.e934Layer {v} (r + 2))).card
          ≤ ∑ z, G.e934W v u r z * (Δ - 1) := by
            apply sum_le_sum
            intro z _
            by_cases hz : G.e934W v u r z = 0
            · simp [hz]
            · apply Nat.mul_le_mul_left
              apply e934_out_le hΔ (e934W_support hu hz)
              intro y hy hyb
              rw [mem_e934Layer_succ] at hy
              exact hy.2 (e934Ball_succ_sub _ _ hyb)
        _ = (∑ z, G.e934W v u r z) * (Δ - 1) := by rw [sum_mul]
        _ ≤ (Δ - 1) ^ r * (Δ - 1) := Nat.mul_le_mul_right _ (e934W_sum_le hΔ hu r)
        _ = (Δ - 1) ^ (r + 1) := by ring

/-- `Σ_{u ∈ U} W_u` is dominated by the geodesic count, for `U ⊆ N(v)`. -/
lemma e934W_le_P {v : V} (U : Finset V) (hU : ∀ u ∈ U, G.Adj v u) :
    ∀ r x, ∑ u ∈ U, G.e934W v u r x ≤ G.e934P v (r + 1) x
  | 0, x => by
      have hL : ∑ u ∈ U, G.e934W v u 0 x = if x ∈ U then 1 else 0 := by
        simp [e934W, sum_ite_eq]
      rw [hL]
      split_ifs with hx
      · have hvx := hU x hx
        have hl : x ∈ G.e934Layer {v} 1 := by
          rw [mem_e934Layer_succ]
          refine ⟨(mem_e934Ball_succ _ 0 x).2 (Or.inr ⟨v, by simp [e934Ball], hvx⟩), ?_⟩
          simp only [e934Ball, mem_singleton]; exact (G.ne_of_adj hvx).symm
        have hP : G.e934P v 1 x = ∑ z ∈ G.neighborFinset x, (if z = v then 1 else 0) := by
          show (if x ∈ G.e934Layer {v} 1 then ∑ z ∈ G.neighborFinset x, G.e934P v 0 z else 0) = _
          rw [if_pos hl]; rfl
        rw [hP]
        calc 1 = (fun z => if z = v then 1 else 0) v := by simp
          _ ≤ ∑ z ∈ G.neighborFinset x, (if z = v then 1 else 0) :=
            single_le_sum (f := fun z => if z = v then 1 else 0) (fun _ _ => Nat.zero_le _)
              ((G.mem_neighborFinset _ _).2 hvx.symm)
      · exact Nat.zero_le _
  | r + 1, x => by
      show ∑ u ∈ U, (if x ∈ G.e934Layer {v} (r + 2) then
          ∑ z ∈ G.neighborFinset x, G.e934W v u r z else 0) ≤
        (if x ∈ G.e934Layer {v} (r + 2) then ∑ z ∈ G.neighborFinset x, G.e934P v (r + 1) z else 0)
      split_ifs with hx
      · rw [sum_comm]
        exact sum_le_sum (fun z _ => e934W_le_P U hU r z)
      · simp

end R6

section R6b

lemma e934_adj_layer1 {v u : V} (h : G.Adj v u) : u ∈ G.e934Layer {v} 1 := by
  rw [mem_e934Layer_succ]
  refine ⟨(mem_e934Ball_succ _ 0 u).2 (Or.inr ⟨v, by simp [e934Ball], h⟩), ?_⟩
  simp only [e934Ball, mem_singleton]; exact (G.ne_of_adj h).symm

lemma e934_layer_ball {v x : V} {r : ℕ} (h : x ∈ G.e934Layer {v} r) : x ∈ G.e934Ball {v} r :=
  (mem_e934Layer h).1

/-- Rising-walk lemma: a walk from a vertex with `W ≥ 1` that ends outside the ball keeps rising. -/
lemma e934W_of_walk {v u : V} (hu : u ∈ G.e934Layer {v} 1) :
    ∀ {a x : V} (p : G.Walk a x) (k : ℕ), 1 ≤ G.e934W v u k a →
      x ∉ G.e934Ball {v} (k + p.length) → 1 ≤ G.e934W v u (k + p.length) x
  | _, _, .nil, k, ha, _ => by simpa using ha
  | a, x, .cons (v := b) hab p, k, ha, hx => by
      have haL : a ∈ G.e934Layer {v} (k + 1) := e934W_support hu (by omega)
      have hlen : k + (Walk.cons hab p).length = (k + 1) + p.length := by
        simp [Walk.length_cons]; omega
      rw [hlen] at hx ⊢
      have hbL : b ∈ G.e934Layer {v} (k + 2) := by
        rw [mem_e934Layer_succ]
        refine ⟨(mem_e934Ball_succ _ (k + 1) b).2 (Or.inr ⟨a, e934_layer_ball haL, hab⟩), ?_⟩
        intro hb
        exact hx (mem_e934Ball_of_walk _ p (k + 1) hb)
      have hb1 : 1 ≤ G.e934W v u (k + 1) b := by
        show 1 ≤ (if b ∈ G.e934Layer {v} (k + 2) then
          ∑ z ∈ G.neighborFinset b, G.e934W v u k z else 0)
        rw [if_pos hbL]
        exact ha.trans (single_le_sum (f := fun z => G.e934W v u k z) (fun _ _ => Nat.zero_le _)
          ((G.mem_neighborFinset _ _).2 hab.symm))
      exact e934W_of_walk hu p (k + 1) hb1 hx

lemma e934W_of_short_walk {v u x : V} {n : ℕ} (hvu : G.Adj v u) (p : G.Walk u x)
    (hp : p.length ≤ n + 1) (hx : x ∉ G.e934Ball {v} (n + 1)) : 1 ≤ G.e934W v u (n + 1) x := by
  have hu := e934_adj_layer1 hvu
  have h0 : 1 ≤ G.e934W v u 0 u := by simp [e934W]
  have hx' : x ∉ G.e934Ball {v} (0 + p.length) := fun h =>
    hx (e934Ball_mono _ (by omega) h)
  have h1 := e934W_of_walk hu p 0 h0 hx'
  have hL := e934W_support hu (show G.e934W v u (0 + p.length) x ≠ 0 by omega)
  have heq : p.length = n + 1 := by
    by_contra hne
    exact hx (e934Ball_mono _ (by omega) (e934_layer_ball hL))
  simpa [heq] using h1

/-- General swap lemma. -/
lemma e934_sum_swap2 (S : V → Prop) [DecidablePred S] (h : V → V → ℕ) :
    ∑ x, (if S x then ∑ z ∈ G.neighborFinset x, h x z else 0)
      = ∑ z, ∑ x ∈ (G.neighborFinset z).filter S, h x z := by
  have h1 : ∀ x, (if S x then ∑ z ∈ G.neighborFinset x, h x z else 0)
      = ∑ z, if G.Adj x z ∧ S x then h x z else 0 := by
    intro x
    split_ifs with hs
    · rw [← sum_filter]; congr 1; ext z; simp [hs]
    · simp [hs]
  have h2 : ∀ z, ∑ x ∈ (G.neighborFinset z).filter S, h x z
      = ∑ x, if G.Adj x z ∧ S x then h x z else 0 := by
    intro z
    rw [← sum_filter]
    congr 1; ext x; simp [G.adj_comm]
  simp_rw [h1, h2]
  exact sum_comm

variable (G)

/-- `Q_n(z) = Σ_{u ∈ N_H(v)} W_u(n, z)`. -/
def e934Qm (E : Finset (Sym2 V)) (v : V) (n : ℕ) (z : V) : ℕ :=
  ∑ u ∈ e934NH E v, G.e934W v u n z

/-- The non-`H` out-edges of `z` to vertices beyond `ball (n+1)`. -/
def e934nonH (E : Finset (Sym2 V)) (v : V) (n : ℕ) (z : V) : ℕ :=
  ((G.neighborFinset z).filter (fun x => x ∉ G.e934Ball {v} (n + 1) ∧ s(z, x) ∉ E)).card

/-- The collision term charged to a level-`(n+2)` vertex. -/
def e934hh (E : Finset (Sym2 V)) (v : V) (n : ℕ) (x z : V) : ℕ :=
  (G.e934Qm E v n z - 1) + if 1 ≤ G.e934Qm E v n z ∧ s(z, x) ∉ E then 1 else 0

def e934T (E : Finset (Sym2 V)) (v : V) (n : ℕ) (x : V) : ℕ :=
  if x ∈ G.e934Layer {v} (n + 2) then ∑ z ∈ G.neighborFinset x, G.e934hh E v n x z else 0

variable {G}

lemma mem_e934NH {E : Finset (Sym2 V)} {x y : V} : y ∈ e934NH E x ↔ s(x, y) ∈ E := by
  simp [e934NH]

lemma e934NH_adj {E : Finset (Sym2 V)} (hE : ∀ f ∈ E, f ∈ G.edgeSet) {x y : V}
    (h : y ∈ e934NH E x) : G.Adj x y := by
  have := hE _ (mem_e934NH.1 h); simpa using this

lemma e934Qm_support {E : Finset (Sym2 V)} (hE : ∀ f ∈ E, f ∈ G.edgeSet) {v z : V} {n : ℕ}
    (h : 1 ≤ G.e934Qm E v n z) : z ∈ G.e934Layer {v} (n + 1) := by
  unfold e934Qm at h
  have h' : ∑ u ∈ e934NH E v, G.e934W v u n z ≠ 0 := by omega
  obtain ⟨u, hu, hw⟩ := exists_ne_zero_of_sum_ne_zero h'
  exact e934W_support (e934_adj_layer1 (e934NH_adj hE hu)) hw

lemma e934Qm_succ {E : Finset (Sym2 V)} {v x : V} {n : ℕ} (hx : x ∈ G.e934Layer {v} (n + 2)) :
    G.e934Qm E v (n + 1) x = ∑ z ∈ G.neighborFinset x, G.e934Qm E v n z := by
  unfold e934Qm
  have : ∀ u, G.e934W v u (n + 1) x = ∑ z ∈ G.neighborFinset x, G.e934W v u n z := by
    intro u
    show (if x ∈ G.e934Layer {v} (n + 2) then ∑ z ∈ G.neighborFinset x, G.e934W v u n z else 0) = _
    rw [if_pos hx]
  simp_rw [this]
  exact sum_comm

lemma e934Qm_off {E : Finset (Sym2 V)} {v x : V} {n : ℕ} (hx : x ∉ G.e934Layer {v} (n + 2)) :
    G.e934Qm E v (n + 1) x = 0 := by
  unfold e934Qm
  apply sum_eq_zero
  intro u _
  show (if x ∈ G.e934Layer {v} (n + 2) then ∑ z ∈ G.neighborFinset x, G.e934W v u n z else 0) = 0
  rw [if_neg hx]

end R6b

section R6c

lemma e934_low_level {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {E : Finset (Sym2 V)}
    (hE : ∀ f ∈ E, f ∈ G.edgeSet) (v : V) (r : ℕ) :
    ∑ x ∈ G.e934Layer {v} (r + 1), ((e934NH E x).filter (· ∉ G.e934Ball {v} r)).card
      ≤ Δ * (Δ - 1) ^ (r + 1) := by
  calc ∑ x ∈ G.e934Layer {v} (r + 1), ((e934NH E x).filter (· ∉ G.e934Ball {v} r)).card
      ≤ ∑ x ∈ G.e934Layer {v} (r + 1), (Δ - 1) := by
        apply sum_le_sum
        intro x hx
        refine le_trans (card_le_card ?_) (e934_out_le hΔ hx (· ∉ G.e934Ball {v} r) (fun _ h => h))
        intro y hy
        rw [mem_filter] at hy ⊢
        exact ⟨(G.mem_neighborFinset _ _).2 (e934NH_adj hE hy.1), hy.2⟩
    _ = (G.e934Layer {v} (r + 1)).card * (Δ - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ (∑ x, G.e934P v (r + 1) x) * (Δ - 1) := by
        apply Nat.mul_le_mul_right
        rw [card_eq_sum_ones]
        calc ∑ x ∈ G.e934Layer {v} (r + 1), 1 ≤ ∑ x ∈ G.e934Layer {v} (r + 1), G.e934P v (r + 1) x :=
              sum_le_sum (fun x hx => e934P_pos hx)
          _ ≤ ∑ x, G.e934P v (r + 1) x := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ (Δ * (Δ - 1) ^ r) * (Δ - 1) := Nat.mul_le_mul_right _ (e934P_sum_le hΔ v r)
    _ = Δ * (Δ - 1) ^ (r + 1) := by ring

lemma e934_Qsum {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {E : Finset (Sym2 V)}
    (hE : ∀ f ∈ E, f ∈ G.edgeSet) (v : V) (n : ℕ) :
    ∑ x, G.e934Qm E v (n + 1) x ≤ (e934NH E v).card * (Δ - 1) ^ (n + 1) := by
  unfold e934Qm
  rw [sum_comm]
  calc ∑ u ∈ e934NH E v, ∑ x, G.e934W v u (n + 1) x ≤ ∑ _u ∈ e934NH E v, (Δ - 1) ^ (n + 1) :=
        sum_le_sum (fun u hu => e934W_sum_le hΔ (e934_adj_layer1 (e934NH_adj hE hu)) (n + 1))
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- The top level `n+1` together with the collision charges. -/
lemma e934_top_level {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {E : Finset (Sym2 V)}
    (hE : ∀ f ∈ E, f ∈ G.edgeSet) (v : V) (n : ℕ) :
    ∑ z ∈ G.e934Layer {v} (n + 1), ((e934NH E z).filter (· ∉ G.e934Ball {v} n)).card
      + ∑ x, G.e934T E v n x ≤ Δ * (Δ - 1) ^ (n + 1) := by
  set L := G.e934Layer {v} (n + 1)
  have hswap : ∑ x, G.e934T E v n x
      = ∑ z, ∑ x ∈ (G.neighborFinset z).filter (· ∈ G.e934Layer {v} (n + 2)), G.e934hh E v n x z := by
    unfold e934T; exact e934_sum_swap2 _ _
  have hsub : ∑ z, ∑ x ∈ (G.neighborFinset z).filter (· ∈ G.e934Layer {v} (n + 2)), G.e934hh E v n x z
      = ∑ z ∈ L, ∑ x ∈ (G.neighborFinset z).filter (· ∈ G.e934Layer {v} (n + 2)), G.e934hh E v n x z := by
    symm
    apply sum_subset (subset_univ _)
    intro z _ hz
    apply sum_eq_zero
    intro x _
    have : G.e934Qm E v n z = 0 := by
      by_contra h; exact hz (e934Qm_support hE (by omega))
    simp [e934hh, this]
  have hinner : ∀ z ∈ L, ((e934NH E z).filter (· ∉ G.e934Ball {v} n)).card
      + ∑ x ∈ (G.neighborFinset z).filter (· ∈ G.e934Layer {v} (n + 2)), G.e934hh E v n x z
      ≤ (Δ - 1) * G.e934P v (n + 1) z := by
    intro z hz
    set F := (G.neighborFinset z).filter (· ∈ G.e934Layer {v} (n + 2))
    have hF : F.card ≤ Δ - 1 := by
      apply e934_out_le hΔ hz
      intro y hy hyb
      rw [mem_e934Layer_succ] at hy
      exact hy.2 (e934Ball_succ_sub _ _ hyb)
    have hsplit : ∑ x ∈ F, G.e934hh E v n x z
        = F.card * (G.e934Qm E v n z - 1)
          + (F.filter (fun x => 1 ≤ G.e934Qm E v n z ∧ s(z, x) ∉ E)).card := by
      unfold e934hh
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      congr 1
      exact (card_filter _ _).symm
    have hnon : ((e934NH E z).filter (· ∉ G.e934Ball {v} n)).card
        + (F.filter (fun x => 1 ≤ G.e934Qm E v n z ∧ s(z, x) ∉ E)).card ≤ Δ - 1 := by
      rw [← card_union_of_disjoint]
      · refine le_trans (card_le_card ?_) (e934_out_le hΔ hz (· ∉ G.e934Ball {v} n) (fun _ h => h))
        intro y hy
        rw [mem_filter]
        rw [mem_union, mem_filter, mem_filter] at hy
        rcases hy with h | h
        · exact ⟨(G.mem_neighborFinset _ _).2 (e934NH_adj hE h.1), h.2⟩
        · refine ⟨(mem_filter.1 h.1).1, ?_⟩
          have h2 := (mem_filter.1 h.1).2
          rw [mem_e934Layer_succ] at h2
          exact fun hb => h2.2 (e934Ball_succ_sub _ _ hb)
      · refine Finset.disjoint_left.2 ?_
        intro y hy1 hy2
        rw [mem_filter, mem_e934NH] at hy1
        rw [mem_filter] at hy2
        exact hy2.2.2 hy1.1
    have hP : 1 + (G.e934Qm E v n z - 1) ≤ G.e934P v (n + 1) z := by
      by_cases h0 : G.e934Qm E v n z = 0
      · rw [h0]; simpa using e934P_pos hz
      · have := e934W_le_P (e934NH E v) (fun u hu => e934NH_adj hE hu) n z
        unfold e934Qm at h0 ⊢; omega
    rw [hsplit]
    calc ((e934NH E z).filter (· ∉ G.e934Ball {v} n)).card + (F.card * (G.e934Qm E v n z - 1)
          + (F.filter (fun x => 1 ≤ G.e934Qm E v n z ∧ s(z, x) ∉ E)).card)
        ≤ (Δ - 1) + (Δ - 1) * (G.e934Qm E v n z - 1) := by
          have := Nat.mul_le_mul_right (G.e934Qm E v n z - 1) hF; omega
      _ = (Δ - 1) * (1 + (G.e934Qm E v n z - 1)) := by ring
      _ ≤ (Δ - 1) * G.e934P v (n + 1) z := Nat.mul_le_mul_left _ hP
  rw [hswap, hsub, ← sum_add_distrib]
  calc ∑ z ∈ L, (((e934NH E z).filter (· ∉ G.e934Ball {v} n)).card
        + ∑ x ∈ (G.neighborFinset z).filter (· ∈ G.e934Layer {v} (n + 2)), G.e934hh E v n x z)
      ≤ ∑ z ∈ L, (Δ - 1) * G.e934P v (n + 1) z := sum_le_sum hinner
    _ ≤ ∑ z, (Δ - 1) * G.e934P v (n + 1) z := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = (Δ - 1) * ∑ z, G.e934P v (n + 1) z := by rw [mul_sum]
    _ ≤ (Δ - 1) * (Δ * (Δ - 1) ^ n) := Nat.mul_le_mul_left _ (e934P_sum_le hΔ v n)
    _ = Δ * (Δ - 1) ^ (n + 1) := by ring

end R6c

section R6d

/-- `s(x)`: the number of `u ∈ N_H(v)` with a rising walk to `x`. -/
def e934sv (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) (v : V) (n : ℕ)
    (x : V) : ℕ :=
  ((e934NH E v).filter (fun u => 1 ≤ G.e934W v u (n + 1) x)).card

/-- F2: for a far edge `ab`, the root neighbours split between `a` and `b`. -/
lemma e934_F2 {E : Finset (Sym2 V)} {n : ℕ} (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (hcl : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → ∃ x ∈ f, ∃ y ∈ f', ∃ p : G.Walk x y, p.length ≤ n + 1)
    (v : V) {a b : V} (hab : s(a, b) ∈ E) (ha : a ∉ G.e934Ball {v} (n + 1))
    (hb : b ∉ G.e934Ball {v} (n + 1)) :
    (e934NH E v).card ≤ G.e934sv E v n a + G.e934sv E v n b := by
  unfold e934sv
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro u hu
  have hvB : ∀ y, y ∈ s(a, b) → y ∉ G.e934Ball {v} (n + 1) := by
    intro y hy; rcases Sym2.mem_iff.1 hy with rfl | rfl <;> assumption
  have hne : s(v, u) ≠ s(a, b) := by
    intro h
    have : v ∈ s(a, b) := h ▸ Sym2.mem_mk_left v u
    exact hvB v this (e934Ball_mono _ (Nat.zero_le _) (by simp [e934Ball]))
  obtain ⟨x, hx, y, hy, p, hp⟩ := hcl _ (mem_e934NH.1 hu) _ hab hne
  have hyfar := hvB y hy
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exfalso
    have := mem_e934Ball_of_walk {x} p 0 (by simp [e934Ball])
    exact hyfar (e934Ball_mono _ (by omega) this)
  · have hw := e934W_of_short_walk (e934NH_adj hE hu) p hp hyfar
    rw [mem_union, mem_filter, mem_filter]
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact Or.inl ⟨hu, hw⟩
    · exact Or.inr ⟨hu, hw⟩

/-- Per-vertex certificate step. -/
lemma e934_vertex_step {E : Finset (Sym2 V)} (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (v : V) (n j : ℕ) (hj : ∀ x, (e934NH E x).card ≤ j) (hv : (e934NH E v).card = j)
    (y : ℕ → ℚ) (α γ : ℚ) (hy0 : ∀ k, 0 ≤ y k)
    (hcert : ∀ k m, k ≤ j → m ≤ j → y k * ((j : ℚ) - m) ≤ α * k + γ * max 0 ((k : ℚ) - m))
    (hα : 0 ≤ α) (hγ0 : 0 ≤ γ) (x : V) :
    y (G.e934sv E v n x) * ((e934NH E x).filter (· ∉ G.e934Ball {v} (n + 1))).card
      ≤ α * G.e934Qm E v (n + 1) x + γ * G.e934T E v n x := by
  set q := ((e934NH E x).filter (· ∉ G.e934Ball {v} (n + 1))).card
  set m := ((e934NH E x).filter (fun z => 1 ≤ G.e934Qm E v n z)).card
  set sx := G.e934sv E v n x
  set Q := G.e934Qm E v (n + 1) x
  set T := G.e934T E v n x
  have hqm : q + m ≤ j := by
    rw [← card_union_of_disjoint]
    · exact le_trans (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) (hj x)
    · refine Finset.disjoint_left.2 ?_
      intro z h1 h2
      rw [mem_filter] at h1 h2
      exact h1.2 (e934_layer_ball (e934Qm_support hE h2.2))
  have hsj : sx ≤ j := hv ▸ card_filter_le _ _
  have hmj : m ≤ j := by omega
  have hsQ : sx ≤ Q := by
    show ((e934NH E v).filter _).card ≤ ∑ u ∈ e934NH E v, G.e934W v u (n + 1) x
    rw [card_filter]
    apply sum_le_sum
    intro u _
    split_ifs with h
    · exact h
    · exact Nat.zero_le _
  have hQ : Q ≤ m + T := by
    by_cases hx : x ∈ G.e934Layer {v} (n + 2)
    · have hQe : Q = ∑ z ∈ G.neighborFinset x, G.e934Qm E v n z := e934Qm_succ hx
      have hTe : T = ∑ z ∈ G.neighborFinset x, G.e934hh E v n x z := by
        show (if x ∈ G.e934Layer {v} (n + 2) then _ else 0) = _
        rw [if_pos hx]
      have hm' : ((G.neighborFinset x).filter (fun z => s(x, z) ∈ E ∧ 1 ≤ G.e934Qm E v n z)).card ≤ m := by
        apply card_le_card
        intro z hz
        rw [mem_filter] at hz ⊢
        exact ⟨mem_e934NH.2 hz.2.1, hz.2.2⟩
      rw [hQe, hTe]
      refine le_trans ?_ (Nat.add_le_add_right hm' _)
      calc ∑ z ∈ G.neighborFinset x, G.e934Qm E v n z
          ≤ ∑ z ∈ G.neighborFinset x, ((if s(x, z) ∈ E ∧ 1 ≤ G.e934Qm E v n z then 1 else 0)
              + G.e934hh E v n x z) := by
            apply sum_le_sum
            intro z _
            unfold e934hh
            rw [Sym2.eq_swap (a := z) (b := x)]
            by_cases h1 : s(x, z) ∈ E <;> by_cases h2 : 1 ≤ G.e934Qm E v n z <;> simp [h1, h2] <;> omega
        _ = _ := by rw [sum_add_distrib, card_filter]
    · have : Q = 0 := e934Qm_off hx
      omega
  have hq : (q : ℚ) ≤ (j : ℚ) - m := by
    have : (q : ℚ) + m ≤ j := by exact_mod_cast hqm
    linarith
  have hc := hcert sx m hsj hmj
  have hmax : max 0 ((sx : ℚ) - m) ≤ T := by
    apply max_le
    · exact_mod_cast Nat.zero_le _
    · have : (sx : ℚ) ≤ m + T := by exact_mod_cast hsQ.trans hQ
      linarith
  calc y sx * q ≤ y sx * ((j : ℚ) - m) := mul_le_mul_of_nonneg_left hq (hy0 _)
    _ ≤ α * sx + γ * max 0 ((sx : ℚ) - m) := hc
    _ ≤ α * Q + γ * T := by
        have h1 : (sx : ℚ) ≤ Q := by exact_mod_cast hsQ
        nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left hmax hγ0]

end R6d

section R6e

lemma e934_far_bound {E : Finset (Sym2 V)} {n : ℕ} (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (hcl : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → ∃ x ∈ f, ∃ y ∈ f', ∃ p : G.Walk x y, p.length ≤ n + 1)
    (v : V) (j : ℕ) (hj : ∀ x, (e934NH E x).card ≤ j) (hv : (e934NH E v).card = j)
    (y : ℕ → ℚ) (α γ : ℚ) (hy0 : ∀ k, 0 ≤ y k)
    (hpair : ∀ a b, a ≤ j → b ≤ j → j ≤ a + b → 1 ≤ y a + y b)
    (hcert : ∀ k m, k ≤ j → m ≤ j → y k * ((j : ℚ) - m) ≤ α * k + γ * max 0 ((k : ℚ) - m))
    (hα : 0 ≤ α) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ((E.filter (fun f => ∀ x ∈ f, x ∉ G.e934Ball {v} (n + 1))).card : ℚ)
      ≤ α * ∑ x, (G.e934Qm E v (n + 1) x : ℚ) + ∑ x, (G.e934T E v n x : ℚ) := by
  classical
  set B := G.e934Ball {v} (n + 1)
  set Far := E.filter (fun f => ∀ x ∈ f, x ∉ B)
  set g : V → ℚ := fun x => y (G.e934sv E v n x)
  have key : ∀ f ∈ Far, (1 : ℚ) ≤ ∑ x ∈ univ.filter (· ∈ f), g x := by
    intro f hf
    rw [mem_filter] at hf
    obtain ⟨hfE, hfar⟩ := hf
    induction f using Sym2.ind with
    | h a b =>
      have hadj : G.Adj a b := by simpa using hE _ hfE
      have hne : a ≠ b := G.ne_of_adj hadj
      have hfil : univ.filter (· ∈ s(a, b)) = {a, b} := by
        ext x; simp [Sym2.mem_iff]
      rw [hfil, sum_pair hne]
      have hF2 := e934_F2 hE hcl v hfE (hfar a (Sym2.mem_mk_left a b)) (hfar b (Sym2.mem_mk_right a b))
      have hsa : G.e934sv E v n a ≤ j := hv ▸ card_filter_le _ _
      have hsb : G.e934sv E v n b ≤ j := hv ▸ card_filter_le _ _
      exact hpair _ _ hsa hsb (hv ▸ hF2)
  have step1 : (Far.card : ℚ) ≤ ∑ f ∈ Far, ∑ x ∈ univ.filter (· ∈ f), g x := by
    rw [Finset.cast_card]
    exact sum_le_sum key
  have step2 : ∑ f ∈ Far, ∑ x ∈ univ.filter (· ∈ f), g x
      = ∑ x, g x * ((Far.filter (x ∈ ·)).card : ℚ) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have step3 : ∀ x, (Far.filter (x ∈ ·)).card ≤ ((e934NH E x).filter (· ∉ B)).card := by
    intro x
    refine le_trans (card_le_card ?_) (card_image_le (f := fun w => s(x, w)))
    intro f hf
    rw [mem_filter] at hf
    obtain ⟨hfF, hxf⟩ := hf
    rw [mem_filter] at hfF
    rw [mem_image]
    refine ⟨Sym2.Mem.other hxf, ?_, Sym2.other_spec hxf⟩
    rw [mem_filter, mem_e934NH, Sym2.other_spec hxf]
    exact ⟨hfF.1, hfF.2 _ (Sym2.other_mem hxf)⟩
  have step4 : ∀ x, g x * ((Far.filter (x ∈ ·)).card : ℚ)
      ≤ α * (G.e934Qm E v (n + 1) x : ℚ) + γ * (G.e934T E v n x : ℚ) := by
    intro x
    have h3 : ((Far.filter (x ∈ ·)).card : ℚ) ≤ (((e934NH E x).filter (· ∉ B)).card : ℚ) := by
      exact_mod_cast step3 x
    exact le_trans (mul_le_mul_of_nonneg_left h3 (hy0 _))
      (e934_vertex_step hE v n j hj hv y α γ hy0 hcert hα hγ0 x)
  have hT0 : (0 : ℚ) ≤ ∑ x, (G.e934T E v n x : ℚ) := sum_nonneg (fun _ _ => by positivity)
  calc (Far.card : ℚ) ≤ ∑ x, g x * ((Far.filter (x ∈ ·)).card : ℚ) := step1.trans step2.le
    _ ≤ ∑ x, (α * (G.e934Qm E v (n + 1) x : ℚ) + γ * (G.e934T E v n x : ℚ)) :=
        sum_le_sum (fun x _ => step4 x)
    _ = α * ∑ x, (G.e934Qm E v (n + 1) x : ℚ) + γ * ∑ x, (G.e934T E v n x : ℚ) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ α * ∑ x, (G.e934Qm E v (n + 1) x : ℚ) + ∑ x, (G.e934T E v n x : ℚ) := by
        nlinarith [mul_le_mul_of_nonneg_right hγ1 hT0]

/-- **Theorem R6.1/R6.2 (single-root certificate bound).** Let `E` be a clique in `L(G)^(n+2)`
(pairwise: some endpoints joined by a walk of length `≤ n+1`), with `H`-degrees `≤ j` and a root
`v` of `H`-degree `j`. For any weight certificate `(y, α, γ)`:
`|E| ≤ j + Δ Σ_{r=1}^{n+1} (Δ-1)^r + α j (Δ-1)^(n+1)`. -/
theorem e934_root_bound {Δ n j : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (E : Finset (Sym2 V))
    (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (hcl : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → ∃ x ∈ f, ∃ y ∈ f', ∃ p : G.Walk x y, p.length ≤ n + 1)
    (v : V) (hj : ∀ x, (e934NH E x).card ≤ j) (hv : (e934NH E v).card = j)
    (y : ℕ → ℚ) (α γ : ℚ) (hy0 : ∀ k, 0 ≤ y k)
    (hpair : ∀ a b, a ≤ j → b ≤ j → j ≤ a + b → 1 ≤ y a + y b)
    (hcert : ∀ k m, k ≤ j → m ≤ j → y k * ((j : ℚ) - m) ≤ α * k + γ * max 0 ((k : ℚ) - m))
    (hα : 0 ≤ α) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (E.card : ℚ) ≤ ((j + Δ * ∑ r ∈ range (n + 1), (Δ - 1) ^ (r + 1) : ℕ) : ℚ)
      + α * j * (((Δ - 1) ^ (n + 1) : ℕ) : ℚ) := by
  classical
  set B := G.e934Ball {v} (n + 1)
  set Ev := E.filter (fun f => v ∈ f)
  set Near := E.filter (fun f => v ∉ f ∧ ∃ x ∈ f, x ∈ B)
  set Far := E.filter (fun f => ∀ x ∈ f, x ∉ B)
  set c : ℕ → V → ℕ := fun r x => ((e934NH E x).filter (· ∉ G.e934Ball {v} r)).card
  have hcover : E ⊆ Ev ∪ Near ∪ Far := by
    intro f hf
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter]
    by_cases h1 : v ∈ f
    · exact Or.inl (Or.inl ⟨hf, h1⟩)
    · by_cases h2 : ∃ x ∈ f, x ∈ B
      · exact Or.inl (Or.inr ⟨hf, h1, h2⟩)
      · push_neg at h2
        exact Or.inr ⟨hf, h2⟩
  have hcard : E.card ≤ Ev.card + Near.card + Far.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hEv : Ev.card ≤ j := by
    rw [← hv]
    refine le_trans (card_le_card ?_) (card_image_le (f := fun u => s(v, u)))
    intro f hf
    rw [mem_filter] at hf
    rw [mem_image]
    refine ⟨Sym2.Mem.other hf.2, ?_, Sym2.other_spec hf.2⟩
    rw [mem_e934NH, Sym2.other_spec hf.2]; exact hf.1
  have hNear : Near.card ≤ ∑ r ∈ range (n + 1), ∑ x ∈ G.e934Layer {v} (r + 1), c r x := by
    have hsub : Near ⊆ (range (n + 1)).biUnion (fun r => (G.e934Layer {v} (r + 1)).biUnion
        (fun x => ((e934NH E x).filter (· ∉ G.e934Ball {v} r)).image (fun w => s(x, w)))) := by
      intro f hf
      rw [mem_filter] at hf
      obtain ⟨hfE, hvf, hex⟩ := hf
      have hP : ∃ r, ∃ x ∈ f, x ∈ G.e934Ball {v} r := ⟨n + 1, hex⟩
      have hle : Nat.find hP ≤ n + 1 := Nat.find_min' hP hex
      have hmin : ∀ r < Nat.find hP, ¬ ∃ x ∈ f, x ∈ G.e934Ball {v} r := fun r hr => Nat.find_min hP hr
      obtain ⟨x, hxf, hxb⟩ := Nat.find_spec hP
      have hne0 : Nat.find hP ≠ 0 := by
        intro h0
        rw [h0] at hxb
        simp [e934Ball] at hxb
        exact hvf (hxb ▸ hxf)
      obtain ⟨r, hr⟩ : ∃ r, Nat.find hP = r + 1 := Nat.exists_eq_succ_of_ne_zero hne0
      have hmr := hmin r (by omega)
      push_neg at hmr
      rw [hr] at hxb
      rw [mem_biUnion]
      refine ⟨r, mem_range.2 (by omega), ?_⟩
      rw [mem_biUnion]
      refine ⟨x, mem_e934Layer_succ.2 ⟨hxb, hmr x hxf⟩, ?_⟩
      rw [mem_image]
      refine ⟨Sym2.Mem.other hxf, ?_, Sym2.other_spec hxf⟩
      rw [mem_filter, mem_e934NH, Sym2.other_spec hxf]
      exact ⟨hfE, hmr _ (Sym2.other_mem hxf)⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun r _ => ?_)))
    exact card_biUnion_le.trans (sum_le_sum (fun x _ => card_image_le))
  have hlow : ∑ r ∈ range n, ∑ x ∈ G.e934Layer {v} (r + 1), c r x
      ≤ ∑ r ∈ range n, Δ * (Δ - 1) ^ (r + 1) :=
    sum_le_sum (fun r _ => e934_low_level hΔ hE v r)
  have htop := e934_top_level hΔ hE v n
  have hQ := e934_Qsum hΔ hE v n
  rw [hv] at hQ
  have hFar := e934_far_bound hE hcl v j hj hv y α γ hy0 hpair hcert hα hγ0 hγ1
  rw [sum_range_succ] at hNear
  have hQq : (∑ x, (G.e934Qm E v (n + 1) x : ℚ)) ≤ (j : ℚ) * (((Δ - 1) ^ (n + 1) : ℕ) : ℚ) := by
    exact_mod_cast hQ
  have hαQ := mul_le_mul_of_nonneg_left hQq hα
  have hTq : ((∑ z ∈ G.e934Layer {v} (n + 1), c n z : ℕ) : ℚ) + ∑ x, (G.e934T E v n x : ℚ)
      ≤ ((Δ * (Δ - 1) ^ (n + 1) : ℕ) : ℚ) := by exact_mod_cast htop
  have hrest : ((Ev.card + Near.card : ℕ) : ℚ) ≤ ((j + ∑ r ∈ range n, Δ * (Δ - 1) ^ (r + 1) : ℕ) : ℚ)
      + ((∑ z ∈ G.e934Layer {v} (n + 1), c n z : ℕ) : ℚ) := by
    have : Ev.card + Near.card ≤ (j + ∑ r ∈ range n, Δ * (Δ - 1) ^ (r + 1))
        + ∑ z ∈ G.e934Layer {v} (n + 1), c n z := by omega
    exact_mod_cast this
  have hE' : (E.card : ℚ) ≤ ((Ev.card + Near.card : ℕ) : ℚ) + (Far.card : ℚ) := by
    exact_mod_cast hcard
  have hgoal : ((j + Δ * ∑ r ∈ range (n + 1), (Δ - 1) ^ (r + 1) : ℕ) : ℚ)
      = ((j + ∑ r ∈ range n, Δ * (Δ - 1) ^ (r + 1) : ℕ) : ℚ) + ((Δ * (Δ - 1) ^ (n + 1) : ℕ) : ℚ) := by
    rw [sum_range_succ, mul_add, mul_sum]; push_cast; ring
  rw [hgoal]
  have : α * (j : ℚ) * (((Δ - 1) ^ (n + 1) : ℕ) : ℚ) = α * ((j : ℚ) * (((Δ - 1) ^ (n + 1) : ℕ) : ℚ)) := by ring
  rw [this]
  linarith

end R6e

section R6f

/-- Weight certificate (R6.2), `j = 1`. -/
def e934yA1 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1 : ℚ) else 1

/-- Weight certificate (R6.2), `j = 2`. -/
def e934yA2 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1/2 : ℚ) else if k = 2 then (1 : ℚ) else 1

/-- Weight certificate (R6.2), `j = 3`. -/
def e934yA3 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1/5 : ℚ) else if k = 2 then (4/5 : ℚ) else if k = 3 then (1 : ℚ) else 1

/-- Weight certificate (R6.2), `j = 4`. -/
def e934yA4 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1/6 : ℚ) else if k = 2 then (1/2 : ℚ) else if k = 3 then (5/6 : ℚ) else if k = 4 then (1 : ℚ) else 1

/-- Weight certificate (R6.2), `j = 5`. -/
def e934yA5 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (3/26 : ℚ) else if k = 2 then (4/13 : ℚ) else if k = 3 then (9/13 : ℚ) else if k = 4 then (23/26 : ℚ) else if k = 5 then (1 : ℚ) else 1

/-- Weight certificate (R6.1), `j = 1`. -/
def e934yB1 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1 : ℚ) else 1

/-- Weight certificate (R6.1), `j = 2`. -/
def e934yB2 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1/2 : ℚ) else if k = 2 then (1 : ℚ) else 1

/-- Weight certificate (R6.1), `j = 3`. -/
def e934yB3 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1/4 : ℚ) else if k = 2 then (3/4 : ℚ) else if k = 3 then (1 : ℚ) else 1

/-- Weight certificate (R6.1), `j = 4`. -/
def e934yB4 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1/6 : ℚ) else if k = 2 then (1/2 : ℚ) else if k = 3 then (5/6 : ℚ) else if k = 4 then (1 : ℚ) else 1

/-- Weight certificate (R6.1), `j = 5`. -/
def e934yB5 (k : ℕ) : ℚ :=
  if k = 0 then (0 : ℚ) else if k = 1 then (1/8 : ℚ) else if k = 2 then (1/3 : ℚ) else if k = 3 then (2/3 : ℚ) else if k = 4 then (7/8 : ℚ) else if k = 5 then (1 : ℚ) else 1

lemma e934_t4_setup {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (E : Finset (Sym2 V))
    (hE : ∀ f ∈ E, f ∈ G.edgeSet) (hne : E.Nonempty) :
    ∃ v j, 1 ≤ j ∧ j ≤ Δ ∧ (∀ x, (e934NH E x).card ≤ j) ∧ (e934NH E v).card = j := by
  haveI : Nonempty V := by
    obtain ⟨f, _⟩ := hne
    induction f using Sym2.ind with
    | h a b => exact ⟨a⟩
  obtain ⟨v, -, hvmax⟩ := exists_max_image univ (fun x => (e934NH E x).card) univ_nonempty
  refine ⟨v, (e934NH E v).card, ?_, ?_, fun x => hvmax x (mem_univ _), rfl⟩
  · obtain ⟨f, hf⟩ := hne
    induction f using Sym2.ind with
    | h a b =>
      have hb : b ∈ e934NH E a := mem_e934NH.2 hf
      have := hvmax a (mem_univ _)
      have : 0 < (e934NH E a).card := card_pos.2 ⟨b, hb⟩
      omega
  · calc (e934NH E v).card ≤ (G.neighborFinset v).card :=
          card_le_card (fun y hy => (G.mem_neighborFinset _ _).2 (e934NH_adj hE hy))
      _ = G.degree v := card_neighborFinset_eq_degree _ _
      _ ≤ Δ := hΔ v

/-- **Theorem R6.2 (Lean).** At `t = 4` and `Δ ≤ 5`, every clique of `L(G)^4` has at most
`572` edges; it has at most `Δ^4` edges, and fewer than `Δ^4` when `Δ ≥ 2`. -/
theorem e934_t4_le_572 {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ5 : Δ ≤ 5)
    (E : Finset (Sym2 V)) (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (hcl : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → ∃ x ∈ f, ∃ y ∈ f', ∃ p : G.Walk x y, p.length + 1 ≤ 4) :
    E.card ≤ 572 ∧ E.card ≤ Δ ^ 4 ∧ (2 ≤ Δ → E.card < Δ ^ 4) := by
  have hcl' : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → ∃ x ∈ f, ∃ y ∈ f', ∃ p : G.Walk x y, p.length ≤ 2 + 1 := by
    intro f hf f' hf' hne
    obtain ⟨x, hx, y, hy, p, hp⟩ := hcl f hf f' hf' hne
    exact ⟨x, hx, y, hy, p, by omega⟩
  rcases E.eq_empty_or_nonempty with h0 | hne
  · subst h0; simp <;> intro _ <;> positivity
  obtain ⟨v, j, hj1, hjΔ, hj, hv⟩ := e934_t4_setup hΔ E hE hne
  have hj5 : j ≤ 5 := hjΔ.trans hΔ5
  interval_cases j
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yA1 (0 : ℚ) (1 : ℚ)
      (fun k => by unfold e934yA1; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yA1]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yA1, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 2 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 2 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 8 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 8 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 44 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 44 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 158 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 158 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 422 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 422 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yA2 (1/2 : ℚ) (1/2 : ℚ)
      (fun k => by unfold e934yA2; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yA2]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yA2, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 10 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 10 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 53 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 53 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 186 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 186 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 487 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 487 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yA3 (2/5 : ℚ) (4/5 : ℚ)
      (fun k => by unfold e934yA3; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yA3]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yA3, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 55 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 55 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 192 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 192 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 500 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 500 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yA4 (1/2 : ℚ) (11/18 : ℚ)
      (fun k => by unfold e934yA4; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yA4]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yA4, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 215 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 215 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 553 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 553 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yA5 (6/13 : ℚ) (9/13 : ℚ)
      (fun k => by unfold e934yA5; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yA5]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yA5, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 573 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 573 by linarith)
      exact ⟨by omega, by norm_num <;> omega, by norm_num <;> omega⟩
/-- **Theorem R6.1 at `(t, Δ) = (4, ≤ 5)` (Lean).** The weights of Theorem R6.1
(`α = 1/2`, `γ = 1`) give `|E| ≤ 585`. -/
theorem e934_t4_le_585 {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ5 : Δ ≤ 5)
    (E : Finset (Sym2 V)) (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (hcl : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → ∃ x ∈ f, ∃ y ∈ f', ∃ p : G.Walk x y, p.length + 1 ≤ 4) :
    E.card ≤ 585 := by
  have hcl' : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → ∃ x ∈ f, ∃ y ∈ f', ∃ p : G.Walk x y, p.length ≤ 2 + 1 := by
    intro f hf f' hf' hne
    obtain ⟨x, hx, y, hy, p, hp⟩ := hcl f hf f' hf' hne
    exact ⟨x, hx, y, hy, p, by omega⟩
  rcases E.eq_empty_or_nonempty with h0 | hne
  · subst h0; simp <;> intro _ <;> positivity
  obtain ⟨v, j, hj1, hjΔ, hj, hv⟩ := e934_t4_setup hΔ E hE hne
  have hj5 : j ≤ 5 := hjΔ.trans hΔ5
  interval_cases j
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yB1 (1/2 : ℚ) (1 : ℚ)
      (fun k => by unfold e934yB1; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yB1]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yB1, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 2 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 2 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 8 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 8 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 48 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 48 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 171 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 171 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 454 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 454 by linarith)
      omega
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yB2 (1/2 : ℚ) (1 : ℚ)
      (fun k => by unfold e934yB2; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yB2]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yB2, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 10 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 10 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 53 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 53 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 186 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 186 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 487 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 487 by linarith)
      omega
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yB3 (1/2 : ℚ) (1 : ℚ)
      (fun k => by unfold e934yB3; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yB3]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yB3, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 58 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 58 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 200 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 200 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 520 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 520 by linarith)
      omega
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yB4 (1/2 : ℚ) (1 : ℚ)
      (fun k => by unfold e934yB4; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yB4]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yB4, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 215 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 215 by linarith)
      omega
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 553 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 553 by linarith)
      omega
  · have h := e934_root_bound (n := 2) hΔ E hE hcl' v hj hv e934yB5 (1/2 : ℚ) (1 : ℚ)
      (fun k => by unfold e934yB5; split_ifs <;> norm_num)
      (fun a b ha hb hab => by interval_cases a <;> interval_cases b <;> (revert hab; norm_num [e934yB5]))
      (fun k m hk hm => by interval_cases k <;> interval_cases m <;> norm_num [e934yB5, max_def])
      (by norm_num) (by norm_num) (by norm_num)
    interval_cases Δ
    · norm_num [sum_range_succ] at h
      have h2 : E.card < 586 := by
        first
        | omega
        | exact_mod_cast (show (E.card : ℚ) < 586 by linarith)
      omega

end R6f

end SimpleGraph
