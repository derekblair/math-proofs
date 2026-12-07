/-
Erdős #934, elementary small-Δ bound (round 16).

For a finite simple graph `G` with maximum degree `≤ Δ`, a set `E` of edges whose members are
pairwise at line-graph distance `≤ t` (the `t`-strong-clique condition; for edges `e ≠ f` the
line-graph distance is `1 + min_{x∈e, y∈f} d_G(x,y)`) satisfies
  `|E| ≤ 1 + 2 * Σ_{k<t} (Δ-1)^(k+1)`.
Consequently at `t = 4` no such `E` has `|E| > Δ^4` when `Δ ≤ 4` (ratio `> 1` impossible).
We only need the condition relative to one fixed edge `e = s(a,b) ∈ E`.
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

end SimpleGraph
