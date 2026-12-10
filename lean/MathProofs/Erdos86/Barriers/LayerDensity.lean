import MathProofs.Erdos86.Barriers.LayerSeed
import Mathlib.Algebra.Order.Chebyshev

/-!
# PROOF.md, Theorem 3: the alternating-layer seed under deletions and additions

We prove `Theorem3_density`: for the alternating-layer seed `S` and every square-free `G ⊆ Q_n`,
`ρ(G) ≤ 1/2 − δ + 1/n + √(2δ)` with `δ = |S \ G| / (n 2^{n-1})`.

Following PROOF.md: write `A = |G \ S|` for the additions, `R = |S \ G|` for the deletions and
`a_v` for the number of additions at the vertex `v`. Two distinct additions at a common vertex
lie in a single discarded transition and span a square whose other two edges are seed edges; as
`G` is square-free one of those is deleted. Encoding each ordered pair of such additions by that
deleted edge, the other direction of the square and an orientation bit is injective, so
`Σ_v a_v (a_v − 1) ≤ 2 n R`. With `Σ_v a_v = 2A` and Cauchy–Schwarz over the `2^n` vertices this
gives `A² ≤ 2^{n-1} (A + n R)`, hence `A ≤ 2^{n-1} + √(2 R n 2^{n-1})`, which is the stated bound.
(The argument in fact gives `√δ` in place of `√(2δ)`; we prove the statement as claimed.)
-/

namespace MathProofs.Erdos86.Barriers

open Finset

section Counting

variable {n : ℕ}

/-- The added (non-seed) edges of `G` incident to the vertex `v`. -/
def incAdded (p : ℕ) (G : Finset (Fin n × Finset (Fin n))) (v : Finset (Fin n)) :
    Finset (Fin n × Finset (Fin n)) :=
  (G \ layerSeed n p).filter (fun e => e.2 = v ∨ insert e.1 e.2 = v)

/-- Code of an ordered pair `(e, e')` of distinct additions at the vertex `v`: a deleted seed edge
of the square spanned by `e` and `e'`, the other direction of that square, and an orientation
bit. -/
def pairCode (G : Finset (Fin n × Finset (Fin n)))
    (t : (_ : Finset (Fin n)) × (Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n))) :
    (Fin n × Finset (Fin n)) × Fin n × Bool :=
  if t.2.1.2 = t.1 then
    if (t.2.2.1, insert t.2.1.1 t.1) ∈ G then ((t.2.1.1, insert t.2.2.1 t.1), t.2.2.1, false)
    else ((t.2.2.1, insert t.2.1.1 t.1), t.2.1.1, true)
  else
    if (t.2.1.1, t.2.1.2.erase t.2.2.1) ∈ G then
      ((t.2.2.1, t.2.1.2.erase t.2.2.1), t.2.1.1, false)
    else ((t.2.1.1, t.2.1.2.erase t.2.2.1), t.2.2.1, true)

/-- Left inverse of `pairCode` on ordered pairs of additions at a common vertex. -/
def pairDecode (c : (Fin n × Finset (Fin n)) × Fin n × Bool) :
    (_ : Finset (Fin n)) × (Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n)) :=
  if c.2.1 ∈ c.1.2 then
    if c.2.2 then ⟨c.1.2.erase c.2.1, ((c.2.1, c.1.2.erase c.2.1), (c.1.1, c.1.2.erase c.2.1))⟩
    else ⟨c.1.2.erase c.2.1, ((c.1.1, c.1.2.erase c.2.1), (c.2.1, c.1.2.erase c.2.1))⟩
  else
    if c.2.2 then
      ⟨insert c.1.1 (insert c.2.1 c.1.2), ((c.1.1, insert c.2.1 c.1.2), (c.2.1, insert c.1.1 c.1.2))⟩
    else
      ⟨insert c.2.1 (insert c.1.1 c.1.2), ((c.2.1, insert c.1.1 c.1.2), (c.1.1, insert c.2.1 c.1.2))⟩

theorem up_mem_layerSeed {p : ℕ} {i j : Fin n} {x : Finset (Fin n)} (hij : i ≠ j) (hi : i ∉ x)
    (hj : j ∉ x) (hx : x.card % 2 ≠ p % 2) : (j, insert i x) ∈ layerSeed n p :=
  mk_mem_layerSeed (by simp [Ne.symm hij, hj]) (by rw [card_insert_of_notMem hi]; omega)

/-- Two additions sharing their lower endpoint. -/
theorem pairCode_up {p : ℕ} {G : Finset (Fin n × Finset (Fin n))} (hsf : SquareFree G)
    {i j : Fin n} {x : Finset (Fin n)} (hij : i ≠ j) (hi : i ∉ x) (hj : j ∉ x)
    (hx : x.card % 2 ≠ p % 2) (hiG : (i, x) ∈ G) (hjG : (j, x) ∈ G) :
    pairCode G ⟨x, ((i, x), (j, x))⟩ ∈ (layerSeed n p \ G) ×ˢ (univ ×ˢ univ) ∧
      pairDecode (pairCode G ⟨x, ((i, x), (j, x))⟩) = ⟨x, ((i, x), (j, x))⟩ := by
  have hS1 : (j, insert i x) ∈ layerSeed n p := up_mem_layerSeed hij hi hj hx
  have hS2 : (i, insert j x) ∈ layerSeed n p := up_mem_layerSeed (Ne.symm hij) hj hi hx
  by_cases h : (j, insert i x) ∈ G
  · have h' : (i, insert j x) ∉ G := fun h' => hsf i j x hij hi hj ⟨hiG, hjG, h, h'⟩
    have hc : pairCode G ⟨x, ((i, x), (j, x))⟩ = ((i, insert j x), j, false) := by
      simp [pairCode, h]
    rw [hc]
    exact ⟨by simp [hS2, h'], by simp [pairDecode, erase_insert hj]⟩
  · have hc : pairCode G ⟨x, ((i, x), (j, x))⟩ = ((j, insert i x), i, true) := by
      simp [pairCode, h]
    rw [hc]
    exact ⟨by simp [hS1, h], by simp [pairDecode, erase_insert hi]⟩

/-- Two additions sharing their upper endpoint `insert i x = insert j y`. -/
theorem pairCode_down {p : ℕ} {G : Finset (Fin n × Finset (Fin n))} (hsf : SquareFree G)
    {i j : Fin n} {x y : Finset (Fin n)} (hij : i ≠ j) (hi : i ∉ x) (hj : j ∉ y)
    (hxy : insert i x = insert j y) (hx : x.card % 2 ≠ p % 2) (hiG : (i, x) ∈ G)
    (hjG : (j, y) ∈ G) :
    pairCode G ⟨insert i x, ((i, x), (j, y))⟩ ∈ (layerSeed n p \ G) ×ˢ (univ ×ˢ univ) ∧
      pairDecode (pairCode G ⟨insert i x, ((i, x), (j, y))⟩) = ⟨insert i x, ((i, x), (j, y))⟩ := by
  have hjx : j ∈ x := by
    have : j ∈ insert i x := by rw [hxy]; exact mem_insert_self j y
    rcases mem_insert.1 this with h | h
    · exact absurd h.symm hij
    · exact h
  have hxv : x ≠ insert i x := fun h => hi (h ▸ mem_insert_self i x)
  have hiw : i ∉ x.erase j := fun h => hi (mem_of_mem_erase h)
  have hjw : j ∉ x.erase j := notMem_erase j x
  have hw1 : insert j (x.erase j) = x := insert_erase hjx
  have hw2 : insert i (x.erase j) = y := by rw [← erase_insert_of_ne hij, hxy, erase_insert hj]
  have hwc : (x.erase j).card % 2 = p % 2 := by
    have h1 := card_erase_of_mem hjx
    have hpos : 0 < x.card := card_pos.2 ⟨j, hjx⟩
    omega
  have hS1 : (i, x.erase j) ∈ layerSeed n p := mk_mem_layerSeed hiw hwc
  have hS2 : (j, x.erase j) ∈ layerSeed n p := mk_mem_layerSeed hjw hwc
  have hsq : (i, x.erase j) ∈ G → (j, x.erase j) ∉ G := fun h h' =>
    hsf i j (x.erase j) hij hiw hjw ⟨h, h', by rw [hw2]; exact hjG, by rw [hw1]; exact hiG⟩
  by_cases h : (i, x.erase j) ∈ G
  · have hc : pairCode G ⟨insert i x, ((i, x), (j, y))⟩ = ((j, x.erase j), i, false) := by
      simp [pairCode, hxv, h]
    rw [hc]
    refine ⟨by simp [hS2, hsq h], ?_⟩
    have hd : pairDecode ((j, x.erase j), i, false) =
        ⟨insert i (insert j (x.erase j)), ((i, insert j (x.erase j)), (j, insert i (x.erase j)))⟩ := by
      simp [pairDecode, hiw]
    rw [hd, hw1, hw2]
  · have hc : pairCode G ⟨insert i x, ((i, x), (j, y))⟩ = ((i, x.erase j), j, true) := by
      simp [pairCode, hxv, h]
    rw [hc]
    refine ⟨by simp [hS1, h], ?_⟩
    have hd : pairDecode ((i, x.erase j), j, true) =
        ⟨insert i (insert j (x.erase j)), ((i, insert j (x.erase j)), (j, insert i (x.erase j)))⟩ := by
      simp [pairDecode, hjw]
    rw [hd, hw1, hw2]

theorem pairCode_spec {p : ℕ} {G : Finset (Fin n × Finset (Fin n))} (hG : G ⊆ cubeEdges n)
    (hsf : SquareFree G)
    {t : (_ : Finset (Fin n)) × (Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n))}
    (ht : t ∈ univ.sigma (fun v => (incAdded p G v).offDiag)) :
    pairCode G t ∈ (layerSeed n p \ G) ×ˢ (univ ×ˢ univ) ∧ pairDecode (pairCode G t) = t := by
  obtain ⟨v, ⟨i, x⟩, ⟨j, y⟩⟩ := t
  simp only [mem_sigma, mem_univ, true_and, mem_offDiag, incAdded, mem_filter, mem_sdiff] at ht
  obtain ⟨⟨⟨hiG, hiS⟩, hv1⟩, ⟨⟨hjG, hjS⟩, hv2⟩, hne⟩ := ht
  have hi : i ∉ x := mem_cubeEdges.1 (hG hiG)
  have hj : j ∉ y := mem_cubeEdges.1 (hG hjG)
  have hx : x.card % 2 ≠ p % 2 := fun h => hiS (mk_mem_layerSeed hi h)
  have hy : y.card % 2 ≠ p % 2 := fun h => hjS (mk_mem_layerSeed hj h)
  rcases hv1 with rfl | rfl
  · rcases hv2 with rfl | hv2
    · have hij : i ≠ j := fun h => hne (by rw [h])
      exact pairCode_up hsf hij hi hj hx hiG hjG
    · exfalso
      have := congrArg card hv2
      rw [card_insert_of_notMem hj] at this
      omega
  · rcases hv2 with hv2 | hv2
    · exfalso
      rw [hv2, card_insert_of_notMem hi] at hy
      omega
    · have hij : i ≠ j := by
        rintro rfl
        apply hne
        have : x = y := by rw [← erase_insert hi, ← hv2, erase_insert hj]
        rw [this]
      exact pairCode_down hsf hij hi hj hv2.symm hx hiG hjG

/-- Ordered pairs of distinct additions at a common vertex number at most `2 n R`. -/
theorem sum_card_offDiag_incAdded_le {p : ℕ} {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    ∑ v : Finset (Fin n), (incAdded p G v).offDiag.card ≤ (layerSeed n p \ G).card * (n * 2) := by
  rw [← card_sigma]
  calc _ ≤ ((layerSeed n p \ G) ×ˢ ((univ : Finset (Fin n)) ×ˢ (univ : Finset Bool))).card := by
        apply card_le_card_of_injOn (pairCode G)
        · intro t ht
          exact mem_coe.2 (pairCode_spec hG hsf (mem_coe.1 ht)).1
        · intro t ht t' ht' h
          calc t = pairDecode (pairCode G t) := (pairCode_spec hG hsf (mem_coe.1 ht)).2.symm
            _ = pairDecode (pairCode G t') := by rw [h]
            _ = t' := (pairCode_spec hG hsf (mem_coe.1 ht')).2
    _ = (layerSeed n p \ G).card * (n * 2) := by simp [card_product]

/-- Handshake: every addition has two endpoints. -/
theorem sum_card_incAdded {p : ℕ} {G : Finset (Fin n × Finset (Fin n))} (hG : G ⊆ cubeEdges n) :
    ∑ v : Finset (Fin n), (incAdded p G v).card = 2 * (G \ layerSeed n p).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Finset (Fin n)))) (t := G \ layerSeed n p)
    (r := fun (v : Finset (Fin n)) (e : Fin n × Finset (Fin n)) => e.2 = v ∨ insert e.1 e.2 = v)
  have h1 : ∀ v, incAdded p G v = (G \ layerSeed n p).bipartiteAbove
      (fun (v : Finset (Fin n)) (e : Fin n × Finset (Fin n)) => e.2 = v ∨ insert e.1 e.2 = v) v :=
    fun v => rfl
  simp only [h1]
  rw [h]
  have h2 : ∀ e ∈ G \ layerSeed n p, ((univ : Finset (Finset (Fin n))).bipartiteBelow
      (fun (v : Finset (Fin n)) (e : Fin n × Finset (Fin n)) => e.2 = v ∨ insert e.1 e.2 = v)
      e).card = 2 := by
    intro e he
    have he1 : e.1 ∉ e.2 := mem_cubeEdges.1 (hG (mem_sdiff.1 he).1)
    have : (univ : Finset (Finset (Fin n))).bipartiteBelow
        (fun (v : Finset (Fin n)) (e : Fin n × Finset (Fin n)) => e.2 = v ∨ insert e.1 e.2 = v) e =
        {e.2, insert e.1 e.2} := by
      ext v
      simp only [bipartiteBelow, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    rw [this, card_pair]
    intro h
    exact he1 (h ▸ mem_insert_self e.1 e.2)
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- The quadratic inequality `A² ≤ 2^{n-1} (n R + A)` for the additions to the layer seed. -/
theorem added_sq_le {p : ℕ} (hn : 0 < n) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    (G \ layerSeed n p).card ^ 2 ≤
      2 ^ (n - 1) * (n * (layerSeed n p \ G).card + (G \ layerSeed n p).card) := by
  have hoff := sum_card_offDiag_incAdded_le (p := p) hG hsf
  set A := (G \ layerSeed n p).card
  set R := (layerSeed n p \ G).card
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Finset (Fin n))))
    (f := fun v => (incAdded p G v).card)
  rw [sum_card_incAdded hG] at hcs
  have hsq : ∀ v : Finset (Fin n), (incAdded p G v).card ^ 2 =
      (incAdded p G v).offDiag.card + (incAdded p G v).card := by
    intro v
    rw [offDiag_card, sq]
    have : (incAdded p G v).card ≤ (incAdded p G v).card * (incAdded p G v).card :=
      Nat.le_mul_self _
    omega
  rw [sum_congr rfl (fun v _ => hsq v), sum_add_distrib, sum_card_incAdded hG] at hcs
  have hcard : (univ : Finset (Finset (Fin n))).card = 2 * 2 ^ (n - 1) := by
    rw [card_univ, Fintype.card_finset, Fintype.card_fin, ← pow_succ']
    congr 1
    omega
  rw [hcard] at hcs
  have h4 : 4 * A ^ 2 ≤ 4 * (2 ^ (n - 1) * (n * R + A)) := by
    calc 4 * A ^ 2 = (2 * A) ^ 2 := by ring
      _ ≤ 2 * 2 ^ (n - 1) * (∑ v : Finset (Fin n), (incAdded p G v).offDiag.card + 2 * A) := hcs
      _ ≤ 2 * 2 ^ (n - 1) * (R * (n * 2) + 2 * A) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hoff _)
      _ = 4 * (2 ^ (n - 1) * (n * R + A)) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

end Counting

/-- The real-arithmetic step: from `g + r = s + a`, `2s = N m` and `a² ≤ m (N r + a)`,
`g / (N m) ≤ 1/2 − r/(N m) + 1/N + √(2 r/(N m))`. -/
theorem layer_density_arith (N m g s r a : ℝ) (hN : 0 < N) (hm : 0 < m) (hr : 0 ≤ r)
    (hgs : g + r = s + a) (hs : 2 * s = N * m) (ha : a ^ 2 ≤ m * (N * r + a)) :
    g / (N * m) ≤ 1 / 2 - r / (N * m) + 1 / N + Real.sqrt (2 * (r / (N * m))) := by
  have hD : 0 < N * m := mul_pos hN hm
  have hsq : N * m * Real.sqrt (2 * (r / (N * m))) = Real.sqrt (2 * r * (N * m)) := by
    have : 2 * r * (N * m) = (N * m) ^ 2 * (2 * (r / (N * m))) := by
      field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD.le]
  have key : a ≤ m + N * m * Real.sqrt (2 * (r / (N * m))) := by
    rw [hsq]
    rcases le_or_gt a m with h | h
    · have : 0 ≤ Real.sqrt (2 * r * (N * m)) := Real.sqrt_nonneg _
      linarith
    · have h1 : (a - m) ^ 2 ≤ 2 * r * (N * m) := by
        have hmn : m * (N * r) ≤ 2 * r * (N * m) := by nlinarith [mul_nonneg hm.le (mul_nonneg hN.le hr)]
        nlinarith [mul_pos hm (sub_pos.2 h)]
      have h2 : a - m ≤ Real.sqrt (2 * r * (N * m)) :=
        le_trans (le_abs_self _) (Real.abs_le_sqrt h1)
      linarith
  rw [div_le_iff₀ hD]
  have e : (1 / 2 - r / (N * m) + 1 / N + Real.sqrt (2 * (r / (N * m)))) * (N * m) =
      N * m / 2 - r + m + N * m * Real.sqrt (2 * (r / (N * m))) := by
    field_simp
  rw [e]
  linarith

/-- **PROOF.md, Theorem 3, density bound**: for the alternating-layer seed and every square-free
`G ⊆ Q_n`, `ρ(G) ≤ 1/2 − δ + 1/n + √(2δ)`. -/
theorem layerSeed_density : Theorem3_density := by
  intro n p hn G hG hsf
  have hD : (0 : ℝ) < (n : ℝ) * 2 ^ (n - 1) := by positivity
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · -- `n = 1`: the density is at most `1` and the right side is at least `3/2`.
    have hn1 : n = 1 := by omega
    subst hn1
    have hδ0 : 0 ≤ deletionFraction (layerSeed 1 p) G := by
      unfold deletionFraction; positivity
    have hδ1 : deletionFraction (layerSeed 1 p) G ≤ 1 := by
      unfold deletionFraction
      rw [div_le_one hD]
      have : (layerSeed 1 p \ G).card ≤ (cubeEdges 1).card :=
        card_le_card (fun e he => filter_subset _ _ (mem_sdiff.1 he).1)
      rw [card_cubeEdges] at this
      exact_mod_cast this
    have hρ : density G ≤ 1 := by
      unfold density
      rw [div_le_one hD]
      have := card_le_card hG
      rw [card_cubeEdges] at this
      exact_mod_cast this
    have hroot : deletionFraction (layerSeed 1 p) G ≤
        Real.sqrt (2 * deletionFraction (layerSeed 1 p) G) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [this]
    linarith
  · have hgs : ((G.card : ℕ) : ℝ) + ((layerSeed n p \ G).card : ℕ) =
        ((layerSeed n p).card : ℕ) + ((G \ layerSeed n p).card : ℕ) := by
      have h1 := card_inter_add_card_sdiff G (layerSeed n p)
      have h2 := card_inter_add_card_sdiff (layerSeed n p) G
      rw [inter_comm] at h1
      exact_mod_cast (by omega : G.card + (layerSeed n p \ G).card =
        (layerSeed n p).card + (G \ layerSeed n p).card)
    have hs : 2 * (((layerSeed n p).card : ℕ) : ℝ) = (n : ℝ) * 2 ^ (n - 1) := by
      have := layerSeed_half n p h2
      rw [card_cubeEdges] at this
      exact_mod_cast this
    have ha : (((G \ layerSeed n p).card : ℕ) : ℝ) ^ 2 ≤
        2 ^ (n - 1) * ((n : ℝ) * ((layerSeed n p \ G).card : ℕ) + ((G \ layerSeed n p).card : ℕ)) := by
      exact_mod_cast added_sq_le hn hG hsf
    have := layer_density_arith (n : ℝ) (2 ^ (n - 1)) _ _ _ _ (by positivity) (by positivity)
      (by positivity) hgs hs ha
    exact this

end MathProofs.Erdos86.Barriers
