import MathProofs.Erdos86.Barriers.BlockingSquares

/-!
# PROOF.md Theorem 1: stability of affine odd-square seeds

`affine_stability : Theorem1` proves the `Statements.lean` proposition as stated there. Let `a` be
a tournament matrix over `F₂`, `b` arbitrary, `S = S(a, b)` the affine seed, and `G ⊆ Q_n`
square-free. Write `m = 2^{n-1}`, `R = |S \ G|`, `O_i = {j : a_{ij} = 1}`, `d_i = |O_i|` and
`f_j(x) = b_j + Σ_{k ∈ x} a_{jk}`. Then `ρ(G) ≤ 1/2 − δ + 67/n + √(32 δ)` with `δ = R/(nm)`.

The proof follows PROOF.md's decomposition of the added edges `G \ S` into easy and hard ones.
The out-neighbourhoods `O_i` form a blocker system (`isBlockerSystem_outNbrs`), so blocking,
charging, the one-direction easy count and the seed size come from `BlockingSquares`. Two steps
take a different route from PROOF.md; the bound proved is the stated one.

* Easy edges (`card_easy_le`): call `(i, x)` easy when `16 k(i, x) ≤ d_i`, where `k(i, x)` is the
  number of `j ∈ O_i` with `f_j(x) = 1`. At most `16 · 2^n` edges of `Q_n` are easy. The
  one-direction bound `#easy_i · 16^{d_i} ≤ 15^{d_i} · 2^n` is summed with the Kraft-type
  inequality `Σ_i 15^{d_i} 16^{n−1−d_i} ≤ 16^n` (`TournamentCounting`); this replaces PROOF.md's
  sorted-outdegree geometric series.
* Hard edges (`card_hard_sq_le`): the quadratic mass bound
  `(Σ_i A_i)^2 ≤ m Σ_i (2 d_i + 1) A_i` of `TournamentCounting`, with charging, gives
  `|H|^2 ≤ 32 m (n − 1) R`. This replaces PROOF.md's sorted filling argument
  (`X < 2 + √(32 R (n − 1)/m)`).
* Assembly (`stability_arith`): `|G| = |S| − R + |easy| + |H|` and `2 |S| ≤ (n + 1) m`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace AffineStability

open TournamentCounting BlockingSquares

variable {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}

/-- The out-neighbourhoods of a tournament form a blocker system. -/
theorem isBlockerSystem_outNbrs (ha : IsTournament a) : IsBlockerSystem a (outNbrs a) where
  diag := ha.1
  out _ _ hj := mem_outNbrs.1 hj
  back _ _ hj := eq_zero_of_eq_one ha (mem_outNbrs.1 hj)

/-- A tournament induces a tournament on every out-neighbourhood. -/
theorem inducesTournament_outNbrs (ha : IsTournament a) (i : Fin n) :
    InducesTournament a (outNbrs a i) :=
  fun j _ k _ hjk => ha.2 j k hjk

/-! ### Easy edges -/

/-- **Easy edges.** At most `16 · 2^n` edges of `Q_n` are easy. -/
theorem card_easy_le (ha : IsTournament a) (b : Fin n → ZMod 2) (hn : 0 < n) :
    ((cubeEdges n).filter (IsEasy a b (outNbrs a))).card ≤ 16 * 2 ^ n := by
  set E := (cubeEdges n).filter (IsEasy a b (outNbrs a)) with hE
  have hdir : ∀ i, (univ.filter fun x : Finset (Fin n) => (i, x) ∈ E).card * 16 ^ (n - 1) ≤
      2 ^ n * (15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card)) := by
    intro i
    have hfilter : (univ.filter fun x : Finset (Fin n) => (i, x) ∈ E) =
        univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (outNbrs a) (i, x) := by
      ext x
      simp only [hE, mem_filter, mem_univ, true_and, mem_cubeEdges]
    rw [hfilter]
    have h1 :=
      card_easy_dir_mul_le (isBlockerSystem_outNbrs ha) b i (inducesTournament_outNbrs ha i)
    have hd := card_outNbrs_le ha i
    set c := (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (outNbrs a) (i, x)).card
    set d := (outNbrs a i).card
    calc c * 16 ^ (n - 1) = c * 16 ^ d * 16 ^ (n - 1 - d) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hd]
      _ ≤ 15 ^ d * 2 ^ n * 16 ^ (n - 1 - d) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ n * (15 ^ d * 16 ^ (n - 1 - d)) := by ring
  have hkraft : ∑ i, 15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card) ≤ 16 ^ n :=
    sum_pow_mul_pow_le ha 15
  have h16 : (16 : ℕ) ^ n = 16 * 16 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : E.card * 16 ^ (n - 1) ≤ 16 * 2 ^ n * 16 ^ (n - 1) := by
    rw [card_eq_sum_dir, sum_mul]
    calc ∑ i, (univ.filter fun x : Finset (Fin n) => (i, x) ∈ E).card * 16 ^ (n - 1)
        ≤ ∑ i, 2 ^ n * (15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card)) :=
          sum_le_sum fun i _ => hdir i
      _ = 2 ^ n * ∑ i, 15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card) := by
          rw [mul_sum]
      _ ≤ 2 ^ n * 16 ^ n := Nat.mul_le_mul_left _ hkraft
      _ = 16 * 2 ^ n * 16 ^ (n - 1) := by rw [h16]; ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-! ### Hard edges -/

/-- **Hard additions.** The added edges that are not easy satisfy
`|H|^2 ≤ 2^{n-1} · 32 (n − 1) R`. -/
theorem card_hard_sq_le (ha : IsTournament a) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    ((G \ affineSeed a b).filter fun e => ¬ IsEasy a b (outNbrs a) e).card ^ 2 ≤
      2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card)) := by
  set H := (G \ affineSeed a b).filter fun e => ¬ IsEasy a b (outNbrs a) e with hH
  set A : Fin n → ℕ := fun i => (H.filter fun e => e.1 = i).card with hAdef
  have hHG : H ⊆ cubeEdges n := (filter_subset _ _).trans (sdiff_subset.trans hG)
  have hA : ∀ i, A i ≤ 2 ^ (n - 1) := fun i => card_filter_fst_eq_le hHG i
  have hHsum : H.card = ∑ i, A i :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun e _ => mem_coe.2 (mem_univ _)
  have hweighted : ∑ i, (2 * (outNbrs a i).card + 1) * A i =
      ∑ e ∈ H, (2 * (outNbrs a e.1).card + 1) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) fun e _ => mem_univ _]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, smul_eq_mul, mul_comm]
  calc H.card ^ 2 = (∑ i, A i) ^ 2 := by rw [hHsum]
    _ ≤ 2 ^ (n - 1) * ∑ i, (2 * (outNbrs a i).card + 1) * A i := sq_sum_le ha A hA
    _ = 2 ^ (n - 1) * ∑ e ∈ H, (2 * (outNbrs a e.1).card + 1) := by rw [hweighted]
    _ ≤ 2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card)) :=
        Nat.mul_le_mul_left _ (sum_hard_weight_le (isBlockerSystem_outNbrs ha) hG hsf)

/-! ### Assembly -/

/-- The real-number arithmetic of the final step. -/
theorem stability_arith (N m g s r e h : ℝ) (hN : 0 < N) (hm : 0 < m)
    (hgs : g + r = s + e + h) (hs : 2 * s ≤ (N + 1) * m) (he : e ≤ 32 * m)
    (hh : h ^ 2 ≤ 32 * r * (N * m)) :
    g / (N * m) ≤ 1 / 2 - r / (N * m) + 67 / N + Real.sqrt (32 * (r / (N * m))) := by
  have hD : 0 < N * m := mul_pos hN hm
  have hsqrt : h / (N * m) ≤ Real.sqrt (32 * (r / (N * m))) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc h ^ 2 ≤ 32 * r * (N * m) := hh
      _ = 32 * (r / (N * m)) * (N * m) ^ 2 := by field_simp
  have key : g / (N * m) ≤ 1 / 2 - r / (N * m) + 67 / N + h / (N * m) := by
    rw [div_le_iff₀ hD]
    have hexp : (1 / 2 - r / (N * m) + 67 / N + h / (N * m)) * (N * m) =
        N * m / 2 - r + 67 * m + h := by
      field_simp
    rw [hexp]
    nlinarith
  linarith

end AffineStability

open AffineStability TournamentCounting BlockingSquares in
/-- **PROOF.md, Theorem 1.** For every affine odd-square seed `S = S(a, b)` (`a` a tournament)
and every square-free `G ⊆ Q_n`, `ρ(G) ≤ 1/2 − δ + 67/n + √(32 δ)` with
`δ = |S \ G| / (n 2^{n-1})`. -/
theorem affine_stability : Theorem1 := by
  intro n a b hn ha G hG hsf
  have h1 := card_inter_add_card_sdiff G (affineSeed a b)
  have h2 := card_inter_add_card_sdiff (affineSeed a b) G
  have h3 := card_filter_add_card_filter_not (s := G \ affineSeed a b) (IsEasy a b (outNbrs a))
  rw [inter_comm] at h1
  set S := affineSeed a b with hS
  set E := (G \ S).filter (IsEasy a b (outNbrs a)) with hE
  set H := (G \ S).filter fun e => ¬ IsEasy a b (outNbrs a) e with hH
  have hm : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hgs : ((G.card : ℕ) : ℝ) + ((S \ G).card : ℕ) =
      ((S.card : ℕ) : ℝ) + ((E.card : ℕ) : ℝ) + ((H.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : G.card + (S \ G).card = S.card + E.card + H.card)
  have hs : 2 * ((S.card : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ (n - 1) := by
    exact_mod_cast two_mul_card_affineSeed_le ha.1 (card_filter_outNbrs_eq_empty_le_one ha) b
  have he : ((E.card : ℕ) : ℝ) ≤ 32 * 2 ^ (n - 1) := by
    have h1 : E.card ≤ ((cubeEdges n).filter (IsEasy a b (outNbrs a))).card :=
      card_le_card (filter_subset_filter _ (sdiff_subset.trans hG))
    have h2 := card_easy_le ha b hn
    have h3 : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    exact_mod_cast (by omega : E.card ≤ 32 * 2 ^ (n - 1))
  have hh : ((H.card : ℕ) : ℝ) ^ 2 ≤
      32 * (((S \ G).card : ℕ) : ℝ) * ((n : ℝ) * 2 ^ (n - 1)) := by
    have h1 : H.card ^ 2 ≤ 2 ^ (n - 1) * (32 * ((n - 1) * (S \ G).card)) :=
      card_hard_sq_le (b := b) ha hG hsf
    have h2 : (n - 1) * (S \ G).card ≤ n * (S \ G).card :=
      Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    have h3 : H.card ^ 2 ≤ 32 * (S \ G).card * (n * 2 ^ (n - 1)) := by
      calc H.card ^ 2 ≤ 2 ^ (n - 1) * (32 * ((n - 1) * (S \ G).card)) := h1
        _ ≤ 2 ^ (n - 1) * (32 * (n * (S \ G).card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 32 * (S \ G).card * (n * 2 ^ (n - 1)) := by ring
    exact_mod_cast h3
  exact stability_arith (n : ℝ) (2 ^ (n - 1)) _ _ _ _ _ hN hm hgs hs he hh

end MathProofs.Erdos86.Barriers
