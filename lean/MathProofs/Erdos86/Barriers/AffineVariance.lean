import MathProofs.Erdos86.Barriers.SquareFreeAffine

/-!
# Pairwise independence for square-free affine seeds, with deletions

The counting steps of PROOF.md Theorem 6. Let `a` have zero diagonal, let `S = S(a, b)` be
square-free, and let `G ⊆ Q_n` be square-free. Write `m = 2^{n-1}` and `R = |S \ G|`.

* Non-constant out-neighbours (`ncOut a i`): the non-constant `j` with `a_{ij} = 1` and
  `a_{ji} = 0`, PROOF.md's `O_i`. They form a blocker system. Put `d_i = |ncOut a i|`; the
  blockers of `(i, x)` are the `j ∈ ncOut a i` with `f_j(x) = 1`, and `Y_i(x)` counts them.
* Signs (`formSign`): `ε_j(x) = 1` if `f_j(x) = 1` and `−1` otherwise, so that
  `2 Y − |O| = Σ_{j ∈ O} ε_j` (`two_mul_card_filter_sub`).
* Pairwise independence (`sum_formSign_mul_le`): for distinct non-constant `j, k`,
  `Σ_x ε_j(x) ε_k(x) ≤ 0`. If the coefficient rows of `j` and `k` differ in a bit `l`, flipping
  bit `l` negates the summand, so the sum is `0`. If they agree, the zero diagonal gives
  `a_{jk} = a_{kj} = 0`, the forms are complementary, and the sum is `−2^n`. This is PROOF.md's
  "covariance zero, or `−1/4` for complements".
* Variance (`sum_sq_le`): for a set `O` of non-constant directions,
  `Σ_x (2 Y(x) − |O|)^2 ≤ |O| 2^n`, i.e. `Var(Y) ≤ |O|/4`.
* Chebyshev (`card_lowBlockers_mul_le`): `#{x ∌ i | 4 Y_i(x) ≤ d_i} · d_i ≤ 4 m`, PROOF.md's
  `Pr[Y_i ≤ d_i/4] ≤ 4/d_i`.
* High directions (`card_high_mul_le`): fix `K`, and let `H` count the additions in non-constant
  directions with `d_i ≥ K`. An addition `e` with `4 Y(e) ≤ d_i` lies in the Chebyshev set of its
  direction; every other one has `K < 4 k(e)` blockers, and charging bounds `Σ k(e)`. So
  `K H ≤ 4 n m + 4 (n − 1) R`.
* Low directions (`card_low_sq_le`): let `L` count the additions in non-constant directions with
  `d_i < K`, and `l_v` those at the vertex `v`. No two of them at `v` are unlinked (complements);
  the ordered asymmetric pairs number at most `2 Σ d_i ≤ 2 K l_v` (`card_offDiag_le`); and the
  linked pairs need a deleted edge each (`CompleteBlocks.sum_card_linkedAt_le`). Cauchy–Schwarz
  over the `2^n` vertices then gives `L^2 ≤ m (n R + (2K + 1) L)`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace AffineVariance

open TransitiveExact TournamentCounting BlockingSquares CompleteBlocks SquareFreeAffine

variable {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {G : Finset (Fin n × Finset (Fin n))}

/-! ### Non-constant out-neighbours -/

/-- The non-constant asymmetric out-neighbours of `i` (PROOF.md Theorem 6's `O_i`). -/
def ncOut (a : Fin n → Fin n → ZMod 2) (i : Fin n) : Finset (Fin n) :=
  (asymOut a i).filter fun j => outNbrs a j ≠ ∅

/-- `j ∈ O_i` when `a_{ij} = 1`, `a_{ji} = 0` and `j` is non-constant. -/
theorem mem_ncOut {i j : Fin n} : j ∈ ncOut a i ↔ a i j = 1 ∧ a j i = 0 ∧ outNbrs a j ≠ ∅ := by
  simp [ncOut, mem_asymOut, and_assoc]

/-- The sets `O_i` form a blocker system. -/
theorem isBlockerSystem_ncOut (hdiag : ∀ k, a k k = 0) : IsBlockerSystem a (ncOut a) where
  diag := hdiag
  out _ _ hj := (mem_ncOut.1 hj).1
  back _ _ hj := (mem_ncOut.1 hj).2.1

/-! ### Signs of forms -/

/-- The sign `ε_j(x)` of the form `f_j` at `x`: `1` if `f_j(x) = 1`, and `−1` otherwise. -/
def formSign (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (j : Fin n)
    (x : Finset (Fin n)) : ℤ :=
  if b j + linForm (a j) x = 1 then 1 else -1

/-- `ε_j(x)^2 = 1`. -/
theorem formSign_mul_self (j : Fin n) (x : Finset (Fin n)) :
    formSign a b j x * formSign a b j x = 1 := by
  unfold formSign
  split_ifs <;> norm_num

/-- Two distinct elements of `F₂` sum to `1`. -/
theorem zmod2_add_eq_one_of_ne {u w : ZMod 2} (h : u ≠ w) : u + w = 1 := by
  revert u w
  decide

/-- Adding `p` and `q` with `p + q = 1` to two values negates the product of their signs. -/
theorem sign_mul_flip (u w p q : ZMod 2) (h : p + q = 1) :
    ((if u + p = 1 then (1 : ℤ) else -1) * if w + q = 1 then 1 else -1) =
      -((if u = 1 then (1 : ℤ) else -1) * if w = 1 then 1 else -1) := by
  revert u w p q
  decide

/-- Complementary values have signs with product `−1`. -/
theorem sign_mul_of_add_eq_one (u w : ZMod 2) (h : u + w = 1) :
    ((if u = 1 then (1 : ℤ) else -1) * if w = 1 then 1 else -1) = -1 := by
  revert u w
  decide

/-- A function on the vertices that changes sign when bit `l` flips sums to zero. -/
theorem sum_eq_zero_of_flip {g : Finset (Fin n) → ℤ} (l : Fin n)
    (hg : ∀ x, g (flipCoord l x) = -g x) : ∑ x, g x = 0 := by
  have h : ∑ x, g (flipCoord l x) = ∑ x, g x :=
    Fintype.sum_equiv ⟨flipCoord l, flipCoord l, flip_flip l, flip_flip l⟩ _ _ fun _ => rfl
  simp only [hg, sum_neg_distrib] at h
  linarith

/-- **Pairwise independence.** For distinct non-constant directions `j, k` of a square-free seed,
`Σ_x ε_j(x) ε_k(x) ≤ 0`. -/
theorem sum_formSign_mul_le (hdiag : ∀ k, a k k = 0) (hsfS : SquareFree (affineSeed a b))
    {j k : Fin n} (hjk : j ≠ k) (hj : outNbrs a j ≠ ∅) (hk : outNbrs a k ≠ ∅) :
    ∑ x : Finset (Fin n), formSign a b j x * formSign a b k x ≤ 0 := by
  by_cases hrow : ∃ l, a j l ≠ a k l
  · obtain ⟨l, hl⟩ := hrow
    refine (sum_eq_zero_of_flip l fun x => ?_).le
    unfold formSign
    rw [linForm_flip, linForm_flip, ← add_assoc, ← add_assoc]
    exact sign_mul_flip _ _ _ _ (zmod2_add_eq_one_of_ne hl)
  · have hrow' : ∀ l, a j l = a k l := fun l => not_not.mp fun h => hrow ⟨l, h⟩
    have h1 : a j k = 0 := by rw [hrow' k, hdiag k]
    have h2 : a k j = 0 := by rw [← hrow' j, hdiag j]
    have hc := add_eq_one_of_squareFree hdiag hsfS hjk h1 h2 hj hk
    have hneg : ∀ x, formSign a b j x * formSign a b k x = -1 := fun x =>
      sign_mul_of_add_eq_one _ _ (hc x)
    rw [sum_congr rfl fun x _ => hneg x, sum_const, smul_neg, nsmul_eq_mul, mul_one,
      neg_nonpos]
    exact Nat.cast_nonneg _

/-! ### Variance and Chebyshev -/

/-- `2 Y(x) − |O| = Σ_{j ∈ O} ε_j(x)`, where `Y(x)` counts the `j ∈ O` with `f_j(x) = 1`. -/
theorem two_mul_card_filter_sub (O : Finset (Fin n)) (x : Finset (Fin n)) :
    2 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) - O.card =
      ∑ j ∈ O, formSign a b j x := by
  have hsplit := card_filter_add_card_filter_not (s := O) (fun j => b j + linForm (a j) x = 1)
  have hcast : (O.card : ℤ) = ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) +
      ((O.filter fun j => ¬ b j + linForm (a j) x = 1).card : ℤ) := by
    exact_mod_cast hsplit.symm
  unfold formSign
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcast]
  ring

/-- **Variance.** For a set `O` of non-constant directions of a square-free seed,
`Σ_x (2 Y(x) − |O|)^2 ≤ |O| 2^n`. -/
theorem sum_sq_le (hdiag : ∀ k, a k k = 0) (hsfS : SquareFree (affineSeed a b))
    {O : Finset (Fin n)} (hO : ∀ j ∈ O, outNbrs a j ≠ ∅) :
    ∑ x : Finset (Fin n),
        (2 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) - O.card) ^ 2 ≤
      (O.card : ℤ) * 2 ^ n := by
  have hexp : ∀ x : Finset (Fin n),
      (2 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) - O.card) ^ 2 =
        ∑ j ∈ O, ∑ k ∈ O, formSign a b j x * formSign a b k x := by
    intro x
    rw [two_mul_card_filter_sub, sq, sum_mul_sum]
  have hj : ∀ j ∈ O,
      ∑ k ∈ O, ∑ x : Finset (Fin n), formSign a b j x * formSign a b k x ≤ 2 ^ n := by
    intro j hj
    rw [← add_sum_erase O _ hj]
    have hd : ∑ x : Finset (Fin n), formSign a b j x * formSign a b j x = 2 ^ n := by
      simp [formSign_mul_self]
    have hoff :
        ∑ k ∈ O.erase j, ∑ x : Finset (Fin n), formSign a b j x * formSign a b k x ≤ 0 :=
      sum_nonpos fun k hk => sum_formSign_mul_le hdiag hsfS (Ne.symm (ne_of_mem_erase hk))
        (hO j hj) (hO k (mem_of_mem_erase hk))
    linarith
  calc ∑ x : Finset (Fin n),
        (2 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) - O.card) ^ 2
      = ∑ x : Finset (Fin n), ∑ j ∈ O, ∑ k ∈ O, formSign a b j x * formSign a b k x :=
        sum_congr rfl fun x _ => hexp x
    _ = ∑ j ∈ O, ∑ k ∈ O, ∑ x : Finset (Fin n), formSign a b j x * formSign a b k x := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm
    _ ≤ ∑ _j ∈ O, (2 : ℤ) ^ n := sum_le_sum hj
    _ = (O.card : ℤ) * 2 ^ n := by rw [sum_const, nsmul_eq_mul]

/-- **Chebyshev.** For a set `O` of non-constant directions of a square-free seed,
`#{x | 4 Y(x) ≤ |O|} · |O| ≤ 4 · 2^n`. -/
theorem card_filter_mul_le (hdiag : ∀ k, a k k = 0) (hsfS : SquareFree (affineSeed a b))
    {O : Finset (Fin n)} (hO : ∀ j ∈ O, outNbrs a j ≠ ∅) :
    (univ.filter fun x : Finset (Fin n) =>
        4 * (O.filter fun j => b j + linForm (a j) x = 1).card ≤ O.card).card * O.card ≤
      4 * 2 ^ n := by
  set F := univ.filter fun x : Finset (Fin n) =>
    4 * (O.filter fun j => b j + linForm (a j) x = 1).card ≤ O.card with hF
  have hvar := sum_sq_le (b := b) hdiag hsfS hO
  have hpt : ∀ x ∈ F, ((O.card : ℤ)) ^ 2 ≤
      4 * (2 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) - O.card) ^ 2 := by
    intro x hx
    have h : 4 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) ≤ O.card := by
      exact_mod_cast (mem_filter.1 hx).2
    have hY : (0 : ℤ) ≤ ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) :=
      Nat.cast_nonneg _
    nlinarith
  have hsum : (F.card : ℤ) * (O.card : ℤ) ^ 2 ≤ 4 * ((O.card : ℤ) * 2 ^ n) := by
    calc (F.card : ℤ) * (O.card : ℤ) ^ 2 = ∑ _x ∈ F, (O.card : ℤ) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F,
            4 * (2 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) - O.card) ^ 2 :=
          sum_le_sum hpt
      _ ≤ ∑ x : Finset (Fin n),
            4 * (2 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) - O.card) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => by positivity
      _ = 4 * ∑ x : Finset (Fin n),
            (2 * ((O.filter fun j => b j + linForm (a j) x = 1).card : ℤ) - O.card) ^ 2 := by
          rw [mul_sum]
      _ ≤ 4 * ((O.card : ℤ) * 2 ^ n) := by linarith
  rcases Nat.eq_zero_or_pos O.card with h0 | hpos
  · rw [h0, mul_zero]
    exact Nat.zero_le _
  · have hp : (0 : ℤ) < O.card := by exact_mod_cast hpos
    have key : (F.card : ℤ) * O.card ≤ 4 * 2 ^ n := by nlinarith
    exact_mod_cast key

/-- **Chebyshev in one direction.** `#{x ∌ i | 4 Y_i(x) ≤ d_i} · d_i ≤ 2 · 2^n`. -/
theorem card_lowBlockers_mul_le (hdiag : ∀ k, a k k = 0) (hsfS : SquareFree (affineSeed a b))
    (i : Fin n) :
    (univ.filter fun x : Finset (Fin n) =>
        i ∉ x ∧ 4 * (blockers a b (ncOut a) (i, x)).card ≤ (ncOut a i).card).card *
        (ncOut a i).card ≤ 2 * 2 ^ n := by
  have hhalf : 2 * (univ.filter fun x : Finset (Fin n) =>
        i ∉ x ∧ 4 * (blockers a b (ncOut a) (i, x)).card ≤ (ncOut a i).card).card =
      (univ.filter fun x : Finset (Fin n) =>
        4 * (blockers a b (ncOut a) (i, x)).card ≤ (ncOut a i).card).card :=
    card_filter_blockers_halve (isBlockerSystem_ncOut hdiag) b i
      fun k => 4 * k ≤ (ncOut a i).card
  have hcheb : (univ.filter fun x : Finset (Fin n) =>
        4 * (blockers a b (ncOut a) (i, x)).card ≤ (ncOut a i).card).card * (ncOut a i).card ≤
      4 * 2 ^ n :=
    card_filter_mul_le (b := b) (O := ncOut a i) hdiag hsfS fun j hj => (mem_ncOut.1 hj).2.2
  set c := (univ.filter fun x : Finset (Fin n) =>
    i ∉ x ∧ 4 * (blockers a b (ncOut a) (i, x)).card ≤ (ncOut a i).card).card with hc
  set C := (univ.filter fun x : Finset (Fin n) =>
    4 * (blockers a b (ncOut a) (i, x)).card ≤ (ncOut a i).card).card with hC
  have h2 : 2 * (c * (ncOut a i).card) ≤ 2 * (2 * 2 ^ n) := by
    calc 2 * (c * (ncOut a i).card) = 2 * c * (ncOut a i).card := by ring
      _ = C * (ncOut a i).card := by rw [hhalf]
      _ ≤ 4 * 2 ^ n := hcheb
      _ = 2 * (2 * 2 ^ n) := by ring
  omega

/-! ### High directions -/

/-- The non-constant directions with `d_i ≥ K`. -/
def highDirs (a : Fin n → Fin n → ZMod 2) (K : ℕ) : Finset (Fin n) :=
  (nonconstDirs a).filter fun i => K ≤ (ncOut a i).card

/-- The non-constant directions with `d_i < K`. -/
def lowDirs (a : Fin n → Fin n → ZMod 2) (K : ℕ) : Finset (Fin n) :=
  (nonconstDirs a).filter fun i => (ncOut a i).card < K

/-- The additions in non-constant directions are the high ones and the low ones. -/
theorem card_addedIn_nonconst (K : ℕ) :
    (addedIn a b (nonconstDirs a) G).card =
      (addedIn a b (highDirs a K) G).card + (addedIn a b (lowDirs a K) G).card := by
  rw [← card_filter_add_card_filter_not (s := addedIn a b (nonconstDirs a) G)
    fun e => K ≤ (ncOut a e.1).card]
  congr 2 <;> ext e <;> simp [addedIn, highDirs, lowDirs, and_assoc]

/-- In direction `i`, the additions `e` with `4 Y(e) ≤ d_i` inject, by their vertex, into
`{x ∌ i | 4 Y_i(x) ≤ d_i}`. -/
theorem card_lowAdded_le (hG : G ⊆ cubeEdges n) (D : Finset (Fin n)) (i : Fin n) :
    ((addedIn a b D G).filter fun e =>
        e.1 = i ∧ 4 * (blockers a b (ncOut a) e).card ≤ (ncOut a e.1).card).card ≤
      (univ.filter fun x : Finset (Fin n) =>
        i ∉ x ∧ 4 * (blockers a b (ncOut a) (i, x)).card ≤ (ncOut a i).card).card := by
  refine card_le_card_of_injOn Prod.snd (fun e he => ?_) fun e he e' he' h => ?_
  · rw [mem_coe, mem_filter] at he
    obtain ⟨heA, rfl, hle⟩ := he
    have hji : e.1 ∉ e.2 := mem_cubeEdges.1 (hG (mem_sdiff.1 (mem_filter.1 heA).1).1)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hji, hle⟩)
  · rw [mem_coe, mem_filter] at he he'
    exact Prod.ext (he.2.1.trans he'.2.1.symm) h

/-- **High directions.** The additions in non-constant directions with `d_i ≥ K` number `H` with
`K H ≤ 4 n 2^{n-1} + 4 (n − 1) R`. -/
theorem card_high_mul_le (hn : 0 < n) (hdiag : ∀ k, a k k = 0)
    (hsfS : SquareFree (affineSeed a b)) (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) (K : ℕ) :
    K * (addedIn a b (highDirs a K) G).card ≤
      4 * n * 2 ^ (n - 1) + 4 * ((n - 1) * (affineSeed a b \ G).card) := by
  set H := addedIn a b (highDirs a K) G with hH
  set P := H.filter fun e => 4 * (blockers a b (ncOut a) e).card ≤ (ncOut a e.1).card with hP
  set Q := H.filter fun e => ¬ 4 * (blockers a b (ncOut a) e).card ≤ (ncOut a e.1).card with hQ
  have hsplit : P.card + Q.card = H.card := card_filter_add_card_filter_not (s := H)
    fun e => 4 * (blockers a b (ncOut a) e).card ≤ (ncOut a e.1).card
  have hQb : K * Q.card ≤ 4 * ((n - 1) * (affineSeed a b \ G).card) := by
    calc K * Q.card = ∑ _e ∈ Q, K := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ Q, 4 * (blockers a b (ncOut a) e).card := sum_le_sum fun e he => by
          rw [hQ, mem_filter] at he
          have hhigh : K ≤ (ncOut a e.1).card := (mem_filter.1 (mem_filter.1 he.1).2).2
          omega
      _ ≤ ∑ e ∈ G \ affineSeed a b, 4 * (blockers a b (ncOut a) e).card :=
          sum_le_sum_of_subset ((filter_subset _ _).trans (filter_subset _ _))
      _ = 4 * ∑ e ∈ G \ affineSeed a b, (blockers a b (ncOut a) e).card := by rw [← mul_sum]
      _ ≤ 4 * ((n - 1) * (affineSeed a b \ G).card) :=
          Nat.mul_le_mul_left _ (sum_card_blockers_le (isBlockerSystem_ncOut hdiag) hG hsf)
  have hfib : ∀ i, (P.filter fun e => e.1 = i).card * (ncOut a i).card ≤ 4 * 2 ^ (n - 1) := by
    intro i
    have hsub : (P.filter fun e => e.1 = i).card ≤ (H.filter fun e =>
        e.1 = i ∧ 4 * (blockers a b (ncOut a) e).card ≤ (ncOut a e.1).card).card := by
      refine card_le_card fun e he => ?_
      rw [mem_filter, hP, mem_filter] at he
      exact mem_filter.2 ⟨he.1.1, he.2, he.1.2⟩
    calc (P.filter fun e => e.1 = i).card * (ncOut a i).card
        ≤ (univ.filter fun x : Finset (Fin n) =>
            i ∉ x ∧ 4 * (blockers a b (ncOut a) (i, x)).card ≤ (ncOut a i).card).card *
            (ncOut a i).card :=
          Nat.mul_le_mul_right _ (hsub.trans (card_lowAdded_le hG _ i))
      _ ≤ 2 * 2 ^ n := card_lowBlockers_mul_le hdiag hsfS i
      _ = 4 * 2 ^ (n - 1) := by
          rw [← mul_pow_sub_one hn.ne' 2]
          ring
  have hPb : K * P.card ≤ 4 * n * 2 ^ (n - 1) := by
    calc K * P.card = ∑ _e ∈ P, K := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ P, (ncOut a e.1).card := sum_le_sum fun e he => by
          rw [hP, mem_filter] at he
          exact (mem_filter.1 (mem_filter.1 he.1).2).2
      _ = ∑ i, (P.filter fun e => e.1 = i).card * (ncOut a i).card := by
          rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) fun e _ => mem_univ _]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, smul_eq_mul]
      _ ≤ ∑ _i : Fin n, 4 * 2 ^ (n - 1) := sum_le_sum fun i _ => hfib i
      _ = 4 * n * 2 ^ (n - 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  calc K * H.card = K * P.card + K * Q.card := by rw [← hsplit, mul_add]
    _ ≤ 4 * n * 2 ^ (n - 1) + 4 * ((n - 1) * (affineSeed a b \ G).card) :=
        Nat.add_le_add hPb hQb

/-! ### Low directions -/

/-- **Pairs at a vertex.** In non-constant directions, the ordered pairs of additions at a vertex
that are not linked number at most `2 Σ_e d_{e.1}`: none is unlinked, and an asymmetric pair is
an addition with one of its non-constant asymmetric out-neighbours, in one of two orders. -/
theorem card_offDiag_le (hdiag : ∀ k, a k k = 0) (hsfS : SquareFree (affineSeed a b))
    {D : Finset (Fin n)} (hD : D ⊆ nonconstDirs a) (v : Finset (Fin n)) :
    (addedAt a b D G v).offDiag.card ≤
      (linkedAt a b D G v).card + 2 * ∑ e ∈ addedAt a b D G v, (ncOut a e.1).card := by
  set E := addedAt a b D G v with hE
  set T := E.sigma fun e => ncOut a e.1 with hT
  have hsplit : (linkedAt a b D G v).card +
      (E.offDiag.filter fun p => ¬ (a p.1.1 p.2.1 = 1 ∧ a p.2.1 p.1.1 = 1)).card =
        E.offDiag.card :=
    card_filter_add_card_filter_not (s := E.offDiag)
      fun p => a p.1.1 p.2.1 = 1 ∧ a p.2.1 p.1.1 = 1
  have hsub : (E.offDiag.filter fun p => ¬ (a p.1.1 p.2.1 = 1 ∧ a p.2.1 p.1.1 = 1)) ⊆
      T.image (fun q => (q.1, (q.2, v.erase q.2))) ∪
        T.image (fun q => ((q.2, v.erase q.2), q.1)) := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpE, hnl⟩ := hp
    have hij := fst_ne_of_mem_offDiag hpE
    rw [mem_offDiag] at hpE
    obtain ⟨h1, h2, -⟩ := hpE
    have h1' := mem_addedAt.1 h1
    have h2' := mem_addedAt.1 h2
    have hp1 : (p.1.1, v.erase p.1.1) = p.1 := Prod.ext rfl h1'.2.2.2
    have hp2 : (p.2.1, v.erase p.2.1) = p.2 := Prod.ext rfl h2'.2.2.2
    have hnc1 := mem_nonconstDirs.1 (hD h1'.2.2.1)
    have hnc2 := mem_nonconstDirs.1 (hD h2'.2.2.1)
    have hS1 : (p.1.1, v.erase p.1.1) ∉ affineSeed a b := by
      rw [hp1]
      exact h1'.2.1
    have hS2 : (p.2.1, v.erase p.2.1) ∉ affineSeed a b := by
      rw [hp2]
      exact h2'.2.1
    rw [mem_union, mem_image, mem_image]
    rcases zmod2_cases (a p.1.1 p.2.1) with hx | hx <;>
      rcases zmod2_cases (a p.2.1 p.1.1) with hy | hy
    · exact (not_unlinked_at_vertex hdiag hsfS hij hx hy hnc1 hnc2 hS1 hS2).elim
    · exact Or.inr ⟨⟨p.2, p.1.1⟩, mem_sigma.2 ⟨h2, mem_ncOut.2 ⟨hy, hx, hnc1⟩⟩,
        Prod.ext hp1 rfl⟩
    · exact Or.inl ⟨⟨p.1, p.2.1⟩, mem_sigma.2 ⟨h1, mem_ncOut.2 ⟨hx, hy, hnc2⟩⟩,
        Prod.ext rfl hp2⟩
    · exact (hnl ⟨hx, hy⟩).elim
  have hrest : (E.offDiag.filter fun p => ¬ (a p.1.1 p.2.1 = 1 ∧ a p.2.1 p.1.1 = 1)).card ≤
      2 * ∑ e ∈ E, (ncOut a e.1).card := by
    calc (E.offDiag.filter fun p => ¬ (a p.1.1 p.2.1 = 1 ∧ a p.2.1 p.1.1 = 1)).card
        ≤ (T.image (fun q => (q.1, (q.2, v.erase q.2))) ∪
            T.image (fun q => ((q.2, v.erase q.2), q.1))).card := card_le_card hsub
      _ ≤ (T.image (fun q => (q.1, (q.2, v.erase q.2)))).card +
            (T.image (fun q => ((q.2, v.erase q.2), q.1))).card := card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add card_image_le card_image_le
      _ = 2 * ∑ e ∈ E, (ncOut a e.1).card := by rw [hT, card_sigma, two_mul]
  omega

/-- **Low directions.** The additions in non-constant directions with `d_i < K` number `L` with
`L^2 ≤ 2^{n-1} (n R + (2K + 1) L)`. -/
theorem card_low_sq_le (hn : 0 < n) (hdiag : ∀ k, a k k = 0)
    (hsfS : SquareFree (affineSeed a b)) (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) (K : ℕ) :
    (addedIn a b (lowDirs a K) G).card ^ 2 ≤
      2 ^ (n - 1) * (n * (affineSeed a b \ G).card +
        (2 * K + 1) * (addedIn a b (lowDirs a K) G).card) := by
  set D := lowDirs a K with hDdef
  set L := (addedIn a b D G).card with hL
  set R := (affineSeed a b \ G).card with hR
  have hD : D ⊆ nonconstDirs a := filter_subset _ _
  have hlinked := sum_card_linkedAt_le (a := a) (b := b) (D := D) (G := G) hsf
  have hRD : ((affineSeed a b \ G).filter fun d => d.1 ∈ D).card ≤ R :=
    card_le_card (filter_subset _ _)
  have hDn : D.card ≤ n := (card_le_univ D).trans_eq (Fintype.card_fin n)
  have hweights : ∑ e ∈ addedIn a b D G, (ncOut a e.1).card ≤ K * L := by
    calc ∑ e ∈ addedIn a b D G, (ncOut a e.1).card ≤ ∑ _e ∈ addedIn a b D G, K :=
          sum_le_sum fun e he => (mem_filter.1 (mem_filter.1 he).2).2.le
      _ = K * L := by rw [sum_const, smul_eq_mul, mul_comm]
  have hlinked' : ∑ v : Finset (Fin n), (linkedAt a b D G v).card ≤ R * (n * 2) :=
    hlinked.trans (Nat.mul_le_mul hRD (Nat.mul_le_mul_right _ hDn))
  have hoff : ∑ v : Finset (Fin n), (addedAt a b D G v).offDiag.card ≤
      R * (n * 2) + 4 * (K * L) := by
    calc ∑ v : Finset (Fin n), (addedAt a b D G v).offDiag.card
        ≤ ∑ v : Finset (Fin n), ((linkedAt a b D G v).card +
            2 * ∑ e ∈ addedAt a b D G v, (ncOut a e.1).card) :=
          sum_le_sum fun v _ => card_offDiag_le hdiag hsfS hD v
      _ = ∑ v : Finset (Fin n), (linkedAt a b D G v).card +
            2 * ∑ v : Finset (Fin n), ∑ e ∈ addedAt a b D G v, (ncOut a e.1).card := by
          rw [sum_add_distrib, mul_sum]
      _ = ∑ v : Finset (Fin n), (linkedAt a b D G v).card +
            2 * (2 * ∑ e ∈ addedIn a b D G, (ncOut a e.1).card) := by
          rw [sum_sum_addedAt hG]
      _ ≤ R * (n * 2) + 4 * (K * L) := by omega
  have hcs : (∑ v : Finset (Fin n), (addedAt a b D G v).card) ^ 2 ≤
      (univ : Finset (Finset (Fin n))).card *
        ∑ v : Finset (Fin n), (addedAt a b D G v).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq : ∀ v : Finset (Fin n), (addedAt a b D G v).card ^ 2 =
      (addedAt a b D G v).offDiag.card + (addedAt a b D G v).card := by
    intro v
    rw [offDiag_card, sq]
    have : (addedAt a b D G v).card ≤ (addedAt a b D G v).card * (addedAt a b D G v).card :=
      Nat.le_mul_self _
    omega
  have hcard : (univ : Finset (Finset (Fin n))).card = 2 * 2 ^ (n - 1) := by
    rw [card_univ, Fintype.card_finset, Fintype.card_fin, mul_pow_sub_one hn.ne']
  rw [sum_congr rfl (fun v _ => hsq v), sum_add_distrib, sum_card_addedAt hG, hcard] at hcs
  have h4 : 4 * L ^ 2 ≤ 4 * (2 ^ (n - 1) * (n * R + (2 * K + 1) * L)) := by
    calc 4 * L ^ 2 = (2 * L) ^ 2 := by ring
      _ ≤ 2 * 2 ^ (n - 1) *
          (∑ v : Finset (Fin n), (addedAt a b D G v).offDiag.card + 2 * L) := hcs
      _ ≤ 2 * 2 ^ (n - 1) * (R * (n * 2) + 4 * (K * L) + 2 * L) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hoff _)
      _ = 4 * (2 ^ (n - 1) * (n * R + (2 * K + 1) * L)) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

end AffineVariance

end MathProofs.Erdos86.Barriers
