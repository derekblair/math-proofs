import MathProofs.HasseStarForest.CliqueCountReduction

/-!
# The size of the queries

The quantitative half of §4 of the record, for the explicit network of a `k`-partite graph with
code bound `N` and the scale `S = 2 (k + 1) (N + 1)²` of `CliqueNetworkScale`:

* the query posets have exactly `K = k² + 1` anchors (`anchorCount_mkNetwork`), and deleting
  them leaves disjoint stars (`IntervalStarHasse.deletedHasse_exact`, which applies because
  every item moves forward, `forward`);
* a prime above the prime bound gives a query poset with fewer than `(K + 1) p` labels
  (`oracleSize_lt`, from the label band `OracleResidue.oracleCard_band`);
* the prime bound is at most `S ^ 56` (`primeBound_mkNetwork_le`), so the `k` primes of the
  search are at most `2 ^ k S ^ 56` and every query poset has fewer than `2 ^ k S ^ 59`
  labels.

`cliqueCount_reduction` assembles the reduction from counting `k`-cliques of a simple graph on
`n` vertices: `k` queries, each a poset with `k² + 1` anchors and fewer than
`2 ^ k S ^ 59` labels at a prime at most `2 ^ k S ^ 56` (with `N = n`), whose numbers of linear
extensions determine `k!` times the number of `k`-cliques through the decoder and the Chinese
remainder lift.  The bounds are `f (k) · poly (n)` by `scale_pow`.  That the queries are built,
the primes found and the lift computed within such time bounds is written, not checked.
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut HasseStarForest.ChineseRemainder IntervalStarOracleSize
  OracleResidue

/-! ### One query -/

section Query

variable {k : ℕ} {G : PartiteGraph k}

/-- **The size of one query.**  At a prime above the supply plus one plus the total size, the
query poset of a network has fewer than `(K + 1) p` labels, `K = 1 + 2m + k` the number of
anchors. -/
theorem oracleSize_lt (net : Network k G) (hU : 1 ≤ net.U) {p : ℕ}
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    oracleSize net p < (1 + 2 * net.m + k + 1) * p :=
  (oracleCard_band p net.T net.dst net.d (by omega) (d_pos net)
    (fun i => pad_nonneg_of_prime_bound p net.T net.dst net.d (le_of_lt (T_pos net)) hp i)
    (T_le_sinkMass net hU) (sinkMass_lt net hp)).2

end Query

/-! ### The explicit network -/

section Explicit

variable {k : ℕ} (G : PartiteGraph k)

/-- `k (k - 1) + k = k ^ 2`. -/
theorem mul_pred_add_self (k : ℕ) : k * (k - 1) + k = k ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring

/-- **The anchors.**  The query posets of the explicit network have `k ^ 2 + 1` anchors: one
for the source, two for each of the `k (k - 1) / 2` color pairs and one for each color. -/
theorem anchorCount_mkNetwork (hk : 2 ≤ k) : 1 + 2 * (mkNetwork G hk).m + k = k ^ 2 + 1 := by
  have h1 : 2 * (mkNetwork G hk).m = k * (k - 1) := by
    show 2 * Fintype.card (Pair k) = k * (k - 1)
    rw [card_pair, Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)
  have h2 := mul_pred_add_self k
  omega

/-- A number below `c` times `s ^ a`, with `c ≤ s ^ b`, is below `s ^ (a + b)`. -/
theorem le_pow_add_of_le_mul {s x c a b n : ℕ} (h : a + b = n) (hc : c ≤ s ^ b)
    (hx : x ≤ c * s ^ a) : x ≤ s ^ n :=
  le_trans hx (le_trans (Nat.mul_le_mul_right _ hc) (le_of_eq (by rw [← pow_add, ← h, Nat.add_comm])))

/-- The prime bound of the explicit network is at most seven times a common bound `T` of its
summands. -/
theorem primeBound_mkNetwork_le_mul (hk : 2 ≤ k) {T : ℕ} (h2 : k ^ 2 + 1 ≤ T)
    (h3 : radixW k G.N * (radixH k G.N + 2 * (mkNetwork G hk).m) ≤ T) (h4 : radixU k G.N ≤ T)
    (h6 : ∑ e, (mkNetwork G hk).d e ≤ T) (h7 : G.N ≤ T) :
    primeBound (mkNetwork G hk) ≤ 7 * T := by
  have hK := anchorCount_mkNetwork G hk
  unfold primeBound
  rw [mkNetwork_W, mkNetwork_H, mkNetwork_U, hK]
  omega

/-- **The prime bound of the explicit network is at most `S ^ 56`.** -/
theorem primeBound_mkNetwork_le (hk : 2 ≤ k) : primeBound (mkNetwork G hk) ≤ (scale k G.N) ^ 56 := by
  have hs := two_le_scale k G.N
  have hm : (mkNetwork G hk).m ≤ k ^ 2 := mkShape_m_le G hk
  -- the summands, each at most `S ^ 54`
  have h2 : k ^ 2 + 1 ≤ (scale k G.N) ^ 54 :=
    scale_lift k G.N 54 (add_le_pow_of_le_pow hs (k_sq_le_scale_sq k G.N)
      (one_le_pow_of_two_le hs 2)) (by omega)
  have hH : radixH k G.N + 2 * (mkNetwork G hk).m + k ≤ (scale k G.N) ^ 7 := by
    have := radixH_add_le k G.N hk
    omega
  have h3 : radixW k G.N * (radixH k G.N + 2 * (mkNetwork G hk).m) ≤ (scale k G.N) ^ 54 :=
    scale_lift k G.N 54
      (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ k))
        (mul_le_pow_of_le_pow (a := 30) (b := 7) rfl (radixW_le k G.N hk) hH)) (by omega)
  have h4 : radixU k G.N ≤ (scale k G.N) ^ 54 :=
    scale_lift k G.N 54 (radixU_le k G.N) (by omega)
  have h6 := mkNetwork_sum_d_le_scale G hk
  have h7 : G.N ≤ (scale k G.N) ^ 54 := scale_lift k G.N 54 (N_le_scale_pow1 k G.N) (by omega)
  have h8 : 7 ≤ (scale k G.N) ^ 2 := by
    have h6' := six_le_scale k G.N hk
    have : 6 * 6 ≤ scale k G.N * scale k G.N := Nat.mul_le_mul h6' h6'
    rw [pow_two]
    omega
  exact le_pow_add_of_le_mul (a := 54) (b := 2) rfl h8 (primeBound_mkNetwork_le_mul G hk h2 h3 h4 h6 h7)

/-- `k ^ 2 + 2` is at most `S ^ 3`. -/
theorem anchor_succ_le : k ^ 2 + 1 + 1 ≤ (scale k G.N) ^ 3 := by
  have hs := two_le_scale k G.N
  have h := add_le_pow_of_le_pow hs (k_sq_le_scale_sq k G.N)
    (scale_lift k G.N 2 (two_le_scale_pow1 k G.N) (by omega))
  omega

/-- **The size of the queries of the explicit network.**  At a prime `p` above its prime bound
and at most `2 ^ k S ^ 56`, the query poset has fewer than `2 ^ k S ^ 59` labels. -/
theorem oracleSize_mkNetwork_lt (hk : 2 ≤ k) {p : ℕ} (hlo : primeBound (mkNetwork G hk) < p)
    (hhi : p ≤ 2 ^ k * (scale k G.N) ^ 56) :
    oracleSize (mkNetwork G hk) p < 2 ^ k * (scale k G.N) ^ 59 := by
  have hb := lt_of_primeBound_lt (mkNetwork G hk) hlo
  have h := oracleSize_lt (mkNetwork G hk) (mkNetwork_U_pos G hk) hb.2.1
  rw [anchorCount_mkNetwork G hk] at h
  calc
    oracleSize (mkNetwork G hk) p < (k ^ 2 + 1 + 1) * p := h
    _ ≤ (scale k G.N) ^ 3 * (2 ^ k * (scale k G.N) ^ 56) :=
      Nat.mul_le_mul (anchor_succ_le G) hhi
    _ = 2 ^ k * (scale k G.N) ^ 59 := by ring

end Explicit

/-! ### The reduction from counting `k`-cliques, with its sizes -/

/-- **The reduction from counting `k`-cliques, with the sizes of its queries.**  For every simple
graph `H` on `n` vertices and every `k ≥ 2`, with the scale `S = 2 (k + 1) (n + 1) ^ 2`, there
are `k` distinct primes, each above the prime bound of the explicit network of the `k`-partite
graph of `H` and at most `2 ^ k S ^ 56`, such that

* each query poset has `k ^ 2 + 1` anchors and fewer than `2 ^ k S ^ 59` labels, and
* `k!` times the number of `k`-cliques of `H` is the Chinese remainder lift of the decoded
  numbers of linear extensions of the `k` query posets. -/
theorem cliqueCount_reduction {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, primeBound (mkNetwork (ofSimpleGraph H k) hk) < p i) ∧
      (∀ i, p i ≤ 2 ^ k * (scale k (Fintype.card V)) ^ 56) ∧
      1 + 2 * (mkNetwork (ofSimpleGraph H k) hk).m + k = k ^ 2 + 1 ∧
      (∀ i, oracleSize (mkNetwork (ofSimpleGraph H k) hk) (p i) <
        2 ^ k * (scale k (Fintype.card V)) ^ 59) ∧
      k.factorial * kcliqueCount H k =
        crtLift p (fun i => @decoder k (ofSimpleGraph H k) (mkNetwork (ofSimpleGraph H k) hk)
          (p i) ⟨hp i⟩
          (OracleResidue.extensionCount (mkNetwork (ofSimpleGraph H k) hk).src
            (mkNetwork (ofSimpleGraph H k) hk).dst (mkNetwork (ofSimpleGraph H k) hk).d
            (mkNetwork (ofSimpleGraph H k) hk).T (p i))) hp hinj := by
  set G := ofSimpleGraph H k with hG
  have hN : G.N = Fintype.card V := rfl
  obtain ⟨p, hp, hinj, hlt, hle⟩ :=
    HasseStarForest.PrimeSearch.exists_primes (primeBound (mkNetwork G hk))
      (by unfold primeBound; omega) k
  have hle' : ∀ i, p i ≤ 2 ^ k * (scale k G.N) ^ 56 := fun i =>
    le_trans (hle i) (Nat.mul_le_mul_left _ (primeBound_mkNetwork_le G hk))
  refine ⟨p, hp, hinj, hlt, fun i => hN ▸ hle' i, anchorCount_mkNetwork G hk,
    fun i => hN ▸ oracleSize_mkNetwork_lt G hk (hlt i) (hle' i), ?_⟩
  rw [mcliqueCount_eq_crtLift_of_decoder (mkNetwork G hk) (by omega) (mkNetwork_U_pos G hk)
    p hp hinj hlt]
  exact (mcliqueCount_ofSimpleGraph H k).symm

end HasseStarForest.CliqueNetwork
