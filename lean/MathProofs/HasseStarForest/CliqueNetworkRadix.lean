import MathProofs.HasseStarForest.CliqueNetworkFamilies
import MathProofs.HasseStarForest.CliqueNetworkReconstruction

/-!
# The explicit radices: the network of every graph, and the bounds on its parameters

The radices of §1 of the record are made explicit functions of the color count `k` and the code
bound `N`: `B = k N² + 1`, `Amax = B N + N²`, `C = k Amax + 1`, `U = k² (1 + C) Amax + 1`
(one more than the record's `U`, so that `U ≥ 1` also when `N = 0`),
`H = 2 k² N² + 2 k² + 3`, and `W = Q P + 1`, where `Q` bounds the number of items and `P` the
payload of an item (`CliqueNetworkFamilies.card_le`, `payload_le`).  With the color pairs
enumerated as the injectors, these meet every inequality of the record (`mkNetwork`): the
network exists for every `k`-partite graph with `k ≥ 2`.  Its number of items is at most
`Q`, its total payload below `W`, every size at most `W (H + 2m + k) + P` and its total size
at most `Q (W (H + 2m + k) + P)` — all `f(k) poly(N)` in value, as the closed forms show.

The final theorem, `mcliqueCount_eq_crtLift`, assembles the reduction for a graph: `k`
distinct primes, each at most `2 ^ k` times the prime bound of the explicit network, such that
the number of multicolored cliques is the Chinese remainder lift of the decoded numbers of
linear extensions of the query posets.  That the construction, the prime search and the
reconstruction run in FPT time is written.
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut HasseStarForest.ChineseRemainder

section Radix

/-- The radix of the vertex codes: `k` codes cannot carry out of the square digit. -/
def radixB (k N : ℕ) : ℕ := k * N ^ 2 + 1

/-- The largest code, `Amax`. -/
def radixA (k N : ℕ) : ℕ := radixB k N * N + N ^ 2

/-- The radix separating the two colors of a pair. -/
def radixC (k N : ℕ) : ℕ := k * radixA k N + 1

/-- The carry range `[0, U]`: every residual is nonnegative, and `U ≥ 1`. -/
def radixU (k N : ℕ) : ℕ := k ^ 2 * (1 + radixC k N) * radixA k N + 1

/-- The tag radix `H`: above `2m + 2` and above twice the number of edges plus two. -/
def radixH (k N : ℕ) : ℕ := 2 * k ^ 2 * N ^ 2 + 2 * k ^ 2 + 3

/-- A bound `Q` on the number of items: the source item, at most `k² N²` edges, `k² (U + 1)`
carries, `2 k² N` endpoints and `k N` selectors. -/
def radixQ (k N : ℕ) : ℕ := 1 + k ^ 2 * N ^ 2 + k ^ 2 * (radixU k N + 1) + 2 * k ^ 2 * N + k * N

/-- A bound `P` on the payload of an item. -/
def radixP (k N : ℕ) : ℕ := radixU k N + k * (1 + radixC k N) * radixA k N

/-- The payload radix `W`: above the total payload of all items. -/
def radixW (k N : ℕ) : ℕ := radixQ k N * radixP k N + 1

end Radix

section Network

variable {k : ℕ} (G : PartiteGraph k)

/-- The shape of the network of `G`: all color pairs, enumerated as the injectors, and the
carry range. -/
noncomputable def mkShape (hk : 2 ≤ k) : Shape k G where
  m := Fintype.card (Pair k)
  ord := (Fintype.equivFin (Pair k)).symm
  U := radixU k G.N
  hk := hk

theorem mkShape_card (hk : 2 ≤ k) : (mkShape G hk).m = Fintype.card (Pair k) := rfl

theorem mkShape_U (hk : 2 ≤ k) : (mkShape G hk).U = radixU k G.N := rfl

theorem mkShape_m_le (hk : 2 ≤ k) : (mkShape G hk).m ≤ k ^ 2 :=
  m_le_sq _ (mkShape_card G hk)

theorem Amax_radix : Amax G (radixB k G.N) = radixA k G.N := rfl

/-- **The network of the record exists for every `k`-partite graph with `k ≥ 2`**, with the
explicit radices. -/
noncomputable def mkNetwork (hk : 2 ≤ k) : Network k G where
  toShape := mkShape G hk
  B := radixB k G.N
  C := radixC k G.N
  H := radixH k G.N
  W := radixW k G.N
  hB := by
    show k * G.N ^ 2 < radixB k G.N
    unfold radixB
    omega
  hC := by
    show k * Amax G (radixB k G.N) < radixC k G.N
    rw [Amax_radix]
    unfold radixC
    omega
  hU := by
    show (mkShape G hk).m * (1 + radixC k G.N) * Amax G (radixB k G.N) ≤ radixU k G.N
    rw [Amax_radix]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (mkShape_m_le G hk))) ?_
    unfold radixU
    omega
  hHm := by
    show 2 * (mkShape G hk).m + 2 < radixH k G.N
    have hm := mkShape_m_le G hk
    unfold radixH
    omega
  hHe := by
    show 2 * (∑ a : Fin (mkShape G hk).m, Fintype.card (Edge (G := G) (mkShape G hk) a)) + 2 <
      radixH k G.N
    have h := sum_card_Edge_le (mkShape G hk) (mkShape_m_le G hk)
    have h2 : 2 * k ^ 2 * G.N ^ 2 = 2 * (k ^ 2 * G.N ^ 2) := by ring
    unfold radixH
    omega
  hW := by
    show ∑ e : Item k G (mkShape G hk),
        payload (G := G) (mkShape G hk) (radixB k G.N) (radixC k G.N) e < radixW k G.N
    have h := sum_payload_le (mkShape G hk) (radixB k G.N) (radixC k G.N) hk
      (mkShape_m_le G hk)
    rw [Amax_radix, mkShape_U G hk] at h
    refine lt_of_le_of_lt h ?_
    unfold radixW radixQ radixP
    exact Nat.lt_succ_self _

theorem mkNetwork_U (hk : 2 ≤ k) : (mkNetwork G hk).U = radixU k G.N := rfl

theorem mkNetwork_B (hk : 2 ≤ k) : (mkNetwork G hk).B = radixB k G.N := rfl

theorem mkNetwork_C (hk : 2 ≤ k) : (mkNetwork G hk).C = radixC k G.N := rfl

theorem mkNetwork_H (hk : 2 ≤ k) : (mkNetwork G hk).H = radixH k G.N := rfl

theorem mkNetwork_W (hk : 2 ≤ k) : (mkNetwork G hk).W = radixW k G.N := rfl

/-- The carry range is nonempty. -/
theorem mkNetwork_U_pos (hk : 2 ≤ k) : 1 ≤ (mkNetwork G hk).U := by
  rw [mkNetwork_U]
  unfold radixU
  omega

/-- **The number of items is at most `Q`.** -/
theorem mkNetwork_card_le (hk : 2 ≤ k) : Fintype.card (mkNetwork G hk).Item ≤ radixQ k G.N :=
  card_le (mkNetwork G hk).sh hk (mkShape_m_le G hk)

/-- **The total payload is below `W`.** -/
theorem mkNetwork_sum_payload_lt (hk : 2 ≤ k) :
    (∑ e : (mkNetwork G hk).Item, (mkNetwork G hk).payload e) < radixW k G.N :=
  (mkNetwork G hk).hW

/-- **Every size is at most `W (H + 2m + k) + P`.** -/
theorem mkNetwork_d_le (hk : 2 ≤ k) (e : (mkNetwork G hk).Item) :
    (mkNetwork G hk).d e ≤
      radixW k G.N * (radixH k G.N + 2 * (mkNetwork G hk).m + k) + radixP k G.N := by
  have h := d_le (mkNetwork G hk).sh (radixH k G.N) (radixW k G.N) (radixB k G.N)
    (radixC k G.N) hk e
  rw [Amax_radix] at h
  exact h

/-- **The total size is at most `Q (W (H + 2m + k) + P)`.** -/
theorem mkNetwork_sum_d_le (hk : 2 ≤ k) :
    (∑ e : (mkNetwork G hk).Item, (mkNetwork G hk).d e) ≤
      radixQ k G.N *
        (radixW k G.N * (radixH k G.N + 2 * (mkNetwork G hk).m + k) + radixP k G.N) := by
  have h := sum_d_le (mkNetwork G hk).sh (radixH k G.N) (radixW k G.N) (radixB k G.N)
    (radixC k G.N) hk (mkShape_m_le G hk)
  rw [Amax_radix] at h
  exact h

/-- **The reduction determines the count.**  For every `k`-partite graph with `k ≥ 2` there are
`k` distinct primes, each at most `2 ^ k` times the prime bound of its explicit network, such
that the number of multicolored cliques is the Chinese remainder lift of the decoded numbers of
linear extensions of the query posets. -/
theorem mcliqueCount_eq_crtLift (hk : 2 ≤ k) :
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, p i ≤ 2 ^ k * primeBound (mkNetwork G hk)) ∧
      crtLift p (fun i => @decoder k G (mkNetwork G hk) (p i) ⟨hp i⟩
        (OracleResidue.extensionCount (mkNetwork G hk).src (mkNetwork G hk).dst (mkNetwork G hk).d
          (mkNetwork G hk).T (p i))) hp hinj = mcliqueCount G :=
  exists_primes_eq_crtLift _ (by omega) (mkNetwork_U_pos G hk)

end Network

end HasseStarForest.CliqueNetwork
