import MathProofs.Erdos86.Barriers.Seeds
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank step of PROOF.md Theorem 1

The proof of PROOF.md Theorem 1 takes `O_i = {j : a_{ij} = 1}` and `d_i = |O_i|` for a tournament
matrix `a`. On the columns indexed by `O_i`, the coefficient matrix of the affine map
`x ↦ (f_j(x) : j ∈ O_i)` is the adjacency matrix `B` of the induced tournament over `F₂`. The
notes then claim: "It satisfies `B + Bᵀ = J + I`, whose rank is at least `d_i − 1`." From this they
conclude `rank B ≥ (d_i − 1)/2`.

This module proves that step as a standalone lemma, which is not a proof of Theorem 1:

* `tournament_add_transpose`: `B + Bᵀ = J + I` for every tournament matrix `B` over `F₂`;
* `rank_allOnes_add_one_ge`: `rank (J + I) ≥ d − 1` on `d` coordinates over `F₂`, because
  `I = (J + I) + J` in characteristic `2` and `rank J ≤ 1`;
* `tournament_rank_ge`: `d − 1 ≤ 2 rank B`, because `rank (B + Bᵀ) ≤ rank B + rank Bᵀ = 2 rank B`;
* `induced_tournament_rank_ge`: the same bound for the tournament that an `IsTournament` matrix
  induces on any set `S` of directions, in particular on `S = O_i`.
-/

namespace MathProofs.Erdos86.Barriers

namespace TournamentRank

open Matrix

/-- The rank of a sum of matrices is at most the sum of the ranks. -/
theorem rank_add_le {K m n : Type*} [Field K] [Fintype m] [Fintype n] (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Over `F₂`, the all-ones matrix plus the identity on `d` coordinates has rank at least
`d − 1`. -/
theorem rank_allOnes_add_one_ge {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Fintype.card ι - 1 ≤ (Matrix.of (fun _ _ : ι => (1 : ZMod 2)) + 1).rank := by
  set J : Matrix ι ι (ZMod 2) := Matrix.of fun _ _ => 1 with hJdef
  have hJ : J.rank ≤ 1 := by
    have hJv : J = Matrix.vecMulVec (fun _ => (1 : ZMod 2)) (fun _ => 1) := by
      ext i j; simp [hJdef, Matrix.vecMulVec]
    rw [hJv]
    exact Matrix.rank_vecMulVec_le _ _
  have hI : (1 : Matrix ι ι (ZMod 2)) = (J + 1) + J := by
    ext i j
    simp only [hJdef, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> decide
  have h := rank_add_le (J + 1) J
  rw [← hI, Matrix.rank_one] at h
  omega

/-- A tournament matrix over `F₂` (`B_{ii} = 0`, `B_{ij} + B_{ji} = 1` for `i ≠ j`) satisfies
`B + Bᵀ = J + I`. -/
theorem tournament_add_transpose {ι : Type*} [DecidableEq ι] (B : ι → ι → ZMod 2)
    (hdiag : ∀ i, B i i = 0) (hpair : ∀ i j, i ≠ j → B i j + B j i = 1) :
    Matrix.of B + (Matrix.of B)ᵀ = Matrix.of (fun _ _ => 1) + 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    rw [hdiag, ite_eq_left rfl]
    decide
  · rw [hpair i j h, ite_eq_right h, add_zero]

/-- **PROOF.md, Theorem 1 (rank step).** The adjacency matrix `B` of a tournament on `d` vertices
satisfies `d − 1 ≤ rank (B + Bᵀ) ≤ 2 rank B` over `F₂`, so `rank B ≥ (d − 1)/2`. -/
theorem tournament_rank_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → ι → ZMod 2)
    (hdiag : ∀ i, B i i = 0) (hpair : ∀ i j, i ≠ j → B i j + B j i = 1) :
    Fintype.card ι - 1 ≤ 2 * (Matrix.of B).rank := by
  have h1 := rank_allOnes_add_one_ge (ι := ι)
  rw [← tournament_add_transpose B hdiag hpair] at h1
  have h2 := rank_add_le (Matrix.of B) (Matrix.of B)ᵀ
  rw [Matrix.rank_transpose] at h2
  omega

/-- The rank step for the induced tournament. For a tournament matrix `a` on `Fin n`
(`IsTournament`) and any set `S` of directions, such as `S = O_i = {j : a_{ij} = 1}` in
PROOF.md, the tournament induced on `S` has adjacency rank at least `(|S| − 1)/2` over `F₂`. -/
theorem induced_tournament_rank_ge {n : ℕ} (a : Fin n → Fin n → ZMod 2) (ha : IsTournament a)
    (S : Finset (Fin n)) :
    S.card - 1 ≤ 2 * (Matrix.of fun j k : S => a j k).rank := by
  have h := tournament_rank_ge (fun j k : S => a j k) (fun j => ha.1 j)
    (fun j k hjk => ha.2 j k fun h => hjk (Subtype.ext h))
  rwa [Fintype.card_coe] at h

end TournamentRank

end MathProofs.Erdos86.Barriers
