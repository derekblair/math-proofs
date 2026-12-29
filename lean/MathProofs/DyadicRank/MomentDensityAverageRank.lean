import MathProofs.DyadicRank.MomentDensityAverageUnits

/-! A small residual can be charged entirely to the row term.
At a dyadic rank no rounding is necessary. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open MomentGrid (rankScale scale_pos)
open MomentIsland (Closed part)
open MomentLocal (quota)
open MomentScout (score)
open MomentTrace (VC)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p M r d c l j : ℕ} {N : Input n} {f : Colour n} {o : Order (Fin n)} {w : Rows n p}

theorem row_allowance (hr : 1 ≤ r) (hp : 3 ≤ p) (hd : 1 ≤ d)
    (hf : Eligible N d f) (hc : d ≤ c*r)
    (hs : score o (part N f true) M w ≤ 2*((n+1)*rankScale r p)) :
    units o N M w ≤ 6*c*quota n (Arena.entries N) r p := by
  have hz := positive_factor hd hc
  have hv := Nat.le_mul_of_pos_right (n+1) (scale_pos hr hp)
  have hm := Nat.mul_le_mul_right ((n+1)*rankScale r p) (show 4 ≤ 6*c by omega)
  refine (rounded_limit o M w hd hf hc).trans ?_
  rw [quota,Nat.mul_add (6*c)]
  omega

theorem dyadic_allowance (hr : 1 ≤ r) (hp : 3 ≤ p) (hj : r = 2^j)
    (hf : Eligible N r f) (hs : score o (part N f true) M w ≤ 2*((n+1)*rankScale r p)) :
    units o N M w ≤ 4*quota n (Arena.entries N) r p := by
  have hv := Nat.le_mul_of_pos_right (n+1) (scale_pos hr hp)
  have he : (1+3*2^j)*Arena.entries N ≤ 4*(Arena.entries N*r) :=
    (Nat.mul_le_mul_right _ (show 1+3*2^j ≤ 4*r by omega)).trans_eq (by ring)
  refine (power_test o M w (raise_limit hf hj.le)).trans ?_
  rw [quota,Nat.mul_add 4]
  omega

theorem rank_allowance (M : ℕ) (w : Rows n p)
    (hs : bounded (Sparse.host N) l (depth o) o.vertices)
    (ha : MomentShelter.factor (2^l-1) p ≤ rankScale r p) :
    score o N M w ≤ 2*((n+1)*rankScale r p) := by
  refine (cover (o := o) M w (MomentPeel.ranked _ _ hs)).trans ?_
  exact (Nat.mul_le_mul (MomentShore.tree_rows o) ha).trans_eq (by ring)

theorem sharp_ranks (M : ℕ) (w : Rows n p) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (hl : ∀ x, f x = false → (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : ∀ x, f x = false → VC (MomentTrace.rows N (N x).toFinset univ) 1)
    (hs : bounded (Sparse.host (part N f true)) l (depth o) o.vertices)
    (ha : MomentShelter.factor (2^l-1) p ≤ rankScale r p) :
    units o N M w ≤ 6*quota n (Arena.entries N) r p ∧
      ∀ k : ℕ, r = 2^k → units o N M w ≤ 4*quota n (Arena.entries N) r p := by
  have hf := linear_limit hn hu hc hl hv
  have ht := rank_allowance (o := o) M w hs ha
  have he := row_allowance (c := 1) hr hp hr hf (by rw [Nat.one_mul]) ht
  rw [Nat.mul_one] at he
  exact ⟨he,fun _ hk => dyadic_allowance hr hp hk hf ht⟩

end DyadicRank.MomentDensity
