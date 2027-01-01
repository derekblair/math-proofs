import MathProofs.DyadicRank.MomentDensityAverage

/-! Reserve r rows at every vertex. Only exceptions of degree
above r can cost extra, in proportion to the number of incident
arcs and the excess over r. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open MomentIsland (Closed)
open MomentLink (name)
open MomentScatter (total)
open MomentTrace (VC)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open Route (Input)
variable {n r t : ℕ} {N : Input n} {f : Colour n} {X : Finset (Fin n)}

def extraRows (N : Input n) (X : Finset (Fin n)) (r : ℕ) (x : Fin n) :=
  if x ∈ X then degree N x - r else 0

theorem square_tail (r : ℕ)
    (hs : ∀ i, f i = false → total (name N)
      (fun x => if x ∈ X then degree N x ^ 2 else 0) i ≤ t * arcs N i) :
    Average N f t (extraRows N X r) := by
  intro i hi
  refine le_trans ?_ (hs i hi)
  unfold total
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ X
  · rw [extraRows,ite_eq_left hx,ite_eq_left hx,sq]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · simp only [extraRows,ite_eq_right hx,Nat.zero_mul,le_refl]

theorem exceptions (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (hr : ∀ x, f x = false → x ∉ X → r < degree N x →
      (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : ∀ x, f x = false → x ∉ X → r < degree N x → VC (MomentTrace.rows N (N x).toFinset univ) 1)
    (ht : Average N f t (extraRows N X r)) : Eligible N (r+t) f := by
  refine average (u := fun x => r + extraRows N X r x) hn hu hc ?_ ?_
  · intro x hx
    have hd : (MomentTrace.rows N (N x).toFinset univ).card ≤ degree N x := by
      unfold MomentTrace.rows degree
      exact card_image_le
    by_cases he : x ∈ X
    · rw [extraRows,ite_eq_left he]
      omega
    · rw [extraRows,ite_eq_right he,Nat.add_zero]
      by_cases hl : r < degree N x
      · exact neighbour_linear hu x (hr x hx he hl) (hv x hx he hl)
      · exact hd.trans (le_of_not_gt hl)
  · intro i hi
    have he := ht i hi
    unfold arcs total at he ⊢
    simp only [Nat.add_mul,sum_add_distrib,← mul_sum]
    exact Nat.add_le_add_left he _

end DyadicRank.MomentDensity
