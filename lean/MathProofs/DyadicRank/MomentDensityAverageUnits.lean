import MathProofs.DyadicRank.MomentDensityAverageTail
import MathProofs.DyadicRank.MomentDensityAverageRound

/-! Bounds on the coefficient selected before opening the solver.
The residual cover applies to the proposed split, independently
of the threshold or colouring actually selected. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open MomentIsland (Closed part)
open MomentLocal (quota)
open MomentPeel (Cover)
open MomentTrace (VC)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n d r t p a b c : ℕ} {N : Input n} {f : Colour n} {o : Order (Fin n)}

theorem covered_units (M : ℕ) (w : Rows n p) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hd : 1 ≤ d) (hf : Eligible N d f) (hc : d ≤ c*r)
    (ht : Cover (part N f true) (2+p) 6 (depth o) o.vertices a)
    (ha : a ≤ b*quota n (Arena.entries N) r p) :
    units o N M w ≤ (6*c+b)*quota n (Arena.entries N) r p := by
  refine (rounded_limit o M w hd hf hc).trans ?_
  rw [Nat.add_mul (6*c) b]
  refine Nat.add_le_add ?_ ((cover M w ht).trans ha)
  have hz := positive_factor hd hc
  have hn := Nat.le_mul_of_pos_right (n+1) (MomentGrid.scale_pos hr hp)
  rw [quota,Nat.mul_add (6*c),Nat.add_comm (2*(n+1))]
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega : 2 ≤ 6*c) hn) _

theorem average_units {R D : Fin n → ℕ} (M : ℕ) (w : Rows n p) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hf : Closed N f)
    (hl : ∀ x, f x = false → (cut (Sparse.host N) (N x).toFinset univ).rank ≤ R x)
    (hv : ∀ x, f x = false → VC (MomentTrace.rows N (N x).toFinset univ) (D x))
    (hs : Average N f d (clipped N R D)) (hd : 1 ≤ d) (hc : d ≤ c*r)
    (ht : Cover (part N f true) (2+p) 6 (depth o) o.vertices a)
    (ha : a ≤ b*quota n (Arena.entries N) r p) :
    units o N M w ≤ (6*c+b)*quota n (Arena.entries N) r p :=
  covered_units M w hr hp hd (average_rank hn hu hf hl hv hs) hc ht ha

theorem exception_units {X : Finset (Fin n)} (M : ℕ) (w : Rows n p) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hf : Closed N f)
    (hl : ∀ x, f x = false → x ∉ X → r < degree N x →
      (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : ∀ x, f x = false → x ∉ X → r < degree N x → VC (MomentTrace.rows N (N x).toFinset univ) 1)
    (hs : Average N f t (extraRows N X r)) (hc : r+t ≤ c*r)
    (ht : Cover (part N f true) (2+p) 6 (depth o) o.vertices a)
    (ha : a ≤ b*quota n (Arena.entries N) r p) :
    units o N M w ≤ (6*c+b)*quota n (Arena.entries N) r p :=
  covered_units M w hr hp (hr.trans (Nat.le_add_right _ _)) (exceptions hn hu hf hl hv hs) hc ht ha

end DyadicRank.MomentDensity
