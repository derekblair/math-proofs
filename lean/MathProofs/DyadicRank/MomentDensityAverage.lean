import MathProofs.DyadicRank.MomentDensityAverageCommon
import MathProofs.DyadicRank.MomentDensityRows

/-! The ticket threshold pays for an average over the distinct
outgoing arcs in each component. Every vertex can use a different
neighbourhood rank and VC bound. No division is needed at isolates. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open MomentIsland (Closed)
open MomentLink (name)
open MomentScatter (total)
open MomentTrace (VC bound)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open Route (Input)
variable {n d r : ℕ} {N : Input n} {f : Colour n} {u R D : Fin n → ℕ}

def Average (N : Input n) (f : Colour n) (d : ℕ) (u : Fin n → ℕ) : Prop :=
  ∀ i, f i = false → total (name N) (fun x => u x * degree N x) i ≤ d * arcs N i

theorem average (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (h : ∀ x, f x = false → (MomentTrace.rows N (N x).toFinset univ).card ≤ u x)
    (ha : Average N f d u) : Eligible N d f := by
  refine ⟨hc,fun i hi => ?_⟩
  rw [Nat.mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left 3 (ha i hi))
  unfold tickets total
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have he : f x = false := by rw [← MomentLink.respects hc x,(mem_filter.mp hx).2,hi]
  rw [← Nat.mul_assoc]
  exact local_bound hu hn (h x he)

theorem neighbour_linear (hu : Undirected N) (x : Fin n)
    (hr : (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : VC (MomentTrace.rows N (N x).toFinset univ) 1) :
    (MomentTrace.rows N (N x).toFinset univ).card ≤ r :=
  common_linear (N := N) (s := (N x).toFinset) (mem_univ x)
    (fun y hy => (hu x y).mp (List.mem_toFinset.mp hy)) hr hv

def clipped (N : Input n) (R D : Fin n → ℕ) (x : Fin n) :=
  min (degree N x) (bound (R x - 1) (D x))

theorem average_rank (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (hr : ∀ x, f x = false → (cut (Sparse.host N) (N x).toFinset univ).rank ≤ R x)
    (hv : ∀ x, f x = false → VC (MomentTrace.rows N (N x).toFinset univ) (D x))
    (ha : Average N f d (clipped N R D)) : Eligible N d f := by
  refine average hn hu hc ?_ ha
  intro x hx
  unfold clipped
  refine le_min ?_ ?_
  · unfold degree MomentTrace.rows
    exact card_image_le
  · exact common_bound (N := N) (s := (N x).toFinset) (mem_univ x)
      (fun y hy => (hu x y).mp (List.mem_toFinset.mp hy)) (hr x hx) (hv x hx)

theorem linear_limit (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (hr : ∀ x, f x = false → (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : ∀ x, f x = false → VC (MomentTrace.rows N (N x).toFinset univ) 1) :
    Eligible N r f :=
  light hu hn hc (fun x hx => neighbour_linear hu x (hr x hx) (hv x hx))

end DyadicRank.MomentDensity
