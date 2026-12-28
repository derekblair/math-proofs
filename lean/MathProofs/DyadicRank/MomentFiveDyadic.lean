import MathProofs.DyadicRank.MomentFiveRank
import MathProofs.DyadicRank.MomentTicketPath
import MathProofs.DyadicRank.MomentTraceCover
import MathProofs.DyadicRank.MomentTracePower

/-! Prices in terms of the actual sibling ranks of the input
order. The nonempty trace extension condition is additional. -/
noncomputable section
namespace DyadicRank.MomentFive
open MomentLocal (quota)
open MomentTicket (Controlled order_cap)
open MomentTrace (onCuts VC Cover bound bound_le width_rank width_vc width_cover)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r c m : ℕ} {N : Input n} {w : Rows n p}

theorem dyadic (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 0 < p) (hu : Undirected N)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hc : Controlled N c (depth o) o.vertices) (s : Cells) :
    Priced o N M w s (n+1+Arena.entries N + 3*Arena.entries N*(depth o*(2^r*c))) :=
  cap_price o hn hm hw hp (order_cap o hu hn (width_rank ha) hc) s

theorem dyadic_vc (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r) (hu : Undirected N)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hc : Controlled N c (depth o) o.vertices)
    (hv : onCuts N (fun F => VC F 1) (depth o) o.vertices) (s : Cells) :
    Priced o N M w s ((1+3*(2*depth o*c))*quota n (Arena.entries N) r p) := by
  have hb : bound r 1 ≤ 2*r := ((bound_le r 1).trans_eq (pow_one _)).trans (by omega)
  refine rank_price (c := 2*depth o*c) o hn hm hw hp hr
    (order_cap o hu hn (width_vc ha hv) hc) ?_ s
  exact (Nat.mul_le_mul_left (depth o) (Nat.mul_le_mul_right c hb)).trans_eq (by ring)

theorem dyadic_cover (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r) (hu : Undirected N)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hc : Controlled N c (depth o) o.vertices)
    (hv : onCuts N (fun F => Cover F m 1) (depth o) o.vertices) (s : Cells) :
    Priced o N M w s ((1+3*(2*depth o*m*c))*quota n (Arena.entries N) r p) := by
  have hb : bound r 1 ≤ 2*r := ((bound_le r 1).trans_eq (pow_one _)).trans (by omega)
  refine rank_price (c := 2*depth o*m*c) o hn hm hw hp hr
    (order_cap o hu hn (width_cover ha hv) hc) ?_ s
  exact (Nat.mul_le_mul_left (depth o)
    (Nat.mul_le_mul_right c (Nat.mul_le_mul_left m hb))).trans_eq (by ring)

end DyadicRank.MomentFive
