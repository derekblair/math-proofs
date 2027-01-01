import MathProofs.DyadicRank.MomentDuoRoute
import MathProofs.DyadicRank.MomentWidthArena

/-! All tapes, including both refusal paths. The rate for the new
gate uses only the order and weight digit lengths and the arity. -/
noncomputable section
namespace DyadicRank.MomentDuo
open Batch (bits)
open MomentWire (Cells answerBits)
open MomentLocal (ioRate)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ}

def frontRate (h p : ℕ) := (3*(h+1)+1)+lookupRate h p
def mergeRate (h u p : ℕ) := 15*ioRate h u p+(2+p)
def rate (h u p : ℕ) := MomentFive.jointRate h u p + mergeRate h u p + frontRate h p

theorem front_le (o : Order (Fin n)) (N : Input n) (p : ℕ) (h : n+1+Arena.entries N ≤ z) :
    front o N p ≤ z*frontRate (bits n) p := by
  have hd := MomentWidth.height_digits n
  rw [front,fee,frontRate,Nat.mul_add z]
  refine Nat.add_le_add ((MomentIsland.side_cost o).trans ?_) (Nat.mul_le_mul_right _ h)
  exact Nat.mul_le_mul (by omega) (show Route.step n ≤ 3*(bits n+1)+1 by
    unfold Route.step
    omega)

theorem price_le (M p : ℕ) (h : n+1 ≤ z) :
    price n M p ≤ z*mergeRate (bits n) (bits M) p := by
  have hy : answerBits n M p ≤ z*ioRate (bits n) (bits M) p :=
    (le_max_right _ _).trans ((MomentWire.port_le n M p).trans (MomentLocal.io_le h _ _ _))
  rw [mergeRate,Nat.mul_add z]
  exact Nat.add_le_add ((Nat.mul_le_mul_left 15 hy).trans_eq (by ring))
    ((Nat.mul_le_mul_left (2+p) ((Nat.le_succ n).trans h)).trans_eq (Nat.mul_comm _ _))

def Priced (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) (z : ℕ) :=
  Spec N M w s (request o N M w) (boundary o N M w)
    (z*rate (bits n) (bits M) p) (run o N M w s)

set_option maxHeartbeats 1200000 in
theorem priced {o : Order (Fin n)} {N : Input n} {w : Rows n p}
    (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (hz : units o N M w ≤ z) (s : Cells) : Priced o N M w s z := by
  obtain ⟨ha,hb,hc⟩ := route_spec o N hn M w hm hw hp s
  have he := (base o N M w).trans hz
  let x := route o N M w (MomentIsland.side o) s
  refine ⟨ha,hb,?_⟩
  change x.2+front o N p+request o N M w ≤ z*rate (bits n) (bits M) p
  rw [Nat.add_right_comm,rate,Nat.mul_add z,Nat.mul_add z]
  refine Nat.add_le_add (hc.trans ?_) (front_le o N p he)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hz) (price_le M p ((Nat.le_add_right _ _).trans he))

theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) : Priced o N M w s (units o N M w) :=
  priced hn hm hw hp le_rfl s

end DyadicRank.MomentDuo
