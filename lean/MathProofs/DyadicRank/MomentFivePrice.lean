import MathProofs.DyadicRank.MomentFiveSolve

/-! At most two volume units per issue, including headers. Pay for
the issue even when the solver's tape probe refuses. -/
noncomputable section
namespace DyadicRank.MomentFive
open Batch (bits)
open MomentFusion (plan fee setup setup_bound)
open MomentWire (Cells port)
open MomentReuse (Answer)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ}

def variableRate (h u p : ℕ) :=
  2*MomentTwin.rate h u p + (MomentLocal.ioRate h u p*12+1) + 6*(3*h)

theorem variable_le (N : Input n) (M p : ℕ) (hn : n+1 ≤ z) (he : records N ≤ z) :
    MomentTicket.volume (plan N) N * MomentTwin.rate (bits n) (bits M) p +
      (12*port n M p+1) + records N*(6*MomentTicket.slot n) ≤
      z*variableRate (bits n) (bits M) p := by
  have hv := (MomentTicket.volume_issues (plan N) N).trans (Nat.mul_le_mul_left 2 he)
  have hy := (MomentWire.port_le n M p).trans (MomentLocal.io_le hn _ _ _)
  have hz : 1 ≤ z := by omega
  rw [variableRate,Nat.mul_add z,Nat.mul_add z]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ he)
  exact Nat.add_le_add ((Nat.mul_le_mul_right (MomentTwin.rate (bits n) (bits M) p) hv).trans_eq (by ring))
    ((Nat.add_le_add (Nat.mul_le_mul_left 12 hy) hz).trans_eq (by ring))

def localRate (h u p : ℕ) := setup h u p + variableRate h u p + recordRate h

def solverRate (h u p : ℕ) := max (localRate h u p) (MomentFusion.rate h u p)

set_option maxHeartbeats 1500000 in
theorem solve_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    (request o N M w ≤ s.length → Answer N M w s (boundary o N M w) (solve o N M w s).1) ∧
      (solve o N M w s).2 ≤ units o N M w * solverRate (bits n) (bits M) p := by
  by_cases h : choose o N M w = true
  · obtain ⟨ha,hc⟩ := MomentDomain.deliver_spec (plan N) o N
      (MomentFusion.sound N) hp hn M w hm hw s
    obtain ⟨hu,hv⟩ := base o N M w
    have he := selected o N M w h
    have hf := setup_bound o N hw hu hv
    have ht := variable_le N M p hu he
    rw [request,boundary,ite_eq_left h,ite_eq_left h,local_eq o N M w s h,solverRate]
    refine ⟨ha,le_trans ?_ (Nat.mul_le_mul_left _ (le_max_left _ _))⟩
    rw [localRate,Nat.mul_add (units o N M w),Nat.mul_add (units o N M w)]
    refine (Nat.add_le_add_left (Nat.add_le_add_right hc
      (records N*recordRate (bits n))) (fee o N M w)).trans ?_
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add hf ht) (Nat.mul_le_mul_right _ he)
  · obtain ⟨ha,hc⟩ := MomentRediscover.solve_spec o N hn M w hm hw hp s
    rw [request,boundary,ite_eq_right h,ite_eq_right h,old_eq o N M w s h,fallback o N M w h]
    exact ⟨ha,hc.trans (Nat.mul_le_mul_left _ (le_max_right _ _))⟩

def requestRate (h u p : ℕ) := MomentLocal.ioRate h u p + MomentChoice.totalRate h u p

theorem request_le (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    request o N M w ≤ units o N M w * requestRate (bits n) (bits M) p := by
  rw [request]
  split
  · rw [requestRate,Nat.mul_add]
    exact ((MomentWire.port_le n M p).trans (MomentLocal.io_le (base o N M w).1 _ _ _)).trans
      (Nat.le_add_right _ _)
  next h =>
    rw [fallback o N M w h]
    exact MomentRediscover.request_le o N hn M w hm hw hp

end DyadicRank.MomentFive
