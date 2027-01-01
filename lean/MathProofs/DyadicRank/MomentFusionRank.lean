import MathProofs.DyadicRank.MomentFusionRun

/-! The same rank-free program meets the stated allowance if
any one of the three tests succeeds. On symmetric supports the
certificate for the rectangle can use any diagonal. -/
noncomputable section
namespace DyadicRank.MomentFusion
open Batch (bits)
open Finset
open MomentChoice (Covered)
open MomentLocal (quota quota_base reduced)
open MomentTwin (Maps augment Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r M : ℕ} {o : Order (Fin n)} {N : Input n} {w : Rows n p}

theorem space_le (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    demand o N M w ≤ count o N M w *
      (MomentLocal.ioRate (bits n) (bits M) p + MomentChoice.totalRate (bits n) (bits M) p) := by
  rw [Nat.mul_add,demand]
  split
  · refine le_trans ?_ (Nat.le_add_right _ _)
    exact (MomentWire.port_le n M p).trans (MomentLocal.io_le (by unfold count; omega) _ _ _)
  next h =>
    have hv := le_of_not_ge (mt (test_iff o N (reduced N M w) p).mpr h)
    have ht := MomentChoice.space_le o N hn M w hm hw hp
    rw [count,min_eq_right hv]
    refine le_trans ?_ (Nat.le_add_left _ _)
    unfold MomentChoice.demand MomentChoice.units at ht
    omega

def jointRate (h u p : ℕ) :=
  rate h u p + (MomentLocal.ioRate h u p + MomentChoice.totalRate h u p)

def Eligible (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (r : ℕ) :=
  Covered o N M w r ∨ (plan N).volume ≤ quota n (Arena.entries N) r p

theorem of_classes (hn : ∀ x, x ∉ N x) (hu : Undirected N)
    {D : Fin n → Bool} {C : Maps n} (hc : C.Valid (augment N D))
    (hs : (univ.image C.left).card * (univ.image C.right).card ≤ MomentGrid.rankScale r p) :
    Eligible o N M w r := by
  right
  rw [volume]
  refine (hu.optimal hn hc).trans (le_trans (Nat.mul_le_mul_right (n+1) hs) ?_)
  rw [Nat.mul_comm]
  exact Nat.le_add_left _ _

theorem count_bound (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Eligible o N M w r) :
    count o N M w ≤ (2+3*MomentTransfer.loss (2+p))*quota n (Arena.entries N) r p := by
  rcases h with h|h
  · exact (count_le o N M w).trans (MomentChoice.units_covered hr hp h)
  · obtain ⟨hn,he⟩ := quota_base n (Arena.entries N) hr hp
    have hl : 1 ≤ MomentTransfer.loss (2+p) := pow_pos (by decide : 0 < 3) _
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 3 ≤ 2+3*MomentTransfer.loss (2+p) by omega))
    unfold count
    omega

set_option maxHeartbeats 1000000 in
theorem fast (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Eligible o N M w r) (s : Cells) :
    ((run o N M w s).1 ≠ none ↔ demand o N M w ≤ s.length) ∧ Correct o N M w s ∧
      (run o N M w s).2 + demand o N M w ≤
        (2+3*MomentTransfer.loss (2+p))*quota n (Arena.entries N) r p *
          jointRate (bits n) (bits M) p := by
  obtain ⟨ha,hc⟩ := run_spec o N hn M w hm hw (by omega) s
  have hs := space_le o N hn M w hm hw (by omega)
  exact ⟨run_iff o N w hw s,ha,((Nat.add_le_add hc hs).trans_eq
    (Nat.mul_add _ _ _).symm).trans (Nat.mul_le_mul_right _ (count_bound hr hp h))⟩

end DyadicRank.MomentFusion
