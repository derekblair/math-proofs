import MathProofs.DyadicRank.MomentPackedPrice

/-! Only the array output of preparation goes to the selector.
There is no separate argument supplying the names or totals. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open MomentDensity (winner traffic)
open MomentTrial (Stage Runs Bid bill)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def select (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) : Stage (Bid n) := fun s =>
  let y := prepare (room n p) N s.toArray
  let z := loop o N M w (bits n+1) y.1.toList
  let reads := y.2.1+n*((bits n+1)*(6*bits n+2))
  let cols := y.2.2+n*((bits n+1)*MomentDensity.columns (bits n))
  (z.1,z.2.1,reads*(addr (bits n) p+2)+cols+z.2.2)

theorem room_le (n p : ℕ) : room n p ≤ limit (room n p) n := by
  rw [limit_eq]
  exact Nat.le_add_right _ _

set_option maxHeartbeats 1200000 in
theorem select_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) :
    Runs (answerBits n M p) (select o N M w) (winner o N M w)
      (fee N p+bill N M p (bits n+1)) := by
  intro s hs
  have h := fits n hm hp
  have ha : limit (room n p) n ≤ s.toArray.size := by simpa using h.trans hs
  obtain ⟨e,r,c⟩ := prepare_spec N ha
  have he := outside e
  let y := prepare (room n p) N s.toArray
  have hr : Ready (room n p) N y.1.toList.toArray := by simpa [y] using r
  have hl := ((room_le n p).trans (h.trans hs)).trans_eq he.size.symm
  obtain ⟨ht,hk,hc⟩ := loop_spec o N hn w hw y.1.toList hr hl (bits n+1) le_rfl
  refine ⟨ht,⟨hk.size.trans he.size,fun j hj =>
    (hk.tail j ((room_le n p).trans (h.trans hj))).trans (he.tail j (h.trans hj))⟩,?_⟩
  simp only [select,c]
  exact Nat.add_le_add_left hc (fee N p)

theorem bill_le (N : Input n) (M p : ℕ) :
    bill N M p (bits n+1) ≤ traffic N M p := by
  unfold traffic
  omega

end DyadicRank.MomentPacked
