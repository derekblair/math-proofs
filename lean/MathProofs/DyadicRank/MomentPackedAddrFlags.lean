import MathProofs.DyadicRank.MomentPackedAddrTable

/-! Each threshold uses one addressed tag read and two addressed
total reads per vertex, including repeated visits to the same bin. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Batch (bits)
open MomentLink (pointer)
open MomentTrial (width Colour)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n k A : ℕ}

def flag (A k j : ℕ) (a : Bank) (x : Fin n) : Meter Bool :=
  bind (readAt A k (bits n) x a) fun t =>
    let i := (pointer n t).getD x
    bind (readAt A (heads k n) (2*bits n) i a) fun e =>
    bind (readAt A (atRecords k n) (width n) i a) fun v =>
      ((MomentDensity.test n j e.val v.val).1,0,0)

theorem flag_bill (hk : limit k n < 2^A) (j : ℕ) (a : Bank) (x : Fin n) :
    Bill A (flag A k j a x) (flags k n j a x) (6*bits n+2) := by
  have ht := (bounds ((fitsScan k n).trans_lt hk)).1
  obtain ⟨he,hr,hw⟩ := sum_bounds hk
  refine Bill.cost (c := bits n+(2*bits n+(width n+0))) ?_
    (by unfold width MomentTicket.width; omega)
  unfold flag
  apply Bill.next (read_bill ht le_rfl x a)
  apply Bill.next (read_bill he (by omega) _ _)
  apply Bill.next (read_bill hr hw _ _)
  exact free A (flags k n j a x)

def panel (A k n j : ℕ) (a : Bank) : Meter (Colour n) :=
  let f := flag (n := n) A k j a
  ((fun x => (f x).1),∑ x, (f x).2.1,∑ x, (f x).2.2)

theorem panel_bill (hk : limit k n < 2^A) (j : ℕ) (a : Bank) :
    Bill A (panel A k n j a) (flags k n j a) (n*(6*bits n+2)) := by
  have h := flag_bill hk j a
  refine ⟨funext (fun x => (h x).1),?_,?_⟩
  · change (∑ x : Fin n, (flag A k j a x).2.1) = _
    have e : (∑ x : Fin n, (flag A k j a x).2.1) = ∑ _x : Fin n, (6*bits n+2) :=
      Finset.sum_congr rfl (fun x _ => (h x).2.1)
    rw [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  · change (∑ x : Fin n, (flag A k j a x).2.2) ≤ _
    have e : (∑ x : Fin n, (flag A k j a x).2.2) ≤ ∑ _x : Fin n, ((6*bits n+2)*(4*A)) :=
      Finset.sum_le_sum (fun x _ => (h x).2.2)
    refine e.trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_assoc]

end DyadicRank.MomentPacked.Cursor
