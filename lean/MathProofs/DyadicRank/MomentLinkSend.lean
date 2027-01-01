import MathProofs.DyadicRank.MomentLinkImage
import MathProofs.DyadicRank.MomentPeelPanel

/-! The whole bank snapshot fits inside the future answer.
After a successful outer probe one round trip sends the final
state to the next stage, retaining the original suffix. -/
noncomputable section
namespace DyadicRank.MomentLink
open Batch (bits)
open Cache.Slots.Deferred.Direct (outputBits)
open MomentWire (Cells stamp sample answerBits)
open MomentReuse (Keeps)
open Route (Input)
variable {n M : ℕ} {s : Cells}

theorem fields_fit (n p : ℕ) (hm : 1 ≤ M) : 2*bits n ≤ outputBits n M p + 1 := by
  by_cases hn : n = 0
  · rw [hn,show bits 0 = 0 by decide,Nat.mul_zero]
    exact Nat.zero_le _
  have hp := Nat.pos_of_ne_zero hn
  have hl : 2^(bits n - 1) ≤ n := by
    have hh : 0 < bits n := by
      have hx := Batch.lt_two_pow n
      by_contra h
      rw [show bits n = 0 by omega,pow_zero] at hx
      omega
    by_contra h
    have hk := Batch.bits_le (lt_of_not_ge h)
    omega
  have he : 2^(bits n - 1 + (bits n - 1)) < 2^outputBits n M p := by
    rw [pow_add]
    refine (Nat.mul_le_mul hl hl).trans_lt (lt_of_le_of_lt ?_
      (Batch.lt_two_pow (WordSieve.bound n M p)))
    rw [← sq]
    exact (Nat.pow_le_pow_right hp (Nat.le_add_right 2 p)).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hm) _)
  have hs : bits n - 1 + (bits n - 1) < outputBits n M p :=
    lt_of_not_ge (fun h => he.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  omega

theorem fits (n p : ℕ) (hm : 1 ≤ M) : width n ≤ answerBits n M p := by
  have hh := fields_fit n p hm
  calc
    n*(4*bits n) ≤ n*(2*(outputBits n M p+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*n*(outputBits n M p+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right 2 p))

def send (a : Banks n) (s : Cells) : MomentPeel.Pass (Banks n) :=
  let u := stamp (image a) s
  let v := sample (width n) u.1
  ((reload n v.1).1,u.1,u.2+v.2)

theorem send_spec (a : Banks n) (hs : width n ≤ s.length) :
    let y := send a s
    y.1 = a ∧ Keeps (width n) s y.2.1 ∧ y.2.2 = 6*width n := by
  have hl := image_length a
  have hw := MomentWire.stamp_eq (image a) s (hl.trans_le hs)
  have ht := MomentWire.sample_image (image a) (s.drop (width n))
  have hr := reload_image a []
  rw [hl] at hw ht
  rw [List.append_nil] at hr
  have hk := MomentReuse.replaced hl
    (show (stamp (image a) s).1 = image a ++ s.drop (width n) from congrArg Prod.fst hw)
    (MomentWire.stamp_length _ _ (hl.trans_le hs))
  refine ⟨?_,hk,?_⟩
  · simp only [send,hw,ht,hr]
  · simp only [send,hw,ht]
    omega

def deliver (N : Input n) (s : Cells) : MomentPeel.Pass (Tags n) :=
  let a := send (store N).1 s
  (a.1.tag,a.2)

theorem deliver_spec (N : Input n) (hs : width n ≤ s.length) :
    let y := deliver N s
    y.1 = name N ∧ Keeps (width n) s y.2.1 ∧ y.2.2 = 6*width n := by
  have h := send_spec (store N).1 hs
  exact ⟨(congrArg Banks.tag h.1).trans (store_spec N).1,h.2⟩

end DyadicRank.MomentLink
