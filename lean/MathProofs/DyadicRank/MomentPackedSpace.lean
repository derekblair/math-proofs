import MathProofs.DyadicRank.MomentPackedTable

/-! Leave room at the front for the resident postorder stack and
one switch per vertex. At orders zero and one a loopless input
has no walks, so the stack needs no cells. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open Cache.Slots.Deferred.Direct (outputBits)
open MomentWire (answerBits)
open Route (Input)
open Sieve.Pinned (walks)
variable {n p M : ℕ}

def digits (n : ℕ) := bits (n*(n-1)*(n-1))
def room (n p : ℕ) := n*((2+p)*digits n+1)

theorem space (o : Order (Fin n)) (G : Input n) (p : ℕ) (hn : ∀ x, x ∉ G x) :
    MomentResident.space o G p ≤ room n p := by
  have hd (x : Fin n) : (G x).toFinset.card ≤ n-1 := by
    have h := Finset.card_le_univ (insert x (G x).toFinset)
    have hx : x ∉ (G x).toFinset := fun he => hn x (List.mem_toFinset.mp he)
    rw [Finset.card_insert_of_notMem hx,Fintype.card_fin] at h
    omega
  obtain ⟨hw,ha⟩ := MomentTail.by_degree G hd
  have hb : bits (walks G) ≤ digits n := Batch.bits_mono (hw.trans (Nat.mul_le_mul_right _ ha))
  rw [MomentResident.space,MomentResident.block,MomentTwin.counted,MomentResident.span]
  by_cases hz : n = 0
  · have ht : bits (walks G) = 0 := Nat.eq_zero_of_le_zero (hb.trans_eq (by rw [hz]; decide))
    rw [ht,Nat.mul_zero,Nat.mul_zero]
    exact Nat.zero_le _
  have hl := MomentPost.depth_bound o
  exact Nat.mul_le_mul (by omega : depth o+1 ≤ n) ((Nat.mul_le_mul_left _ hb).trans (Nat.le_succ _))

theorem lower (n : ℕ) (hn : 0 < n) : 2^(bits n-1) ≤ n := by
  by_contra h
  have ht := Batch.bits_le (lt_of_not_ge h)
  have he := Batch.lt_two_pow n
  rw [show bits n = 0 by omega,pow_zero] at he
  omega

theorem slack (hn : 2 ≤ n) (hp : 3 ≤ p) (hm : 1 ≤ M) :
    digits n + 2*(bits n-1) ≤ outputBits n M p := by
  have hx : 0 < n := by omega
  have h := lower n hx
  have ht := lower (n^3) (by positivity)
  have he : 2^(bits (n^3)-1 + 2*(bits n-1)) < 2^outputBits n M p := by
    rw [pow_add,Nat.mul_comm 2 (bits n-1),pow_mul]
    refine (Nat.mul_le_mul ht (Nat.pow_le_pow_left h 2)).trans_lt
      (lt_of_le_of_lt ?_ (Batch.lt_two_pow (WordSieve.bound n M p)))
    rw [← pow_add]
    exact (Nat.pow_le_pow_right hx (by omega : 3+2 ≤ 2+p)).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hm) _)
  have hu : bits (n^3)-1+2*(bits n-1) < outputBits n M p :=
    lt_of_not_ge (fun g => he.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) g))
  have hd : digits n ≤ bits (n^3) := Batch.bits_mono
    ((Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 1)).trans_eq (by ring))
  omega

theorem fits (n : ℕ) (hm : 1 ≤ M) (hp : 3 ≤ p) :
    limit (room n p) n ≤ answerBits n M p := by
  rw [limit_eq,room,← Nat.mul_add,answerBits,Nat.mul_comm (2+p) n,Nat.mul_assoc n]
  apply Nat.mul_le_mul_left
  have hk : 5 ≤ 2+p := by omega
  by_cases hn : 2 ≤ n
  · have hh : 2 ≤ bits n := by
      have h := Batch.lt_two_pow n
      by_contra he
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : bits n ≤ 1)
      rw [pow_one] at hx
      omega
    have he := Nat.mul_le_mul_left (2+p) (Nat.add_le_add_right (slack hn hp hm) 1)
    rw [Nat.add_assoc (digits n),Nat.mul_add] at he
    have hx := Nat.mul_le_mul_right (2*(bits n-1)+1) hk
    omega
  · have hb : bits n ≤ 1 := Batch.bits_le (by rw [pow_one]; omega)
    have hd : digits n = 0 := by unfold digits; rw [show n-1 = 0 by omega,Nat.mul_zero,Nat.mul_zero]; decide
    have hl := MomentLink.fields_fit n p hm
    have hv := Nat.mul_le_mul_right (outputBits n M p+1) hk
    rw [hd,Nat.mul_zero]
    omega

end DyadicRank.MomentPacked
