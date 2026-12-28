import MathProofs.DyadicRank.MomentTicketList
import MathProofs.DyadicRank.MomentReuseTail

/-! All records pass through the same three fields. A valid
transfer returns the head to the start and preserves the suffix. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Batch (bits)
open MomentWire (Cells stamp sample answerBits)
open MomentReuse (Keeps)
variable {n : ℕ}

def slot (n : ℕ) := 3*bits n

theorem fits (n M : ℕ) {p : ℕ} (hp : 0 < p) : slot n ≤ answerBits n M p := by
  have hn : bits n ≤ n := Batch.bits_le (Nat.lt_two_pow_self n)
  exact (Nat.mul_le_mul (show 3 ≤ 2+p by omega) hn).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

def send (z : Ticket n) (s : Cells) :=
  let w := stamp ((fields n).emit (record z)) s
  let a := sample (slot n) w.1
  (restore (n := n) ((fields n).read a.1).1,w.1,w.2+a.2)

theorem send_spec (z : Ticket n) {s : Cells} (hs : slot n ≤ s.length) :
    let y := send z s
    y.1 = some z ∧ Keeps (slot n) s y.2.1 ∧ y.2.2 = 6*slot n := by
  let a := (fields n).emit (record z)
  have he : a.length = slot n := by
    refine ((fields n).size _).trans ?_
    change bits n + bits n + bits n = 3*bits n
    omega
  have hw := MomentWire.stamp_eq a s (he.trans_le hs)
  have hl := MomentWire.stamp_length a s (he.trans_le hs)
  have ht := MomentWire.sample_image a (s.drop (slot n))
  rw [he] at hw ht
  have hr := (fields n).round (record z) []
  rw [List.append_nil] at hr
  change (fields n).read a = (record z,[]) at hr
  have hk := MomentReuse.replaced he (show (stamp a s).1 = a ++ s.drop (slot n)
    from congrArg Prod.fst hw) hl
  change restore (n := n) ((fields n).read (sample (slot n) (stamp a s).1).1).1 = some z ∧
    Keeps (slot n) s (stamp a s).1 ∧ (stamp a s).2 + (sample (slot n) (stamp a s).1).2 = _
  refine ⟨?_,hk,?_⟩
  · simp only [hw,ht,hr,restore_record]
  · simp only [hw,ht]
    omega

end DyadicRank.MomentTicket
