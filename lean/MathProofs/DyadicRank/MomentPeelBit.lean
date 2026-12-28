import MathProofs.DyadicRank.MomentPeelPanel

/-! One physical cell per decision. A flag and a colour column
can share exactly the same interval as the names. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Arena (Word)
open Batch (bits)
open MomentWire (Cells answerBits)
open MomentReuse (Keeps)
open Cache.Slots.Deferred.Direct (outputBits)
variable {n M p : ℕ}

def digit (v : Bool) : Word 1 := if v then ⟨1,by decide⟩ else ⟨0,by decide⟩
def readBit (x : Word 1) := decide (x.val = 1)

theorem read_digit (v : Bool) : readBit (digit v) = v := by cases v <;> decide

def switches (f : Fin n → Bool) (s : Cells) : Pass (Fin n → Bool) :=
  let a := transfer (fun i => digit (f i)) s
  (fun i => readBit (a.1 i),a.2)

theorem switches_spec (f : Fin n → Bool) {s : Cells} (hs : n ≤ s.length) :
    let y := switches f s
    y.1 = f ∧ Keeps n s y.2.1 ∧ y.2.2 = 6*n := by
  have h := transfer_spec (fun i => digit (f i)) (s := s) (by rw [Nat.mul_one]; exact hs)
  simp only [Nat.mul_one] at h
  refine ⟨?_,h.2⟩
  funext i
  simp only [switches,h.1,read_digit]

def space (n : ℕ) := n * bits n

theorem flags_fit (n : ℕ) : n ≤ space n := by
  by_cases hn : n = 0
  · rw [hn]; exact Nat.zero_le _
  apply Nat.le_mul_of_pos_right
  by_contra h
  have ht := Batch.lt_two_pow n
  rw [show bits n = 0 by omega,pow_zero] at ht
  omega

theorem overlay (n p : ℕ) (hm : 1 ≤ M) : space n ≤ answerBits n M p := by
  have hb : bits n ≤ outputBits n M p := by
    apply Batch.bits_mono (y := WordSieve.bound n M p)
    have hn := Nat.le_mul_of_pos_right n hm
    by_cases h : n*M = 0
    · exact (show n = 0 by omega).le.trans (Nat.zero_le _)
    exact hn.trans ((pow_one (n*M)).ge.trans
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by omega : 1 ≤ 2+p)))
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) (hb.trans (Nat.le_succ _))

end DyadicRank.MomentPeel
