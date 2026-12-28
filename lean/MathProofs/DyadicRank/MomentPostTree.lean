import MathProofs.DyadicRank.MomentPostRow
import MathProofs.DyadicRank.MomentPostSlot

/-! A left-first traversal needs one saved row per pending right
turn. The height used here is one-sided even on an unbalanced plan. -/
noncomputable section
namespace DyadicRank.MomentPost
open MomentKey (Plan plan)
variable {n : ℕ}

def slots : Plan n → ℕ
  | .tip _ => 0
  | .fork _ _ l r => max (slots l) (1+slots r)

def forks : Plan n → ℕ
  | .tip _ => 0
  | .fork _ _ l r => forks l + forks r + 1

def Fits (B : ℕ) : Plan n → ℕ → Prop
  | .tip _, _ => True
  | .fork _ _ l r, m => Fits B l m ∧ B ≤ m ∧ Fits B r (m-B)

theorem fits_iff (B : ℕ) (P : Plan n) (m : ℕ) : Fits B P m ↔ slots P * B ≤ m := by
  induction P generalizing m with
  | tip S => simp [Fits,slots]
  | fork D S l r ihl ihr =>
    have he (a b : ℕ) : max a b * B = max (a*B) (b*B) := by
      rcases le_total a b with h|h
      · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_right _ h)]
      · rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_right _ h)]
    rw [Fits,ihl,ihr,slots,he,max_le_iff,Nat.add_mul,Nat.one_mul]
    omega

theorem dimensions (d : ℕ) (vs : List (Fin n)) (P : ℕ → MomentKey.Book n) :
    slots (plan d vs P).1 = d ∧ forks (plan d vs P).1 + 1 = 2^d := by
  induction d generalizing vs P with
  | zero => simp [plan,slots,forks]
  | succ d ih =>
    obtain ⟨hl,hx⟩ := ih (left vs) (fun i => P (i+1))
    obtain ⟨hr,hy⟩ := ih (right vs) (fun i => P (i+1))
    simp only [plan,slots,forks,hl,hr,pow_succ 2 d]
    omega

end DyadicRank.MomentPost
