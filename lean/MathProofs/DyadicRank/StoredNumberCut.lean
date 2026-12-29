import MathProofs.DyadicRank.StoredNumberAddress

/-! On a valid register position subtract the site count. The carry
selects the scratch suffix. Its low bits already give the offset,
including when the type has just one register and the width is zero. -/
noncomputable section
namespace DyadicRank.StoredNumber
open StoredBias (invert invert_spec)
variable {n p k : ℕ}

def cut (j : Addr n p k) :=
  let a := width n p k
  let m := invert a ((2+p)*n)
  let u := Bits.adc a j.val m.1 1
  (u.1,m.2+u.2+1)

theorem cut_eq (j : Addr n p k) :
    let a := width n p k
    (cut j).1 = j.val+(2^a-1-(2+p)*n)+1 ∧ (cut j).2 = a+a+1 := by
  have hb := base_lt n p k
  have hm : 2^width n p k-1-(2+p)*n < 2^width n p k := by omega
  dsimp only [cut]
  rw [invert_spec hb,Bits.adc_spec _ _ _ 1 (fits j) hm (by decide)]
  <;> exact ⟨rfl,rfl⟩

theorem test (j : Addr n p k) : (cut j).1 < 2^width n p k ↔ j.val < (2+p)*n := by
  have hb := base_lt n p k
  rw [(cut_eq j).1]
  omega

theorem low (j : Addr n p k) (h : ¬ (cut j).1 < 2^width n p k) :
    (cut j).1 % 2^width n p k = j.val-(2+p)*n := by
  have ht := fits j
  have hb := base_lt n p k
  have he := (cut_eq j).1
  rw [Nat.mod_eq_sub_mod (le_of_not_gt h),
    show (cut j).1-2^width n p k = j.val-(2+p)*n by omega,Nat.mod_eq_of_lt (by omega)]

theorem offset_lt (j : Addr n p k) (h : ¬ (cut j).1 < 2^width n p k) :
    (cut j).1 % 2^width n p k < k+1 := by
  have ht := j.isLt.trans_eq (card n p k)
  rw [low j h]
  omega

end DyadicRank.StoredNumber
