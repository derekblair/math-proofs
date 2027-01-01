import MathProofs.HasseJump.AnchorDivisibility

/-! # Obtaining the divisibility bit from an exact counter -/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param

theorem divFour_fpt {M : CostModel} (h : FPTComputable M fours countFour) :
    FPT M divFour := by
  obtain ⟨t,run,f,e,bound⟩ := h
  obtain ⟨a,read⟩ := M.ident (α := PrimeQuery)
  have raw := M.recode read (g := fun q : PrimeQuery => q.val) fun _ => rfl
  obtain ⟨b,tag⟩ := M.fst (α := ℕ) (β := Four)
  obtain ⟨c,target⟩ := M.snd (α := ℕ) (β := Four)
  obtain ⟨d,test⟩ := M.dvd
  have alg := M.comp raw (M.comp (M.pair (M.comp target run) tag) test)
  refine ⟨fun q => decide (q.val.1 ∣ countFour q.val.2),fun _ => decide_eq_true_iff,
    _,alg,fun k => a+c+b+f k+d*4,e+4,fun q => ?_⟩
  let s := fours.size q.val.2 + q.val.1
  change a + (c + t q.val.2 + b + d * ((countFour q.val.2).size + q.val.1.size + 1)^2) ≤
    (a+c+b+f (fours.param q.val.2)+d*4) * (s+1)^(e+4)
  have le : fours.size q.val.2 ≤ s := Nat.le_add_right _ _
  have time : t q.val.2 ≤ f (fours.param q.val.2) * (s+1)^(e+4) :=
    (bound q.val.2).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ le) e).trans (succ_pow_le (by omega))))
  have bits : (countFour q.val.2).size + q.val.1.size + 1 ≤ 2*(s+1)^2 := by
    have := Batch.answer_bits q.val.2
    have square := Nat.mul_le_mul le le
    have p : q.val.1.size ≤ q.val.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have ps : q.val.1 ≤ s := Nat.le_add_left _ _
    rw [show (s+1)^2 = s*s + 2*s + 1 by ring]
    omega
  have cost : d * ((countFour q.val.2).size + q.val.1.size + 1)^2 ≤
      d*4*(s+1)^(e+4) := by
    calc
      _ ≤ d*(2*(s+1)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bits 2)
      _ = d*4*(s+1)^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (succ_pow_le (by omega))
  have fixed : a+c+b ≤ (a+c+b)*(s+1)^(e+4) :=
    Nat.le_mul_of_pos_right _ (one_le_succ_pow _ _)
  rw [add_mul,add_mul (a+c+b) (f (fours.param q.val.2))]
  omega

end HasseJump.AnchorOrder
