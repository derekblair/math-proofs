import Lean
namespace RedundantRank

def signedRadix (B : Int) : List Int → Int
  | [] => 0
  | d::ds => d + B*signedRadix B ds

theorem radix_zero (a B b : Int) (hB : 0 < B) (ha : -B < a ∧ a < B)
    (h : a+B*b=0) : a=0 ∧ b=0 := by
  by_cases hb : b = 0
  · subst b
    omega
  · have hcases : 1 ≤ b ∨ b ≤ -1 := by omega
    rcases hcases with hp | hn
    · have hh := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt hB)
      simp at hh
      omega
    · have hh := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hB)
      simp at hh
      omega

theorem all_digits_zero (B : Int) (hB : 0 < B) (ds : List Int)
    (hd : ∀ d ∈ ds, -B < d ∧ d < B) (h : signedRadix B ds=0) :
    ∀ d ∈ ds, d=0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hz := radix_zero d B (signedRadix B ds) hB (hd d (by simp))
      (by simpa [signedRadix] using h)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact hz.1
    · exact ih (fun y hy => hd y (by simp [hy])) hz.2 x ht

theorem range_step (B K d z : Int) (hB : 0 < B) (hK : 0 < K)
    (hd : -B < d ∧ d < B) (hz : -K < z ∧ z < K) :
    -(B*K) < d+B*z ∧ d+B*z < B*K := by
  have hlo : -K+1 ≤ z := by omega
  have hhi : z ≤ K-1 := by omega
  have hl := Int.mul_le_mul_of_nonneg_left hlo (Int.le_of_lt hB)
  have hh := Int.mul_le_mul_of_nonneg_left hhi (Int.le_of_lt hB)
  rw [Int.mul_add,Int.mul_neg,Int.mul_one] at hl
  rw [Int.mul_sub,Int.mul_one] at hh
  omega

theorem radix_range (B : Int) (hB : 0 < B) (ds : List Int)
    (hd : ∀ d ∈ ds, -B < d ∧ d < B) :
    -(B^ds.length) < signedRadix B ds ∧ signedRadix B ds < B^ds.length := by
  induction ds with
  | nil => simp [signedRadix]
  | cons d ds ih =>
    have hK : 0 < B^ds.length := Int.pow_pos hB
    have hr := range_step B (B^ds.length) d (signedRadix B ds) hB hK
      (hd d (by simp)) (ih (fun x hx => hd x (by simp [hx])))
    simpa [signedRadix, List.length_cons, Int.pow_succ, Int.mul_comm] using hr

theorem ternary_fill (n : Nat) (d : Int) (h : -((n : Int)) ≤ d ∧ d ≤ (n : Int)) :
    ∃ xs : List Int, xs.length=n ∧ xs.sum=d ∧ ∀ x ∈ xs, -1 ≤ x ∧ x ≤ 1 := by
  induction n generalizing d with
  | zero =>
    simp at h
    have hz : d=0 := by omega
    subst d
    exact ⟨[],rfl,rfl,by simp⟩
  | succ n ih =>
    push_cast at h
    by_cases hp : 0 < d
    · obtain ⟨xs,hlen,hsum,hxs⟩ := ih (d-1) (by omega)
      refine ⟨1::xs,by simp [hlen],by simp [hsum]; omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · decide
      · exact hxs x ht
    · by_cases hn : d < 0
      · obtain ⟨xs,hlen,hsum,hxs⟩ := ih (d+1) (by omega)
        refine ⟨(-1)::xs,by simp [hlen],by simp [hsum]; omega,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|ht
        · decide
        · exact hxs x ht
      · have hz : d=0 := by omega
        obtain ⟨xs,hlen,hsum,hxs⟩ := ih 0 (by omega)
        refine ⟨0::xs,by simp [hlen],by simp [hsum,hz],?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|ht
        · decide
        · exact hxs x ht

#print axioms all_digits_zero
#print axioms radix_range
#print axioms ternary_fill
end RedundantRank
