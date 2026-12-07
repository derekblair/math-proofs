import Std
namespace HingeNearTie
def pos (x : Int) : Int := if 0≤x then x else 0

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hn := Int.mul_nonneg h' h'
    grind

theorem hinge_upper (a b f : Int) :
    pos (b-a)*pos (b-a) ≤ (pos (f-a)+(b-f))*(pos (f-a)+(b-f)) := by
  unfold pos
  by_cases h : 0 ≤ f-a
  · simp only [ite_eq_left h]
    have e : f-a+(b-f)=b-a := by omega
    rw [e]
    by_cases h' : 0 ≤ b-a
    · simp only [ite_eq_left h']; exact Int.le_refl _
    · simp only [ite_eq_right h']
      exact sq_nonneg _
  · simp only [ite_eq_right h]
    simp only [Int.zero_add]
    by_cases h' : 0 ≤ b-a
    · simp only [ite_eq_left h']
      have hle : b-a ≤ b-f := by omega
      have hnf : 0≤b-f := by omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hle h') (Int.mul_le_mul_of_nonneg_right hle hnf)
    · simp only [ite_eq_right h']
      exact sq_nonneg _

theorem hinge_lower (a b f : Int) :
    pos (a-f)*pos (a-f) ≤ pos (a-b)*pos (a-b) + 2*pos (a-f)*(b-f) := by
  unfold pos
  by_cases h : 0 ≤ a-f
  · simp only [ite_eq_left h]
    by_cases h' : 0≤a-b
    · simp only [ite_eq_left h']
      have hn := sq_nonneg (b-f)
      grind
    · simp only [ite_eq_right h']
      have hle : a-f ≤ 2*(b-f) := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hle h
      grind
  · simp only [ite_eq_right h]
    have hn := sq_nonneg (if 0≤a-b then a-b else 0)
    grind

-- Rational constants cleared to exact integers.
def factorial : Nat → Nat | 0 => 1 | n+1 => (n+1)*factorial n
def expNum : Int := (List.range 10).foldl (fun z i =>
  z + (if i%2=0 then 1 else -1) * Int.ofNat (36^i * 37^(9-i) * (factorial 9 / factorial i))) 0
theorem exp_taylor_bound : 100000*expNum > 37795*Int.ofNat (37^9*factorial 9) := by decide

theorem z_bound : 18*(100000-76429)^2 > 100000^2 := by decide
-- m0 = 37/36 - 76429/100000 + 1/12 = 312139/900000
theorem m_value : 37*900000*100000 + 36*900000*100000/12 =
    36*76429*900000 + 36*100000*312139 := by decide
-- cov upper (12831/100000)^2 > (2*(37/36)*m0 - m0^2)/36.
theorem cov_bound :
    12831^2 * 36 * 36 * 900000^2 >
      100000^2 * (2*37*312139*900000 - 36*312139^2) := by decide
-- Upper B = (37/36)^2*(1-37795/100000)+12831/100000.
-- Lower B = (76429/100000)*(1+(23571/100000)^2/2).
theorem final_bound :
    (37^2*(100000-37795) + 12831*36^2) * (2*100000^2) <
       36^2 * 76429 * (2*100000^2 + 23571^2) := by decide

#print axioms hinge_upper
#print axioms hinge_lower
#print axioms exp_taylor_bound
#print axioms z_bound
#print axioms m_value
#print axioms cov_bound
#print axioms final_bound
end HingeNearTie
