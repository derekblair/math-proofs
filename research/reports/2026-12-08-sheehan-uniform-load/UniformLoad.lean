import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace UniformLoad
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem tangent (n : ℕ) (x t : K) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    t^(n+1) + (n+1 : ℕ) * t^n * (x-t) ≤ x^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h := mul_nonneg hx (sub_nonneg.mpr ih)
    have hs := mul_nonneg (mul_nonneg (Nat.cast_nonneg (n+1)) (pow_nonneg ht n)) (sq_nonneg (x-t))
    push_cast at h hs ⊢
    simp only [pow_succ] at h ⊢
    nlinarith only [h, hs]

theorem scalar15 (a : K) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (3/2:K)*a < 1 + 15*a^15 := by
  have h := tangent 14 a (6991/10000) ha (by norm_num)
  norm_num at h
  linarith only [h, ha1]

theorem scalar16 (a : K) (ha : 0 ≤ a) :
    (3/2:K)*a < 1 + 16*a^16 := by
  have h := tangent 15 a (7099/10000) ha (by norm_num)
  norm_num at h
  linarith only [h, ha]

theorem secant (c b B : K) (hc : 0 ≤ c) (hb : 0 ≤ b) (h : b ≤ B) :
    1/(1+c*b) ≤ 1-c*b/(1+c*B) := by
  have hB : 0 ≤ B := hb.trans h
  have hd : 0 < 1+c*B := by positivity
  have he : 0 < 1+c*b := by positivity
  apply (div_le_iff₀ he).2
  have hid : (1-c*b/(1+c*B))*(1+c*b) = 1 + c^2*b*(B-b)/(1+c*B) := by
    field_simp
   ; ring
  rw [hid]
  have hp : 0 ≤ c^2*b*(B-b)/(1+c*B) := by
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) hb) (sub_nonneg.mpr h)) hd.le
  linarith

theorem loadBarrier (a b c p : K) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (h2 : 2*b ≤ a) (hc : 0 ≤ c)
    (hs : (3/2:K)*a < 1+c*(a/2))
    (hp0 : (1-p)*(1+c*b) ≤ a)
    (hp1 : p*(1+c*(a/2)) ≤ b) : False := by
  have hB : b ≤ a/2 := by linarith
  have ha2 : 0 ≤ a / 2 := by linarith
  have hd : 0 < 1+c*(a/2) := by positivity
  have he : 0 < 1+c*b := by positivity
  have hq0 : 1-p ≤ a/(1+c*b) := (le_div_iff₀ he).2 hp0
  have hq1 : p ≤ b/(1+c*(a/2)) := (le_div_iff₀ hd).2 hp1
  have hm := mul_le_mul_of_nonneg_left (secant c b (a/2) hc hb hB) ha
  have haux : a/(1+c*b) ≤ a*(1-c*b/(1+c*(a/2))) := by
    simpa [div_eq_mul_inv, mul_assoc] using hm
  have hsum : 1 ≤ a*(1-c*b/(1+c*(a/2))) + b/(1+c*(a/2)) := by linarith
  have hlin : 1 ≤ a+b*((1-a*c)/(1+c*(a/2))) := by
    convert hsum using 1
    ring
  by_cases hsgn : 0 ≤ (1-a*c)/(1+c*(a/2))
  · have hcorner : 1 ≤ a+(a/2)*((1-a*c)/(1+c*(a/2))) := hlin.trans (add_le_add_right (mul_le_mul_of_nonneg_right hB hsgn) a)
    have hid : a+(a/2)*((1-a*c)/(1+c*(a/2))) = ((3/2:K)*a)/(1+c*(a/2)) := by
      field_simp
     ; ring
    rw [hid] at hcorner
    have hh := (le_div_iff₀ hd).1 hcorner
    linarith
  · have hh : b*((1-a*c)/(1+c*(a/2))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge hsgn)
    linarith

theorem no_k15 (a b p : K) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (h2 : 2*b ≤ a) (hp0 : (1-p)*(1+30*b*a^14) ≤ a)
    (hp1 : p*(1+15*a^15) ≤ b) : False := by
  apply loadBarrier a b (30*a^14) p ha ha1 hb h2 (by positivity)
  · convert scalar15 a ha ha1.le using 1; ring
  · convert hp0 using 1; ring
  · convert hp1 using 1; ring

theorem no_k16 (a b p : K) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (h2 : 2*b ≤ a) (hp0 : (1-p)*(1+32*b*a^15) ≤ a)
    (hp1 : p*(1+16*a^16) ≤ b) : False := by
  apply loadBarrier a b (32*a^15) p ha ha1 hb h2 (by positivity)
  · convert scalar16 a ha using 1; ring
  · convert hp0 using 1; ring
  · convert hp1 using 1; ring

#print axioms no_k15
#print axioms no_k16
end UniformLoad
