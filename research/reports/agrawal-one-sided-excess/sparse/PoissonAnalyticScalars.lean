import Mathlib
namespace AgrawalPoissonCaps

def analyticCases : List (ℚ × ℚ × ℚ) :=
  [(1/169,76923/1000000,776284703538394915/2^56),
   (1/144,83333/1000000,703251571921150552/2^56),
   (1/100,100000/1000000,571223995292872201/2^56),
   (1/64,125000/1000000,444939024366401192/2^56),
   (1/49,142857/1000000,385023098352960356/2^56),
   (1/36,166666/1000000,319199868643507704/2^56),
   (1/25,200000/1000000,253084791819480337/2^56),
   (1/16,250000/1000000,190146430612183756/2^56),
   (1/12,288675/1000000,157998389788168369/2^56),
   (1/9,333333/1000000,126582181306747646/2^56),
   (1/6,408248/1000000,91452489906114168/2^56),
   (1/4,500000/1000000,62770842659786716/2^56),
   (3/8,612372/1000000,39546429451761557/2^56),
   (1/2,707106/1000000,26189648279040016/2^56),
   (5/8,790569/1000000,16813438608849851/2^56),
   (3/4,866025/1000000,9806523989735040/2^56),
   (7/8,935414/1000000,4053239664633446/2^56)]

def expPoly (a : ℚ) : ℚ := ∑ k ∈ Finset.range 21, a^k/(k.factorial:ℚ)
def base (b : ℚ) : ℚ := 1/b-1
def upperBound (a b : ℚ) : ℚ := base b/2+(2/5)*(1-a)*min (1/(1+a+a^2/2)) (10/(27*a))
def lowerBound (a b : ℚ) : ℚ := 3*base b/4+(1-a)/30+26/expPoly (480*a)
def valid (t : ℚ×ℚ×ℚ) : Prop :=
  1/169 ≤ t.1 ∧ t.1 < 1 ∧ 0 < t.2.1 ∧ (t.2.1)^2 ≤ t.1 ∧
  upperBound t.1 t.2.1 + 56/100000 < t.2.2 ∧
  lowerBound t.1 t.2.1 + 29/100000 < t.2.2

instance (t : ℚ×ℚ×ℚ) : Decidable (valid t) := by unfold valid; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticCases_verified : ∀ t ∈ analyticCases, valid t := by
  simp only [analyticCases,List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals decide +kernel

#print axioms analyticCases_verified

theorem real_analyticCaps {t : ℚ×ℚ×ℚ} (ht : t ∈ analyticCases) :
    (1 / Real.sqrt (t.1:ℝ)-1)/2 + (2/5)*(1-(t.1:ℝ))*
      min (1/(1+(t.1:ℝ)+(t.1:ℝ)^2/2)) (10/(27*(t.1:ℝ))) ≤ (t.2.2:ℝ) ∧
    3*(1 / Real.sqrt (t.1:ℝ)-1)/4 + (1-(t.1:ℝ))/30 +
      26*Real.exp (-(480*(t.1:ℝ))) ≤ (t.2.2:ℝ) := by
  obtain ⟨hamin,hamax,hbp,hbs,hu,hl⟩ := analyticCases_verified t ht
  let a := (t.1:ℝ)
  let b := (t.2.1:ℝ)
  have ha0 : 0 ≤ a := by
    have H : (1/169:ℝ) ≤ a := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 hamin
    linarith
  have hb : 0 < b := Rat.cast_pos.2 hbp
  have hs : b^2 ≤ a := by
    simpa only [Rat.cast_pow] using (Rat.cast_le (K:=ℝ)).2 hbs
  have hbase : 1 / Real.sqrt a-1 ≤ 1/b-1 := by
    have h := one_div_le_one_div_of_le hb ((Real.le_sqrt hb.le ha0).2 hs)
    linarith
  let P := ∑ k ∈ Finset.range 21, (480*a)^k / (k.factorial:ℝ)
  have hP : 0 < P := by
    have H := Finset.single_le_sum (s:=Finset.range 21)
      (f:=fun k : ℕ => (480*a)^k / (k.factorial:ℝ))
      (fun k _ => by positivity) (show 0 ∈ Finset.range 21 by decide)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at H
    exact zero_lt_one.trans_le H
  have hPE : P ≤ Real.exp (480*a) :=
    Real.sum_le_exp_of_nonneg (by positivity) 21
  have hTail : 26*Real.exp (-(480*a)) ≤ (26:ℝ)/P := by
    rw [Real.exp_neg]
    have H := (inv_le_inv₀ (Real.exp_pos _) hP).2 hPE
    calc
      _ ≤ 26*P⁻¹ := mul_le_mul_of_nonneg_left H (by norm_num)
      _ = _ := by ring
  have U : (↑(upperBound t.1 t.2.1) : ℝ) + 56/100000 < (t.2.2:ℝ) := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).2 hu
  have L : (↑(lowerBound t.1 t.2.1) : ℝ) + 29/100000 < (t.2.2:ℝ) := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).2 hl
  unfold upperBound base at U
  unfold lowerBound base expPoly at L
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_min,
    Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sum,Rat.cast_natCast] at U L
  change (1/b-1)/2+(2/5)*(1-a)*min (1/(1+a+a^2/2)) (10/(27*a)) +
    56/100000 < (t.2.2:ℝ) at U
  change 3*(1/b-1)/4+(1-a)/30+26/P+29/100000 < (t.2.2:ℝ) at L
  change (1 / Real.sqrt a-1)/2 + (2/5)*(1-a)*min (1/(1+a+a^2/2)) (10/(27*a))
      ≤ (t.2.2:ℝ) ∧ 3*(1 / Real.sqrt a-1)/4 + (1-a)/30 +
      26*Real.exp (-(480*a)) ≤ (t.2.2:ℝ)
  constructor <;> linarith
#print axioms real_analyticCaps
end AgrawalPoissonCaps
