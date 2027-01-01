import HasseBitBudget

/-! Size of explicit fractions. Addition uses the product of the
denominators and multiplication uses the two separate products.
No reduction or gcd estimate is needed for interpolation. -/
namespace HasseCounting

def Fraction (a : ℚ) (b : ℕ) : Prop :=
  ∃ u v : ℤ, v ≠ 0 ∧ |u| ≤ (2 : ℤ)^b ∧ |v| ≤ (2 : ℤ)^b ∧ a = (u : ℚ)/v

namespace Fraction
variable {a b : ℚ} {l r : ℕ}

theorem nat {x : ℕ} (h : x ≤ 2^l) : Fraction (x : ℚ) l := by
  refine ⟨x,1,one_ne_zero,?_,?_,by simp⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  · rw [abs_one]
    exact one_le_pow₀ (by decide)

theorem mono (ha : Fraction a l) (h : l ≤ r) : Fraction a r := by
  obtain ⟨u,v,d,x,y,e⟩ := ha
  have t : (2 : ℤ)^l ≤ 2^r := pow_le_pow_right₀ (by decide) h
  exact ⟨u,v,d,x.trans t,y.trans t,e⟩

private theorem product {x y : ℤ} (hx : |x| ≤ (2 : ℤ)^l) (hy : |y| ≤ (2 : ℤ)^r) :
    |x*y| ≤ (2 : ℤ)^(l+r) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem mul (ha : Fraction a l) (hb : Fraction b r) : Fraction (a*b) (l+r) := by
  obtain ⟨u,v,d,x,y,rfl⟩ := ha
  obtain ⟨w,z,f,p,q,rfl⟩ := hb
  exact ⟨u*w,v*z,mul_ne_zero d f,product x p,product y q,by simp [div_mul_div_comm]⟩

theorem neg (ha : Fraction a l) : Fraction (-a) l := by
  obtain ⟨u,v,d,x,y,rfl⟩ := ha
  exact ⟨-u,v,d,by simpa using x,y,by simp [neg_div]⟩

theorem inv (ha : Fraction a l) (h : a ≠ 0) : Fraction a⁻¹ l := by
  obtain ⟨u,v,d,x,y,rfl⟩ := ha
  have e : u ≠ 0 := by intro e; simp [e] at h
  exact ⟨v,u,e,y,x,by simp⟩

theorem add (ha : Fraction a l) (hb : Fraction b r) : Fraction (a+b) (l+r+1) := by
  obtain ⟨u,v,d,x,y,rfl⟩ := ha
  obtain ⟨w,z,f,p,q,rfl⟩ := hb
  refine ⟨u*z+v*w,v*z,mul_ne_zero d f,?_,?_,?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [pow_succ,mul_two]
    exact add_le_add (product x q) (product y p)
  · exact (product y q).trans (pow_le_pow_right₀ (by decide) (Nat.le_succ _))
  · rw [div_add_div _ _ (by exact_mod_cast d) (by exact_mod_cast f)]
    push_cast
    ring

variable {A : Type} (s : Finset A) (f : A → ℚ)

theorem prod (h : ∀ i ∈ s, Fraction (f i) l) :
    Fraction (∏ i ∈ s, f i) (s.card*l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,zero_mul]
    simpa using (nat (x := 1) (l := 0) (by decide))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum (h : ∀ i ∈ s, Fraction (f i) l) :
    Fraction (∑ i ∈ s, f i) (s.card*(l+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,zero_mul]
    simpa using (nat (x := 0) (l := 0) (by decide))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    rw [add_comm (f i),← Nat.add_assoc]
    exact (ih fun j hj => h j (Finset.mem_insert_of_mem hj)).add (h i (by simp))

end Fraction
end HasseCounting
