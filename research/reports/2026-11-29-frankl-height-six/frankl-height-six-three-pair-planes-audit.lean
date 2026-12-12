import Mathlib
namespace FranklThreePairPlanes

theorem support_margins (n : ℝ) (hn : 64000000 ≤ n) :
    (19/100)*n ≤ n/5-3 ∧
    (18/100)*n < (19/100)*n-8629 ∧
    n^2/400 < ((18/100)*(7/200)/2)*n^2 := by
  constructor
  · linarith
  constructor
  · linarith
  · have hp : 0 < n^2 := by positivity
    nlinarith only [hp]

theorem mass_margins (n t : ℝ) (hn : 64000000 ≤ n) (ht : n^2/400 ≤ t) :
    t/4 ≤ t/3-228*n ∧ n < t-689*n ∧
    2*t/3+5*n/3 < t-689*n ∧ t/5 ≤ t/4-2*n := by
  have hn0 : 0 ≤ n := by linarith
  have hmul := mul_le_mul_of_nonneg_right hn hn0
  have hh : 160000*n ≤ t := by nlinarith only [hmul,ht]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem residual_product_margins (n : ℝ) (hn : 64000000 ≤ n) :
    (n/10+4)^2 ≤ n^2/80 ∧ n^2/50000 > 918*n := by
  have hn0 : 0 ≤ n := by linarith
  have hm := mul_le_mul_of_nonneg_right hn hn0
  constructor <;> nlinarith only [hn,hm]

/-- Every point absent from one base is present in the other two.
Then a triple intersection recovers each of three containers. -/
theorem double_cover_recover {α : Type*} [DecidableEq α]
    {P Q R U X Y Z : Finset α} (hPX : P ⊆ X) (hQY : Q ⊆ Y)
    (hRZ : R ⊆ Z) (hX : X ⊆ U)
    (hc : ∀ a ∈ U, a ∉ P → a ∈ Q ∧ a ∈ R) :
    X = P ∪ (X ∩ Y ∩ Z) := by
  ext a
  constructor
  · intro ha
    by_cases hp : a ∈ P
    · exact Finset.mem_union_left _ hp
    · obtain ⟨hq,hr⟩ := hc a (hX ha) hp
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨ha,hQY hq⟩,hRZ hr⟩)
  · intro ha
    rcases Finset.mem_union.mp ha with hp | hs
    · exact hPX hp
    · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hs).1).1

#print axioms support_margins
#print axioms mass_margins
#print axioms residual_product_margins
#print axioms double_cover_recover
end FranklThreePairPlanes
