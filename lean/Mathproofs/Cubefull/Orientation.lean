import Mathproofs.Cubefull.ProductUpper
import Mathproofs.Cubefull.IntBox

namespace CubefullSearch.IntBox

/-- Any one of the three expanded contributions of a leg. -/
def leg (total left right h : ℚ) (i : Fin 3) : ℚ :=
  if i = 0 then (total - h) / 2 else if i = 1 then left - h else right - h

theorem leg_shift (total left right h k : ℚ) (hkle : h ≤ k) (i : Fin 3) :
    leg total left right h i ≤ leg total left right k i + (k - h) := by
  fin_cases i <;> norm_num [leg] <;> linarith

theorem mix_mono (f h k u v U V α β : ℚ)
    (hh : h ≤ k) (ha : 0 ≤ α) (hb : 0 ≤ β) (ht : α + β ≤ 1)
    (hu : u ≤ U + (k - h)) (hv : v ≤ V + (k - h)) :
    f + h + (α*u + β*v) ≤ f + k + (α*U + β*V) := by
  have hm := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  have hd : (α+β)*(k-h) ≤ k-h := by
    simpa using mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hh)
  calc
    f + h + (α*u + β*v) ≤ f+h+(α*(U+(k-h)) + β*(V+(k-h))) :=
      add_le_add (le_refl _) hm
    _ = (f+h+(α*U+β*V)) + (α+β)*(k-h) := by ring
    _ ≤ (f+h+(α*U+β*V)) + (k-h) := add_le_add (le_refl _) hd
    _ = f+k+(α*U+β*V) := by ring

inductive Term where
  | left (i : Fin 3)
  | right (j : Fin 3)
  | cross (i j : Fin 3)
  deriving DecidableEq

/-- Exact affine expansions of the three terms in the real recovery
exponent, before taking their maxima. The two weights are p/(2(p+q))
and q/(2(p+q)) in the original dispatcher. -/
def term (f A a₁ a₂ G g₁ g₂ α β h : ℚ) : Term → ℚ
  | .left i => f+h+((1/3 : ℚ)*leg A a₁ a₂ h i + 0)
  | .right j => f+h+(0+(1/3 : ℚ)*leg G g₁ g₂ h j)
  | .cross i j => f+h+(α*leg A a₁ a₂ h i + β*leg G g₁ g₂ h j)

theorem term_mono (f A a₁ a₂ G g₁ g₂ α β h k : ℚ)
    (hh : h ≤ k) (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α+β ≤ 1) (i : Term) :
    term f A a₁ a₂ G g₁ g₂ α β h i ≤ term f A a₁ a₂ G g₁ g₂ α β k i := by
  cases i with
  | left i =>
    simpa [term] using mix_mono f h k (leg A a₁ a₂ h i) 0 (leg A a₁ a₂ k i) 0
      (1/3) 0 hh (by norm_num) (by norm_num) (by norm_num)
      (leg_shift A a₁ a₂ h k hh i) (by linarith)
  | right j =>
    simpa [term] using mix_mono f h k 0 (leg G g₁ g₂ h j) 0 (leg G g₁ g₂ k j)
      0 (1/3) hh (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (leg_shift G g₁ g₂ h k hh j)
  | cross i j =>
    exact mix_mono f h k _ _ _ _ α β hh ha hb hab
      (leg_shift A a₁ a₂ h k hh i) (leg_shift G g₁ g₂ h k hh j)

theorem h_plane_first (A G aL gH : ℚ) (ha : aL ≤ A) (hg : G ≤ gH) :
    (9/8 : ℚ)*(A*G) ≤ (9/8 : ℚ)*(aL*G + gH*A - aL*gH) :=
  mul_le_mul_of_nonneg_left (CubefullSearch.product_upper_first A G aL gH ha hg) (by norm_num)

theorem h_plane_second (A G aH gL : ℚ) (ha : A ≤ aH) (hg : gL ≤ G) :
    (9/8 : ℚ)*(A*G) ≤ (9/8 : ℚ)*(aH*G + gL*A - aH*gL) :=
  mul_le_mul_of_nonneg_left (CubefullSearch.product_upper_second A G aH gL ha hg) (by norm_num)

/-- Link a failed true-cost test to at least one integer affine row from
a disjunction, once the emitted row-to-term identity is supplied. -/
theorem a_failed_option_gives_row
    (f A a₁ a₂ G g₁ g₂ α β h k R : ℚ)
    (rows : List Row) (x : Fin 6 → ℚ)
    (hh : h ≤ k) (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α+β ≤ 1)
    (matches : ∀ i, ∃ r ∈ rows, ∃ d : ℚ, 0 ≤ d ∧
      r.eval x = d*(R-term f A a₁ a₂ G g₁ g₂ α β k i))
    (bad : ∃ i, R ≤ term f A a₁ a₂ G g₁ g₂ α β h i) :
    ∃ r ∈ rows, r.eval x ≤ 0 := by
  obtain ⟨i, hbad⟩ := bad
  obtain ⟨r, hmem, d, hd, hr⟩ := matches i
  refine ⟨r,hmem,?_⟩
  rw [hr]
  exact mul_nonpos_of_nonneg_of_nonpos hd
    (sub_nonpos.mpr (le_trans hbad (term_mono f A a₁ a₂ G g₁ g₂ α β h k hh ha hb hab i)))

end CubefullSearch.IntBox

#print axioms CubefullSearch.IntBox.term_mono
#print axioms CubefullSearch.IntBox.a_failed_option_gives_row
