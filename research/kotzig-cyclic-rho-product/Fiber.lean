import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KotzigProduct

/-- Cancels the low-coordinate factor in the cyclic product. -/
theorem lift_same_base_cancel {m q r a b : ℤ} (hm : m ≠ 0)
    (h : m*q ∣ (r+m*a)-(r+m*b)) : q ∣ a-b := by
  rw [show (r+m*a)-(r+m*b) = m*(a-b) by ring] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  have eq : m*(a-b) = m*(q*z) := by simpa [mul_assoc] using hz
  exact mul_left_cancel₀ hm eq

/-- A signed oriented difference has the correct reduction to its base residue. -/
theorem lift_edge_reduction (m x y a b : ℤ) :
    m ∣ ((y+m*b)-(x+m*a))-(y-x) := by
  refine ⟨b-a,?_⟩
  ring

/-- Multiplication by 2 is cancellable modulo every positive odd fiber size. -/
theorem double_cancel_odd {q a b : ℤ} (hq : Odd q)
    (h : q ∣ 2*(a-b)) : q ∣ a-b := by
  obtain ⟨k,hk⟩ := hq
  obtain ⟨z,hz⟩ := h
  refine ⟨(a-b)-k*z,?_⟩
  calc
    a-b = (1+2*k)*(a-b)-k*(2*(a-b)) := by ring
    _ = q*((a-b)-k*z) := by rw [hz,hk]; ring

/-- Distinct low base residues give distinct lifted vertex residues. -/
theorem lift_vertex_sep {m q x y a b : ℤ} (hx : 0 ≤ x ∧ x < m)
    (hy : 0 ≤ y ∧ y < m)
    (h : m*q ∣ (y+m*b)-(x+m*a)) : x = y := by
  have hd : m ∣ (y+m*b)-(x+m*a) := dvd_trans (dvd_mul_right m q) h
  have hr : m ∣ y-x := by
    convert Int.dvd_sub hd (lift_edge_reduction m x y a b) using 1; ring
  obtain ⟨z,hz⟩ := hr
  by_contra hneq
  have hmm : 0 < m := by omega
  by_cases hpos : 0 < z
  · have h1 : 1 ≤ z := by omega
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hmm)
    nlinarith
  · have h1 : z ≤ -1 := by
      have h0 : z ≠ 0 := by
        intro hz0
        rw [hz0, mul_zero] at hz
        omega
      omega
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hmm)
    nlinarith

open scoped BigOperators in
theorem fiber_template_necessity {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G]
    (p w : I ≃ G) (a : I → G) (h : ∀ i, w i = p i - a i) :
    ∑ i, a i = 0 := by
  have hp : (∑ i, p i) = ∑ z : G, z := Equiv.sum_comp p id
  have hw : (∑ i, w i) = ∑ z : G, z := Equiv.sum_comp w id
  calc
    ∑ i, a i = ∑ i, (p i - w i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h, sub_sub_cancel]
    _ = (∑ i, p i) - ∑ i, w i := Finset.sum_sub_distrib (fun i => p i) (fun i => w i)
    _ = 0 := by rw [hp,hw,sub_self]

/-- Signed difference uniqueness gives unique covering of oriented host edges. -/
theorem cyclic_decomposition_of_differences {E G : Type*} [AddCommGroup G]
    (s t : E → G) (hi : Function.Injective (fun e => t e - s e))
    (hs : ∀ d : G, d ≠ 0 → ∃ e, t e - s e = d)
    (a b : G) (hne : a ≠ b) :
    ∃! z : E × G, z.2+s z.1 = a ∧ z.2+t z.1 = b := by
  obtain ⟨e,he⟩ := hs (b-a) (sub_ne_zero.mpr hne.symm)
  refine ⟨(e,a-s e), ⟨?_,?_⟩, ?_⟩
  · exact sub_add_cancel _ _
  · change a-s e+t e=b
    calc
      a-s e+t e=a+(t e-s e) := by abel
      _ = b := by rw [he]; abel
  · rintro ⟨f,k⟩ ⟨hk,hkt⟩
    change k+s f=a at hk
    change k+t f=b at hkt
    have hdif : t f-s f=b-a := by
      rw [←hkt, ←hk]; abel
    have hf : f=e := hi (hdif.trans he.symm)
    subst f
    exact Prod.ext rfl (eq_sub_iff_add_eq.mpr hk)

end KotzigProduct

#print axioms KotzigProduct.lift_same_base_cancel
#print axioms KotzigProduct.double_cancel_odd
#print axioms KotzigProduct.lift_vertex_sep
#print axioms KotzigProduct.fiber_template_necessity
#print axioms KotzigProduct.cyclic_decomposition_of_differences
