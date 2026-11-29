import Mathlib

namespace VertexIntegrityGoodSamples
open Polynomial

variable {I : Type*}

noncomputable def goodSamples (C : Finset ℤ) (S : Finset I)
    (p : I → ℚ[X]) : Finset ℤ := by
  classical
  exact C.filter fun t => ∀ i ∈ S, (p i).eval (t : ℚ) ≠ 0

theorem goodSamples_mem {C : Finset ℤ} {S : Finset I} {p : I → ℚ[X]} {t : ℤ} :
    t ∈ goodSamples C S p ↔ t ∈ C ∧ ∀ i ∈ S, (p i).eval (t : ℚ) ≠ 0 := by
  classical
  simp [goodSamples]

theorem bad_card_le (C : Finset ℤ) (S : Finset I) (p : I → ℚ[X])
    (hp : ∀ i ∈ S, p i ≠ 0) :
    (C \ goodSamples C S p).card ≤ ∑ i ∈ S, (p i).natDegree := by
  classical
  let Q := ∏ i ∈ S, p i
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  let bad := C \ goodSamples C S p
  have hcast : Function.Injective ((↑) : ℤ → ℚ) := Int.cast_injective
  have hsub : bad.image ((↑) : ℤ → ℚ) ⊆ Q.roots.toFinset := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htC,htbad⟩ := Finset.mem_sdiff.mp ht
    have hnot : ¬ ∀ i ∈ S, (p i).eval (t : ℚ) ≠ 0 :=
      fun hs => htbad (goodSamples_mem.mpr ⟨htC,hs⟩)
    push Not at hnot
    obtain ⟨i,hi,hval⟩ := hnot
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hQ).mpr
    change Q.eval (t : ℚ) = 0
    change (∏ i ∈ S, p i).eval (t : ℚ) = 0
    rw [show (∏ i ∈ S, p i).eval (t : ℚ) =
        ∏ i ∈ S, (p i).eval (t : ℚ) from map_prod (Polynomial.evalRingHom (t : ℚ)) _ _]
    exact Finset.prod_eq_zero hi hval
  calc
    bad.card = (bad.image ((↑) : ℤ → ℚ)).card := (Finset.card_image_of_injective _ hcast).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ ∑ i ∈ S, (p i).natDegree := Polynomial.natDegree_prod_le _ _

theorem enough (C : Finset ℤ) (S : Finset I) (p : I → ℚ[X])
    (hp : ∀ i ∈ S, p i ≠ 0) (D : ℕ)
    (hC : ∑ i ∈ S, (p i).natDegree + (D + 1) ≤ C.card) :
    D + 1 ≤ (goodSamples C S p).card := by
  classical
  have hsub : goodSamples C S p ⊆ C := fun _ h => (goodSamples_mem.mp h).1
  have hc := Finset.card_sdiff_of_subset hsub
  have hg := Finset.card_le_card hsub
  have hb := bad_card_le C S p hp
  omega

#print axioms bad_card_le
#print axioms enough
end VertexIntegrityGoodSamples
