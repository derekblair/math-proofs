import URMSignedRank

namespace URMSignedRank
open Finset

/-- A free chain of length n has n+1 strict placements and n possible
ties when a new fixed anchor splits its gap. -/
theorem anchor (n : ℕ) :
    (∑ _i : Fin (n+1), (-1 : ℤ)^n) + (∑ _j : Fin n, (-1 : ℤ)^(n-1)) = (-1 : ℤ)^n := by
  cases n with
  | zero => simp
  | succ n =>
    simp [pow_succ]
    ring

theorem gaps {I : Type} (g : Finset I) (p q : I → ℕ) :
    (∏ i ∈ g, mergeWeight (p i) (q i)) =
      (-1 : ℤ)^(∑ i ∈ g, p i) * (-1 : ℤ)^(∑ i ∈ g, q i) := by
  simp only [mergeWeight_eq,pow_add,prod_mul_distrib,prod_pow_eq_pow_sum]

variable {R : Type} [DecidableEq R]

def charge (s t : Finset R) : ℤ := (-1 : ℤ)^(s \ t).card

theorem charge_trans {s t u : Finset R} (ht : t ⊆ s) (hu : u ⊆ t) :
    charge s t * charge t u = charge s u := by
  unfold charge
  rw [← pow_add,card_sdiff_of_subset ht,card_sdiff_of_subset hu,
    card_sdiff_of_subset (hu.trans ht)]
  congr 1
  have := card_le_card ht
  have := card_le_card hu
  omega

/-- Count lost values, even when many occurrences copy the same rank. -/
def projectSign {T U : Type} [Fintype T] [Fintype U] (r : T → R) (f : U → T) :=
  charge (univ.image r) (univ.image (r ∘ f))

theorem project_comp {T U V : Type} [Fintype T] [Fintype U] [Fintype V]
    (r : T → R) (f : U → T) (g : V → U) :
    projectSign r f * projectSign (r ∘ f) g = projectSign r (f ∘ g) := by
  apply charge_trans
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨f i,mem_univ _,rfl⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨g i,mem_univ _,rfl⟩

end URMSignedRank
#print axioms URMSignedRank.anchor
#print axioms URMSignedRank.gaps
#print axioms URMSignedRank.charge_trans
#print axioms URMSignedRank.project_comp
