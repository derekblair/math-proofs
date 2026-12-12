import Mathlib

open scoped BigOperators
namespace JumpMoments

/-- Each forced subset contributes `(z-1)^size` to a single order. -/
theorem oneOrder {A : Type*} [DecidableEq A] (B : Finset A) (z : ℤ) :
    (∑ S ∈ B.powerset, (z-1)^S.card) = z^B.card := by
  have h := Finset.prod_one_add (f := fun _ : A => z-1) B
  simpa only [Finset.prod_const, add_sub_cancel] using h.symm

/-- Weighted binomial inversion over all exact extensions. The forced-subset
counter may count by any method; no assumption on that method is used. -/
theorem histogram {A W : Type*} [DecidableEq A] (E : Finset A)
    (orders : Finset W) (bumps : W → Finset A)
    (h : ∀ w ∈ orders, bumps w ⊆ E) (z : ℤ) :
    (∑ S ∈ E.powerset,
        (∑ w ∈ orders, if S ⊆ bumps w then 1 else (0 : ℤ)) * (z-1)^S.card) =
      ∑ w ∈ orders, z^(bumps w).card := by
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← oneOrder (bumps w) z]
  symm
  calc
    _ = ∑ S ∈ (bumps w).powerset, (if S ⊆ bumps w then (z-1)^S.card else 0) := by
      apply Finset.sum_congr rfl
      intro S hB
      simp [Finset.mem_powerset.mp hB]
    _ = _ := Finset.sum_subset (Finset.powerset_mono.mpr (h w hw)) (by
      intro S hU hB
      simp only [Finset.mem_powerset] at hB
      simp [hB])

/-- Distinct selected arcs with the same tail, or with the same head,
cannot coexist in a word. Assign each arc to an occupied cover slot. -/
theorem atMostTwoPerCover {V : Type*} [DecidableEq V]
    (C : Finset V) (S : Finset (V × V))
    (hit : ∀ e ∈ S, e.1 ∈ C ∨ e.2 ∈ C)
    (out : ∀ e ∈ S, ∀ f ∈ S, e.1 = f.1 → e = f)
    (inc : ∀ e ∈ S, ∀ f ∈ S, e.2 = f.2 → e = f) :
    S.card ≤ 2*C.card := by
  let pick (e : V × V) : V × Bool :=
    if e.1 ∈ C then (e.1,true) else (e.2,false)
  have inj : Set.InjOn pick ↑S := by
    intro e he f hf h
    change e ∈ S at he
    change f ∈ S at hf
    by_cases a : e.1 ∈ C <;> by_cases b : f.1 ∈ C <;>
      simp [pick,a,b] at h
    · exact out e he f hf h
    · exact inc e he f hf h
  have sub : S.image pick ⊆ C ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    rcases hit e he with a|b
    · simp [pick,a]
    · by_cases a : e.1 ∈ C <;> simp [pick,a,b]
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_product] at h
  simpa [Nat.mul_comm] using h

#print axioms oneOrder
#print axioms histogram
#print axioms atMostTwoPerCover
end JumpMoments
