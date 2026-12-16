import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped BigOperators
namespace FranklDeficitTwo
variable {V : Type*} [DecidableEq V]

/-- Summing the equalized count, with at most one miss surcharge per point. -/
theorem support_overlap (n r m d misses W : ℤ)
    (rows : d=n+1) (width : r=n+2)
    (weight : W≤2*r+m+misses) (cost : 3*d+m-3≤W)
    (support : m≤n-2) : m-misses≤2 := by omega

/-- If every member contains a fixed part, projection onto the remaining
support is injective. -/
theorem common_core_bound {F : Finset (Finset V)} {T A : Finset V}
    (sub : ∀ G ∈ F, G ⊆ T)
    (core : ∀ G ∈ F, T \ A ⊆ G) :
    F.card ≤ 2^(T ∩ A).card := by
  have inj : Set.InjOn (fun G : Finset V => G ∩ A) F := by
    intro G hG H hH gh
    ext z
    by_cases hz : z ∈ A
    · have eh := Finset.ext_iff.mp gh z
      simpa [hz] using eh
    · constructor
      · intro h
        exact core H hH (mem_sdiff.mpr ⟨sub G hG h,hz⟩)
      · intro h
        exact core G hG (mem_sdiff.mpr ⟨sub H hH h,hz⟩)
  rw [← card_image_of_injOn inj, ← card_powerset]
  apply card_le_card
  intro G hG
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hG
  exact mem_powerset.mpr fun z hz => mem_inter.mpr ⟨sub H hH (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩

/-- Every join into a proper row is ruled out by the three-point minimum.
The maximum then forces a common core in the double-avoiding family. -/
theorem proper_row_contradiction {F X : Finset (Finset V)} {T C A : Finset V}
    (more : 4 < F.card) (minsize : ∀ G ∈ F, 3 ≤ G.card)
    (sub : ∀ G ∈ F, G ⊆ T) (top : T ⊆ C)
    (hA : A ∈ X) (properA : A ≠ C)
    (join : ∀ B ∈ X, ∀ G ∈ F, B ∪ G ∈ X)
    (small : ∀ B ∈ X, B ≠ C → (T ∩ B).card ≤ 2) : False := by
  have hcore : ∀ G ∈ F, T \ A ⊆ G := by
    intro G hG
    have eq : A ∪ G = C := by
      by_contra h
      have gsub : G ⊆ T ∩ (A ∪ G) := fun z hz =>
        mem_inter.mpr ⟨sub G hG hz, mem_union.mpr (Or.inr hz)⟩
      have large := card_le_card gsub
      have m := minsize G hG
      have s := small _ (join A hA G hG) h
      omega
    intro z hz
    have hin : z ∈ C := top (mem_sdiff.mp hz).1
    rw [← eq] at hin
    exact (mem_union.mp hin).resolve_left (mem_sdiff.mp hz).2
  have cap := common_core_bound sub hcore
  have bound : 2^(T ∩ A).card ≤ 4 :=
    calc
      _ ≤ 2^2 := Nat.pow_le_pow_right (by decide) (small A hA properA)
      _ = 4 := rfl
  omega

/-- If all proper rows touch at most k support points and the support is
larger than 2k, their proper subfamily is union-closed and lives on k bits. -/
theorem proper_fiber_cap {X : Finset (Finset V)} {T C : Finset V} {k : ℕ}
    (wide : 2*k < T.card) (under : T ⊆ C)
    (nonempty : (X.erase C).Nonempty)
    (uc : ∀ A ∈ X, ∀ B ∈ X, A ∪ B ∈ X)
    (absorb : ∀ A ∈ X, A ≠ C → A ∪ T = C)
    (small : ∀ B ∈ X, B ≠ C → (T ∩ B).card ≤ k) :
    (X.erase C).card ≤ 2^k := by
  let Y := X.erase C
  have hy (A : Finset V) (h : A ∈ Y) : A ≠ C ∧ A ∈ X := mem_erase.mp h
  have Yuc (A : Finset V) (ha : A ∈ Y) (B : Finset V) (hb : B ∈ Y) :
      A ∪ B ∈ Y := by
    apply mem_erase.mpr
    refine ⟨?_, uc _ (hy _ ha).2 _ (hy _ hb).2⟩
    intro hc
    have hsmall := card_union_le (T ∩ A) (T ∩ B)
    rw [← inter_union_distrib_left, hc, inter_eq_left.mpr under] at hsmall
    have a := small A (hy _ ha).2 (hy _ ha).1
    have b := small B (hy _ hb).2 (hy _ hb).1
    omega
  obtain ⟨M,hM,maxM⟩ := exists_max_image Y Finset.card nonempty
  have sub (A : Finset V) (ha : A ∈ Y) : A ⊆ M := by
    have mm : (A ∪ M).card ≤ M.card := maxM _ (Yuc A ha M hM)
    have eq : M = A ∪ M := eq_of_subset_of_card_le (subset_union_right) mm
    exact eq ▸ subset_union_left
  have core (A : Finset V) (ha : A ∈ Y) : M \ T ⊆ A := by
    intro z hz
    have zC : z ∈ C := by
      rw [← absorb M (hy _ hM).2 (hy _ hM).1]
      exact mem_union.mpr (Or.inl (mem_sdiff.mp hz).1)
    rw [← absorb A (hy _ ha).2 (hy _ ha).1] at zC
    exact (mem_union.mp zC).resolve_right (mem_sdiff.mp hz).2
  refine (common_core_bound sub core).trans ?_
  rw [inter_comm M T]
  exact Nat.pow_le_pow_right (by decide) (small M (hy _ hM).2 (hy _ hM).1)

#print axioms support_overlap
#print axioms common_core_bound
#print axioms proper_row_contradiction
#print axioms proper_fiber_cap
end FranklDeficitTwo
