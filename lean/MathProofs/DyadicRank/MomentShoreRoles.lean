import MathProofs.DyadicRank.MomentShoreFormula
import MathProofs.DyadicRank.PairProfiles

/-! Specialize the pattern to the directed two-step paths, with no
loops, repetitions of middle images or endpoint collisions. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset Sieve.Pinned Tape.Formula
open scoped Classical
variable {n p : ℕ} {R : Type} [CommRing R]

def need (p : ℕ) (i j : Role p) : Prop :=
  (∃ a : Fin p, i = .inl false ∧ j = .inr a) ∨
  (∃ a : Fin p, i = .inr a ∧ j = .inl true)

def assignments (n p : ℕ) : (Fin n × Fin n × (Fin p → Fin n)) ≃ (Role p → Fin n) where
  toFun a := imageOf a.1 a.2.1 a.2.2
  invFun f := (f (.inl false),f (.inl true),fun i => f (.inr i))
  left_inv := by rintro ⟨x,y,f⟩; rfl
  right_inv := by
    intro f
    funext j
    rcases j with b|i
    · cases b <;> rfl
    · rfl

theorem images (v x y : Fin n) (N : Fin n → List (Fin n)) (f : Fin p → Fin n) :
    Fits v N (need p) univ univ (fun _ _ => True) (imageOf x y f) ↔
      x ≠ y ∧ Function.Injective f ∧ ∀ i, f i ∈ allowed N x y := by
  constructor
  · intro h
    have hi : Function.Injective (imageOf x y f) :=
      by intro i j; exact h.unique i (mem_univ _) j (mem_univ _)
    refine ⟨fun e => ?_,by intro i j e; exact Sum.inr.inj (@hi (.inr i) (.inr j) e),?_⟩
    · have he : (Sum.inl false : Role p) = .inl true := @hi (.inl false) (.inl true) e
      cases he
    · intro i
      rw [mem_allowed]
      refine ⟨fun e => ?_,fun e => ?_,?_,?_⟩
      · have he : (Sum.inr i : Role p) = .inl false := @hi (.inr i) (.inl false) e
        cases he
      · have he : (Sum.inr i : Role p) = .inl true := @hi (.inr i) (.inl true) e
        cases he
      · exact h.arc (.inl false) (mem_univ _) (.inr i) (mem_univ _) (Or.inl ⟨i,rfl,rfl⟩)
      · exact h.arc (.inr i) (mem_univ _) (.inl true) (mem_univ _) (Or.inr ⟨i,rfl,rfl⟩)
  · rintro ⟨hxy,hf,ha⟩
    have hm (i : Fin p) := (mem_allowed N x y _).mp (ha i)
    refine ⟨fun i h => (h (mem_univ i)).elim,fun _ _ => mem_univ _,fun _ _ => trivial,?_,?_⟩
    · rintro (b|i) _ (c|j) _ he
      · cases b <;> cases c <;> first | rfl | exact (hxy he).elim | exact (hxy he.symm).elim
      · cases b
        · exact ((hm j).1 he.symm).elim
        · exact ((hm j).2.1 he.symm).elim
      · cases c
        · exact ((hm i).1 he).elim
        · exact ((hm i).2.1 he).elim
      · exact congrArg Sum.inr (hf he)
    · rintro i _ j _ (⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩)
      · exact (hm a).2.2.1
      · exact (hm a).2.2.2

theorem root_mass (z : Role p × Fin n → R) (v : Fin n) (N : Fin n → List (Fin n)) :
    mass z v N (need p) univ univ (fun _ _ => True) = value z (circuit N p) := by
  rw [mass,placements,sum_filter,← Equiv.sum_comp (assignments n p),value_circuit]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun f _ => ?_
  change (if Fits v N (need p) univ univ (fun _ _ => True) (imageOf x y f)
      then ∏ i, z (i,imageOf x y f i) else 0) = term N z x y f
  rw [← Raw.labels_prod (imageOf x y f) z,labels_product,term]
  by_cases h : x ≠ y <;> simp [images,h]

end DyadicRank.MomentShore
