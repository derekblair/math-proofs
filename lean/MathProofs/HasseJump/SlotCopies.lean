import MathProofs.HasseJump.SlotExtract
import MathProofs.HasseJump.SlotProduct
import Mathlib.Data.Fintype.BigOperators

/-! # Realizing the interpolation grid with private leaves

Give each slot in the first mask a copies and each slot in the second b
copies. Each leaf has a unique name, even when its slot is repeated.
Disjoint masks allow the product over free slots to split into two powers.
-/

namespace HasseJump.Clique.Slots
open Finset

variable {V : Type} [DecidableEq V]

def copiesAt (A B : Finset (V × Bool)) (a b : ℕ) (q : V × Bool) : ℕ :=
  (if q ∈ A then a else 0) + (if q ∈ B then b else 0)

abbrev LeafCopies (A B : Finset (V × Bool)) (a b : ℕ) :=
  (q : V × Bool) × Fin (copiesAt A B a b q)

def copyOwner (A B : Finset (V × Bool)) (a b : ℕ) (w : LeafCopies A B a b) : V × Bool :=
  w.1

variable [Fintype V]

theorem card_leafCopies (A B : Finset (V × Bool)) (a b : ℕ) :
    Fintype.card (LeafCopies A B a b) = A.card * a + B.card * b := by
  have one (T : Finset (V × Bool)) (d : ℕ) :
      (∑ q : V × Bool, if q ∈ T then d else 0) = T.card * d := by
    have all : univ.filter (fun q => q ∈ T) = T := by ext q; simp
    rw [← sum_filter,all]
    simp
  unfold LeafCopies
  rw [Fintype.card_sigma]
  calc
    _ = ∑ q, copiesAt A B a b q :=
      sum_congr rfl fun q _ => Fintype.card_fin (copiesAt A B a b q)
    _ = _ := by
      unfold copiesAt
      rw [sum_add_distrib,one A a,one B b]

theorem card_leafCopies_le {A B : Finset (V × Bool)} (dis : Disjoint A B)
    {a b : ℕ} (ha : a ≤ A.card) (hb : b ≤ B.card) :
    Fintype.card (LeafCopies A B a b) ≤ (2 * Fintype.card V)^2 := by
  have h := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint dis,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] at h
  rw [card_leafCopies,pow_two]
  calc
    _ ≤ A.card * (2 * Fintype.card V) + B.card * (2 * Fintype.card V) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ h

theorem multiplicity_copyOwner (A B : Finset (V × Bool)) (a b : ℕ) (q : V × Bool) :
    multiplicity (copyOwner A B a b) q = copiesAt A B a b q := by
  let put : Fin (copiesAt A B a b q) → LeafCopies A B a b := fun j => ⟨q,j⟩
  have inj : Function.Injective put := by
    intro j k e
    exact eq_of_heq (Sigma.mk.inj e).2
  have fibre : (univ.filter fun w => copyOwner A B a b w = q) = univ.image put := by
    ext ⟨r,j⟩
    constructor
    · intro h
      have e : r = q := (mem_filter.mp h).2
      subst r
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    · intro h
      obtain ⟨k,_,e⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,(congrArg (copyOwner A B a b) e).symm⟩
  rw [multiplicity,fibre,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

omit [DecidableEq V] in
theorem free_iff_bit (S : V → V → Bool) (q : V × Bool) : Free S q ↔ bit q S = false := by
  rw [bit,decide_eq_false_iff_not]
  constructor
  · rintro h ⟨y,e⟩
    exact Bool.eq_false_iff.mp (h y) e
  · intro h y
    exact Bool.eq_false_iff.mpr fun e => h ⟨y,e⟩

open scoped Classical

private theorem power_vacant (S : V → V → Bool) (A : Finset (V × Bool)) (z : ℚ) :
    (∏ q ∈ univ.filter (fun q => Free S q), if q ∈ A then z else 1) =
      z ^ vacant A S := by
  have keep : (univ.filter (fun q => Free S q)).filter (fun q => q ∈ A) =
      A.filter (fun q => bit q S = false) := by
    ext q
    simp only [mem_filter,mem_univ,true_and,free_iff_bit,and_comm]
  rw [← prod_filter,keep,prod_const,vacant]

theorem copies_product {A B : Finset (V × Bool)} (dis : Disjoint A B)
    (S : V → V → Bool) (a b i : ℕ) :
    (∏ q ∈ univ.filter (fun q => Free S q),
      (1 + (multiplicity (copyOwner A B a b) q : ℚ) * point i)) =
      copies i a ^ vacant A S * copies i b ^ vacant B S := by
  calc
    _ = ∏ q ∈ univ.filter (fun q => Free S q),
        (if q ∈ A then copies i a else 1) * (if q ∈ B then copies i b else 1) := by
      apply prod_congr rfl
      intro q _
      rw [multiplicity_copyOwner]
      by_cases h : q ∈ A
      · have no : q ∉ B := disjoint_left.mp dis h
        simp [copiesAt,copies,h,no]
      · by_cases k : q ∈ B <;> simp [copiesAt,copies,h,k]
    _ = _ := by rw [prod_mul_distrib,power_vacant,power_vacant]

noncomputable def sample (C : V → V → Bool) (p : Request V) : Samples :=
  fun a b i => value
    (attach (copyOwner (marks p false) (marks p true) a b) C (fun _ => true)) (point i)

theorem expansion_sample (C : V → V → Bool) (p : Request V)
    (dis : Disjoint (marks p false) (marks p true)) :
    Expansion (univ.filter (fun S => Feasible C S)) p (sample C p) := by
  intro a b i
  rw [sample,product_value]
  apply sum_congr rfl
  intro S _
  rw [copies_product dis,monomial,← mul_assoc]

end HasseJump.Clique.Slots
