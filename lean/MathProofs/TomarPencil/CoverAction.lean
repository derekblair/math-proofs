import MathProofs.TomarPencil.CoverPerm

/-! Transport the abstract fifth-column problem along an automorphism.
Both the pair targets and the outside-row condition are preserved. -/
namespace TomarPencil.Uniform.Cover
open Finset

theorem under {A : Bag} {i} (e : Equiv.Perm ℕ) : e i ∈ A.image e ↔ i ∈ A := by
  simp [mem_image]

theorem twin_image (e : Equiv.Perm ℕ) {A D : Bag} :
    Twin (A.image e) (D.image e) ↔ Twin A D := by
  constructor
  · rintro ⟨i,a,j,b,d,x,y⟩
    obtain ⟨i,u,rfl⟩ := mem_image.mp a
    obtain ⟨j,v,rfl⟩ := mem_image.mp b
    exact ⟨i,u,j,v,fun h => d (congrArg e h),(under e).mp x,
      (under e).mp y⟩
  rintro ⟨i,a,j,b,d,x,y⟩
  exact ⟨_,mem_image_of_mem _ a,_,mem_image_of_mem _ b,e.injective.ne d,
    mem_image_of_mem _ x,mem_image_of_mem _ y⟩

namespace Auto
variable {B : Board} (z : Auto B) {A : Bag}

theorem exact_image (n m : ℕ) (c : Word) (bound : n ≤ 129)
    (b : ∀ i, z.f i < n ↔ i < n) (r : ∀ i, z.p i < m ↔ i < m)
    (a : (Matrix.mk m n B.rows c).Exact A) :
    (Matrix.mk m n B.rows c).Exact (A.image z.f) := by
  constructor
  · intro i h
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    exact (b i).mpr (a.1 i u)
  intro x k
  obtain ⟨x,rfl⟩ := z.p.surjective x
  obtain ⟨i,⟨t,w⟩,h⟩ := a.2 x ((r x).mp k)
  refine ⟨z.f i,⟨mem_image_of_mem _ t,(z.mem _ (lt_of_lt_of_le (a.1 i t) bound) _).mpr w⟩,?_⟩
  rintro j ⟨u,v⟩
  obtain ⟨j,q,rfl⟩ := mem_image.mp u
  exact congrArg z.f (h j ⟨q,(z.mem _ (lt_of_lt_of_le (a.1 j q) bound) _).mp v⟩)

theorem request (a : Request B (A.image z.f)) : Request B A := by
  unfold Request at a
  rw [card_image_of_injective _ z.f.injective] at a
  have b i (u : i ∈ A) := (z.blocks i).mp (a.2.1 _ (mem_image_of_mem _ u))
  refine ⟨a.1.imp_right (fun h => ⟨h.1,fun i u =>
    (z.rows i).mp (h.2 _ (mem_image_of_mem _ u))⟩),b,?_⟩
  intro i u j v n
  have d := a.2.2 _ (mem_image_of_mem _ u) _ (mem_image_of_mem _ v) (z.f.injective.ne n)
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff,ne_eq,Bool.and_eq_true]
  rintro ⟨l,k⟩
  exact disjoint_bit d (listed.mpr ((z.mem _ (b _ u) x).mpr (listed.mp l)))
    (listed.mpr ((z.mem _ (b _ v) x).mpr (listed.mp k)))

def act (P : Choice B) : Choice B where
  fiber e := (P.fiber e).image z.f
  nine e := (card_image_of_injective _ z.f.injective).trans (P.nine e)
  exact e := z.exact_image 81 36 B.short (by decide) z.rows z.labels (P.exact e)
  unique i a := by
    obtain ⟨i,rfl⟩ := z.f.surjective i
    simp only [under z.f]
    exact P.unique i ((z.rows i).mp a)
  force D req := by
    obtain ⟨D,rfl⟩ : ∃ A : Bag, D = A.image z.f := by
      exact ⟨D.image z.f.symm,by simp [image_image,Function.comp_def]⟩
    rcases P.force _ (z.request req) with ⟨e,t⟩|⟨A,s,k,l,t,o⟩
    · exact .inl ⟨e,(twin_image z.f).mpr t⟩
    refine .inr ⟨A.image z.f,z.exact_image 129 40 B.full le_rfl z.blocks z.points s,
      (card_image_of_injective _ z.f.injective).trans k,
      fun e h => l e ((twin_image z.f).mp h),(twin_image z.f).mpr t,?_⟩
    rw [card_image_of_injective _ z.f.injective]
    intro nine
    obtain ⟨x,b,r,n⟩ := o nine
    exact ⟨_,mem_image_of_mem _ b,(z.rows _).mpr r,fun h =>
      n ((under z.f).mp h)⟩

end Auto

end TomarPencil.Uniform.Cover
