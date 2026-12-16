import MathProofs.TomarPencil.Profile

/-! Comparing the six intersections on page 1 with the incidence record.
This argument uses only the local geometry, before the exclusion proof. -/
namespace TomarPencil
open Finset

variable {P L : Type*} [DecidableEq P] {A : Arc P L}

/-- The intersection determines the unordered pair of planes. -/
def SixDistinct (X : Fin 4 → Finset P) : Prop :=
  ∀ i j k r, i ≠ j → k ≠ r → X i ∩ X j = X k ∩ X r →
    (i = k ∧ j = r) ∨ (i = r ∧ j = k)

theorem Pencil.six_distinct (D : Pencil A) : SixDistinct D.X := by
  intro i j k r ij kr eq
  obtain ⟨p,hp,ne⟩ := exists_mem_ne (show 1 < (D.X i ∩ D.X j).card by
    rw [D.pair_size i j ij]; decide) D.o
  obtain ⟨hi,hj⟩ := mem_inter.mp hp
  have only (s) (hs : p ∈ D.X s) : i = s ∨ j = s := by
    by_contra! h
    exact D.distinct p ne i j s ij h.1 h.2 hi hj hs
  rw [eq] at hp
  obtain ⟨hk,hr⟩ := mem_inter.mp hp
  rcases only k hk with a|a <;> rcases only r hr with b|b <;> grind

/-- An outside point lies on only one extended line of the first plane,
whereas the intersections with planes 1 and 2 give two distinct lines. -/
theorem SixDistinct.centre_mem {X : Fin 4 → Finset P} {o : P} (six : SixDistinct X)
    (plane : ∀ i, A.Closed (X i))
    (shared : ∀ i j, i ≠ j → ∃ l ∈ A.pencil o, X i ∩ X j = A.block l) :
    o ∈ A.K := by
  by_contra ho
  obtain ⟨l,hl,e⟩ := shared 0 1 (by decide)
  obtain ⟨m,hm,f⟩ := shared 0 2 (by decide)
  have one := card_le_one.mp (A.one_inside (plane 0) ho).le
  have eq := one l (mem_filter.mpr ⟨hl, by rw [← e]; exact inter_subset_left⟩)
    m (mem_filter.mpr ⟨hm, by rw [← f]; exact inter_subset_left⟩)
  have bad := six 0 1 0 2 (by decide) (by decide) (by rw [e,f,eq])
  exact absurd bad (by decide)

/-- Construct the record from concurrence of the ambient extensions.
Membership of the centre in the four planes follows from the assumptions. -/
def Pencil.ofLines (o : P) (X : Fin 4 → Finset P) (plane : ∀ i, A.Closed (X i))
    (shared : ∀ i j, i ≠ j → ∃ l ∈ A.pencil o, X i ∩ X j = A.block l)
    (six : SixDistinct X) : Pencil A where
  o := o
  X := X
  plane := plane
  shared := shared
  centre := by
    intro i
    obtain ⟨j,_,ne⟩ := exists_mem_ne (show 1 < (univ : Finset (Fin 4)).card by simp) i
    obtain ⟨l,hl,e⟩ := shared i j ne.symm
    have h : o ∈ X i ∩ X j := by
      rw [e]
      exact A.mem_block.mpr ⟨(A.mem_pencil.mp hl).2, six.centre_mem plane shared⟩
    exact (mem_inter.mp h).1
  distinct := by
    intro p ne i j k ij ik jk hi hj hk
    obtain ⟨l,hl,e⟩ := shared i j ij
    obtain ⟨m,hm,f⟩ := shared i k ik
    have a : p ∈ A.block l := by rw [← e]; exact mem_inter.mpr ⟨hi,hj⟩
    have b : p ∈ A.block m := by rw [← f]; exact mem_inter.mpr ⟨hi,hk⟩
    have eq := (A.pencil_hit ((plane i).sub hi) ne).unique
      ⟨hl,(A.mem_block.mp a).1⟩ ⟨hm,(A.mem_block.mp b).1⟩
    exact (six i j i k ij ik (by rw [e,f,eq])).elim (fun h => jk h.2) (fun h => ik h.1)

end TomarPencil
