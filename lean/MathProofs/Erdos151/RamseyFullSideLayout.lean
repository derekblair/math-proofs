import MathProofs.Erdos151.RamseyFullSideMasks

/-! Record the four blank neighborhoods in increasing order, retaining
multiplicities in all sums and witnesses in the original group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide

variable {A : SimpleGraph Point} {D P : Finset Point}

theorem Frame.mem (F : Frame A D) (i : Fin 5) : F.f i ∈ D :=
  F.image.subset (mem_image_of_mem F.f (mem_univ i))

structure Layout (F : Frame A D) (P : Finset Point) (g : List ℕ) where
  code : Point → ℕ
  valid : ∀ z ∈ P, code z ∈ masks
  adj : ∀ z ∈ P, ∀ i, i ∈ bits (code z) ↔ A.Adj (F.f i) z
  read : ∀ n ∈ g, ∃ z ∈ P, code z = n
  total : ∀ f : ℕ → ℕ, bill g f = ∑ z ∈ P, f (code z)

private theorem encode (F : Frame A D) (small : Thin A (D ∪ P) 4) (z : Point) :
    ∃ n ∈ masks, z ∈ P → ∀ i, i ∈ bits n ↔ A.Adj (F.f i) z := by
  by_cases j : z ∈ P
  · let S := univ.filter fun i => A.Adj (F.f i) z
    have ind : ∀ i ∈ S, ∀ k ∈ S, ¬ paired i k := by
      intro i u k v e
      have a : A.Adj (F.f i) z := (mem_filter.mp u).2
      have b : A.Adj (F.f k) z := (mem_filter.mp v).2
      exact small.tf (mem_union_right _ j) (mem_union_left _ (F.mem i))
        (mem_union_left _ (F.mem k)) a.symm b.symm ((F.edge i k).mpr e)
    obtain ⟨n,m,eq⟩ := represented S ind
    exact ⟨n,m,fun _ i => by rw [eq]; simp [S]⟩
  exact ⟨0,by decide,fun u => (j u).elim⟩

theorem layout (F : Frame A D) (small : Thin A (D ∪ P) 4) (four : P.card = 4) :
    ∃ g ∈ columns, Nonempty (Layout F P g) := by
  choose code valid adj using encode F small
  obtain ⟨a,i,mi⟩ := exists_min_image P code (card_pos.mp (by omega))
  have three := card_erase_of_mem i
  obtain ⟨b,j,mj⟩ := exists_min_image (P.erase a) code (card_pos.mp (by omega))
  have two := card_erase_of_mem j
  obtain ⟨c,k,mk⟩ := exists_min_image ((P.erase a).erase b) code (card_pos.mp (by omega))
  have one := card_erase_of_mem k
  obtain ⟨d,eq⟩ := card_eq_one.mp (show (((P.erase a).erase b).erase c).card = 1 by omega)
  have l : d ∈ ((P.erase a).erase b).erase c := eq.symm.subset (mem_singleton_self _)
  have jb := (mem_erase.mp j).2
  have kc := (mem_erase.mp k).2
  have ld := (mem_erase.mp l).2
  refine ⟨_,column (valid a) (valid b) (valid c) (valid d) (mi b jb) (mj c kc) (mk d ld),
    ⟨⟨code,fun z _ => valid z,adj,?_,?_⟩⟩⟩
  · intro n m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨a,i,rfl⟩
    · exact ⟨b,jb,rfl⟩
    · exact ⟨c,(mem_erase.mp kc).2,rfl⟩
    exact ⟨d,(mem_erase.mp (mem_erase.mp ld).2).2,rfl⟩
  intro f
  rw [← add_sum_erase _ _ i,← add_sum_erase _ _ j,← add_sum_erase _ _ k,eq,sum_singleton]
  simp [bill,add_assoc]

end Erdos151.MarkSums.FullSide
