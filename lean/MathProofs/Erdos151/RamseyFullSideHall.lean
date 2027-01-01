import MathProofs.Erdos151.RamseyFullSideLayout

/-! An independent set of blanks must meet at least as many vertices
of each full group. Otherwise those blanks and the untouched vertices
of that group would be independent of size greater than four. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide
variable {A : SimpleGraph Point} {D P : Finset Point} {F : Frame A D} {g : List ℕ}

theorem Layout.contacts (l : Layout F P g) : bill g width = links A D P := by
  rw [l.total,links_flip,links]
  refine sum_congr rfl fun z m => ?_
  have same : (bits (l.code z)).image F.f = neighborsIn A D z := by
    ext x
    constructor
    · intro j
      obtain ⟨i,u,rfl⟩ := mem_image.mp j
      exact mem_neighbors.mpr ⟨F.mem i,((l.adj z m i).mp u).symm⟩
    intro j
    obtain ⟨u,e⟩ := mem_neighbors.mp j
    obtain ⟨i,_,rfl⟩ := mem_image.mp (F.image.symm.subset u)
    exact mem_image_of_mem F.f ((l.adj z m i).mpr e.symm)
  rw [(properties _ (l.valid z m)).1,← same,card_image_of_injective _ F.inj]

theorem Layout.pays (l : Layout F P g) (small : Thin A (D ∪ P) 4)
    (dp : Disjoint D P) (ip : Independent A P) (size : P.card = 4)
    (n : ℕ) (m : n ∈ masks) : width n ≤ bill g (paid n) := by
  let B := (bits n).image F.f
  let T := P.filter fun z => overlap n (l.code z) = true
  have sub : B ⊆ D := by
    intro x j
    obtain ⟨i,_,rfl⟩ := mem_image.mp j
    exact F.mem i
  have ind : Independent A B := by
    intro x y i j e
    obtain ⟨u,a,rfl⟩ := mem_image.mp i
    obtain ⟨v,b,rfl⟩ := mem_image.mp j
    exact (properties n m).2 u a v b ((F.edge u v).mp e)
  have no : ∀ x ∈ B, ∀ z ∈ P \ T, ¬ A.Adj x z := by
    intro x j z r e
    obtain ⟨i,u,rfl⟩ := mem_image.mp j
    obtain ⟨v,out⟩ := mem_sdiff.mp r
    exact out (mem_filter.mpr ⟨v,(meet_iff n m _ (l.valid z v)).mpr
      ⟨i,u,(l.adj z v i).mpr e⟩⟩)
  have cap := small.cap _ (union_subset_union sub sdiff_subset)
    (ind.combine (ip.subset sdiff_subset) no)
  have dis : Disjoint B (P \ T) := (dp.mono_left sub).mono_right sdiff_subset
  have cost : bill g (paid n) = T.card := by rw [l.total]; simp only [paid,T,card_filter]
  have count : B.card = width n := (card_image_of_injective _ F.inj).trans (properties n m).1.symm
  rw [card_union_of_disjoint dis,card_sdiff_of_subset (show T ⊆ P from filter_subset _ _),
    size,count] at cap
  omega

theorem Layout.profile (l : Layout F P g) (col : g ∈ columns) (small : Thin A (D ∪ P) 4)
    (dp : Disjoint D P) (ip : Independent A P) (size : P.card = 4) :
    g ∈ profiles (links A D P) :=
  List.mem_filter.mpr ⟨col,Bool.and_eq_true_iff.mpr ⟨decide_eq_true l.contacts,
    List.all_eq_true.mpr (fun n m => decide_eq_true (l.pays small dp ip size n m))⟩⟩

end Erdos151.MarkSums.FullSide
