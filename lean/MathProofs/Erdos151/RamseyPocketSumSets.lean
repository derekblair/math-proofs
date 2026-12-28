import MathProofs.Erdos151.RamseyPocket127

/-! Omitting a center deletes precisely its neighbors from both
parts of the outsiders. The root has already been deleted. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen.PocketSum

variable {A : SimpleGraph (Fin 34)} {B X : Finset (Fin 34)} {z x a : Fin 34}

def privatePart (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) :=
  others A B z \ pairVertices A B z

def keep (A : SimpleGraph (Fin 34)) (X : Finset (Fin 34)) (a : Fin 34) :=
  X \ neighborsIn A X a

theorem mem_keep : x ∈ keep A X a ↔ x ∈ X ∧ ¬ A.Adj a x := by
  rw [keep,mem_sdiff,mem_neighbors]
  exact ⟨fun h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩,fun h => ⟨h.1,fun i => h.2 i.2⟩⟩

theorem centers_only (i : x ∈ others A B z) :
    neighborsIn A (B.erase z) x = neighborsIn A B x := by
  apply Subset.antisymm (filter_subset_filter _ (erase_subset _ _))
  intro y j
  obtain ⟨m,e⟩ := mem_neighbors.mp j
  exact mem_neighbors.mpr ⟨mem_erase.mpr ⟨by
    rintro rfl
    exact (mem_dual.mp (mem_sdiff.mp i).1).2.2 e.symm,m⟩,e⟩

theorem one_center (i : x ∈ privatePart A B z) :
    (neighborsIn A (B.erase z) x).card = 1 := by
  obtain ⟨m,h⟩ := mem_sdiff.mp i
  rw [centers_only m]
  exact Classical.byContradiction fun ne => h (mem_filter.mpr ⟨m,ne⟩)

theorem keep_private (p : PairShape A B z) (j : a ∈ B.erase z) :
    ((B.erase z).erase a).biUnion (pocket A B) = keep A (privatePart A B z) a := by
  ext x
  rw [mem_keep]
  constructor
  · intro i
    obtain ⟨b,u,v⟩ := mem_biUnion.mp i
    obtain ⟨ne,m⟩ := mem_erase.mp u
    obtain ⟨out,_,miss⟩ := in_pocket v
    have dst : x ∈ others A B z := mem_sdiff.mpr
      ⟨mem_dual.mpr ⟨mem_univ _,fun e => out (e.symm ▸ p.root),
        fun e => miss z (mem_erase.mpr ⟨(mem_erase.mp m).1.symm,p.root⟩) e.symm⟩,
        fun h => out (mem_erase.mp h).2⟩
    refine ⟨mem_sdiff.mpr ⟨dst,fun r => (mem_filter.mp r).2 ?_⟩,
      fun e => miss a (mem_erase.mpr ⟨ne.symm,(mem_erase.mp j).2⟩) e.symm⟩
    rw [(mem_filter.mp v).2,card_singleton]
  rintro ⟨i,miss⟩
  have dst := (mem_sdiff.mp i).1
  have out : x ∉ B := fun m => (mem_sdiff.mp dst).2
    (mem_erase.mpr ⟨(mem_dual.mp (mem_sdiff.mp dst).1).2.1,m⟩)
  obtain ⟨b,eq⟩ := card_eq_one.mp (one_center i)
  have hit : b ∈ neighborsIn A (B.erase z) x := by rw [eq]; exact mem_singleton_self _
  obtain ⟨m,e⟩ := mem_neighbors.mp hit
  have ne : b ≠ a := by rintro rfl; exact miss e.symm
  exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ne,m⟩,mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,(centers_only dst).symm.trans eq⟩⟩

theorem keep_pairs (A : SimpleGraph (Fin 34)) (j : a ∈ B.erase z) :
    pairsWithin A B z ((B.erase z).erase a) = keep A (pairVertices A B z) a := by
  ext x
  rw [pairsWithin,mem_filter,mem_keep]
  refine and_congr_right fun i => ?_
  rw [← centers_only (show x ∈ others A B z from (mem_filter.mp i).1)]
  constructor
  · exact fun s e => (mem_erase.mp (s (mem_neighbors.mpr ⟨j,e.symm⟩))).1 rfl
  intro miss y u
  obtain ⟨m,e⟩ := mem_neighbors.mp u
  exact mem_erase.mpr ⟨by rintro rfl; exact miss e.symm,m⟩

end Erdos151.Frozen.PocketSum
