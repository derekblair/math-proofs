import MathProofs.Erdos151.RamseyLeafClasses

/-! For an independent three keep the union on the sevens, even
when only the sum of the three counts on the eights is available. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

abbrev seen (A : SimpleGraph Point) (x y z : Point) :=
  hitsR A x ∪ hitsR A y ∪ hitsR A z

theorem seen_sub (A : SimpleGraph Point) (x y z : Point) : seen A x y z ⊆ sevens A :=
  union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)

theorem reach (p : Five A L) (a : x ∈ sixes A) (b : y ∈ sixes A) (c : z ∈ sixes A)
    (i : y ∈ dual A univ x) (j : z ∈ dual A univ x) (k : z ∈ dual A univ y) :
    18 ≤ (sixes A).card + (seen A x y z).card + ns A x + ns A y + ns A z ∧
    (hitsR A x).card + (hitsR A y).card + (hitsR A z).card + ns A x + ns A y + ns A z ≤
      (sixes A).card + (seen A x y z).card := by
  let S := sixes A \ {x,y,z}
  let E := hitsE A x ∪ hitsE A y ∪ hitsE A z
  have xy := (mem_dual.mp i).2.1.symm
  have xz := (mem_dual.mp j).2.1.symm
  have yz := (mem_dual.mp k).2.1.symm
  have size : S.card + 3 = (sixes A).card := by
    have sub : ({x,y,z} : Finset Point) ⊆ sixes A :=
      insert_subset a (insert_subset b (singleton_subset_iff.mpr c))
    have n := card_sdiff_add_card_eq_card sub
    have out : x ∉ ({y,z} : Finset Point) := by simp [xy,xz]
    rwa [card_insert_of_notMem out,card_pair_eq_two_iff.mpr yz] at n
  have cover : neighborsIn A univ x ∪ neighborsIn A univ y ∪ neighborsIn A univ z ⊆
      S ∪ seen A x y z ∪ E := by
    intro v m
    have adj : A.Adj x v ∨ A.Adj y v ∨ A.Adj z v := by
      simp only [mem_union,mem_neighbors,mem_univ,true_and] at m
      exact or_assoc.mp m
    by_cases u : v ∈ sixes A
    · apply mem_union_left
      apply mem_union_left
      refine mem_sdiff.mpr ⟨u,?_⟩
      have l := (mem_dual.mp i).2.2
      have r := (mem_dual.mp j).2.2
      have s := (mem_dual.mp k).2.2
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl) <;> rcases adj with t|t|t <;>
        first | exact t.ne rfl | exact l t | exact r t | exact s t |
          exact l t.symm | exact r t.symm | exact s t.symm
    by_cases w : v ∈ sevens A
    · exact mem_union_left _ (mem_union_right _ (by
        simp only [seen,hitsR,mem_union,mem_neighbors,w,true_and,or_assoc]
        exact adj))
    apply mem_union_right
    simp only [E,hitsE,mem_union,mem_neighbors,mem_sdiff,mem_univ,u,w,false_or,
      not_false_eq_true,true_and,or_assoc]
    exact adj
  have bound := (fifteen p.rows.thin a b c i j k).trans (card_le_card cover)
  have := card_union_le (S ∪ seen A x y z) E
  have := card_union_le S (seen A x y z)
  have cap : E.card ≤ (hitsE A x ∪ hitsE A y).card + (hitsE A z).card := card_union_le _ _
  have := card_union_le (hitsE A x) (hitsE A y)
  obtain ⟨ea,la⟩ := p.six_contacts a
  obtain ⟨eb,lb⟩ := p.six_contacts b
  obtain ⟨ec,lc⟩ := p.six_contacts c
  constructor <;> omega

end Erdos151.MarkSums.WalkDeficit.Five
