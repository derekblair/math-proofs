import MathProofs.Erdos151.RamseyOppositeGrid

/-! A sixth six sees three triples. With a two-vertex remainder
it must see both leaves of the three-vertex block. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

theorem sixth (p : Five A L) (six : (sixes A).card = 6) :
    ∃ v ∉ triples L, (neighborsIn A (triples L) v).card = 3 := by
  obtain ⟨v,i,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (triples L).card < (sixes A).card by rw [p.size,six]; decide)
  have dis : Disjoint {v} (triples L) := disjoint_singleton_left.mpr out
  have eq : {v} ∪ triples L = sixes A := eq_of_subset_of_card_le
    (union_subset (singleton_subset_iff.mpr i) p.sub)
    (by rw [card_union_of_disjoint dis,card_singleton,p.size,six] <;> omega)
  have cap := LowPairs.mass_bound p.rows.thin.tf {v}
  rw [card_singleton] at cap
  have split := links_join (G := A) dis
  rw [eq,p.three_edges,links,sum_singleton] at split
  refine ⟨v,out,?_⟩
  rcases p.six_mass with h|h <;> omega

theorem two_inside (p : Five A L) (k : K.card = 3) (three : (block L K).card = 3)
    {v : Point} (n : (neighborsIn A (triples L) v).card = 3) :
    2 ≤ (neighborsIn A (block L K) v).card := by
  let C := triples L \ block L K
  have sub := block_sub (L := L) k
  have size : C.card = 2 := by
    unfold C
    rw [card_sdiff_of_subset sub,p.size,three]
  have split : mass A (triples L) = mass A (block L K) + mass A C :=
    block_split p.rows k _ (Subset.refl _) sub
  have pos : 0 < mass A C := by have := p.three_edges; have := p.forest k; omega
  have le : (neighborsIn A C v).card ≤ 1 := by
    by_contra! big
    have eq := eq_of_subset_of_card_le
      (show neighborsIn A C v ⊆ C from filter_subset _ _) (by omega)
    have inc : C ⊆ neighborsIn A univ v := eq.symm.subset.trans
      (filter_subset_filter _ (subset_univ C))
    have zero := links_independent ((neighbors_independent p.rows.thin.tf (mem_univ v)).subset inc)
    rw [links_self] at zero
    omega
  have cut := links_split (G := A) (U := {v})
    (show Disjoint C (block L K) from sdiff_disjoint)
  rw [show C ∪ block L K = triples L from sdiff_union_of_subset sub] at cut
  simp only [links,sum_singleton] at cut
  omega

theorem both_copies (p : Five A L) (k : K.card = 3) (three : (block L K).card = 3)
    {x y z v : Point} (eq : cls L K = {x,y}) (opp : cls L (other K) = {z})
    (e : A.Adj x z) (f : A.Adj y z) (n : (neighborsIn A (triples L) v).card = 3) :
    A.Adj x v ∧ A.Adj y v := by
  have hit := p.two_inside k three n
  have sub : neighborsIn A (block L K) v ⊆ {x,y} := by
    by_contra fail
    obtain ⟨w,i,out⟩ := not_subset.mp fail
    obtain ⟨j,a⟩ := mem_neighbors.mp i
    have wz := mem_singleton.mp (opp.subset ((mem_union.mp j).resolve_left
      (fun m => out (eq.subset m))))
    subst w
    have inc : neighborsIn A (block L K) v ⊆ {z} := by
      intro u m
      obtain ⟨b,t⟩ := mem_neighbors.mp m
      rcases mem_union.mp b with l|r
      · have edge : A.Adj u z := by
          rcases mem_insert.mp (eq.subset l) with rfl|s
          · exact e
          rwa [mem_singleton.mp s]
        exact (p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) t a edge).elim
      exact opp.subset r
    have := card_le_card inc
    rw [card_singleton] at this
    omega
  have full := eq_of_subset_of_card_le sub
    ((show ({x,y} : Finset Point).card ≤ 2 by rw [← eq]; exact p.copies k).trans hit)
  exact ⟨(mem_neighbors.mp (full.symm.subset (mem_insert_self _ _))).2.symm,
    (mem_neighbors.mp (full.symm.subset (by simp : y ∈ ({x,y} : Finset Point)))).2.symm⟩

end Erdos151.MarkSums.WalkDeficit.Five
