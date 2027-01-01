import MathProofs.Erdos151.RamseySeparateTriples
import MathProofs.Erdos151.RamseyMarkSlots

/-! If the double labels are distinct, a double meeting both sides
of an adjacent pair of triples has just one neighbor on each. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.DoubleSides
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y z : Point}

theorem complementary (h : Rows A L) (a : (L x).card = 3) (b : (L y).card = 3)
    (e : A.Adj x y) : L y = other (L x) := by
  apply eq_of_subset_of_card_le
  · exact fun _ i => mem_other.mpr fun j => disjoint_left.mp (h.apart _ _ e) j i
  exact (other_three a).le.trans b.ge

private theorem one_side (h : Rows A L) (two : ∀ v ∈ D, (L v).card = 2)
    (inj : Set.InjOn L ↑D) (a : (L x).card = 3) (b : (L y).card = 3)
    (e : A.Adj x y) (m : z ∈ D)
    (opposite : 0 < (neighborsIn A (neighborsIn A D y) z).card) :
    (neighborsIn A (neighborsIn A D x) z).card ≤ 1 := by
  have comp := complementary h b a e.symm
  obtain ⟨v,j⟩ := card_pos.mp opposite
  obtain ⟨p,zv⟩ := mem_neighbors.mp j
  obtain ⟨d,yv⟩ := mem_neighbors.mp p
  have sub : L v ⊆ L x := by
    rw [comp]
    exact fun _ i => mem_other.mpr fun k => disjoint_left.mp (h.apart _ _ yv) k i
  have meet : ∃ r ∈ L z, r ∈ L y := by
    by_contra! no
    have inside : L z ⊆ L x := by
      rw [comp]
      exact fun r i => mem_other.mpr (no r i)
    have le := card_le_card (union_subset inside sub)
    rw [card_union_of_disjoint (h.apart _ _ zv),two z m,two v d,a] at le
    omega
  obtain ⟨r,u,w⟩ := meet
  have same (v) (i : v ∈ neighborsIn A (neighborsIn A D x) z) :
      v ∈ D ∧ L v = (L y).erase r := by
    obtain ⟨j,f⟩ := mem_neighbors.mp i
    obtain ⟨k,g⟩ := mem_neighbors.mp j
    refine ⟨k,eq_of_subset_of_card_le ?_ ?_⟩
    · intro s t
      refine mem_erase.mpr ⟨?_,?_⟩
      · rintro rfl
        exact disjoint_left.mp (h.apart _ _ f) u t
      rw [complementary h a b e]
      exact mem_other.mpr fun l => disjoint_left.mp (h.apart _ _ g) l t
    rw [card_erase_of_mem w,b,two v k] <;> omega
  apply card_le_one_iff.mpr
  intro v u' i j'
  exact inj (same v i).1 (same u' j').1 ((same v i).2.trans (same u' j').2.symm)

theorem neutral_bound {i j : ℕ} (h : Rows A L)
    (low : ∀ v ∈ D, (neighborsIn A univ v).card ≤ 7)
    (out : x ∉ D) (out' : y ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j)
    (two : ∀ v ∈ D, (L v).card = 2) (inj : Set.InjOn L ↑D)
    (a : (L x).card = 3) (b : (L y).card = 3) (e : A.Adj x y) (z) (m : z ∈ D) :
    (neighborsIn A (neighborsIn A D x ∪ neighborsIn A D y) z).card ≤ 2+i+j := by
  have := union_degree A (neighborsIn A D x) (neighborsIn A D y) z
  have := side_common h.thin low out dx z m
  have := side_common h.thin low out' dy z m
  by_cases left : 0 < (neighborsIn A (neighborsIn A D x) z).card
  · by_cases right : 0 < (neighborsIn A (neighborsIn A D y) z).card
    · have := one_side h two inj a b e m right
      have := one_side h two inj b a e.symm m left
      omega
    omega
  omega

end Erdos151.MarkSums.DoubleSides
