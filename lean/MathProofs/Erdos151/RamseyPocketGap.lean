import MathProofs.Erdos151.RamseyPocketCost
import MathProofs.Erdos151.RamseyPocketLeaves

/-! The gap for a triple of pockets is nonnegative. With five
contacts split 2,2,1 the degree budget forces adjacent leaves,
but the two double contacts force them into the same pocket. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {B K D Z : Finset (Fin 34)} {z : Fin 34}

namespace PocketTriple

private theorem split_five (p : PocketTriple A D Z) (five : links A Z D = 5)
    (small : ∀ x ∈ Z, (neighborsIn A D x).card ≤ 2) :
    ∃ a ∈ Z, ∃ b ∈ Z, a ≠ b ∧ (neighborsIn A D a).card = 2 ∧
      (neighborsIn A D b).card = 2 := by
  have each (x) (i : x ∈ Z) : (neighborsIn A D x).card ≤
      1 + if (neighborsIn A D x).card = 2 then 1 else 0 := by
    have := small x i
    split <;> omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,p.three,← card_filter] at total
  unfold links at five
  obtain ⟨a,u,b,v,ne⟩ := one_lt_card.mp
    (show 1 < (Z.filter fun x => (neighborsIn A D x).card = 2).card by omega)
  exact ⟨a,(mem_filter.mp u).1,b,(mem_filter.mp v).1,ne,(mem_filter.mp u).2,(mem_filter.mp v).2⟩

theorem five_split (p : PocketTriple A D Z) (q : PocketTraces A D Z)
    (five : links A Z D = 5) (small : ∀ x ∈ Z, (neighborsIn A D x).card ≤ 2) :
    28 ≤ mass A D := by
  by_contra! few
  obtain ⟨_,even⟩ := mass_even A D
  obtain ⟨a,i,b,j,ne,sa,sb⟩ := p.split_five five small
  let M := Z.biUnion (neighborsIn A D)
  let T := D \ M
  have sub : M ⊆ D := by
    intro x u
    obtain ⟨_,_,v⟩ := mem_biUnion.mp u
    exact (mem_neighbors.mp v).1
  have marked : M.card = 5 := (card_biUnion q.separate).trans five
  have seven : T.card = 7 := by
    unfold T
    rw [card_sdiff_of_subset sub,p.size,marked]
  have free (x) (u : x ∈ T) (y) (v : y ∈ Z) : ¬ A.Adj x y := fun e =>
    (mem_sdiff.mp u).2 (mem_biUnion.mpr ⟨y,v,mem_neighbors.mpr ⟨(mem_sdiff.mp u).1,e.symm⟩⟩)
  have cap : Thin A T 3 := by
    have h := p.missed sdiff_subset (Subset.refl Z) free
    rw [p.three] at h
    exact h
  have low := (edge_bounds 3 (by decide) cap).2
  rw [seven] at low
  change 12 ≤ mass A T at low
  obtain ⟨la,ha⟩ := p.double_contact q sdiff_subset seven free i sa
  obtain ⟨lb,hb⟩ := p.double_contact q sdiff_subset seven free j sb
  have cross : links A (neighborsIn A D a) T + links A (neighborsIn A D b) T ≤ links A M T := by
    rw [← links_add (q.separate i j ne)]
    apply links_mono
    exact union_subset (fun _ u => mem_biUnion.mpr ⟨a,i,u⟩) (fun _ u => mem_biUnion.mpr ⟨b,j,u⟩)
  have deg := p.min_links sub
  rw [marked] at deg
  have dis : Disjoint T M := sdiff_disjoint
  have eq : T ∪ M = D := sdiff_union_of_subset sub
  have part := links_add (G := A) (U := D) dis
  have row := links_split (G := A) (U := T) dis
  rw [eq,links_self,links_flip A T M] at row
  rw [eq,links_self,row] at part
  obtain ⟨x,u,y,v,e,l,r⟩ := adjacent_leaves cap seven (by omega)
  have left := ha (by omega)
  have right := hb (by omega)
  exact q.common a i b j ne x (sdiff_subset u) y (sdiff_subset v)
    (left x u l) (right x u l) (left y v r) (right y v r) e

theorem gap (p : PocketTriple A D Z) (q : PocketTraces A D Z) :
    48 ≤ mass A D + 4*links A Z D := by
  have low := p.min_links (Subset.refl D)
  rw [p.size,links_self] at low
  by_contra! bad
  have five : links A Z D ≤ 5 := by omega
  have each (x) (i : x ∈ Z) : (neighborsIn A D x).card + 3 ≤ links A Z D := by
    have many : 3 ≤ links A (Z.erase x) D := by
      by_contra! small
      have := p.concentrated i (by omega) five
      omega
    unfold links at many ⊢
    rw [← add_sum_erase Z _ i]
    omega
  have count : links A Z D = 5 := by
    have more := sum_le_sum each
    simp only [sum_add_distrib,sum_const,smul_eq_mul,p.three] at more
    unfold links at more five ⊢
    omega
  have := p.five_split q count (fun x i => by have := each x i; omega)
  omega

end PocketTriple

theorem PairShape.triple_gap (p : PairShape A B z) (sub : K ⊆ B.erase z) (three : K.card = 3) :
    48 ≤ mass A (K.biUnion (pocket A B)) +
      4*links A (pairsWithin A B z K) (K.biUnion (pocket A B)) :=
  (p.pocket_triple sub three).gap (p.pocket_traces three)

end Erdos151.Frozen
