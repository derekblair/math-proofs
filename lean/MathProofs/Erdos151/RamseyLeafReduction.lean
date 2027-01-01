import MathProofs.Erdos151.RamseyLeafDoubles
import MathProofs.Erdos151.RamseyLeafRows

/-! At 127 edges with four doubles, deletion at both leaves
would realize the four-row test on 22 vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b y z : Point}

theorem MissedPair.leaf_rows (p : MissedPair A L x a b) (edge : mass A univ = 254)
    (i : y ∈ neighborsIn A (triples L) a) (j : z ∈ neighborsIn A (triples L) a)
    (ne : y ≠ z) : LeafRows A (dual A (dual A univ y) z) x := by
  let H := dual A (dual A univ y) z
  have h := p.data.rows
  have tight : mass A univ + (twice L).card = 258 := by rw [edge,p.data.four]
  obtain ⟨l,e⟩ := mem_neighbors.mp i
  obtain ⟨r,f⟩ := mem_neighbors.mp j
  have yz : z ∈ dual A univ y := mem_dual.mpr ⟨mem_univ _,ne.symm,
    h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) e f⟩
  have dy := seven_six h p.data.size tight l
  have dz := seven_six h p.data.size tight r
  have two := p.leaf_common i j ne
  have n : H.card = 22 := by
    have size := dual_size (G := A) (mem_univ y)
    rw [card_univ,Fintype.card_fin] at size
    have := degree_split yz
    have := dual_size (G := A) yz
    unfold H
    omega
  have mx : x ∈ H := mem_dual.mpr ⟨p.avoids l,(mem_dual.mp (p.avoids r)).2⟩
  have low : 4 ≤ (neighborsIn A H x).card := by
    have thin : Thin A H 6 := (h.thin.away (mem_univ y)).away yz
    have lim := (edge_bounds 5 (by decide) (thin.away mx)).1
    change (dual A H x).card < 18 at lim
    have := dual_size (G := A) mx
    omega
  obtain ⟨one,_,left⟩ := p.lost_doubles i
  obtain ⟨single,twice_z,right⟩ := p.lost_doubles j
  let D := neighborsIn A (twice L) y ∪ neighborsIn A (twice L) z
  have many : 3 ≤ D.card := p.data.joint l r ne one single p.first.mem e f
  have sub : D ⊆ neighborsIn A univ x := by
    intro d m
    rcases mem_union.mp m with u|u
    · exact mem_neighbors.mpr ⟨mem_univ _,(mem_label.mp (left u)).2.2⟩
    exact mem_neighbors.mpr ⟨mem_univ _,(mem_label.mp (right u)).2.2⟩
  have dis : Disjoint D (neighborsIn A H x) := by
    apply disjoint_left.mpr
    intro d k w
    obtain ⟨v,_,out⟩ := mem_dual.mp (mem_neighbors.mp w).1
    rcases mem_union.mp k with u|u
    · exact (mem_dual.mp v).2.2 (mem_neighbors.mp u).2
    exact out (mem_neighbors.mp u).2
  have bound := card_le_card (union_subset sub
    (show neighborsIn A H x ⊆ neighborsIn A univ x from filter_subset_filter _ (subset_univ _)))
  rw [card_union_of_disjoint dis] at bound
  have dx := h.degree x
  rw [p.two] at dx
  have four : (neighborsIn A H x).card = 4 := by omega
  refine TripleBlocks.leaf_rows h.thin yz dy dz two mx four ?_
  have rest : x ∈ dual A (dual A univ z) y :=
    mem_dual.mpr ⟨p.avoids r,(mem_dual.mp (p.avoids l)).2⟩
  have swap : dual A (dual A univ z) y = H := by
    ext d
    simp only [H,mem_dual]
    tauto
  have cost := degree_split rest
  rw [swap] at cost
  have inc : neighborsIn A (exclusiveNeighbors A y z) x ⊆ label A (dual A univ z) y x := by
    intro d m
    obtain ⟨w,u⟩ := mem_neighbors.mp m
    obtain ⟨v,t⟩ := mem_neighbors.mp w
    exact mem_label.mpr ⟨v,t,u⟩
  have := card_le_card inc
  have := degree_split (p.avoids r)
  have := card_le_card right
  omega

/-- The degree-four vertex cuts down to a core of order seventeen. -/
theorem LeafRows.core {H : Finset Point} (p : LeafRows A H x) :
    Thin A (dual A H x) 5 ∧ (dual A H x).card = 17 ∧
      76 ≤ mass A (dual A H x) ∧ mass A (dual A H x) ≤ 85 := by
  have thin := p.thin.away p.center
  have n : (dual A H x).card = 17 := by
    have := dual_size (G := A) p.center
    have := p.order
    have := p.degree
    omega
  have low := (edge_bounds 5 (by decide) thin).2
  rw [n] at low
  have high := sum_le_sum (s := dual A H x) fun _ m => thin.deg m
  rw [sum_const,smul_eq_mul,n] at high
  exact ⟨thin,n,low,high⟩

end Erdos151.MarkSums.TripleBlocks
