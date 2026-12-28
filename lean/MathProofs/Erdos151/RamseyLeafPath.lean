import MathProofs.Erdos151.RamseyLeafSplit

/-! Name the path x,b,c,y and the isolated triple z. The endpoint
with fewer contacts among all sixes comes first. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

variable {K : Label} {b c : Point}

structure Chain (A : SimpleGraph Point) (L : Point → Label) (x b c y z : Point) : Prop where
  tx : x ∈ triples L
  tb : b ∈ triples L
  tc : c ∈ triples L
  ty : y ∈ triples L
  tz : z ∈ triples L
  xb : A.Adj x b
  bc : A.Adj b c
  cy : A.Adj c y
  xc : c ∈ dual A univ x
  xy : y ∈ dual A univ x
  byEnd : y ∈ dual A univ b
  xz : z ∈ dual A univ x
  bz : z ∈ dual A univ b
  cz : z ∈ dual A univ c
  yz : z ∈ dual A univ y
  dx : nt A L x = 1
  db : nt A L b = 2
  dc : nt A L c = 2
  dy : nt A L y = 1
  dz : nt A L z = 0
  all : triples L = ({x,c} ∪ {y,b}) ∪ {z}
  order : ns A x ≤ ns A y

theorem missing_edge (p : Five A L) (k : K.card = 3) (four : (block L K).card = 4) :
    ∃ u ∈ cls L K, ∃ v ∈ cls L (other K), ¬ A.Adj u v := by
  by_contra! full
  have dis : Disjoint (cls L K) (cls L (other K)) := by
    apply cls_disjoint
    intro eq
    have h : (0 : Fin 6) ∈ K ↔ (0 : Fin 6) ∈ other K := by rw [← eq]
    rw [mem_other] at h
    tauto
  have eq (u) (i : u ∈ cls L K) :
      (neighborsIn A (cls L (other K)) u).card = (cls L (other K)).card := by
    congr 1
    ext v
    rw [mem_neighbors]
    exact ⟨And.left,fun j => ⟨j,full u i v j⟩⟩
  have t := links_join (G := A) dis
  change mass A (block L K) = _ at t
  rw [links,sum_congr rfl eq,sum_const,smul_eq_mul] at t
  have := p.copies k
  have := p.copies (other_three k)
  have := p.forest k
  have := block_size L K
  rw [show (cls L K).card = 2 by omega,show (cls L (other K)).card = 2 by omega] at t
  omega

theorem end_middle (p : Five A L) (k : K.card = 3) (ix : x ∈ cls L K)
    (iy : y ∈ cls L (other K)) (out : ¬ A.Adj x y)
    (two : (cls L K).card = 2) (opp : (cls L (other K)).card = 2) :
    ∃ c ∈ cls L K, x ≠ c ∧ cls L K = {x,c} ∧ A.Adj c y ∧ nt A L x = 1 := by
  obtain ⟨c,ic,ne⟩ := exists_mem_ne (show 1 < (cls L K).card by omega) x
  have eq : cls L K = {x,c} := (eq_of_subset_of_card_le
    (insert_subset ix (singleton_subset_iff.mpr ic))
    (by rw [two,card_pair_eq_two_iff.mpr ne.symm] <;> omega)).symm
  obtain ⟨b,ib,e,f⟩ := p.common_copy k ne.symm eq
  have diff : b ≠ y := by rintro rfl; exact out e
  have pair : cls L (other K) = {b,y} := (eq_of_subset_of_card_le
    (insert_subset ib (singleton_subset_iff.mpr iy))
    (by rw [opp,card_pair_eq_two_iff.mpr diff] <;> omega)).symm
  obtain ⟨d,id,_,g⟩ := p.common_copy (other_three k) diff pair
  rw [other_other,eq] at id
  have dc : d = c := mem_singleton.mp ((mem_insert.mp id).resolve_left (by
    rintro rfl
    exact out g.symm))
  have only : neighborsIn A (triples L) x = {b} := by
    apply Subset.antisymm
    · intro w i
      have := pair.subset (opposite_class p.rows k ix i)
      exact mem_singleton.mpr ((mem_insert.mp this).resolve_right (by
        intro q
        exact out (mem_singleton.mp q ▸ (mem_neighbors.mp i).2)))
    exact singleton_subset_iff.mpr (mem_neighbors.mpr ⟨block_sub k (mem_union_right _ ib),e⟩)
  exact ⟨c,ic,ne.symm,eq,dc ▸ g.symm,by rw [nt,only,card_singleton]⟩

end Erdos151.MarkSums.WalkDeficit.Five
