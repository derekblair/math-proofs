import MathProofs.Erdos151.RamseySevenDense
import MathProofs.Erdos151.RamseyFiveTripleSides

/-! Two doubles at the dense boundary must touch opposite ends of
each isolated edge. Their labels are disjoint, so only one of them
can meet the two leaves with equal labels. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

variable {d f : Point}

theorem Fork.isolated_edge (p : Fork A L x) :
    ∃ a ∈ outsideFork L x, ∃ b ∈ outsideFork L x, A.Adj a b := by
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (outsideFork L x).card by rw [p.four]; omega)
  obtain ⟨b,j⟩ := card_pos.mp (show 0 < (neighborsIn A (outsideFork L x) a).card by
    rw [(p.partner i).2]; omega)
  exact ⟨a,i,b,(mem_neighbors.mp j).1,(mem_neighbors.mp j).2⟩

theorem opposite_doubles (h : Rows A L) {a b : Point}
    (i : a ∈ triples L) (j : b ∈ triples L) (e : A.Adj a b)
    (left : A.Adj a d) (right : A.Adj b f) : Disjoint (L d) (L f) := by
  have bside := opposite_class h (mem_triple.mp i) (x := a) (mem_cls.mpr rfl)
    (mem_neighbors.mpr ⟨j,e⟩)
  apply disjoint_left.mpr
  intro c u v
  have m : c ∈ L b := by
    rw [mem_cls.mp bside,mem_other]
    exact fun w => disjoint_left.mp (h.apart _ _ left) w u
  exact disjoint_left.mp (h.apart _ _ right) m v

theorem Fork.separate (p : Fork A L x) (lo : 256 ≤ mass A univ) (ne : d ≠ f)
    (first : (L d).card = 2) (second : (L f).card = 2) : Disjoint (L d) (L f) := by
  obtain ⟨a,u,b,v,e⟩ := p.isolated_edge
  have h := p.split.rows
  have i := (mem_sdiff.mp u).1
  have j := (mem_sdiff.mp v).1
  have hit (z) (m : z ∈ outsideFork L x) :=
    spare_doubles h lo p.split.size ne first second (mem_sdiff.mp m).1 (p.partner m).1
  rcases hit a u with l|l <;> rcases hit b v with r|r
  · exact (h.thin.tf (mem_univ a) (mem_univ b) (mem_univ d) e l r).elim
  · exact opposite_doubles h i j e l r
  · exact opposite_doubles h j i e.symm r l
  exact (h.thin.tf (mem_univ a) (mem_univ b) (mem_univ f) e l r).elim

theorem Fork.two_contacts (p : Fork A L x) (lo : 256 ≤ mass A univ) (ne : d ≠ f)
    (first : (L d).card = 2) (second : (L f).card = 2) :
    2 ≤ (neighborsIn A (outsideFork L x) d).card := by
  have h := p.split.rows
  have one (a) (i : a ∈ outsideFork L x) := (p.partner i).2
  have edge : mass A (outsideFork L x) = 4 := by
    rw [mass,sum_congr rfl one,sum_const,smul_eq_mul,mul_one,p.four]
  have few := TripleWalks.missed_ends (T := outsideFork L x) (k := 1) h.thin.tf (fun a i => (one a i).le) f
  rw [edge,p.four] at few
  have sub : outsideFork L x ⊆ neighborsIn A (outsideFork L x) d ∪
      neighborsIn A (outsideFork L x) f := by
    intro a i
    rcases spare_doubles h lo p.split.size ne first second (mem_sdiff.mp i).1
      (p.partner i).1 with e|e
    · exact mem_union_left _ (mem_neighbors.mpr ⟨i,e.symm⟩)
    exact mem_union_right _ (mem_neighbors.mpr ⟨i,e.symm⟩)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [p.four] at count
  omega

end Erdos151.MarkSums.TripleBlocks
