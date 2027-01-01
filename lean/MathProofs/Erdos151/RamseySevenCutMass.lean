import MathProofs.Erdos151.RamseyForkCells
import MathProofs.Erdos151.RamseySpareMiss

/-! With seven triples an isolated edge divides all spare units equally.
A positive vertex missing the triples uses the whole budget on its
closed neighborhood. In both cases the deletion attains its floor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem cut_account (h : Rows A L) (x : Point) :
    mass A (dual A univ x) + 16*(neighborsIn A univ x).card =
      mass A univ + 4*(neighborsIn A (triples L) x).card +
        2 * ∑ y ∈ neighborsIn A univ x, spare A L y := by
  have each (v) (_ : v ∈ neighborsIn A univ x) :
      (neighborsIn A univ v).card + 2*(if v ∈ triples L then 1 else 0) +
        spare A L v = 8 := by
    have := h.thin.deg (mem_univ v)
    have := h.degree v
    simp only [spare,mem_triple]
    split <;> omega
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,neighbor_sum,sum_const,smul_eq_mul] at total
  have split := h.thin.mass_split (mem_univ x)
  unfold rowsum at split
  omega

theorem Fork.half_spare (f : Fork A L x) (i : y ∈ outsideFork L x) :
    mass A univ + 2 * (∑ v ∈ neighborsIn A univ y, spare A L v) = 258 := by
  have h := f.split.rows
  obtain ⟨z,j⟩ := card_pos.mp (show 0 < (neighborsIn A (outsideFork L x) y).card by
    rw [(f.partner i).2]; omega)
  obtain ⟨k,e⟩ := mem_neighbors.mp j
  have dis : Disjoint (neighborsIn A univ y) (neighborsIn A univ z) :=
    disjoint_left.mpr fun v a b => h.thin.tf (mem_univ _) (mem_univ _) (mem_univ v)
      e (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
  have upper := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (neighborsIn A univ y ∪ neighborsIn A univ z))
  rw [sum_union dis] at upper
  have left := spare_line h y
  have right := spare_line h z
  rw [(f.partner i).1,mem_triple.mp (mem_sdiff.mp i).1] at left
  rw [(f.partner k).1,mem_triple.mp (mem_sdiff.mp k).1] at right
  have := spare_total h
  have := f.split.size
  omega

theorem Fork.no_spare (f : Fork A L x) (i : y ∈ triples L) : spare A L y = 0 := by
  by_contra pos
  obtain ⟨_,C,_,sub,_,size,_,containsLabel⟩ := f.ends (d := y) (Nat.pos_of_ne_zero pos)
  obtain ⟨u,a,v,b,ne⟩ := one_lt_card.mp (show 1 < C.card by omega)
  have same (w) (j : w ∈ C) : L y = L w := eq_of_subset_of_card_le (containsLabel w j)
    (by rw [mem_triple.mp i,mem_triple.mp (mem_sdiff.mp (sub j)).1])
  exact f.distinct (sub a) ne ((same u a).symm.trans (same v b))

theorem Fork.end_cut (f : Fork A L x) (i : y ∈ outsideFork L x) :
    (dual A univ y).card = 27 ∧ mass A (dual A univ y) = 166 := by
  have t := (mem_sdiff.mp i).1
  have zero := f.no_spare t
  rw [spare,if_pos t] at zero
  have := f.split.rows.degree y
  have := mem_triple.mp t
  have := f.half_spare i
  have := (f.partner i).1
  have := cut_account f.split.rows y
  have n := dual_size (G := A) (mem_univ y)
  rw [card_univ,Fintype.card_fin] at n
  constructor <;> omega

theorem Seven127.miss_cut (p : Seven127 A L) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    ((L x).card = 2 ∧ (dual A univ x).card = 26 ∧ mass A (dual A univ x) = 148) ∨
    ((L x).card = 3 ∧ (dual A univ x).card = 27 ∧ mass A (dual A univ x) = 166) := by
  have zero := not_nonempty_iff_eq_empty.mp miss
  have need := spare_row p.rows p.edge x
  have cut := cut_account p.rows x
  rw [zero,card_empty] at need cut
  have upper := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (insert x (neighborsIn A univ x)))
  rw [sum_insert (show x ∉ neighborsIn A univ x from fun i => (mem_neighbors.mp i).2.ne rfl)]
    at upper
  have n := dual_size (G := A) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at n
  have := p.edge
  have := p.budget
  have := p.rows.degree x
  have := p.small x
  have own := (p.exhaust big miss).1
  have eq : spare A L x = 8 - ((neighborsIn A univ x).card +
      2*(if (L x).card = 3 then 1 else 0)) := by simp only [spare,mem_triple]
  split at eq <;> omega

end Erdos151.MarkSums.TripleBlocks
