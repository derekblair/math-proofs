import MathProofs.Erdos151.RamseySevenRoomDouble
import MathProofs.Erdos151.RamseySevenRoomUnion

/-! Two doubles pay all spare units at 128 edges. Choose the
double meeting a leaf. Its rows need seven private vertices,
contradicting the bound from the blanks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenRoom
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point} {d f : Point}

open TripleBlocks

theorem places (h : Rows A L) (m : mass A univ = 256) (size : (triples L).card = 7)
    (ne : d ≠ f) (first : (L d).card = 2) (second : (L f).card = 2) (x : Point) :
    (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card ≤ 7 := by
  have dis : Disjoint (blank L) (once L) := (disjoint_union_left.mp (Frozen.parts L).2).1
  let N := neighborsIn A (blank L ∪ once L) x
  have each (y) (i : y ∈ N) : (neighborsIn A univ y).card = 8 := by
    have low : (L y).card ≤ 1 := by
      rcases mem_union.mp (mem_neighbors.mp i).1 with j|j
      · have := (mem_filter.mp j).2
        omega
      exact (mem_once.mp j).le
    have out : y ∉ ({d,f} : Finset Point) := by
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl) <;> omega
    have cap := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert y {d,f}))
    rw [sum_insert out,sum_pair ne] at cap
    have := spare_total h
    have := double_spare h first
    have := double_spare h second
    have zero : spare A L y = 0 := by omega
    rw [spare,if_neg (show y ∉ triples L from fun j => by have := mem_triple.mp j; omega)] at zero
    have := h.thin.deg (mem_univ y)
    omega
  have sub : N ⊆ neighborsIn A univ x := filter_subset_filter _ (subset_univ _)
  have bound := sum_le_sum_of_subset (f := fun y => (neighborsIn A univ y).card) sub
  rw [sum_congr rfl each,sum_const,smul_eq_mul] at bound
  have line := deficit_line h.thin x
  unfold rowsum at line
  have := h.thin.deg (mem_univ x)
  have eq := links_split (G := A) (U := {x}) dis
  simp only [links,sum_singleton] at eq
  unfold N at bound
  omega

theorem orient (p : Fork A L x) (lo : 256 ≤ mass A univ)
    (ne : d ≠ f) (first : (L d).card = 2) (second : (L f).card = 2) :
    L d ⊆ L x ∨ L f ⊆ L x := by
  obtain ⟨y,i⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by
    rw [p.degree]; omega)
  have h := p.split.rows
  have hit := spare_doubles h lo p.split.size ne first second (mem_neighbors.mp i).1 (p.leaf i)
  rw [p.sides.2.2] at i
  have inside {z} (e : A.Adj y z) : L z ⊆ L x := by
    intro a j
    by_contra out
    exact disjoint_left.mp (h.apart _ _ e) (by rw [mem_cls.mp i,mem_other]; exact out) j
  exact hit.imp inside inside

set_option synthInstance.maxSize 2048 in
theorem impossible {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 256) (seven : (blank L).card = 7)
    (eighteen : (once L).card = 18) (s : (∑ z, (L z).card) = 43) : False := by
  obtain ⟨center,p⟩ := dense_fork ok g (by omega) (by omega) (by omega) (by omega)
  have h := p.split.rows
  have := double_count L
  obtain ⟨v,i,w,j,diff⟩ := one_lt_card.mp (show 1 < (twice L).card by omega)
  have left : (L v).card = 2 := (mem_filter.mp i).2
  have right : (L w).card = 2 := (mem_filter.mp j).2
  obtain ⟨d,f,ne,first,second,inc⟩ : ∃ d f, d ≠ f ∧ (L d).card = 2 ∧ (L f).card = 2 ∧
      L d ⊆ L center := by
    rcases orient p m.ge diff left right with k|k
    · exact ⟨v,w,diff,left,right,k⟩
    exact ⟨w,v,diff.symm,right,left,k⟩
  have sep := p.separate m.ge ne first second
  have miss : ¬ L f ⊆ L center := by
    intro sub
    have bound := card_le_card (union_subset inc sub)
    rw [card_union_of_disjoint sep,first,second,mem_triple.mp p.center] at bound
    omega
  obtain ⟨a,b,ab,lab⟩ := card_eq_two.mp first
  have room (y) (_ : y ∈ blank L) := places h m p.split.size ne first second y
  have few := double_limit h (covers_blanks ok) seven eighteen room ab lab
  have hits := p.four_hits m.ge ne first second miss
  exact ten_impossible ok g m seven s ab (union_size h seven eighteen lab second sep hits few)
    (shared p lab first inc)

end Erdos151.MarkSums.SevenRoom
