import MathProofs.Erdos151.RamseySixReachFiveCover
import MathProofs.Erdos151.RamseySixReachLabels

/-! Each degree-five triple misses a double with no contact into the
opposite side. Four crossing edges force both remaining doubles on
each side to have two contacts, determining the opposite label. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C : Finset Point}
  {x y : Point}

private theorem five_cross (cap : ∀ z ∈ C, (neighborsIn A B z).card ≤ 2)
    (miss : ∃ v ∈ C, (neighborsIn A B v).card = 0) :
    links A C B + 2 ≤ 2*C.card ∧
    (C.card = 3 → 4 ≤ links A C B →
      ∃ H ⊆ C, H.card = 2 ∧ ∀ z ∈ H, 2 ≤ (neighborsIn A B z).card) := by
  obtain ⟨v,i,zero⟩ := miss
  have pos := card_pos.mpr (show C.Nonempty from ⟨v,i⟩)
  have bound (z) (j : z ∈ C.erase v) := cap z (mem_erase.mp j).2
  have total := sum_le_sum bound
  rw [sum_const,smul_eq_mul,card_erase_of_mem i] at total
  have eq : links A C B = ∑ z ∈ C.erase v, (neighborsIn A B z).card := by
    rw [links,← add_sum_erase _ _ i,zero,zero_add]
  refine ⟨by omega,?_⟩
  intro three many
  refine ⟨C.erase v,erase_subset _ _,by rw [card_erase_of_mem i,three],?_⟩
  intro z j
  by_contra! few
  have strict := sum_lt_sum bound ⟨z,j,few⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem i] at strict
  omega

theorem Data.reach_five (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (ne : x ≠ y) (no : ¬ A.Adj x y)
    (dx : (neighborsIn A univ x).card = 5) (dy : (neighborsIn A univ y).card = 5)
    (hi : mass A univ ≤ 260)
    (outside : ∀ v, v ∉ D → v ≠ x → v ≠ y → (neighborsIn A univ v).card = 8)
    (need : bill A L ≤ 4*((neighborsIn A D x).card+(neighborsIn A D y).card) +
      mass A D + 2) : False := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  obtain ⟨sep,cover⟩ := p.five_cover a b ne no dx dy
  change Disjoint B C at sep
  change B ∪ C = D at cover
  have sb : B ⊆ D := filter_subset _ _
  have sc : C ⊆ D := filter_subset _ _
  have size : B.card + C.card = 6 := by
    rw [← card_union_of_disjoint sep,cover,p.size]
  obtain ⟨left,tight⟩ := five_cross (A := A) (B := B) (C := C)
    (fun z i => side_common (i := 0) p.rows.thin p.low (p.out a) dx.le z (sc i))
    (p.five_miss hi dx outside cover)
  have right := (five_cross (A := A) (B := C) (C := B)
    (fun z i => side_common (i := 0) p.rows.thin p.low (p.out b) dy.le z (sb i))
    (p.five_miss (y := x) hi dy (fun z i u v => outside z i v u)
      ((union_comm C B).trans cover))).1
  rw [links_flip A B C] at right
  have massD := links_join (G := A) sep
  have zeroB : mass A B = 0 := links_independent (side_ind p.rows.thin.tf D x)
  have zeroC : mass A C = 0 := links_independent (side_ind p.rows.thin.tf D y)
  rw [cover,zeroB,zeroC,links_flip A B C] at massD
  change bill A L ≤ 4*(B.card+C.card) + mass A D + 2 at need
  have := basic p.rows p.covers p.five p.count
  have inj := p.distinct (by omega)
  obtain ⟨H,sub,num,two⟩ := tight (by omega) (by omega)
  have hd := sub.trans sc
  have hit : neighborsIn A H y = H :=
    Subset.antisymm (filter_subset _ _)
      (fun _ m => mem_neighbors.mpr ⟨m,(mem_neighbors.mp (sub m)).2⟩)
  have distinct : Set.InjOn L ↑H := by
    intro u i v j same
    exact inj (hd i) (hd j) same
  have inc (z) (i : z ∈ H) : L z ⊆ L x := back_pair p.rows p.two inj a (two z i)
  have opp : L y = other (L x) :=
    eq_of_subset_of_card_le
      (split_pairs (z := y) p.rows p.two hd inc a distinct (by rw [hit]; exact num.ge))
      ((other_three a).le.trans b.ge)
  have first := side_slots p.rows p.two a
  have second := side_slots p.rows p.two b
  have bx : B ⊆ insidePairs L D (other (L x)) := fits p.rows
  have cy : C ⊆ insidePairs L D (other (L y)) := fits p.rows
  rw [opp,other_other] at cy
  rw [opp] at second
  have := card_le_card bx
  have := card_le_card cy
  have := private_split L (L x)
  have := p.count
  omega

end Erdos151.MarkSums.SixPairs
