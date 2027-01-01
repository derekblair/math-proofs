import MathProofs.Erdos151.RamseySixPairs

/-! At nine edges, a cover of the doubles by two triple neighborhoods
forces a complete bipartite graph. Each side uses all three available
marks even when some double labels repeat. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D S : Finset Point}
  {x y : Point} {K : Label}

private theorem cubic_independent (p : Data A L D) (m : mass A D = 18)
    (sub : S ⊆ D) (ind : Independent A S) : S.card ≤ 3 := by
  by_contra! big
  obtain ⟨u,i⟩ := card_pos.mp (show 0 < S.card by omega)
  have inc : neighborsIn A D u ⊆ D \ S := fun _ j =>
    mem_sdiff.mpr ⟨(mem_neighbors.mp j).1,fun k => ind i k (mem_neighbors.mp j).2⟩
  have := six_delete p.rows.thin.tf p.size (sub i)
  have := card_le_card inc
  have := card_sdiff_add_card_eq_card sub
  have := p.size
  omega

private theorem cubic_marks (p : Data A L D) (sub : S ⊆ D) (three : S.card = 3)
    (k : K.card = 3) (inc : ∀ u ∈ S, L u ⊆ K) : S.biUnion L = K := by
  refine Subset.antisymm ?_ ?_
  · intro a i
    obtain ⟨u,j,l⟩ := mem_biUnion.mp i
    exact inc u j l
  intro a i
  by_contra miss
  have small (u) (j : u ∈ S) : L u ⊆ K.erase a := by
    intro b l
    refine mem_erase.mpr ⟨?_,inc u j l⟩
    rintro rfl
    exact miss (mem_biUnion.mpr ⟨u,j,l⟩)
  have two (u) (j : u ∈ S) := p.two u (sub j)
  have cap := inside_slots p.rows small (fun u j => (two u j).ge)
  have pair : (K.erase a).card = 2 := by rw [card_erase_of_mem i,k]
  rw [sum_congr rfl two,sum_const,smul_eq_mul,three,pair] at cap
  have four : (other (K.erase a)).card = 4 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,pair]
  have rest := private_bound p.rows (other (K.erase a))
  rw [four] at rest
  have total := private_split L (K.erase a)
  rw [p.count] at total
  omega

theorem Data.cubic_cover (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (cover : neighborsIn A D x ∪ neighborsIn A D y = D) (m : mass A D = 18) : False := by
  let B := neighborsIn A D x
  let R := D \ B
  have sub : B ⊆ D := filter_subset _ _
  have rem : R ⊆ neighborsIn A D y := by
    intro z i
    obtain ⟨j,out⟩ := mem_sdiff.mp i
    exact (mem_union.mp (cover.symm.subset j)).resolve_left out
  have part : R.card + B.card = 6 := (card_sdiff_add_card_eq_card sub).trans p.size
  have ind : Independent A B := side_ind p.rows.thin.tf D x
  have c := cubic_independent p m sub ind
  have d := cubic_independent p m (show R ⊆ D from sdiff_subset)
    ((side_ind p.rows.thin.tf D y).subset rem)
  have sx : B.biUnion L = other (L x) :=
    cubic_marks p sub (by omega) (other_three a) (fun _ i => near_triple p.rows (mem_neighbors.mp i).2)
  have sy : R.biUnion L = other (L y) :=
    cubic_marks p (show R ⊆ D from sdiff_subset) (by omega) (other_three b)
      (fun _ i => near_triple p.rows (mem_neighbors.mp (rem i)).2)
  have zero : mass A B = 0 := links_independent ind
  have cross := cubic_full p.rows.thin.tf sub (by omega) p.size m (by omega)
  have inc : other (L y) ⊆ L x := by
    rw [← sy]
    intro z i
    obtain ⟨v,j,l⟩ := mem_biUnion.mp i
    by_contra miss
    have hit : z ∈ B.biUnion L := by rw [sx,mem_other]; exact miss
    obtain ⟨u,k,r⟩ := mem_biUnion.mp hit
    exact disjoint_left.mp (p.rows.apart _ _ (cross u k v j)) r l
  have eq := eq_of_subset_of_card_le inc (a.le.trans (other_three b).ge)
  have opp : L y = other (L x) := by rw [← eq,other_other]
  have first := side_slots p.rows p.two a
  have second := side_slots p.rows p.two b
  have bx : B ⊆ insidePairs L D (other (L x)) := fits p.rows
  have ry : R ⊆ insidePairs L D (other (L y)) := rem.trans (fits p.rows)
  rw [eq] at ry
  rw [opp] at second
  have := card_le_card bx
  have := card_le_card ry
  have := private_split L (L x)
  have := p.count
  omega

end Erdos151.MarkSums.SixPairs
