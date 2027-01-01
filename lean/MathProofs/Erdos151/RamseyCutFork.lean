import MathProofs.Erdos151.RamseyCutMissTriple
import MathProofs.Erdos151.RamseyLowPairs

/-! Every vertex with positive spare meets an end of each isolated
edge. If it also meets both leaves, neither leaf can leave 83 edges.
The two leaf neighborhoods must account for every spare unit. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y z d r : Point}

theorem Fork.cut_six (f : Fork A L x) (i : y ∈ triples L) :
    (neighborsIn A univ y).card = 6 := by
  have zero := f.no_spare i
  rw [spare,if_pos i] at zero
  have := f.split.rows.degree y
  have := mem_triple.mp i
  omega

theorem Fork.apart_leaf (f : Fork A L x) (i : y ∈ neighborsIn A (triples L) x)
    (j : r ∈ outsideFork L x) : y ≠ r ∧ ¬ A.Adj y r := by
  constructor
  · rw [f.sides.2.2] at i
    exact fun e => (mem_sdiff.mp j).2 (mem_union_right _ (e ▸ i))
  intro e
  have k : x ∈ neighborsIn A (triples L) y :=
    mem_neighbors.mpr ⟨f.center,(mem_neighbors.mp i).2.symm⟩
  have u : r ∈ neighborsIn A (triples L) y := mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e⟩
  have eq := card_le_one_iff.mp (f.leaf i).le u k
  exact (mem_sdiff.mp j).2 (by rw [eq]; exact self_block _ _)

theorem Fork.shared_cost (f : Fork A L x)
    (i : y ∈ neighborsIn A (triples L) x) (j : z ∈ neighborsIn A (triples L) x)
    (ne : y ≠ z) (pay : 0 < spare A L d) (l : A.Adj y d) (u : A.Adj z d) :
    260 ≤ mass A univ + 2 * ∑ w ∈ neighborsIn A univ y, spare A L w := by
  have h := f.split.rows
  obtain ⟨t,a⟩ := mem_neighbors.mp i
  obtain ⟨s,b⟩ := mem_neighbors.mp j
  have dy := f.cut_six t
  have need := spare_line h y
  have eq := cut_account h y
  rw [f.leaf i,mem_triple.mp t] at need
  rw [f.leaf i,dy] at eq
  by_contra! small
  have cut : mass A (dual A univ y) = 166 := by
    obtain ⟨_,even⟩ := mass_even A univ
    omega
  obtain ⟨v,m,w,n,e⟩ := f.isolated_edge
  obtain ⟨r,k,hit⟩ : ∃ r ∈ outsideFork L x, A.Adj r d :=
    (f.spend m n e pay).elim (fun p => ⟨v,m,p⟩) (fun p => ⟨w,n,p⟩)
  obtain ⟨yr,first⟩ := f.apart_leaf i k
  obtain ⟨zr,last⟩ := f.apart_leaf j k
  have cap := CutMissTriple.at_most_one h.thin cut dy (f.cut_six s)
    (f.cut_six (mem_sdiff.mp k).1) (h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) a b)
    first last ne.symm yr.symm zr.symm ⟨d,mem_label.mpr ⟨mem_univ _,l,hit⟩⟩
  have same : d = x := card_le_one_iff.mp cap (mem_label.mpr ⟨mem_univ _,l,u⟩)
    (mem_label.mpr ⟨mem_univ _,a.symm,b.symm⟩)
  rw [same,f.no_spare f.center] at pay
  omega

set_option maxHeartbeats 800000 in
theorem Fork.cover_spare (f : Fork A L x) (lo : 254 ≤ mass A univ)
    (i : y ∈ neighborsIn A (triples L) x) (j : z ∈ neighborsIn A (triples L) x)
    (ne : y ≠ z) (pay : 0 < spare A L d) : A.Adj y d ∨ A.Adj z d := by
  by_contra! miss
  let Y := neighborsIn A univ y
  let Z := neighborsIn A univ z
  let C := Y ∩ Z
  have out : d ∉ (Y \ Z) ∪ Z := by
    intro m
    rcases mem_union.mp m with a|b
    · exact miss.1 (mem_neighbors.mp (mem_sdiff.mp a).1).2
    exact miss.2 (mem_neighbors.mp b).2
  have cap := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert d ((Y \ Z) ∪ Z)))
  rw [sum_insert out,sum_union sdiff_disjoint] at cap
  have eq := sum_sdiff (f := spare A L) (show C ⊆ Y from inter_subset_left)
  have diff : Y \ C = Y \ Z := by ext w; simp only [C,mem_sdiff,mem_inter]; tauto
  rw [diff] at eq
  have total := spare_total f.split.rows
  rw [f.split.size] at total
  obtain ⟨t,a⟩ := mem_neighbors.mp i
  obtain ⟨s,b⟩ := mem_neighbors.mp j
  have left := spare_line f.split.rows y
  have right := spare_line f.split.rows z
  rw [mem_triple.mp t,f.leaf i] at left
  rw [mem_triple.mp s,f.leaf j] at right
  have pos : (∑ w ∈ C, spare A L w) ≠ 0 := by
    unfold Y Z at cap eq
    omega
  obtain ⟨w,k,paid⟩ : ∃ w ∈ C, 0 < spare A L w := by
    by_contra! no
    exact pos (sum_eq_zero fun v m => Nat.eq_zero_of_le_zero (no v m))
  have l := (mem_neighbors.mp (mem_inter.mp k).1).2
  have r := (mem_neighbors.mp (mem_inter.mp k).2).2
  have first := f.shared_cost i j ne paid l r
  have last := f.shared_cost j i ne.symm paid r l
  have sub : C ⊆ label A univ y z := fun _ m => mem_label.mpr
    ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp m).1).2,(mem_neighbors.mp (mem_inter.mp m).2).2⟩
  have upper := LowPairs.common f.split.rows.thin ne (f.cut_six t).le (f.cut_six s).le (by decide)
  have center : x ∈ C := mem_inter.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,a.symm⟩,
    mem_neighbors.mpr ⟨mem_univ _,b.symm⟩⟩
  have wx : w ≠ x := by intro e; rw [e,f.no_spare f.center] at paid; omega
  have pair : C = {w,x} := by
    have := card_le_card sub
    exact (eq_of_subset_of_card_le (insert_subset k (singleton_subset_iff.mpr center))
      (by rw [card_pair_eq_two_iff.mpr wx]; omega)).symm
  rw [pair,sum_pair wx,f.no_spare f.center] at eq
  have := f.half_cap w
  unfold Y Z at cap eq
  omega

end Erdos151.MarkSums.TripleBlocks
