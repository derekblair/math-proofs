import MathProofs.Erdos151.RamseyFiveSix96
import MathProofs.Erdos151.RamseyLeafCoverage
import MathProofs.Erdos151.RamseyBudgetCatalogue

/-! Delete the two sevens. The three exclusive neighbors on the
second side still have degree at least five after the first cut. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FiveSix96
open Frozen WalkDeficit TripleBlocks ActiveCuts.RowMasks.CutSearch.PackedCuts

variable {A : SimpleGraph Point} {y z a : Point}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem layout_mass : leafLayouts.all (fun g => decide (126 ≤ degreeSum g)) = true :=
  by decide +kernel

theorem min22 {H : Finset Point} (h : Thin A H 6) (n : H.card = 22)
    (m : mass A H ≤ 122) (v : Point) (i : v ∈ H) : 5 ≤ (neighborsIn A H v).card := by
  have lim := (edge_bounds 5 (by decide) (h.away i)).1
  change (dual A H v).card < 18 at lim
  have := dual_size (G := A) i
  by_contra! small
  obtain ⟨g,k,f,r⟩ := leaf_coverage h n i (by omega)
  have bound : 126 ≤ degreeSum g := of_decide_eq_true (List.all_eq_true.mp layout_mass g k)
  rw [(read_layout r).2] at bound
  omega

theorem Pair.tall (p : Pair A y z) (ha : a ∈ sixes A) (ca : a ∈ label A univ y z)
    {v : Point} (ne : v ≠ a) (adj : A.Adj y v ∨ A.Adj z v) :
    (neighborsIn A univ v).card = 8 := by
  obtain ⟨_,ya,za⟩ := mem_label.mp ca
  obtain ⟨_,zy,apart⟩ := mem_dual.mp p.apart
  have no6 : v ∉ sixes A := by
    intro i
    exact adj.elim (p.unique ha i ne y ya) (p.unique ha i ne z za)
  have no7 : v ∉ sevens A := by
    intro i
    have budget := counts p.thin p.mass130
    have := p.five
    have eq : ({y,z} : Finset Point) = sevens A :=
      eq_of_subset_of_card_le (insert_subset p.left (singleton_subset_iff.mpr p.right))
        (by rw [card_insert_of_notMem (by simp [zy.symm]),card_singleton]; omega)
    rw [← eq,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl
    · exact adj.elim (fun e => e.ne rfl) (fun e => apart e.symm)
    exact adj.elim apart (fun e => e.ne rfl)
  simp only [mem_sixes] at no6
  simp only [mem_sevens] at no7
  have := p.floor v
  have := p.thin.deg (mem_univ v)
  omega

set_option maxHeartbeats 1000000 in
theorem Pair.cut (p : Pair A y z) (ha : a ∈ sixes A) (ca : a ∈ label A univ y z) :
    (dual A (dual A univ y) z).card = 22 ∧ mass A (dual A (dual A univ y) z) ≤ 122 := by
  have dy := mem_sevens.mp p.left
  have dz := mem_sevens.mp p.right
  have i := p.apart
  obtain ⟨_,ne,apart⟩ := mem_dual.mp i
  have j : y ∈ dual A univ z :=
    mem_dual.mpr ⟨mem_univ _,ne.symm,fun e => apart e.symm⟩
  have left := degree_split j
  rw [label_symm A univ z y,p.shared,dy] at left
  have right := degree_split i
  rw [p.shared,dz] at right
  have n := dual_size (G := A) (mem_univ y)
  rw [card_univ,Fintype.card_fin] at n
  have := dual_size (G := A) i
  refine ⟨by omega,?_⟩
  have ya := (mem_label.mp ca).2.1
  have first : rowsum A univ y = 54 := by
    have mem : a ∈ neighborsIn A univ y := mem_neighbors.mpr ⟨mem_univ _,ya⟩
    have eq := sum_congr (s₁ := (neighborsIn A univ y).erase a) rfl fun v u =>
      p.tall ha ca (mem_erase.mp u).1 (.inl (mem_neighbors.mp (mem_erase.mp u).2).2)
    unfold rowsum
    rw [← add_sum_erase _ _ mem,eq,sum_const,smul_eq_mul,card_erase_of_mem mem,dy,mem_sixes.mp ha]
  have each (v) (u : v ∈ neighborsIn A (dual A univ y) z) :
      5 ≤ (neighborsIn A (dual A univ y) v).card := by
    obtain ⟨k,e⟩ := mem_neighbors.mp u
    have diff : v ≠ a := by rintro rfl; exact (mem_dual.mp k).2.2 ya
    have d := p.tall ha ca diff (.inr e)
    have sub : label A univ y v ⊆ neighborsIn A (dual A univ z) y := by
      intro w m
      obtain ⟨s,f,g⟩ := mem_label.mp m
      have wz : w ≠ z := by rintro rfl; exact apart f
      exact mem_neighbors.mpr ⟨mem_dual.mpr ⟨s,wz,fun t =>
        p.thin.tf (mem_univ _) (mem_univ _) s e t g⟩,f⟩
    have := card_le_card sub
    have := degree_split k
    omega
  have second := sum_le_sum each
  rw [sum_const,smul_eq_mul,← rowsum] at second
  have := p.thin.mass_split (mem_univ y)
  have := (p.thin.away (mem_univ y)).mass_split i
  have := p.mass130
  omega

end Erdos151.MarkSums.FiveSix96
