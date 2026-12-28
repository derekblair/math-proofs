import MathProofs.Erdos151.RamseyQuadReach

/-! Erase the quad and the only positive vertex it meets.
The rest has total weight five and hence ordered weight at most twelve. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.QuadReach
open Frozen Heavy

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem exclude (h : Rows A L) (t : (blank L).card = 4) (p : (once L).card = 24)
    (s : (∑ v, (L v).card) = 39)
    (need : 12 + 2*gains A L ≤ weighted A (fun z => extra (L z).card))
    (i : x ∈ quads L) : False := by
  let w := fun z => extra (L z).card
  let U := supportOf w
  let V := U.erase x
  have four : (L x).card = 4 := (mem_filter.mp i).2
  have val : w x = 3 := by simp [w,extra,four]
  have ux : x ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < w x by omega⟩
  have cost : 6 ≤ gains A L := by
    have a := single_le_sum (f := fun z => gain (L z).card (neighborsIn A univ z).card)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [four,quad_degree h i,show gain 4 5 = 6 by decide] at a
    exact a
  have priv := private_bound h (L x)
  rw [four] at priv
  obtain ⟨places,bound⟩ := quad_weight_count h four
  rw [extra_weight,s,t] at bound
  change (once L).card + 2*(neighborsIn A V x).card ≤ privateSum L (L x) + 10 at places
  change 2*weighted A w ≤ 36 + 12*(neighborsIn A V x).card at bound
  change 12 + 2*gains A L ≤ weighted A w at need
  have cap : gains A L ≤ 6 := by omega
  obtain ⟨y,only⟩ := card_eq_one.mp (show (neighborsIn A V x).card = 1 by omega)
  obtain ⟨j,e⟩ := mem_neighbors.mp (show y ∈ neighborsIn A V x by rw [only]; simp)
  have one : w y = 1 := by
    have := quad_neighbor h i (y := y) (mem_neighbors.mpr ⟨mem_univ _,e⟩)
    have pos : 0 < (L y).card - 1 := (mem_filter.mp (mem_erase.mp j).2).2
    change (L y).card - 1 = 1
    omega
  have rest : (∑ z ∈ V.erase y, w z) = 5 := by
    have same : (∑ z ∈ U, w z) = ∑ z, extra (L z).card := by
      apply sum_subset (subset_univ U)
      intro z _ n
      exact Nat.eq_zero_of_not_pos fun q => n (mem_filter.mpr ⟨mem_univ _,q⟩)
    rw [extra_weight,s,t,← add_sum_erase _ _ ux,val] at same
    change 3 + (∑ z ∈ V, w z) = 9 at same
    rw [← add_sum_erase _ _ j,one] at same
    omega
  have small := LowPairs.square h.thin.tf w (V.erase y)
  rw [rest] at small
  have pay := next_load h i cap e j t p s
  change load A w (V.erase y) y ≤ 2 at pay
  have first := LowPairs.total_add (A := A) (w := w) (notMem_erase x U)
  rw [insert_erase ux,val] at first
  have hit : load A w V x = 1 := by rw [load,only,sum_singleton,one]
  change total A w U U = total A w V V + 2*(3*load A w V x) at first
  rw [hit] at first
  have second := LowPairs.total_add (A := A) (w := w) (notMem_erase y V)
  rw [insert_erase j,one] at second
  rw [← restrict_total] at need
  change 12 + 2*gains A L ≤ total A w U U at need
  omega

end Erdos151.MarkSums.QuadReach
