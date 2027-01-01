import MathProofs.Erdos151.RamseyLoss105

/-! A six with no neighbor below eight must have a neighbor of load
at least three. The surplus at eights pays for all such incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Charge106
open Parity104 Parity103 Loss105

variable {A : SimpleGraph V}

def rich (A : SimpleGraph V) := (univ \ below A).filter fun x => 3 ≤ load A x

private theorem shared {x y z : V} (six : deg A x = 6)
    (i : y ∈ neighborsIn A univ x) (j : z ∈ (below A).erase x)
    (e : A.Adj y z) : 3 ≤ load A y := by
  have hit : x ∈ neighborsIn A univ y :=
    mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp i).2.symm⟩
  have other : z ∈ (neighborsIn A univ y).erase x :=
    mem_erase.mpr ⟨(mem_erase.mp j).1,mem_neighbors.mpr ⟨mem_univ _,e⟩⟩
  have eq := add_sum_erase (neighborsIn A univ y) (loss A) hit
  have one := single_le_sum (f := loss A) (fun _ _ => Nat.zero_le _) other
  have low := mem_below.mp (mem_erase.mp j).2
  have a : loss A x = 2 := by change 8 - deg A x = 2; omega
  have b : 1 ≤ loss A z := by change 1 ≤ 8 - deg A z; omega
  change 3 ≤ ∑ z ∈ neighborsIn A univ y, loss A z
  rw [← eq]
  exact Nat.add_le_add (le_of_eq a.symm) (b.trans one)

private theorem point (h : Thin A univ 8) (n : 8 ≤ (below A).card)
    {x : V} (six : deg A x = 6) :
    1 ≤ (neighborsIn A (below A) x).card + (neighborsIn A (rich A) x).card := by
  by_contra! small
  have high (y) (i : y ∈ neighborsIn A univ x) : y ∉ below A := by
    intro m
    have := card_pos.mpr (show (neighborsIn A (below A) x).Nonempty from
      ⟨y,mem_neighbors.mpr ⟨m,(mem_neighbors.mp i).2⟩⟩)
    omega
  let D := (below A).erase x
  have dis : Disjoint (neighborsIn A univ x) D :=
    disjoint_left.mpr fun y i j => high y i (mem_erase.mp j).2
  have no (y) (i : y ∈ neighborsIn A univ x) (z) (j : z ∈ D) : ¬ A.Adj y z := by
    intro e
    have r : y ∈ rich A :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,high y i⟩,shared six i j e⟩
    have := card_pos.mpr (show (neighborsIn A (rich A) x).Nonempty from
      ⟨y,mem_neighbors.mpr ⟨r,(mem_neighbors.mp i).2⟩⟩)
    omega
  have cap : Thin A D 2 := by
    refine ⟨(h.restrict (subset_univ D)).tf,?_⟩
    intro I s free
    have both : Independent A (neighborsIn A univ x ∪ I) := by
      intro y z i j e
      rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
      · exact neighbors_independent h.tf (mem_univ x) i j e
      · exact no y i z (s j) e
      · exact no z j y (s i) e.symm
      exact free i j e
    have bound := h.cap _ (subset_univ _) both
    have sep : Disjoint (neighborsIn A univ x) I :=
      disjoint_left.mpr fun _ i j => disjoint_left.mp dis i (s j)
    rw [card_union_of_disjoint sep] at bound
    change (neighborsIn A univ x).card = 6 at six
    omega
  have size := (edge_bounds 2 (by decide) cap).1
  change D.card < 6 at size
  have m : x ∈ below A := mem_below.mpr (by omega)
  unfold D at size
  rw [card_erase_of_mem m] at size
  omega

theorem charge (h : Thin A univ 8) (n : 8 ≤ (below A).card) (U : Finset V)
    (sub : U ⊆ sixes A) : U.card ≤ links A U (below A) + links A U (rich A) := by
  have t := sum_le_sum (s := U) fun _ i => point h n (mem_six.mp (sub i))
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at t
  exact t

theorem payment (h : Thin A univ 8) (two : ∀ x, deg A x = 8 → 2 ≤ load A x) :
    2 * (univ \ below A).card + links A (sixes A) (rich A) ≤
      ∑ x ∈ univ \ below A, load A x := by
  have each (x) (i : x ∈ univ \ below A) :
      2 + (if 3 ≤ load A x then (neighborsIn A (sixes A) x).card else 0) ≤ load A x := by
    have high : deg A x = 8 := by
      have := mt mem_below.mpr (mem_sdiff.mp i).2
      have cap : deg A x ≤ 8 := h.deg (mem_univ x)
      omega
    have inc : neighborsIn A (sixes A) x ⊆ neighborsIn A univ x :=
      filter_subset_filter _ (subset_univ _)
    have line (y) (j : y ∈ neighborsIn A (sixes A) x) : 2 ≤ loss A y := by
      have := mem_six.mp (mem_neighbors.mp j).1
      change 2 ≤ 8 - deg A y
      omega
    have bound := (sum_le_sum line).trans (sum_le_sum_of_subset (f := loss A) inc)
    rw [sum_const,smul_eq_mul] at bound
    change (neighborsIn A (sixes A) x).card * 2 ≤ load A x at bound
    have := two x high
    split <;> omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 2] at total
  rw [links_flip,links,rich,sum_filter]
  exact total

end Erdos151.Charge106
