import MathProofs.Erdos151.RamseyInternalReserve
import MathProofs.Erdos151.RamseyDoubleSides

/-! In a set of ten low-degree vertices, a vertex x of degree five
or six spends the internal reserve both at x and on its neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.InternalReserve

variable {A : SimpleGraph Point} {U : Finset Point} {x : Point}

private theorem side (h : Thin A univ 8)
    (low : ∀ y ∈ U, (neighborsIn A univ y).card ≤ 7) (m : x ∈ U)
    {i : ℕ} (deg : (neighborsIn A univ x).card ≤ 5+i) :
    let a := (neighborsIn A U x).card
    4*a ≤ (∑ y ∈ U, shortage A U y) + a + (U.card-1-a)*(2+i) := by
  let D := U.erase x
  let B := neighborsIn A U x
  have sub : B ⊆ U := filter_subset _ _
  have eq : neighborsIn A D x = B := by
    ext y
    simp only [D,B,mem_neighbors,mem_erase]
    exact ⟨fun p => ⟨p.1.2,p.2⟩,fun p => ⟨⟨p.2.ne.symm,p.1⟩,p.2⟩⟩
  have across := DoubleSides.side_sum h
    (fun y (j : y ∈ D) => low y (mem_erase.mp j).2) (notMem_erase x U) deg
  rw [eq,show D.card = U.card - 1 from card_erase_of_mem m] at across
  have each (y) (_ : y ∈ B) :
      4 ≤ shortage A U y + 1 + (neighborsIn A D y).card := by
    have er : neighborsIn A D y = (neighborsIn A U y).erase x := by
      ext z
      simp only [D,mem_neighbors,mem_erase,and_assoc]
    rw [er]
    unfold shortage
    by_cases j : x ∈ neighborsIn A U y
    · rw [card_erase_of_mem j]
      omega
    rw [erase_eq_of_notMem j]
    omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at total
  have := sum_le_sum_of_subset (f := shortage A U) sub
  change 4 * B.card ≤ (∑ y ∈ U, shortage A U y) + B.card + (U.card-1-B.card)*(2+i)
  unfold links at across
  omega

private theorem compare {a i M r : ℕ} (lim : i ≤ 1) (cap : a ≤ 5+i)
    (bound : 7*M + a*(2-i) + 3*r ≤ 290) (cost : 4*a ≤ r+a+(9-a)*(2+i)) :
    M + 2*a < 48 + 4*i := by
  interval_cases i <;> norm_num at * <;> omega

theorem one_triple (h : Thin A univ 8) (size : U.card = 10)
    (low : ∀ y ∈ U, (neighborsIn A univ y).card ≤ 7) (m : x ∈ U)
    {i : ℕ} (deg : (neighborsIn A univ x).card ≤ 5+i) (lim : i ≤ 1) :
    mass A U + 2 * (neighborsIn A U x).card < 48 + 4*i := by
  have atX := single_le_sum (f := fun y => (neighborsIn A U y).card * deficit A y)
    (fun _ _ => Nat.zero_le _) m
  have le := Nat.mul_le_mul_left (neighborsIn A U x).card
    (show 2-i ≤ deficit A x by unfold deficit; omega)
  have b := budget h low
  have c := side h low m deg
  dsimp only at c
  rw [size] at b c
  have cap := (card_le_card (filter_subset_filter (A.Adj x) (subset_univ U))).trans deg
  exact compare lim cap (by omega) c

end Erdos151.MarkSums.InternalReserve
