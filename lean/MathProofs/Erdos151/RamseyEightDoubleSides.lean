import MathProofs.Erdos151.RamseySixJoinedCosts
import MathProofs.Erdos151.RamseyTenReserve

/-! One triple next to eight doubles. Its neighbors on the doubles
form an independent set. Count walks between these neighbors through
the triple itself and through each of the remaining doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightDoubles

variable {A : SimpleGraph Point} {D B Z : Finset Point} {x : Point} {i : ℕ}

private theorem side_moment (h : Thin A univ 8) (out : x ∉ Z)
    (sees : ∀ y ∈ B, A.Adj x y) :
    B.card*B.card + 2*links A Z B + 2*(∑ z ∈ B, SixJoined.charge A z) ≤
      B.card + 2*Z.card + 2*(B.card*(∑ z ∈ B, SixJoined.charge A z)) := by
  have all : neighborsIn A B x = B := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro y m
    exact mem_neighbors.mpr ⟨m,sees y m⟩
  have high := TripleWalks.second_moment (T := B) (q := SixJoined.charge A) h (insert x Z)
    (fun z _ => SixJoined.degree A z)
  rw [sum_insert out,all,links_flip,links,sum_insert out,all] at high
  have sq : ∀ n ≤ 8, 3*n ≤ n*n + 2 := by decide +kernel
  have low := sum_le_sum (s := Z) fun z _ => sq (neighborsIn A B z).card
    ((card_le_card (filter_subset_filter _ (subset_univ B))).trans (h.deg (mem_univ z)))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at low
  unfold links
  omega

private theorem charged_links (h : Thin A univ 8) (out : x ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (sub : Z ⊆ D) :
    links A Z (neighborsIn A D x) ≤ (∑ z ∈ Z, SixJoined.charge A z) + Z.card*i := by
  have each (z) (m : z ∈ Z) :
      (neighborsIn A (neighborsIn A D x) z).card ≤ SixJoined.charge A z + i := by
    have inc : neighborsIn A (neighborsIn A D x) z ⊆ label A univ x z :=
      fun _ u => mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_neighbors.mp u).1).2,
        (mem_neighbors.mp u).2⟩
    have := LowPairs.common h (show x ≠ z from fun eq => out (eq.symm ▸ sub m))
      dx (SixJoined.degree A z) (by omega)
    have := card_le_card inc
    omega
  simpa only [links,sum_add_distrib,sum_const,smul_eq_mul] using sum_le_sum each

private theorem reserve (h : Thin A univ 8) (size : D.card = 8)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7) :
    6*mass A D ≤ 120 + 4*(∑ z ∈ D, SixJoined.charge A z) := by
  have cap := reserve_sum h low
  rw [size] at cap
  have sum := sum_le_sum (s := D) fun z _ => SixJoined.degree A z
  rw [sum_add_distrib,sum_const,smul_eq_mul,size] at sum
  unfold links at cap
  omega

theorem side_costs (h : Thin A univ 8) (size : D.card = 8)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7) (out : x ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) :
    let B := neighborsIn A D x
    let Z := D \ B
    let Q := ∑ z ∈ D, ((neighborsIn A univ z).card - 5)
    let F := links A Z B
    mass A D = mass A Z + 2*F ∧ 2*mass A Z ≤ Z.card^2 ∧ F ≤ Z.card*(2+i) ∧
      6*mass A D ≤ 120+4*Q ∧ (∃ P : ℕ, P ≤ Q ∧ F+P ≤ Q + Z.card*i ∧
        B.card*B.card + 2*F + 2*P ≤ B.card + 2*Z.card + 2*(B.card*P)) := by
  let B := neighborsIn A D x
  let Z := D \ B
  have sub : B ⊆ D := filter_subset _ _
  have rem : Z ⊆ D := sdiff_subset
  have empty : mass A B = 0 := links_independent (DoubleSides.side_ind h.tf D x)
  have total := links_join (G := A) (show Disjoint Z B from sdiff_disjoint)
  rw [show Z ∪ B = D from sdiff_union_of_subset sub,empty,add_zero] at total
  have cap := sum_le_sum (s := Z) fun z m => DoubleSides.side_common h low out dx z (rem m)
  rw [sum_const,smul_eq_mul] at cap
  have sum : (∑ z ∈ Z, SixJoined.charge A z) + (∑ z ∈ B, SixJoined.charge A z) = ∑ z ∈ D, SixJoined.charge A z :=
    sum_sdiff sub
  have bound : links A Z B ≤ (∑ z ∈ Z, SixJoined.charge A z) + Z.card*i :=
    charged_links h out dx rem
  have pay : links A Z B + (∑ z ∈ B, SixJoined.charge A z) ≤ (∑ z ∈ D, SixJoined.charge A z) + Z.card*i := by
    omega
  have miss : x ∉ Z := fun m => out (rem m)
  exact ⟨total,LowPairs.mass_bound h.tf Z,cap,reserve h size low,
    (∑ z ∈ B, SixJoined.charge A z),sum_le_sum_of_subset (f := SixJoined.charge A) sub,pay,
    side_moment h miss (B := B) (fun _ m => (mem_neighbors.mp m).2)⟩

end Erdos151.MarkSums.EightDoubles
