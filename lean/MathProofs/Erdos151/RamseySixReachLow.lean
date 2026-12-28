import MathProofs.Erdos151.RamseySixReachCount

/-! A degree-five triple leaves at least one double beyond distance
two. If the two triples have a common neighbor, it leaves two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

theorem Data.low_side (p : Data A L D) (a : (L x).card = 3) (out : Outside A D x y)
    (dx : (neighborsIn A univ x).card = 5) (hi : mass A univ ≤ 260) :
    let B := neighborsIn A D x
    let c := (B ∩ neighborsIn A D y).card
    (B.card = 4 → mass A D ≤ 6) ∧
      (B.card = 3 → mass A D ≤ 12 ∧ (0 < c → mass A D ≤ 8)) := by
  intro B c
  let R := D \ B
  let F := (distant A univ x).erase y
  have sub : B ⊆ D := filter_subset _ _
  have inc : F ⊆ R := by
    intro v m
    obtain ⟨ne,i⟩ := mem_erase.mp m
    obtain ⟨_,u,miss⟩ := mem_dual.mp (mem_filter.mp i).1
    refine mem_sdiff.mpr ⟨?_,fun j => miss (mem_neighbors.mp j).2⟩
    by_contra bad
    have := out v bad u ne
    have := distant_degree p.rows.thin i
    omega
  have many : 1 ≤ F.card ∧ (0 < c → 2 ≤ F.card) := by
    have count := (far_count p.rows.thin hi dx).1
    by_cases m : y ∈ distant A univ x
    · have zero : B ∩ neighborsIn A D y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v i
        obtain ⟨j,k⟩ := mem_inter.mp i
        exact distant_apart m v (mem_neighbors.mp j).2 (mem_neighbors.mp k).2
      unfold F c
      rw [zero,card_empty,card_erase_of_mem m]
      omega
    unfold F
    rw [erase_eq_of_notMem m]
    omega
  have zero : links A F B = 0 := by
    apply sum_eq_zero
    intro v i
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u j
    obtain ⟨k,e⟩ := mem_neighbors.mp j
    exact distant_apart (mem_erase.mp i).2 u (mem_neighbors.mp k).2 e
  have few := sum_le_sum (s := R \ F) fun v m =>
    side_common (i := 0) p.rows.thin p.low (p.out a) dx.le v (mem_sdiff.mp (mem_sdiff.mp m).1).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset inc] at few
  change links A (R \ F) B ≤ (R.card - F.card) * (2+0) at few
  have cross := links_add (G := A) (U := B) (show Disjoint (R \ F) F from sdiff_disjoint)
  rw [sdiff_union_of_subset inc,zero] at cross
  have split := links_join (G := A) (show Disjoint R B from sdiff_disjoint)
  have none : mass A B = 0 := links_independent (side_ind p.rows.thin.tf D x)
  rw [show R ∪ B = D from sdiff_union_of_subset sub,none] at split
  have size : R.card + B.card = 6 := (card_sdiff_add_card_eq_card sub).trans p.size
  have cap := LowPairs.mass_bound p.rows.thin.tf R
  constructor
  · intro four
    rw [show R.card = 2 by omega] at cap
    omega
  intro three
  rw [show R.card = 3 by omega] at cap
  constructor
  · omega
  intro pos
  have := many.2 pos
  omega

end Erdos151.MarkSums.SixPairs
