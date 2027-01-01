import MathProofs.Erdos151.RamseyPrice95Private
import MathProofs.Erdos151.RamseyMarkSlots

/-! At nineteen private vertices there is just one triple.
Its five possible contacts, and the sole unit of unused loss,
must attain equality in the same sum. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Price95
open Frozen WalkDeficit Loss129 TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

structure One (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  edges : mass A univ = 260
  low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y
  five : (blank L).card = 5
  count : (once L).card = 19
  forty : (∑ x, (L x).card) = 40
  need : 18 + 2*blankLoad A L + 2*gains A L ≤ weighted A (fun y => extra (L y).card)

theorem One.weight (f : One A L) : (∑ x, extra (L x).card) = 11 := by
  rw [extra_weight,f.forty,f.five]

theorem One.sizes (f : One A L) : (triples L).card = 1 ∧ (quads L).card = 0 := by
  have := SixBlanks.count_large f.rows
  rw [f.five,f.forty,f.count] at this
  omega

private theorem One.five_slots (f : One A L) (x : Point) (tri : (L x).card = 3) :
    (neighborsIn A (positives L) x).card ≤ 5 := by
  have sub (y) (i : y ∈ neighborsIn A (positives L) x) : L y ⊆ other (L x) :=
    fun _ j => mem_other.mpr fun k => disjoint_left.mp (f.rows.apart _ _ (mem_neighbors.mp i).2) k j
  have two (y) (i : y ∈ neighborsIn A (positives L) x) : 2 ≤ (L y).card := by
    have : 0 < (L y).card - 1 := (mem_filter.mp (mem_neighbors.mp i).1).2
    omega
  have cap := inside_slots f.rows sub two
  rw [other_three tri] at cap
  have split := private_split L (L x)
  rw [f.count] at split
  have bound := private_bound f.rows (L x)
  rw [tri] at bound
  have low := sum_le_sum two
  rw [sum_const,smul_eq_mul] at low
  omega

private def due (i d n : ℕ) :=
  n*extra i + d*(8-d) + (if i = 3 then 1+n else 0) + 4*d

private def paid (i d n : ℕ) :=
  n*(8-d) + 2*gain i d + 3*extra i + 32

private def tightAt (i d n : ℕ) : Prop :=
  (i = 3 → n = 5) ∧ (extra i < 8-d → i = 2 ∧ d = 6 ∧ n = 1)

set_option maxHeartbeats 800000 in
private theorem table : ∀ i ≤ 3, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    ∀ n ≤ 8, 1 ≤ n → (i = 3 → n ≤ 5) →
    due i d n ≤ paid i d n ∧ (due i d n = paid i d n → tightAt i d n) := by
  unfold tightAt
  decide +kernel

theorem One.equality (f : One A L) :
    blankLoad A L = 7 ∧ ∀ x, ((L x).card = 3 → (neighborsIn A (positives L) x).card = 5) ∧
      (extra (L x).card < loss A x →
        (L x).card = 2 ∧ (neighborsIn A univ x).card = 6 ∧ (neighborsIn A (positives L) x).card = 1) := by
  let d := fun x => (neighborsIn A univ x).card
  let n := fun x => (neighborsIn A (positives L) x).card
  have each (x : Point) (_ : x ∈ univ) :
      due (L x).card (d x) (n x) ≤ paid (L x).card (d x) (n x) ∧
      (due (L x).card (d x) (n x) = paid (L x).card (d x) (n x) →
        tightAt (L x).card (d x) (n x)) := by
    have cap := label_limit L x
    rw [f.forty,f.five,f.count] at cap
    have hi := (card_le_card (filter_subset_filter _ (subset_univ (positives L)) :
      neighborsIn A (positives L) x ⊆ neighborsIn A univ x)).trans (f.rows.thin.deg (mem_univ x))
    exact table _ (by omega) _ (f.rows.thin.deg (mem_univ x)) (min_five f.rows.thin x)
      (f.rows.degree x) _ hi (contacts f.rows f.edges f.low f.weight x).1 (f.five_slots x)
  have totals : (∑ x, paid (L x).card (d x) (n x)) + 2*blankLoad A L ≤
      (∑ x, due (L x).card (d x) (n x)) + 14 := by
    obtain ⟨one,zero⟩ := f.sizes
    have cap := weighted_split f.rows
    have tiny := LowPairs.mass_bound f.rows.thin.tf (triples L)
    rw [one] at tiny
    have need := f.need
    have size : (positives L).card = 10 := by rw [positives,LowPairs.extra_support,f.five,f.count]
    have outside := sum_le_sum (s := univ \ positives L) fun x _ => f.low x
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,size] at outside
    have split := sum_sdiff (f := fun x => ∑ y ∈ neighborsIn A univ x, loss A y)
      (subset_univ (positives L))
    rw [TripleWalks.by_middle A univ (positives L), TripleWalks.by_middle A univ univ] at split
    rw [TripleWalks.by_middle] at cap
    have m := f.edges
    unfold mass at m
    unfold links at cap
    unfold gains at need
    have filter_eq : (univ.filter fun x => (L x).card = 3) = triples L := rfl
    simp only [paid,due,d,n,sum_add_distrib,← mul_sum,← sum_filter,filter_eq,
      f.weight,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,one]
    unfold loss at split outside
    omega
  have le (x) (i : x ∈ univ) := (each x i).1
  have price := sum_le_sum le
  have lower := blanks f.rows f.edges f.low
  rw [f.five,f.weight] at lower
  refine ⟨by omega,fun x => (each x (mem_univ x)).2 ?_⟩
  exact (sum_eq_sum_iff_of_le le).mp (by omega) x (mem_univ x)

end Erdos151.MarkSums.Price95
