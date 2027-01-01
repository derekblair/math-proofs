import MathProofs.Erdos151.RamseyLoss105
import MathProofs.Erdos151.RamseySpare105

/-! The graph side of the comparison at 131 edges with forty incidences.
Every spare on a double uses a separate six outside the triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Upper105
open Frozen Parity104 Parity103 Hot104 Loss105 Spare105

variable {A : SimpleGraph V} {L : V → Label}

def triples (L : V → Label) := univ.filter fun x => (L x).card = 3

def reserved (A : SimpleGraph V) (L : V → Label) := twice L ∩ sixes A

theorem reserved_card (h : Bound A) (cap : ∀ x, deg A x + max 1 (L x).card ≤ 9) :
    (reserved A L).card = ∑ x ∈ twice L, spare A L x := by
  unfold reserved
  rw [← filter_mem_eq_inter,card_filter]
  apply sum_congr rfl
  intro x i
  have d := (mem_filter.mp i).2
  have := h.minDeg x
  have := cap x
  simp only [mem_six,spare,d]
  split <;> omega

theorem labels (h : Bound A) (cap : ∀ x, deg A x + max 1 (L x).card ≤ 9)
    (s : (∑ x, (L x).card) = 40) :
    (triples L).card + 28 = 2*(blank L).card + (once L).card := by
  have eq (x : V) (_ : x ∈ univ) :
      (L x).card + 2*(if (L x).card = 0 then 1 else 0) +
        (if (L x).card = 1 then 1 else 0) = 2 + (if (L x).card = 3 then 1 else 0) := by
    have := h.minDeg x
    have := cap x
    split_ifs <;> omega
  have t := sum_congr (s₁ := univ) rfl eq
  simp only [sum_add_distrib,← mul_sum,s,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  have one : once L = univ.filter fun x => (L x).card = 1 := by
    ext x
    simp [mem_once]
  rw [one]
  change 40 + 2*(blank L).card + (univ.filter fun x => (L x).card = 1).card =
    34*2 + (triples L).card at t
  omega

theorem upper (h : Bound A) (cap : ∀ x, deg A x + max 1 (L x).card ≤ 9) :
    let C := triples L
    let T := below A
    total A L ≤ mass A T + 2*links A C T + mass A C := by
  let C := triples L
  let T := below A
  have w (x : V) : weight L x ≤ (if x ∈ T then 1 else 0) + (if x ∈ C then 1 else 0) := by
    have := cap x
    have := h.minDeg x
    simp only [weight,T,mem_below,C,triples,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have line (x : V) : (∑ y ∈ neighborsIn A univ x, weight L y) ≤
      (neighborsIn A T x).card + (neighborsIn A C x).card := by
    have t := sum_le_sum (s := neighborsIn A univ x) fun y _ => w y
    rw [sum_add_distrib,← card_filter,← card_filter] at t
    have eq (S : Finset V) : (neighborsIn A univ x).filter (· ∈ S) = neighborsIn A S x := by
      ext y
      simp [mem_neighbors,and_comm]
    rwa [eq,eq] at t
  have sum := sum_le_sum (s := univ) fun x _ => Nat.mul_le_mul (w x) (line x)
  simp only [add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,univ_inter] at sum
  change _ ≤ mass A T + links A T C + (links A C T + mass A C) at sum
  rw [links_flip A T C] at sum
  unfold total
  simp only [← mul_sum]
  unfold C T at sum
  omega

theorem estimates (h : Bound A) (cap : ∀ x, deg A x + max 1 (L x).card ≤ 9) :
    let c := (triples L).card
    let r := ∑ x ∈ twice L, spare A L x
    let m := mass A (below A)
    let k := links A (sixes A) (below A)
    c + r ≤ (sixes A).card ∧
    (c = 0 → total A L ≤ m) ∧
    (c = 1 → total A L + 2*r ≤ m + 2*k) ∧
    (c = 2 → total A L ≤ m + 2*k + 2) := by
  have dis : Disjoint (triples L) (reserved A L) := by
    apply disjoint_left.mpr
    intro x i j
    have := (mem_filter.mp i).2
    have := (mem_filter.mp (mem_inter.mp j).1).2
    omega
  have sub : triples L ∪ reserved A L ⊆ sixes A := by
    apply union_subset _ inter_subset_right
    intro x i
    have := (mem_filter.mp i).2
    have := cap x
    have := h.minDeg x
    exact mem_six.mpr (by omega)
  have size := card_le_card sub
  rw [card_union_of_disjoint dis,reserved_card h cap] at size
  have k := links_mono (G := A) (U := below A) sub
  rw [links_add dis] at k
  have r := h.charge (reserved A L)
  rw [reserved_card h cap] at r
  have small := small_mass h.thin (triples L) (by have := h.few; omega)
  have budget := upper h cap
  dsimp only at budget ⊢
  refine ⟨size,?_,by omega,by omega⟩
  intro none
  have zero : links A (triples L) (below A) = 0 := by
    rw [card_eq_zero.mp none,links,sum_empty]
  omega

end Erdos151.Upper105
