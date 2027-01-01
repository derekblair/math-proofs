import MathProofs.Erdos151.RamseyWindows109
import MathProofs.Erdos151.RamseyDensity

/-! A single blank with four full private groups at 27/85. Count its
contribution to the reversed load separately. The degree-four case
forces all private vertices to have degree six and all loads to be
tight, contrary to the contacts at a private neighbor of the blank. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Blank110
open Windows109

variable {V : Type*} {A : SimpleGraph V} {S M : Finset V} {z : V}

def debit (d r : ℕ) :=
  2*((d-r)*(7-d) + (if d = 5 then 1 else 0)) + (if r = 0 then 3 else 0)

def credit (d r : ℕ) := 9*(7-d) + (if r = 1 then 1 else 0)

theorem rate : ∀ d ≤ 7, ∀ r ≤ d, (r = 0 → d = 4) →
    debit d r ≤ credit d r ∧ (r = 1 → debit d r = credit d r → d = 6) := by
  intro d hd r hr
  interval_cases d <;> interval_cases r <;> decide

structure Data (A : SimpleGraph V) (S M : Finset V) (z : V) : Prop where
  thin : Thin A S 7
  size : S.card = 27
  edges : mass A S = 170
  sub : M ⊆ S
  four : M.card = 4
  full : ∀ x ∈ M, (neighborsIn A S x).card = 7
  blank : group A S M 0 = {z}
  privateSize : (group A S M 1).card = 16
  floor : Cuts A S (S \ M) starts
  excluded : Cuts A S (S \ M) (fun d c => ¬ eight d c)
  small : ∀ x ∈ S \ M, 4 ≤ (neighborsIn A S x).card ∧
    ((neighborsIn A S x).card = 4 → 122 ≤ mass A (dual A S x))

theorem Data.member (h : Data A S M z) : z ∈ S \ M :=
  (mem_filter.mp (show z ∈ group A S M 0 by rw [h.blank]; exact mem_singleton_self _)).1

variable [Fintype V]

set_option maxHeartbeats 1500000 in
/-- Use only the pointwise bounds from the eight selected windows. -/
theorem Data.tight (h : Data A S M z) (d4 : (neighborsIn A S z).card = 4)
    (y : V) (iy : y ∈ group A S M 1) :
    (neighborsIn A S y).card = 6 ∧ load A S y = 4 := by
  let d (x : V) := (neighborsIn A S x).card
  let r (x : V) := (neighborsIn A M x).card
  let paid (x : V) := 2*(load A S x + (if d x = 5 then 1 else 0)) +
    (if r x = 0 then 3 else 0)
  let due (x : V) := 2*4 + (if r x = 0 then 3 else 0)
  have low (x) (i : x ∈ S \ M) : due x ≤ paid x := by
    have a := Windows109.need h.thin h.edges h.floor h.excluded h.small x i
    change 4 ≤ load A S x + (if d x = 5 then 1 else 0) at a
    unfold due paid
    omega
  have point (x) (i : x ∈ S \ M) : debit (d x) (r x) ≤ credit (d x) (r x) ∧
      (r x = 1 → debit (d x) (r x) = credit (d x) (r x) → d x = 6) := by
    have inc : neighborsIn A M x ⊆ neighborsIn A S x := filter_subset_filter _ h.sub
    apply rate _ (h.thin.deg (mem_sdiff.mp i).1) _ (card_le_card inc)
    intro no
    have j : x ∈ group A S M 0 := mem_filter.mpr ⟨i,no⟩
    rw [h.blank,mem_singleton] at j
    exact j.symm ▸ d4
  have sumEq : ∑ x ∈ S \ M, paid x = ∑ x ∈ S \ M, debit (d x) (r x) := by
    have card (x : V) : (neighborsIn A (S \ M) x).card = d x - r x := by
      have inc : neighborsIn A M x ⊆ neighborsIn A S x := filter_subset_filter _ h.sub
      have eq : neighborsIn A (S \ M) x = neighborsIn A S x \ neighborsIn A M x := by
        ext w
        simp only [mem_neighbors,mem_sdiff]
        tauto
      exact (congrArg Finset.card eq).trans (card_sdiff_of_subset inc)
    unfold paid debit
    simp only [sum_add_distrib,← mul_sum,Windows109.reverse h.sub h.full,card,loss,d]
  have count := card_sdiff_add_card_eq_card h.sub
  rw [h.four,h.size] at count
  have bottom : ∑ x ∈ S \ M, due x = 187 := by
    have n : (group A S M 0).card = 1 := by rw [h.blank,card_singleton]
    unfold due r
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul]
    unfold group at n
    omega
  have top : (∑ x ∈ S \ M, credit (d x) (r x)) ≤ 187 := by
    have all := sum_congr (s₁ := S) rfl fun x i => Nat.sub_add_cancel (h.thin.deg i)
    rw [sum_add_distrib,sum_const,smul_eq_mul,h.size] at all
    have bank := sum_le_sum_of_subset (f := loss A S) (show S \ M ⊆ S from sdiff_subset)
    have p := h.privateSize
    have m := h.edges
    unfold group at p
    unfold mass at m
    unfold loss at bank
    unfold credit d r
    rw [sum_add_distrib,← mul_sum,← card_filter]
    omega
  have lo := sum_le_sum low
  have high (x) (i : x ∈ S \ M) := (point x i).1
  have hi := sum_le_sum high
  obtain ⟨i,one⟩ := mem_filter.mp iy
  have deg : d y = 6 := by
    apply (point y i).2 one
    by_contra ne
    have := sum_lt_sum high ⟨y,i,lt_of_le_of_ne (high y i) ne⟩
    omega
  refine ⟨deg,?_⟩
  have eq : due y = paid y := by
    by_contra ne
    have := sum_lt_sum low ⟨y,i,lt_of_le_of_ne (low y i) ne⟩
    omega
  unfold due paid at eq
  rw [deg,ite_eq_right (by decide : (6 : ℕ) ≠ 5)] at eq
  omega

/-- In the application each private has a neighbor in each of the
other three groups. Two such neighbors at one contact suffice. -/
theorem Data.five (h : Data A S M z)
    (hit : ∃ y ∈ group A S M 1, A.Adj y z ∧ 2 ≤ (neighborsIn A (group A S M 1) y).card) :
    5 ≤ (neighborsIn A S z).card := by
  by_contra! small
  have d4 : (neighborsIn A S z).card = 4 := by have := (h.small z h.member).1; omega
  obtain ⟨y,i,e,two⟩ := hit
  let P := neighborsIn A (group A S M 1) y
  have each (x) (j : x ∈ P) : loss A S x = 1 := by
    rw [loss,(h.tight d4 x (mem_neighbors.mp j).1).1]
  have sum := sum_congr (s₁ := P) rfl each
  rw [sum_const,smul_eq_mul,mul_one] at sum
  have no : z ∉ P := by
    intro j
    have b : z ∈ group A S M 0 := by rw [h.blank]; exact mem_singleton_self _
    have := (mem_filter.mp b).2
    have := (mem_filter.mp (mem_neighbors.mp j).1).2
    omega
  have inc : insert z P ⊆ neighborsIn A S y := by
    refine insert_subset (mem_neighbors.mpr ⟨(mem_sdiff.mp h.member).1,e⟩) ?_
    exact filter_subset_filter _ ((filter_subset _ _).trans sdiff_subset)
  have price := sum_le_sum_of_subset (f := loss A S) inc
  rw [sum_insert no,sum,show loss A S z = 3 by rw [loss,d4]] at price
  have cost := (h.tight d4 y i).2
  unfold load at cost
  change 2 ≤ P.card at two
  omega

/-- Removing the blank alone leaves a pocket cut. The remaining
finite exclusion concerns one independent row on at most 80 edges. -/
theorem Data.erase (h : Data A S M z)
    (hit : ∃ y ∈ group A S M 1, A.Adj y z ∧ 2 ≤ (neighborsIn A (group A S M 1) y).card) :
    mass A (S.erase z) ≤ 160 := by
  have := mass_erase A (mem_sdiff.mp h.member).1
  have := h.five hit
  have := h.edges
  omega

end Erdos151.Blank110
