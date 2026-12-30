import MathProofs.Erdos151.RamseyTightFloors
import MathProofs.Erdos151.RamseyCompleteRows
import MathProofs.Erdos151.RamseyLinks
import MathProofs.Erdos151.RamseySixteen
import MathProofs.Erdos151.RamseyGrowBudget
import MathProofs.Erdos151.RamseyBlock19E37
import MathProofs.Erdos151.RamseyBlock21E51

/-! Reversing the loss count in the linked-six case of §§731–734.
The argument works for any four marked vertices. It keeps individual
shortfalls in the degree-dependent deletion bounds, so no catalogue
of placed restorations is needed for the counting inequality. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Endpoint98

variable {V : Type} {G : SimpleGraph V} {S M U : Finset V} {p : ℕ}

def loss (G : SimpleGraph V) (S : Finset V) (x : V) := 7 - (neighborsIn G S x).card

def doubles (G : SimpleGraph V) (S M : Finset V) :=
  (S \ M).filter fun x => (neighborsIn G M x).card = 2

def blanks (G : SimpleGraph V) (S M : Finset V) :=
  (S \ M).filter fun x => (neighborsIn G M x).card = 0

/-- Required edges after deleting a vertex of degree d and its neighbors.
Here t counts its marked neighbors. Zero means no additional test. -/
def target (d t : ℕ) : ℕ :=
  if d = 5 then (if t = 2 then 53 else 0)
  else if d = 6 then 46
  else if d = 7 then (if t = 2 then 0 else if t = 0 then 39 else 40)
  else 0

def shortfall (G : SimpleGraph V) (S M : Finset V) (x : V) :=
  target (neighborsIn G S x).card (neighborsIn G M x).card - mass G (dual G S x) / 2

private theorem loss_sum (h : Thin G S 7) (sub : U ⊆ S) :
    (∑ x ∈ U, loss G S x) + links G U S = 7*U.card := by
  have atVertex (x) (i : x ∈ U) : loss G S x + (neighborsIn G S x).card = 7 :=
    Nat.sub_add_cancel (h.deg (sub i))
  have t := sum_congr rfl atVertex
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm U.card] at t
  exact t

private theorem reverse (G : SimpleGraph V) (S U : Finset V) :
    (∑ x ∈ U, ∑ y ∈ neighborsIn G S x, loss G S y) =
    ∑ y ∈ S, (neighborsIn G U y).card * loss G S y := by
  simp only [neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x, G.Adj x y ↔ G.Adj y x from fun x => G.adj_comm x y]
  rw [← sum_filter,sum_const,smul_eq_mul]

/-- A vertex outside U can pay at most six times its own loss. -/
private theorem budget (G : SimpleGraph V) (sub : U ⊆ S) :
    (∑ x ∈ U, ∑ y ∈ neighborsIn G S x, loss G S y) + 6*(∑ x ∈ U, loss G S x) ≤
      (∑ y ∈ U, (neighborsIn G U y).card * loss G S y) + 6*(∑ x ∈ S, loss G S x) := by
  let f := fun y => (neighborsIn G U y).card * loss G S y
  have bound (x) (_ : x ∈ S \ U) : f x ≤ 6 * loss G S x := by
    by_cases small : (neighborsIn G S x).card ≤ 6
    · exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset_filter _ sub)).trans small)
    have zero : loss G S x = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [f,zero]
  have cost := sum_le_sum bound
  rw [← mul_sum] at cost
  rw [reverse]
  have := sum_sdiff (f := f) sub
  have := sum_sdiff (f := loss G S) sub
  unfold f at *
  omega

set_option maxHeartbeats 2000000 in
private theorem line {d t u e a : ℕ} (hi : d ≤ 7) (split : u + t = d)
    (total : a + 84 + p = e + 7*d) (four : d = 4 → 59 ≤ e)
    (five : d = 5 → 51 ≤ e) (seven : d = 7 → 37 ≤ e) :
    u*(7-d) + 4*(if t = 2 then 7-d else 0) + 5 ≤
      a + p + 6*(7-d) + 3*(if t = 2 then 1 else 0) + (if t = 0 then 1 else 0) +
      (target d t - e) := by
  unfold target
  interval_cases d <;> norm_num <;> split_ifs <;> omega

variable [Fintype V]

/-- Only the elementary supporting line for order 22 is needed here.
The complete classification of the equality case at 60 is unnecessary. -/
private theorem at22 (h : Thin G S 6) (n : S.card = 22) : 118 ≤ mass G S := by
  let f := fun q => if q = 16 then 32 else edgeFloor 5 q
  have low (x) (i : x ∈ S) : 2 * f (dual G S x).card ≤ mass G (dual G S x) := by
    unfold f
    split
    next eq => exact (h.away i).sixteen eq
    exact (edge_bounds 5 (by decide) (h.away i)).2
  exact h.raise_floor (e := 59) n f low 8 74 (by decide) (by decide) (by decide +kernel)

private theorem local_bound (h : Thin G S 7) (n : S.card = 27)
    (m : mass G S = 168 + 2*p) (sub : M ⊆ S) (x : V) (i : x ∈ S \ M) :
    (neighborsIn G (S \ M) x).card * loss G S x +
      4*(if (neighborsIn G M x).card = 2 then loss G S x else 0) + 5 ≤
    (∑ y ∈ neighborsIn G S x, loss G S y) + p + 6*loss G S x +
      3*(if (neighborsIn G M x).card = 2 then 1 else 0) +
      (if (neighborsIn G M x).card = 0 then 1 else 0) + shortfall G S M x := by
  have j := (mem_sdiff.mp i).1
  have split := links_split (G := G) (U := {x}) (show Disjoint (S \ M) M from sdiff_disjoint)
  simp only [sdiff_union_of_subset sub,links,sum_singleton] at split
  have hi := loss_sum h (show neighborsIn G S x ⊆ S from filter_subset _ _)
  change (∑ y ∈ neighborsIn G S x, loss G S y) + rowsum G S x = _ at hi
  have := h.mass_split j
  have := dual_size (G := G) j
  have low := FloorCascade.atSix tight_six_floors (h.away j)
  apply line (h.deg j) split.symm (by omega)
  · intro four
    have cost := at22 (h.away j) (by omega)
    omega
  · intro five
    rw [show (dual G S x).card = 21 by omega] at low
    change 102 ≤ _ at low
    omega
  intro seven
  rw [show (dual G S x).card = 19 by omega] at low
  change 74 ≤ _ at low
  omega

/-- A restoration with five doubles of small total degree has to miss
the deletion targets by at least eight edges in total at size 84, and
by at least one at size 85. The marks need not be independent. -/
theorem deficit (h : Thin G S 7) (n : S.card = 27) (m : mass G S = 168 + 2*p)
    (sub : M ⊆ S) (four : M.card = 4) (five : (doubles G S M).card = 5)
    (two : (blanks G S M).card ≤ 2) (small : links G (doubles G S M) S + p ≤ 26) :
    8 ≤ 7*p + ∑ x ∈ S \ M, shortfall G S M x := by
  have a := sum_le_sum (local_bound h n m sub)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← sum_filter] at a
  have size : (S \ M).card = 23 := by rw [card_sdiff_of_subset sub,n,four]
  rw [size] at a
  have cost := budget G (show S \ M ⊆ S from sdiff_subset)
  have dbl := loss_sum h (show doubles G S M ⊆ S from (filter_subset _ _).trans sdiff_subset)
  rw [five] at dbl
  have all := loss_sum h (Subset.refl _)
  rw [links_self,n,m] at all
  unfold doubles blanks at *
  omega

theorem exclude (h : Thin G S 7) (n : S.card = 27) (m : mass G S = 168 + 2*p)
    (window : p ≤ 1) (sub : M ⊆ S) (four : M.card = 4) (five : (doubles G S M).card = 5)
    (two : (blanks G S M).card ≤ 2) (small : links G (doubles G S M) S + p ≤ 26)
    (tests : ∀ x ∈ S \ M, 2 * target (neighborsIn G S x).card (neighborsIn G M x).card ≤
      mass G (dual G S x)) : False := by
  have t := deficit h n m sub four five two small
  have z : (∑ x ∈ S \ M, shortfall G S M x) = 0 := by
    apply sum_eq_zero
    intro x i
    have := tests x i
    unfold shortfall
    omega
  omega

/-- The order and edge count of the remaining graph, with t marks
adjacent to the deleted vertex. At 19/39 a blank cannot contribute. -/
def branch (q e t : ℕ) : Prop :=
  (q = 21 ∧ e = 52 ∧ t = 2) ∨
  (q = 20 ∧ e = 45) ∨
  (q = 19 ∧ 38 ≤ e ∧ e ≤ 39 ∧ t ≠ 2 ∧ (e = 39 → t ≠ 0))

private theorem classify {q e t d : ℕ} (order : q + d = 26)
    (at21 : q = 21 → 52 ≤ e)
    (at20 : q = 20 → 45 ≤ e) (at19 : q = 19 → 38 ≤ e)
    (pos : 0 < target d t - e) :
    target d t - e ≤ 1 + (if q = 19 ∧ e = 38 ∧ t ≠ 0 then 1 else 0) ∧ branch q e t := by
  unfold target at *
  unfold branch
  split_ifs at pos ⊢ <;> omega

def required (G : SimpleGraph V) (S M : Finset V) (x : V) :=
  branch (dual G S x).card (mass G (dual G S x) / 2) (neighborsIn G M x).card

abbrev extra (G : SimpleGraph V) (S M : Finset V) (x : V) : Prop :=
  (dual G S x).card = 19 ∧ mass G (dual G S x) / 2 = 38 ∧ (neighborsIn G M x).card ≠ 0

open ActiveCuts.RowMasks.CutSearch PackedCuts

/-- All eleven original 19/37 exclusions at degree seven used enlarged
rows, hence apply at every edge budget, including the 84 and 85 cases. -/
private theorem unlimited19 (b : ℕ) : Blocked family19_37 6 7 b :=
  Blocked.cons (grow_budget83 empty27_19_37_0) (
  Blocked.cons (grow_budget83 empty27_19_37_1) (
  Blocked.cons (grow_budget83 empty27_19_37_2) (
  Blocked.cons (grow_budget83 empty27_19_37_3) (
  Blocked.cons (grow_budget83 empty27_19_37_4) (
  Blocked.cons (grow_budget83 empty27_19_37_5) (
  Blocked.cons (grow_budget83 empty27_19_37_6) (
  Blocked.cons (grow_budget83 empty27_19_37_7) (
  Blocked.cons (grow_budget83 empty27_19_37_8) (
  Blocked.cons (grow_budget83 empty27_19_37_9) (
  Blocked.cons (grow_budget83 empty27_19_37_10) (
  Blocked.nil)))))))))))

theorem at19 (h : Thin G S 7) (n : S.card = 27) {x : V} (i : x ∈ S)
    (q : (dual G S x).card = 19) : 76 ≤ mass G (dual G S x) := by
  have := dual_size (G := G) i
  have low := FloorCascade.atSix tight_six_floors (h.away i)
  rw [q] at low
  change 74 ≤ _ at low
  obtain ⟨e,m⟩ := mass_even G (dual G S x)
  by_contra! lt
  exact (unlimited19 (mass G S)).exclude covered19_37 h i (by omega) q (by omega) (by omega)

private theorem unlimited21 (b : ℕ) : Blocked family21_51 6 5 b :=
  Blocked.cons (grow_budget83 empty27_21_51_0) (
  Blocked.cons (grow_budget83 empty27_21_51_1) (
  Blocked.cons (grow_budget83 empty27_21_51_2) (
  Blocked.cons (grow_budget83 empty27_21_51_3) (
  Blocked.nil))))

theorem at21 (h : Thin G S 7) (n : S.card = 27) {x : V} (i : x ∈ S)
    (q : (dual G S x).card = 21) : 104 ≤ mass G (dual G S x) := by
  have := dual_size (G := G) i
  have low := FloorCascade.atSix tight_six_floors (h.away i)
  rw [q] at low
  change 102 ≤ _ at low
  obtain ⟨e,m⟩ := mass_even G (dual G S x)
  by_contra! lt
  exact (unlimited21 (mass G S)).exclude covered21_51 h i (by omega) q (by omega) (by omega)

theorem locate (h : Thin G S 7) (n : S.card = 27) {x : V} (i : x ∈ S)
    (pos : 0 < shortfall G S M x) :
    shortfall G S M x ≤ 1 + (if extra G S M x then 1 else 0) ∧ required G S M x := by
  have := dual_size (G := G) i
  unfold extra
  refine classify (q := (dual G S x).card) (by omega) ?_ ?_ ?_ pos
  · intro eq
    have := at21 h n i eq
    omega
  · intro eq
    have cost := ActiveCuts.NoSix.lower (V := V) ActiveCuts.RowMasks.no_six h i
      (by omega) (by omega) (by omega)
    omega
  intro eq
  have := at19 h n i eq
  omega

/-- Count each required root once. Only roots at 19/38 with at least
one marked neighbor can earn a second unit. -/
theorem weighted (h : Thin G S 7) (n : S.card = 27) (m : mass G S = 168 + 2*p)
    (sub : M ⊆ S) (four : M.card = 4) (five : (doubles G S M).card = 5)
    (two : (blanks G S M).card ≤ 2) (small : links G (doubles G S M) S + p ≤ 26) :
    let R := (S \ M).filter (required G S M)
    8 ≤ 7*p + (R.card + (R.filter (extra G S M)).card) := by
  have le (x : V) (i : x ∈ S \ M) :
      shortfall G S M x ≤ if required G S M x then 1 + (if extra G S M x then 1 else 0)
        else 0 := by
    by_cases pos : 0 < shortfall G S M x
    · obtain ⟨cap,hit⟩ := locate h n (mem_sdiff.mp i).1 pos
      rw [ite_eq_left hit]
      exact cap
    omega
  have t := sum_le_sum le
  rw [← sum_filter,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at t
  exact (deficit h n m sub four five two small).trans (Nat.add_le_add_left t _)

/-- At 84 edges there are at least four roots in the three indicated
ranges. At 85 edges there is at least one such root. -/
theorem many (h : Thin G S 7) (n : S.card = 27) (m : mass G S = 168 + 2*p)
    (sub : M ⊆ S) (four : M.card = 4) (five : (doubles G S M).card = 5)
    (two : (blanks G S M).card ≤ 2) (small : links G (doubles G S M) S + p ≤ 26) :
    8 ≤ 7*p + 2*((S \ M).filter (required G S M)).card := by
  have := weighted h n m sub four five two small
  have := card_le_card (filter_subset (extra G S M) ((S \ M).filter (required G S M)))
  omega

end Erdos151.Endpoint98
