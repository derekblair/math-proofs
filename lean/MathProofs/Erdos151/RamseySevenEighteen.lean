import MathProofs.Erdos151.RamseySevenForced

/-! The two nonadjacent blanks cannot both miss any of the five
groups. They can supply at most three repeats between them. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

def repeatAt (A : SimpleGraph Point) (L : Point → Label) (x : Point) (i : Fin 6) :=
  if 2 ≤ (neighborsIn A (group L i) x).card then 1 else 0

def repeats (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) (x : Point) :=
  ∑ i ∈ univ.erase a, repeatAt A L x i

def contacts (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) (x : Point) :=
  ∑ i ∈ univ.erase a, (neighborsIn A (group L i) x).card

theorem Layout.local_cost (u : Layout A L a) (m : x ∈ blank L) :
    repeats A L a x ≤ 2 ∧ (repeats A L a x = 0 ∨ contacts A L a x ≤ 4) := by
  have line (i) (_ : i ∈ univ.erase a) :
      2 * repeatAt A L x i ≤ (neighborsIn A (group L i) x).card := by
    unfold repeatAt
    split <;> omega
  have lower := sum_le_sum line
  rw [← mul_sum] at lower
  change 2 * repeats A L a x ≤ contacts A L a x at lower
  by_cases small : contacts A L a x ≤ 4
  · exact ⟨by omega,.inr small⟩
  have all (i) (j : i ∈ univ.erase a) : (neighborsIn A (group L i) x).card = 1 := by
    by_cases leaf : x ∈ leaves A L
    · exact (u.leaf leaf).2 i j
    have eq := private_sum A L x
    rw [← add_sum_erase _ _ (mem_univ a)] at eq
    have ne : (neighborsIn A (blank L) x).card ≠ 1 := fun e => leaf (mem_leaf.mpr ⟨m,e⟩)
    have := u.degrees m
    have := u.room x
    have := u.full_hits m
    unfold contacts at small
    exact (u.six_hits m (by omega) (by omega)).2 i
  have zero : repeats A L a x = 0 := by
    apply sum_eq_zero
    intro i j
    simp [repeatAt,all i j]
  exact ⟨by omega,.inl zero⟩

theorem Layout.pair_limit (u : Layout A L a) (m : x ∈ blank L) (n : y ∈ blank L)
    (ne : x ≠ y) (no : ¬ A.Adj x y) : repeats A L a x + repeats A L a y ≤ 3 := by
  have line (i) (j : i ∈ univ.erase a) :
      1 + repeatAt A L x i + repeatAt A L y i ≤
        (neighborsIn A (group L i) x).card + (neighborsIn A (group L i) y).card := by
    have pos : 1 ≤ (neighborsIn A (group L i) x).card +
        (neighborsIn A (group L i) y).card := by
      by_contra! bad
      exact no (adjacent_misses u.rows (u.rest i j) m n ne.symm (by omega) (by omega))
    unfold repeatAt
    split_ifs <;> omega
  have low := sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,rest_size] at low
  change 5 * 1 + repeats A L a x + repeats A L a y ≤ contacts A L a x + contacts A L a y at low
  have := u.local_cost m
  have := u.local_cost n
  omega

theorem Layout.impossible (u : Layout A L a) : False := by
  obtain ⟨v,m,w,n,ne,no,hit⟩ := u.pair
  have line (i) (j : i ∈ univ.erase a) :
      7 ≤ links A (blank L) (group L i) + repeatAt A L v i + repeatAt A L w i := by
    have := u.six_cost (by have := u.sparse.1; omega) i j
    by_cases six : links A (blank L) (group L i) = 6
    · have := hit i j six
      unfold repeatAt
      split_ifs <;> omega
    omega
  have low := sum_le_sum line
  rw [sum_const,smul_eq_mul,rest_size,sum_add_distrib,sum_add_distrib] at low
  have cap := u.pair_limit m n ne no
  unfold repeats at cap
  have := u.limit
  omega

theorem seven_eighteen (h : Rows A L) (c : CoversBlanks A L)
    (seven : (blank L).card = 7) : (once L).card ≤ 18 := by
  by_contra! many
  have := h.seven_private c seven
  obtain ⟨_,u⟩ := layout h c seven (by omega)
  exact u.impossible

end Erdos151.MarkSums.SevenBlanks
