import MathProofs.Erdos151.RamseyNeutralDouble

/-! Seven doubles around adjacent triples. Repetition pays for a
stronger lower bound. Otherwise the disjoint labels give a sharper
upper bound on edges from the untouched doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.DoubleSides
open Frozen

private theorem joined_budget {a b i j z M E N F : ℕ} (ix : i ≤ 1) (iy : j ≤ 1)
    (slots : a+b ≤ 5) (size : z+(a+b) = 7) (cap : 2*M ≤ 7^2)
    (cross : E ≤ b*(1+i)) (back : E ≤ a*(1+j)) (total : M = N+2*E+2*F)
    (need : 46+4*(i+j) ≤ 4*(a+b+2)+M)
    (last : z = 2 → i+j = 0 → N+2*F ≤ 16)
    (small : 2*N ≤ z^2)
    (sharp : 4*(a+b+2)+M < 50+4*(i+j) → F ≤ z*(2+i+j)) : False := by
  by_cases high : 50+4*(i+j) ≤ 4*(a+b+2)+M
  · have := last (by omega) (by omega)
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    rw [hi] at cross
    rw [hj] at back
    omega
  have := sharp (by omega)
  have casesZ : z = 2 ∨ z = 3 := by omega
  rcases casesZ with rfl|rfl <;> interval_cases i <;> interval_cases j <;> norm_num at * <;> omega

theorem joined {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}
    {i j : ℕ} (h : Rows A L) (size : D.card = 7)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (out' : y ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j)
    (ix : i ≤ 1) (iy : j ≤ 1) (two : ∀ z ∈ D, (L z).card = 2)
    (a : (L x).card = 3) (b : (L y).card = 3) (e : A.Adj x y)
    (slots : (neighborsIn A D x).card + (neighborsIn A D y).card ≤ 5)
    (need : 46+4*(i+j) ≤ 4*((neighborsIn A D x).card+(neighborsIn A D y).card+2)+mass A D)
    (distinct : 4*((neighborsIn A D x).card+(neighborsIn A D y).card+2)+mass A D <
      50+4*(i+j) → Set.InjOn L ↑D) : False := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  let S := B ∪ C
  let Z := D \ S
  have sub : S ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint B C := disjoint_left.mpr fun z u v =>
    h.thin.tf (mem_univ _) (mem_univ _) (mem_univ z) e (mem_neighbors.mp u).2 (mem_neighbors.mp v).2
  have count : S.card = B.card + C.card := card_union_of_disjoint dis
  have all : Z.card + S.card = 7 := (card_sdiff_add_card_eq_card sub).trans size
  have inside := links_join (G := A) dis
  have emptyB : mass A B = 0 := links_independent (side_ind h.thin.tf D x)
  have emptyC : mass A C = 0 := links_independent (side_ind h.thin.tf D y)
  rw [emptyB,emptyC,zero_add,zero_add] at inside
  change mass A S = _ at inside
  have total := links_join (G := A) (show Disjoint Z S from sdiff_disjoint)
  rw [show Z ∪ S = D from sdiff_union_of_subset sub,inside] at total
  have cross := cross_bound h.thin low out out' dx e
  rw [links_flip] at cross
  have back := cross_bound h.thin low out' out dy e.symm
  have cap := LowPairs.mass_bound h.thin.tf D
  rw [size] at cap
  rw [count] at all
  refine joined_budget ix iy slots all cap cross back total need ?_ (LowPairs.mass_bound h.thin.tf Z) ?_
  · intro pair sum
    apply last_two (S := S) h.thin.tf pair (by omega)
    have le := sum_le_sum (s := Z) fun z m =>
      into_sides h.thin low out out' dx dy z (mem_sdiff.mp m).1
    rw [sum_const,smul_eq_mul,pair] at le
    change links A Z S ≤ 2 * (4+i+j) at le
    omega
  intro lt
  have le := sum_le_sum (s := Z) fun z m =>
    neutral_bound h low out out' dx dy two (distinct lt) a b e z (mem_sdiff.mp m).1
  rw [sum_const,smul_eq_mul] at le
  exact le

end Erdos151.MarkSums.DoubleSides
