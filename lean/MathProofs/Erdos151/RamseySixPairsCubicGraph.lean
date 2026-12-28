import MathProofs.Erdos151.RamseySixPairsLabels
import MathProofs.Erdos151.RamseyEight128Pairs

/-! At nine edges each of the six doubles has at least three
neighbors within the six. A triple of these vertices spanning
at most one edge must see every vertex of its complement. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open DoubleSides

variable {A : SimpleGraph Point} {D S : Finset Point} {x y : Point}

theorem cubic_full (tf : TriangleFreeOn A univ) (sub : S ⊆ D) (three : S.card = 3)
    (size : D.card = 6) (m : mass A D = 18) (few : mass A S ≤ 2) :
    ∀ u ∈ S, ∀ z ∈ D \ S, A.Adj u z := by
  let Z := D \ S
  have num : Z.card = 3 := by unfold Z; rw [card_sdiff_of_subset sub,size,three]
  have low (u) (i : u ∈ S) : 3 ≤ (neighborsIn A D u).card := by
    have := six_delete tf size (sub i)
    omega
  have degree (u) (i : u ∈ S) :
      3 ≤ (neighborsIn A Z u).card + (neighborsIn A S u).card := by
    have split := links_split (G := A) (U := {u}) (show Disjoint Z S from sdiff_disjoint)
    rw [show Z ∪ S = D from sdiff_union_of_subset sub] at split
    simp only [links,sum_singleton] at split
    exact (low u i).trans split.le
  have ind : Independent A S := by
    intro u v i j e
    have pair : ({u,v} : Finset Point) ⊆ S := insert_subset i (singleton_subset_iff.mpr j)
    have inside := sum_le_sum_of_subset (f := fun y => (neighborsIn A S y).card) pair
    rw [sum_pair e.ne] at inside
    have := Eight128.adjacent tf e Z
    have := degree u i
    have := degree v j
    unfold mass at few
    omega
  intro u i z j
  have inc : neighborsIn A D u ⊆ Z := fun _ t =>
    mem_sdiff.mpr ⟨(mem_neighbors.mp t).1,fun k => ind i k (mem_neighbors.mp t).2⟩
  have full := eq_of_subset_of_card_le inc (num.le.trans (low u i))
  exact (mem_neighbors.mp (full.symm.subset j)).2

theorem cubic_sides (h : Thin A univ 8) (size : D.card = 6) (m : mass A D = 18)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (out' : y ∉ D) (dx : (neighborsIn A univ x).card ≤ 5)
    (e : A.Adj x y) (big : 2 ≤ (neighborsIn A D x).card)
    (num : (neighborsIn A D x).card + (neighborsIn A D y).card = 3) :
    (neighborsIn A D y).card = 1 ∧
      mass A (neighborsIn A D x ∪ neighborsIn A D y) ≤ 2 := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  have atLeast (z) (i : z ∈ B) : 3 ≤ (neighborsIn A D z).card := by
    have := six_delete h.tf size (mem_neighbors.mp i).1
    omega
  have lower := sum_le_sum atLeast
  rw [sum_const,smul_eq_mul] at lower
  change B.card * 3 ≤ links A B D at lower
  have cap := side_sum (i := 0) h low out dx
  rw [size] at cap
  change links A B D ≤ (6-B.card)*(2+0) at cap
  change B.card + C.card = 3 at num
  change 2 ≤ B.card at big
  have one : C.card = 1 := by omega
  have dis : Disjoint B C := Eight128.apart h.tf e D
  have inside := links_join (G := A) dis
  have zeroB : mass A B = 0 := links_independent (side_ind h.tf D x)
  have zeroC : mass A C = 0 := links_independent (side_ind h.tf D y)
  rw [zeroB,zeroC,links_flip A B C] at inside
  have cross := cross_bound (i := 0) h low out out' dx e
  change links A C B ≤ C.card * (1+0) at cross
  refine ⟨one,?_⟩
  change mass A (B ∪ C) ≤ 2
  omega

end Erdos151.MarkSums.SixPairs
