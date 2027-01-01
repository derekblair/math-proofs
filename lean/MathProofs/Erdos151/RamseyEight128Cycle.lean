import MathProofs.Erdos151.RamseyEight128Pairs

/-! A large independent set among the untouched doubles leaves
just two vertices. Count the neighbors shared by that pair. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Eight128

variable {A : SimpleGraph Point} {B Z : Finset Point} {x : Point} {k : ℕ}

theorem fan (tf : TriangleFreeOn A univ) (many : B.card * k < links A Z B) :
    ∃ I ⊆ Z, I.card = k+1 ∧ Independent A I := by
  obtain ⟨b,_,big⟩ : ∃ b ∈ B, k < (neighborsIn A Z b).card := by
    by_contra! small
    have bound := sum_le_sum small
    rw [sum_const,smul_eq_mul] at bound
    rw [links_flip,links] at many
    omega
  obtain ⟨I,sub,size⟩ := exists_subset_card_eq (show k+1 ≤ (neighborsIn A Z b).card from big)
  exact ⟨I,sub.trans (filter_subset _ _),size,(DoubleSides.side_ind tf Z b).subset sub⟩

theorem cycle (h : Thin A univ 8) (dx : (neighborsIn A univ x).card ≤ 5)
    (side : ∀ y ∈ B, A.Adj x y) (away : Z ⊆ dual A univ x)
    (size : Z.card = k+3) (many : B.card * k < links A Z B)
    (dense : 2 * Z.card ≤ mass A Z) :
    2 * links A Z B + mass A Z + 4 ≤
      2 * (∑ y ∈ Z, SixJoined.charge A y) + 2 * Z.card := by
  obtain ⟨I,sub,num,ind⟩ := fan h.tf many
  have two : (Z \ I).card = 2 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  have split := links_join (G := A) (show Disjoint (Z \ I) I from sdiff_disjoint)
  have zero : mass A I = 0 := links_independent ind
  rw [sdiff_union_of_subset sub,eq,zero,links,sum_pair ne] at split
  have small := LowPairs.mass_bound h.tf (Z \ I)
  rw [two,eq] at small
  have no : ¬ A.Adj a b := by
    intro e
    have := adjacent h.tf e I
    omega
  rw [DoubleSides.nonedge_mass no] at split
  let J := neighborsIn A I a ∩ neighborsIn A I b
  have both : 2 * J.card + 2 * I.card ≥ mass A Z := by
    have u : neighborsIn A I a ∪ neighborsIn A I b ⊆ I :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have := card_le_card u
    have := card_union_add_card_inter (neighborsIn A I a) (neighborsIn A I b)
    unfold J
    omega
  have inc : J ⊆ Z \ (Z \ I) := by
    intro y m
    have j := (mem_neighbors.mp (mem_inter.mp m).1).1
    exact mem_sdiff.mpr ⟨sub j,fun u => (mem_sdiff.mp u).2 j⟩
  have allEdges (y) (m : y ∈ Z \ I) (z) (j : z ∈ J) : A.Adj y z := by
    rw [eq,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact (mem_neighbors.mp (mem_inter.mp j).1).2
    exact (mem_neighbors.mp (mem_inter.mp j).2).2
  have := cycle_cost h dx side away (show Z \ I ⊆ Z from sdiff_subset)
    two inc (by omega) allEdges
  omega

end Erdos151.MarkSums.Eight128
