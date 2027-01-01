import MathProofs.Erdos151.RamseySixReach

/-! Translate the degree-five count to contacts with the six doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

def Outside (A : SimpleGraph Point) (D : Finset Point) (x y : Point) : Prop :=
  ∀ v, v ∉ D → v ≠ x → v ≠ y → (neighborsIn A univ v).card = 8

theorem Outside.swap (h : Outside A D x y) : Outside A D y x :=
  fun v i j k => h v i k j

theorem Data.reach (p : Data A L D) (out : Outside A D x y)
    (b : (L y).card = 3) (e : A.Adj x y) (dx : (neighborsIn A univ x).card = 5)
    (hi : mass A univ ≤ 260) : Nonempty (Reach A D x y) := by
  have h := p.rows.thin
  let F := distant A univ x
  have sub : F ⊆ D := by
    intro v i
    by_contra no
    obtain ⟨_,ne,miss⟩ := mem_dual.mp (mem_filter.mp i).1
    have := out v no ne (fun t => miss (t.symm ▸ e))
    have := distant_degree h i
    omega
  obtain ⟨count,eq⟩ := far_count h hi dx
  have my : y ∈ neighborsIn A univ x := mem_neighbors.mpr ⟨mem_univ y,e⟩
  let R := (neighborsIn A univ x).erase y
  have size : R.card = 4 := by unfold R; rw [card_erase_of_mem my,dx]
  have split : rowsum A univ x = (neighborsIn A univ y).card +
      ∑ v ∈ R, (neighborsIn A univ v).card := by
    unfold rowsum
    exact (add_sum_erase _ (fun v => (neighborsIn A univ v).card) my).symm
  refine ⟨⟨F,sub,count,?_,fun t f => (eq t).2 y f,
    fun _ i => (mem_dual.mp (mem_filter.mp i).1).2.2,fun _ i => distant_apart i,?_⟩⟩
  · intro two _
    have each (v) (_ : v ∈ R) :
        (neighborsIn A univ v).card + (if v ∈ D then 1 else 0) ≤ 8 := by
      split
      · exact Nat.succ_le_succ (p.low v ‹_›)
      rw [add_zero]
      exact h.deg (mem_univ _)
    have total := sum_le_sum each
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at total
    have inc : neighborsIn A D x ⊆ R.filter (· ∈ D) := by
      intro v m
      obtain ⟨i,f⟩ := mem_neighbors.mp m
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun t => p.out b (t ▸ i),
        mem_neighbors.mpr ⟨mem_univ _,f⟩⟩,i⟩
    have := card_le_card inc
    have := (eq two).1
    have := h.deg (mem_univ y)
    omega
  intro _ dy
  by_contra none
  have full (v) (m : v ∈ R) : (neighborsIn A univ v).card = 8 := by
    obtain ⟨ne,i⟩ := mem_erase.mp m
    have f := (mem_neighbors.mp i).2
    exact out v (fun d => none (card_pos.mpr
      ⟨v,mem_neighbors.mpr ⟨d,f⟩⟩)) f.ne.symm ne
  rw [sum_congr rfl full,sum_const,smul_eq_mul,size] at split
  have := (distant_five h dx).2
  omega

end Erdos151.MarkSums.SixPairs
