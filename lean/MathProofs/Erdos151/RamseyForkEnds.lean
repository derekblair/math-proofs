import MathProofs.Erdos151.RamseyForkContacts

/-! Each end of an isolated edge needs half the entire spare
budget. Every vertex paying any spare must therefore meet one
end, even when it is the only double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y z d : Point}

theorem Fork.spend (p : Fork A L x) (i : y ∈ outsideFork L x)
    (j : z ∈ outsideFork L x) (e : A.Adj y z) (pay : 0 < spare A L d) :
    A.Adj y d ∨ A.Adj z d := by
  by_contra! miss
  have h := p.split.rows
  have dis : Disjoint (neighborsIn A univ y) (neighborsIn A univ z) :=
    disjoint_left.mpr fun w u v => h.thin.tf (mem_univ _) (mem_univ _) (mem_univ w)
      e (mem_neighbors.mp u).2 (mem_neighbors.mp v).2
  have out : d ∉ neighborsIn A univ y ∪ neighborsIn A univ z := by
    intro m
    rcases mem_union.mp m with u|u
    · exact miss.1 (mem_neighbors.mp u).2
    exact miss.2 (mem_neighbors.mp u).2
  have bound := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (insert d (neighborsIn A univ y ∪ neighborsIn A univ z)))
  rw [sum_insert out,sum_union dis] at bound
  have left := spare_line h y
  have right := spare_line h z
  rw [(p.partner i).1,mem_triple.mp (mem_sdiff.mp i).1] at left
  rw [(p.partner j).1,mem_triple.mp (mem_sdiff.mp j).1] at right
  have := spare_total h
  have := p.split.size
  omega

private theorem half {T B : Finset Point} (sub : B ⊆ T) (size : T.card = 4)
    (one : ∀ y ∈ T, (neighborsIn A T y).card = 1) (ind : Independent A B) :
    B.card ≤ 2 := by
  have cut := links_split (G := A) (U := B) (show Disjoint (T \ B) B from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_independent ind,add_zero] at cut
  have bound := links_mono (G := A) (U := T \ B) sub
  rw [← cut,links_flip A T (T \ B)] at bound
  have count (U : Finset Point) (inc : U ⊆ T) : links A U T = U.card := by
    rw [links,sum_congr (s₁ := U) rfl (fun y i => one y (inc i)),sum_const,smul_eq_mul,mul_one]
  rw [count B sub,count (T \ B) sdiff_subset,card_sdiff_of_subset sub,size] at bound
  omega

/-- The four isolated endpoints split into two labels disjoint
from the paying vertex's label and two containing it. -/
theorem Fork.ends (p : Fork A L x) (pay : 0 < spare A L d) :
    ∃ B C : Finset Point, B ⊆ outsideFork L x ∧ C ⊆ outsideFork L x ∧
      B.card = 2 ∧ C.card = 2 ∧ (∀ y ∈ B, L y ⊆ other (L d)) ∧
      (∀ y ∈ C, L d ⊆ L y) := by
  let T := outsideFork L x
  let B := neighborsIn A T d
  have sub : B ⊆ T := filter_subset _ _
  have miss (y) (i : y ∈ T \ B) : ¬ A.Adj y d :=
    fun e => (mem_sdiff.mp i).2 (mem_neighbors.mpr ⟨(mem_sdiff.mp i).1,e.symm⟩)
  have ind : Independent A (T \ B) := by
    intro y z i j e
    exact (p.spend (mem_sdiff.mp i).1 (mem_sdiff.mp j).1 e pay).elim (miss y i) (miss z j)
  have one (y) (i : y ∈ T) : (neighborsIn A T y).card = 1 := (p.partner i).2
  have m := half sub p.four one ((neighbors_independent p.split.rows.thin.tf (mem_univ d)).subset
    (filter_subset_filter _ (subset_univ T)))
  have n := half sdiff_subset p.four one ind
  have size : T.card = 4 := p.four
  have := card_sdiff_add_card_eq_card sub
  refine ⟨B,T \ B,sub,sdiff_subset,by omega,by omega,?_,?_⟩
  · intro y i a j
    exact mem_other.mpr fun u => disjoint_left.mp (p.split.rows.apart _ _ (mem_neighbors.mp i).2) u j
  intro y i
  have u := (mem_sdiff.mp i).1
  obtain ⟨z,v⟩ := card_pos.mp (show 0 < (neighborsIn A T y).card by rw [one y u]; omega)
  obtain ⟨j,e⟩ := mem_neighbors.mp v
  have hit := (p.spend u j e pay).resolve_left (miss y i)
  have opp := opposite_class p.split.rows (mem_triple.mp (mem_sdiff.mp u).1)
    (x := y) (mem_cls.mpr rfl) (mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e⟩)
  intro a k
  by_contra no
  exact disjoint_left.mp (p.split.rows.apart _ _ hit)
    (by rw [mem_cls.mp opp,mem_other]; exact no) k

end Erdos151.MarkSums.TripleBlocks
