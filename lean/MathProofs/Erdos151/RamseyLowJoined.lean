import MathProofs.Erdos151.RamseyLowApart

/-! If two fives are joined, each has at least three low neighbors.
Four more low vertices are distant from the first five. Equality
would prevent a six on the first side from seeing a second low vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Low127
open SixPairs

variable {A : SimpleGraph Point} {x y : Point}

private theorem pay (h : Thin A univ 8) (m : mass A univ = 254) (e : A.Adj x y)
    (dx : (neighborsIn A univ x).card = 5) (dy : (neighborsIn A univ y).card = 5)
    {k : ℕ} (bound : ∀ v ∈ side A x, v ≠ y → debt A v ≤ k) :
    6 ≤ (side A x).card * k + (3 - k) := by
  have each (v) (i : v ∈ side A x) :
      debt A v ≤ k + (if v = y then 3 - k else 0) := by
    split
    next eq => rw [eq,debt,dy]; omega
    next ne => have := bound v i ne; omega
  have hy : y ∈ side A x := mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩
  have cap := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hy] at cap
  exact (five_needs h m dx).1.trans cap

private theorem three (h : Thin A univ 8) (m : mass A univ = 254) (e : A.Adj x y)
    (dx : (neighborsIn A univ x).card = 5) (dy : (neighborsIn A univ y).card = 5) :
    3 ≤ (side A x).card := by
  have cap : 6 ≤ (side A x).card * 2 + (3 - 2) := by
    apply pay h m e dx dy
    intro v i vy
    have := third h m e.ne dx dy (mem_neighbors.mp i).2.ne.symm vy
    unfold debt
    omega
  omega

theorem joined (h : Thin A univ 8) (m : mass A univ = 254) (e : A.Adj x y)
    (dx : (neighborsIn A univ x).card = 5) (dy : (neighborsIn A univ y).card = 5) :
    11 ≤ (low A).card := by
  by_contra! small
  let Z := low A \ (side A x ∪ side A y)
  have sub : distant A univ x ⊆ Z := by
    intro v i
    have lo : v ∈ low A := mem_filter.mpr ⟨mem_univ _,by have := distant_degree h i; omega⟩
    refine mem_sdiff.mpr ⟨lo,fun j => ?_⟩
    rcases mem_union.mp j with a|a
    · exact (mem_dual.mp (mem_filter.mp i).1).2.2 (mem_neighbors.mp a).2
    exact distant_apart i y e (mem_neighbors.mp a).2.symm
  have size : Z.card = (low A).card - ((side A x).card + (side A y).card) := by
    unfold Z
    have inc : side A x ∪ side A y ⊆ low A := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [card_sdiff_of_subset inc,card_union_of_disjoint (separate h e.ne dx dy)]
  have := three h m e dx dy
  have := three h m e.symm dy dx
  have := (five_needs h m dx).2
  have := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have cap : 6 ≤ (side A x).card * 1 + (3 - 1) := by
    apply pay h m e dx dy
    intro v i vy
    have a := (mem_neighbors.mp i).2
    unfold debt
    by_contra! poor
    have six : (neighborsIn A univ v).card ≤ 6 := by omega
    obtain ⟨u,j,ux,b⟩ := other_low h m a six
    have far : u ∈ Z := by
      refine mem_sdiff.mpr ⟨j,fun inside => ?_⟩
      rcases mem_union.mp inside with c|c
      · exact h.tf (mem_univ _) (mem_univ _) (mem_univ _) a (mem_neighbors.mp c).2 b
      have many : 1 < (label A univ v y).card := one_lt_card.mpr
        ⟨u,mem_label.mpr ⟨mem_univ _,b,(mem_neighbors.mp c).2⟩,
          x,mem_label.mpr ⟨mem_univ _,a.symm,e.symm⟩,ux⟩
      have := LowPairs.common h vy six dy.le (by decide)
      omega
    exact distant_apart (eq.symm.subset far) v a b.symm
  omega

theorem few_fives (h : Thin A univ 8) (m : mass A univ = 254) (small : (low A).card ≤ 10) :
    (univ.filter fun v => (neighborsIn A univ v).card = 5).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y i j
  by_contra ne
  have dx : (neighborsIn A univ x).card = 5 := (mem_filter.mp i).2
  have dy : (neighborsIn A univ y).card = 5 := (mem_filter.mp j).2
  by_cases e : A.Adj x y
  · have := joined h m e dx dy
    omega
  have := apart h m ne e dx dy
  omega

end Erdos151.MarkSums.Low127
