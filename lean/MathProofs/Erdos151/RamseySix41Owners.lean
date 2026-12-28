import MathProofs.Erdos151.RamseySixDistinct

/-! At equality in the full group bound, four blanks have one
contact each and account for the entire group. The two other
blanks each have two contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut

structure Full (A : SimpleGraph Point) (D P : Finset Point) : Prop where
  cap : Thin A (D ∪ P) 4
  sep : Disjoint D P
  free : Independent A P
  six : D.card = 6
  four : P.card = 4
  eight : links A D P = 8

variable {A : SimpleGraph Point} {D P : Finset Point}

/-- An independent set of blanks needs as many distinct contacts. -/
theorem Full.hall (h : Full A D P) {B R : Finset Point} (sub : B ⊆ D)
    (ind : Independent A B) (inc : R ⊆ P)
    (hits : ∀ v ∈ B, neighborsIn A P v ⊆ R) : B.card ≤ R.card := by
  have dis : Disjoint B (P \ R) := (h.sep.mono_left sub).mono_right sdiff_subset
  have avoid {u v} (i : u ∈ B) (j : v ∈ P \ R) (e : A.Adj u v) : False :=
    (mem_sdiff.mp j).2 (hits u i (mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e⟩))
  have bound := h.cap.cap (B ∪ (P \ R)) (union_subset_union sub sdiff_subset) (by
    intro u v i j e
    rcases mem_union.mp i with a|a <;> rcases mem_union.mp j with b|b
    · exact ind a b e
    · exact avoid a b e
    · exact avoid b a e.symm
    exact h.free (mem_sdiff.mp a).1 (mem_sdiff.mp b).1 e)
  rw [card_union_of_disjoint dis,card_sdiff_of_subset inc,h.four] at bound
  omega

def singles (A : SimpleGraph Point) (D P : Finset Point) :=
  D.filter fun x => (neighborsIn A P x).card = 1

theorem Full.positive (h : Full A D P) (x) (m : x ∈ D) :
    1 ≤ (neighborsIn A P x).card := by
  have t := h.hall (singleton_subset_iff.mpr m) (ActiveCuts.one_independent A x)
    (show neighborsIn A P x ⊆ P from filter_subset _ _)
    (fun y i => (congrArg (neighborsIn A P) (mem_singleton.mp i)).subset)
  rwa [card_singleton] at t

theorem Full.owner_bound (h : Full A D P) (w) (m : w ∈ P) :
    (neighborsIn A (singles A D P) w).card ≤ 1 := by
  let B := neighborsIn A (singles A D P) w
  have sub : B ⊆ D := fun _ i => (mem_filter.mp (mem_neighbors.mp i).1).1
  have ind : Independent A B :=
    (neighbors_independent h.cap.tf (mem_union_right _ m)).subset
      (filter_subset_filter _ ((show singles A D P ⊆ D from filter_subset _ _).trans subset_union_left))
  have each (v) (i : v ∈ B) : neighborsIn A P v ⊆ {w} := by
    obtain ⟨j,e⟩ := mem_neighbors.mp i
    have one : (neighborsIn A P v).card = 1 := (mem_filter.mp j).2
    have hit : w ∈ neighborsIn A P v := mem_neighbors.mpr ⟨m,e.symm⟩
    exact fun _ k => mem_singleton.mpr (card_le_one_iff.mp one.le k hit)
  exact (h.hall sub ind (singleton_subset_iff.mpr m) each).trans (card_singleton _).le

theorem Full.count (h : Full A D P) :
    (singles A D P).card = 4 ∧
    (∀ w ∈ P, (neighborsIn A (singles A D P) w).card = 1) ∧
    (∀ x ∈ D \ singles A D P, (neighborsIn A P x).card = 2) := by
  let S := singles A D P
  have eq : (∑ w ∈ P, (neighborsIn A S w).card) = S.card := by
    have one (x) (m : x ∈ S) : (neighborsIn A P x).card = 1 := (mem_filter.mp m).2
    rw [incidence_flip,sum_congr rfl one,sum_const,smul_eq_mul,mul_one]
  have upper := sum_le_sum h.owner_bound
  rw [eq,sum_const,smul_eq_mul,mul_one,h.four] at upper
  have line (x) (i : x ∈ D) :
      2 ≤ (neighborsIn A P x).card + (if (neighborsIn A P x).card = 1 then 1 else 0) := by
    have := h.positive x i
    split <;> omega
  have total := sum_le_sum line
  rw [sum_const,smul_eq_mul,h.six,sum_add_distrib,← card_filter] at total
  change 6 * 2 ≤ links A D P + S.card at total
  have := h.eight
  change S.card ≤ 4 at upper
  refine ⟨by change S.card = 4; omega,?_,?_⟩
  · intro w m
    by_contra ne
    have strict := sum_lt_sum h.owner_bound ⟨w,m,lt_of_le_of_ne (h.owner_bound w m) ne⟩
    rw [eq,sum_const,smul_eq_mul,mul_one,h.four] at strict
    omega
  intro x m
  obtain ⟨i,n⟩ := mem_sdiff.mp m
  have no : (neighborsIn A P x).card ≠ 1 := fun e => n (mem_filter.mpr ⟨i,e⟩)
  have := h.positive x i
  by_contra ne
  have strict := sum_lt_sum line ⟨x,i,by omega⟩
  rw [sum_const,smul_eq_mul,h.six,sum_add_distrib,← card_filter] at strict
  change 6 * 2 < links A D P + S.card at strict
  omega

end Erdos151.MarkSums.SixBlanks.PairCut
