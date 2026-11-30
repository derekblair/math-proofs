import MergeLabels
import Mathlib.Tactic.Abel

namespace MarkedTreeCut
open scoped BigOperators
universe u v w
variable {L : Type u} {M : Type v} {C : Type w}
variable [Fintype L] [DecidableEq L] [DecidableEq M] [AddCommGroup C]

def PairKernel (π : L→M) (x y : L) : Prop :=
  ∀ i j, π i=π j ↔ i=j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x)

def twoDelta (x y : L) (c : C) : L→C :=
  fun i => if i=x ∨ i=y then c else 0

theorem merge_other {π : L→M} {x y z : L} (h : PairKernel π x y)
    (hx : z≠x) (hy : z≠y) (f : L→C) :
    mergeFlux π f (π z)=f z := by
  unfold mergeFlux
  rw [Finset.sum_eq_single z]
  · simp
  · intro i _ iz
    have ne : π i≠π z := by
      intro e
      rcases (h i z).mp e with e|e|e
      · exact iz e
      · exact hy e.2
      · exact hx e.2
    simp [ne]
  · simp

theorem merge_at_pair {π : L→M} {x y : L} (h : PairKernel π x y)
    (xy : x≠y) (f : L→C) :
    mergeFlux π f (π x)=f x+f y := by
  unfold mergeFlux
  have e : π y=π x := (h y x).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have step : (∑ i∈({x,y} : Finset L), if π i=π x then f i else 0) =
              ∑ i, if π i=π x then f i else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have ne : π i≠π x := by
      intro m
      rcases (h i x).mp m with t|t|t
      · exact hi (by simp [t])
      · exact xy t.2
      · exact hi (by simp [t.1])
    simp [ne]
  rw [←step,Finset.sum_insert (by simp [xy]),Finset.sum_singleton]
  simp [e]

theorem matching_fibres_are_pair_shifts {π : L→M} {x y : L} (h : PairKernel π x y)
    (xy : x≠y) (htwo : ∀ c : C, c+c=0) {f g : L→C}
    (eq : mergeFlux π f=mergeFlux π g) :
    ∃ c, g=f+twoDelta x y c := by
  let c := g x-f x
  refine ⟨c,?_⟩
  have together := congrFun eq (π x)
  rw [merge_at_pair h xy,merge_at_pair h xy] at together
  have neg : -c=c := by
    calc
      -c = -c+(c+c) := by rw [htwo c,add_zero]
      _ = c := by abel
  funext i
  change g i=f i+twoDelta x y c i
  by_cases hx : i=x
  · subst i
    simp only [twoDelta,true_or,if_true]
    dsimp [c]
    abel
  by_cases hy : i=y
  · subst i
    simp only [twoDelta,or_true,if_true]
    calc
      g y = (g x+g y)-g x := by abel
      _ = (f x+f y)-g x := by rw [together]
      _ = f y + -c := by dsimp [c]; abel
      _ = f y + c := by rw [neg]
  · have same := congrFun eq (π i)
    rw [merge_other h hx hy,merge_other h hx hy] at same
    simp [twoDelta,hx,hy,same]

theorem pair_shifts_give_period {π : L→M} {x y : L} (h : PairKernel π x y)
    (xy : x≠y) (htwo : ∀ c : C, c+c=0) (b : Branch L)
    (shift : ∀ (s c : C) (f : L→C), Flow b s f → Flow b s (f+twoDelta x y c)) :
    PeriodClosed (C := C) π b := by
  intro s f g hf eq
  obtain ⟨c,rfl⟩ := matching_fibres_are_pair_shifts h xy htwo eq
  exact shift s c f hf

#print axioms matching_fibres_are_pair_shifts
#print axioms pair_shifts_give_period
end MarkedTreeCut
