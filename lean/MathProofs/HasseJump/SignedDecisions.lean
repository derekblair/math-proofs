import MathProofs.HasseJump.PrefixRank
import MathProofs.HasseJump.Cancellation
import MathProofs.HasseJump.Run

/-! # Signed weights and conditioned counts of required subsets

Clip negative weights only when finding the best score. The level set and
all its conditioned counts use the original weights. The reference sum
ranges over Boolean matrices and has no efficiency claim.
-/

namespace HasseJump.SignedDecisions
open HasseTreedepth Finset PrefixRank
open scoped Classical

variable {X : Type*}

abbrev Selection (X : Type*) := X → X → Bool

def bit (e : X × X) (T : Selection X) := T e.1 e.2

def clip (w : X × X → ℤ) (e : X × X) := (w e).toNat

def trim (w : X × X → ℤ) (T : Selection X) : Selection X :=
  fun x y => T x y && decide (0 ≤ w (x,y))

variable [Fintype X] [DecidableEq X] (w : X × X → ℤ)

def score (T : Selection X) := ∑ e ∈ arcsOf T, w e

omit [DecidableEq X] in
theorem score_le (T : Selection X) :
    score w T ≤ (selectionWeight (clip w) T : ℤ) := by
  rw [score,selectionWeight,Nat.cast_sum]
  apply sum_le_sum
  intro e _
  unfold clip
  omega

omit [DecidableEq X] in
theorem score_trim (T : Selection X) :
    score w (trim w T) = (selectionWeight (clip w) T : ℤ) := by
  have eq : arcsOf (trim w T) = (arcsOf T).filter (fun e => 0 ≤ w e) := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_arcsOf,trim,Bool.and_eq_true,decide_eq_true_eq]
  rw [score,eq,sum_filter,selectionWeight,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold clip
  split <;> omega

variable (lt : X → X → Prop) [DecidableRel lt] [IsStrictOrder X lt]

/-- The optimum concerns subsets. A realizing extension may contain additional
negative bumps. The theorem includes the empty order. -/
theorem clipped_optimum :
    ∃ U, Feasible (coversB lt) U ∧ score w U = (maxSel (clip w) (coversB lt) : ℤ) ∧
      ∀ T, Feasible (coversB lt) T → score w T ≤ (maxSel (clip w) (coversB lt) : ℤ) := by
  obtain ⟨u,hu,ok,_,best⟩ := weighted_optimum lt (clip w)
  let S := selOf lt (posUnder u)
  have le (T : Selection X) (h : Feasible (coversB lt) T) :
      selectionWeight (clip w) T ≤ maxSel (clip w) (coversB lt) := by
    obtain ⟨a,ha⟩ := h.2.2.2
    exact le_maxSel _ (lam := a) ⟨h.1,h.2.1,h.2.2.1,ha⟩
  have eq : selectionWeight (clip w) S = maxSel (clip w) (coversB lt) :=
    le_antisymm (le S ok) (maxSel_le _ fun T a h =>
      best T ⟨h.1,h.2.1,h.2.2.1,a,h.2.2.2⟩)
  refine ⟨trim w S,feasible_iff_realized.mpr ⟨u,hu,?_⟩,?_,?_⟩
  · exact fun _ _ h => (Bool.and_eq_true_iff.mp h).1
  · rw [score_trim,eq]
  · intro T h
    have := le T h
    exact (score_le w T).trans (by omega)

noncomputable def winners :=
  univ.filter fun T : Selection X => Feasible (coversB lt) T ∧
    score w T = (maxSel (clip w) (coversB lt) : ℤ)

theorem mem_winners (T : Selection X) :
    T ∈ winners w lt ↔ Feasible (coversB lt) T ∧
      ∀ U, Feasible (coversB lt) U → score w U ≤ score w T := by
  obtain ⟨U,hU,eq,upper⟩ := clipped_optimum w lt
  simp only [winners,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,fun Y hy => (upper Y hy).trans_eq e.symm⟩
  · rintro ⟨h,best⟩
    exact ⟨h,le_antisymm (upper T h) (eq.symm.le.trans (best U hU))⟩

/-- Constraints test the selection. They never delete an unselected cover
from the relation whose inequalities must still be respected. -/
noncomputable def mass (z : ℤ) (p : Decisions (X × X)) : ℤ :=
  ∑ T ∈ univ.filter (fun T : Selection X => score w T = z ∧ accepts bit p T),
    contribution (coversB lt) T

omit [IsStrictOrder X lt] in
theorem mass_eq (z : ℤ) (p : Decisions (X × X)) :
    mass w lt z p = ((univ.filter fun T : Selection X =>
      Feasible (coversB lt) T ∧ score w T = z ∧ accepts bit p T).card : ℤ) := by
  rw [mass,signed_count]
  apply congrArg (fun n : ℕ => (n : ℤ))
  apply congrArg Finset.card
  ext T
  simp only [mem_filter,mem_univ,true_and]
  tauto

noncomputable def count (p : Decisions (X × X)) :=
  (mass w lt (maxSel (clip w) (coversB lt)) p).toNat

omit [IsStrictOrder X lt] in
theorem count_eq (p : Decisions (X × X)) :
    count w lt p = (fiber bit (winners w lt) p).card := by
  rw [count,mass_eq,Int.toNat_natCast]
  apply congrArg Finset.card
  ext T
  simp only [mem_fiber,winners,mem_filter,mem_univ,true_and,and_assoc]

/-- One scheduled nonnegative optimization supplies the target for every prefix. -/
theorem count_scheduled {parent : X → Option X} {S : Schedule X}
    (hc : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hs : IsSched parent S) (v : X) (p : Decisions (X × X)) :
    (mass w lt (weightedRun (clip w) allStates (coversB lt) v S) p).toNat =
      (fiber bit (winners w lt) p).card := by
  obtain ⟨f,hf⟩ := coversB_labelable (lt := lt)
  rw [run_eq_maxSel (clip w) hs _ coversB_asym hc f hf allStates (fun _ _ => Iff.rfl) v]
  exact count_eq w lt p

theorem inverse (es : List (X × X)) (all : ∀ x y, coversB lt x y = true → (x,y) ∈ es) :
    let c := count w lt
    (∀ T ∈ winners w lt, PrefixRank.rank bit c T es [] < c [] ∧
      unrank c es [] (PrefixRank.rank bit c T es []) = es.map (fun e => bit e T)) ∧
    ∀ i, i < c [] → ∃ T ∈ winners w lt, PrefixRank.rank bit c T es [] = i ∧
      unrank c es [] i = es.map (fun e => bit e T) := by
  exact PrefixRank.inverse bit (winners w lt) (count w lt) (count_eq w lt) es
    (cover_separates _ es all _ fun T h => ((mem_winners w lt T).mp h).1)

end HasseJump.SignedDecisions
