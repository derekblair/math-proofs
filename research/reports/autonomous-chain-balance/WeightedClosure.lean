import Std.Tactic
namespace WeightedClosure

def arcChange (s : Nat → Bool) (e : Nat × Nat × Int) : Int :=
  (if s e.1 then e.2.2 else 0) - (if s e.2.1 then e.2.2 else 0)

theorem arc_nonpositive (s : Nat → Bool) (e : Nat × Nat × Int)
    (hn : 0 ≤ e.2.2) (hclosed : s e.1 = true → s e.2.1 = true) :
    arcChange s e ≤ 0 := by
  unfold arcChange
  cases ha : s e.1 <;> cases hb : s e.2.1 <;> simp_all
  all_goals omega

theorem transfer_sum_nonpositive (s : Nat → Bool) (es : List (Nat × Nat × Int))
    (h : ∀ e ∈ es, 0 ≤ e.2.2 ∧ (s e.1 = true → s e.2.1 = true)) :
    (es.map (arcChange s)).sum ≤ 0 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have hr : ∀ f ∈ es, 0 ≤ f.2.2 ∧ (s f.1 = true → s f.2.1 = true) :=
      fun f hf => h f (by simp [hf])
    have h1 := arc_nonpositive s e he.1 he.2
    have h2 := ih hr
    simp only [List.map_cons, List.sum_cons]
    omega

theorem nonnegative_original (s : Nat → Bool) (es : List (Nat × Nat × Int))
    (orig residual : Int)
    (h : ∀ e ∈ es, 0 ≤ e.2.2 ∧ (s e.1 = true → s e.2.1 = true))
    (hbalance : orig + (es.map (arcChange s)).sum = residual)
    (hres : 0 ≤ residual) : 0 ≤ orig := by
  have hsum := transfer_sum_nonpositive s es h
  omega

/-- Legal natural-label extensions are exactly the words avoiding a fixed
set of forbidden inversions. -/
def Legal (inv : Nat → Nat → Prop) (forbid : Nat → Prop) (w : Nat) : Prop :=
  ∀ e, inv w e → ¬ forbid e

theorem inversion_saturation (inv : Nat → Nat → Prop) (forbid : Nat → Prop)
    (w : Nat) (h : ∀ e, inv w e → ∃ v, Legal inv forbid v ∧ inv v e) :
    Legal inv forbid w := by
  intro e he hf
  obtain ⟨v,hv,hi⟩ := h e he
  exact hv e hi hf

/-- A missing word either becomes included, or some inversion in it is absent
from every retained legal word. These branches cover all actual order sets. -/
theorem saturation_branch (inv : Nat → Nat → Prop) (forbid : Nat → Prop)
    (w : Nat) :
    Legal inv forbid w ∨
      ∃ e, inv w e ∧ ∀ v, Legal inv forbid v → ¬ inv v e := by
  classical
  by_cases h : Legal inv forbid w
  · exact Or.inl h
  · right
    by_cases hx : ∃ e, inv w e ∧ forbid e
    · obtain ⟨e,he,hf⟩ := hx
      exact ⟨e,he,fun v hv hi => hv e hi hf⟩
    · exact False.elim (h (fun e he hf => hx ⟨e,he,hf⟩))

#print axioms inversion_saturation
#print axioms saturation_branch
#print axioms arc_nonpositive
#print axioms transfer_sum_nonpositive
#print axioms nonnegative_original
end WeightedClosure
