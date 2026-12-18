import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases

namespace Sumner14Sharp

/-- The cyclic regular tournament on 25 vertices, using the 12 forward steps. -/
def arc (u v : Fin 25) : Prop :=
  (u.val < v.val ∧ v.val ≤ u.val + 12) ∨
  (v.val < u.val ∧ v.val + 13 ≤ u.val)

theorem arc_tournament (u v : Fin 25) (h : u ≠ v) :
    (arc u v ∧ ¬arc v u) ∨ (arc v u ∧ ¬arc u v) := by
  have hv : u.val ≠ v.val := fun he => h (Fin.ext he)
  unfold arc
  omega

theorem arc_irreflexive (u : Fin 25) : ¬arc u u := by unfold arc; omega

def step (u v : Fin 25) : Nat :=
  if u.val < v.val then v.val - u.val else v.val + 25 - u.val

theorem step_bounds {u v : Fin 25} (h : arc u v) :
    1 ≤ step u v ∧ step u v ≤ 12 := by
  have hu := u.isLt
  have hv := v.isLt
  unfold step arc at *
  split <;> omega

theorem step_injective (u : Fin 25) : Function.Injective (step u) := by
  intro a b h
  apply Fin.ext
  have hu := u.isLt
  have ha := a.isLt
  have hb := b.isLt
  unfold step at h
  by_cases a' : u.val < a.val <;> by_cases b' : u.val < b.val <;>
    simp only [a', b', if_true, if_false] at h <;> omega

/-- The cyclic tournament contains no out-star with thirteen leaves. -/
theorem no_out_star (u : Fin 25) (f : Fin 13 → Fin 25) (inj : Function.Injective f) :
    ¬∀ i, arc u (f i) := by
  intro hs
  let g (i : Fin 13) : Fin 12 :=
    ⟨step u (f i) - 1, by have h := step_bounds (hs i); omega⟩
  have ig : Function.Injective g := by
    intro a b hab
    apply inj
    apply step_injective u
    have ha := step_bounds (hs a)
    have hb := step_bounds (hs b)
    have hx : step u (f a) - 1 = step u (f b) - 1 := congrArg Fin.val hab
    omega
  have hc := Fintype.card_le_of_injective g ig
  simp at hc

#print axioms arc_tournament
#print axioms no_out_star
end Sumner14Sharp
