import Mathlib.Algebra.Group.Equiv.Defs

namespace Resonance

variable {A : Type*} [AddCommGroup A]

theorem fourthPower_fixed (T : A ≃+ A) (d : A)
    (h : T (T d) = d ∨ T (T d) = -d) :
    T (T (T (T d))) = d := by
  rcases h with h | h
  · calc
      T (T (T (T d))) = T (T d) := congrArg (fun x => T (T x)) h
      _ = d := h
  · calc
      T (T (T (T d))) = T (T (-d)) := congrArg (fun x => T (T x)) h
      _ = -(T (T d)) := by rw [map_neg, map_neg]
      _ = d := by rw [h, neg_neg]

#print axioms fourthPower_fixed
end Resonance
