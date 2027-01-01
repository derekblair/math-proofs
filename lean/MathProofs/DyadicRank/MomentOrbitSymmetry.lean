import MathProofs.DyadicRank.PinnedRoles
import MathProofs.DyadicRank.RouteBlock

/-! A permutation acts on the endpoints and all middle images.
Only arc membership matters, even when the raw lists contain repeats. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open scoped Classical
variable {n p : ℕ} {N : Input n} {w : Rows n p} {e : Equiv.Perm (Fin n)}

def Preserves (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) : Prop :=
  (∀ x y, y ∈ N x ↔ e y ∈ N (e x)) ∧ ∀ j x, w j x = w j (e x)

def moveImages (p : ℕ) (e : Equiv.Perm (Fin n)) : (Fin p → Fin n) ≃ (Fin p → Fin n) where
  toFun f := e ∘ f
  invFun f := e.symm ∘ f
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

theorem Preserves.move (h : Preserves N w e) (x y : Fin n) (f : Fin p → Fin n) :
    summand N w x y f = summand N w (e x) (e y) (moveImages p e f) := by
  have hn (u v : Fin n) : u ≠ v ↔ e u ≠ e v :=
    not_congr ⟨congrArg e,fun h' => e.injective h'⟩
  have hi : Function.Injective f ↔ Function.Injective (moveImages p e f) :=
    ⟨fun g => e.injective.comp g,fun g _ _ he => g (congrArg e he)⟩
  have hm : monomial w x y f = monomial w (e x) (e y) (moveImages p e f) := by
    unfold monomial
    apply congrArg₂ (· * ·)
    · exact congrArg₂ (· * ·) (h.2 (.inl false) x) (h.2 (.inl true) y)
    · exact Finset.prod_congr rfl fun i _ => h.2 (.inr i) (f i)
  unfold summand
  refine if_congr (hn x y) (if_congr (and_congr hi ?_) hm rfl) rfl
  exact forall_congr' fun i => and_congr (hn (f i) x) (and_congr (hn (f i) y)
    (and_congr (h.1 x (f i)) (h.1 (f i) y)))

theorem Preserves.entry_eq (h : Preserves N w e) (j : Role p) (a : Fin n) :
    entry N w j a = entry N w j (e a) := by
  unfold entry
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y =>
    Fintype.sum_equiv (moveImages p e) _ _ fun f => ?_
  have he : imageOf (e x) (e y) (moveImages p e f) j = e (imageOf x y f j) := by
    cases j with
    | inl b => cases b <;> rfl
    | inr => rfl
  rw [he]
  have hi : imageOf x y f j = a ↔ e (imageOf x y f j) = e a :=
    ⟨congrArg e,fun h' => e.injective h'⟩
  exact if_congr hi (h.move x y f) rfl

end DyadicRank.Sieve.Pinned
