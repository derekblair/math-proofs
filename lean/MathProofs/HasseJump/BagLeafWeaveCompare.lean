import MathProofs.HasseJump.BagLeafCompare
import MathProofs.HasseJump.BagLeafPort

/-! # Composition of comparisons into a retained tree

An empty-mask tip with positive load is not padding. In a retained
tree it cannot be the right child of a fork. This one-sided invariant
is enough to compose even when the intermediate tree is unrestricted.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset

variable {n : ℕ} {s t u : Target n}

def Padded : Target n → Prop
  | .tip _ _ => True
  | .fork _ _ a b => Padded a ∧ Padded b ∧ ∀ j, b = .tip ∅ j → j = 0

theorem to_pad (h : Raises s (.tip ∅ 0)) : s = .tip ∅ 0 := by
  cases h with
  | tip le => rw [Nat.eq_zero_of_le_zero le]

theorem from_pad (h : Raises (.tip ∅ 0) t) (ok : ∀ j, t = .tip ∅ j → j = 0) :
    t = .tip ∅ 0 := by
  cases h with
  | tip => rw [ok _ rfl]

private theorem compose_aux (fuel : ℕ) (a : Raises s t) (b : Raises t u) (ok : Padded u)
    (bound : volume s + volume t + volume u < fuel) : Raises s u := by
  induction fuel generalizing s t u with
  | zero => omega
  | succ fuel ih =>
    cases a with
    | tip h =>
      cases b with
      | tip j => exact .tip (h.trans j)
    | fork h l r =>
      cases b with
      | fork j x y =>
        rw [Padded] at ok
        simp only [volume] at bound
        exact .fork (h.trans j) (ih l x ok.1 (by omega)) (ih r y ok.2.1 (by omega))
      | left j x =>
        cases to_pad r
        exact .left (h.trans j) (ih l x ok (by simp only [volume] at *; omega))
      | right j x =>
        rw [Padded] at ok
        exact .right (h.trans j) (ih (.fork h l r) x ok.1 (by simp only [volume] at *; omega))
    | left h l =>
      cases b with
      | fork j x y =>
        exact .left (h.trans j) (ih l (.fork j x y) ok (by simp only [volume] at *; omega))
      | left j x =>
        exact .left (h.trans j) (ih l (.left j x) ok (by simp only [volume] at *; omega))
      | right j x =>
        exact .left (h.trans j) (ih l (.right j x) ok (by simp only [volume] at *; omega))
    | right h l =>
      cases b with
      | fork j x y =>
        rw [Padded] at ok
        cases from_pad y ok.2.2
        exact .right (h.trans j) (ih l x ok.1 (by simp only [volume] at *; omega))
      | left _ x =>
        exact ih l x ok (by simp only [volume] at *; omega)
      | right j x =>
        rw [Padded] at ok
        exact .right (h.trans j) (ih (.right h l) x ok.1 (by simp only [volume] at *; omega))

theorem compare_into (a : Raises s t) (b : Raises t u) (ok : Padded u) : Raises s u :=
  compose_aux _ a b ok (Nat.lt_succ_self _)

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
