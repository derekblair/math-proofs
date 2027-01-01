import MathProofs.HasseJump.BagLeafCompare
import MathProofs.HasseJump.BagLeafPort
import MathProofs.HasseJump.BagLeafShape

/-! # Executable comparison for the outgoing target

The test can shorten either side of a matching pair of nonterminals.
Every recursive call removes at least one fork from their combined
size. Terminals can only match terminals.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many

variable {n d : ℕ} {s t : Target n}

def trial : ℕ → Target n → Target n → Bool
  | 0, _, _ => false
  | _+1, .tip C i, .tip D j => decide (C = D ∧ i ≤ j)
  | d+1, .fork C i a b, .fork D j x y =>
    decide (C = D ∧ i ≤ j ∧
      ((trial d a x = true ∧ trial d b y = true) ∨
       (b = .tip ∅ 0 ∧ trial d a (.fork D j x y) = true) ∨
       (y = .tip ∅ 0 ∧ trial d (.fork C i a b) x = true)))
  | _+1, _, _ => false

theorem trial_sound (hit : trial d s t = true) : Raises s t := by
  induction d generalizing s t with
  | zero => cases hit
  | succ d ih =>
    cases s with
    | tip =>
      cases t with
      | tip =>
        rw [trial] at hit
        obtain ⟨rfl,le⟩ := of_decide_eq_true hit
        exact .tip le
      | fork => cases hit
    | fork =>
      cases t with
      | tip => cases hit
      | fork =>
        rw [trial] at hit
        obtain ⟨rfl,le,h⟩ := of_decide_eq_true hit
        rcases h with ⟨l,r⟩ | ⟨rfl,l⟩ | ⟨rfl,r⟩
        · exact .fork le (ih l) (ih r)
        · exact .left le (ih l)
        exact .right le (ih r)

theorem trial_complete (e : Raises s t) (room : volume s + volume t < d) :
    trial d s t = true := by
  induction e generalizing d with
  | tip le =>
    cases d with
    | zero => omega
    | succ => exact decide_eq_true ⟨rfl,le⟩
  | fork le _ _ il ir =>
    cases d with
    | zero => omega
    | succ d =>
      rw [trial,decide_eq_true_eq]
      simp only [volume] at room
      exact ⟨rfl,le,.inl ⟨il (by omega),ir (by omega)⟩⟩
  | left le _ ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [trial,decide_eq_true_eq]
      exact ⟨rfl,le,.inr (.inl ⟨rfl,ih (by simp only [volume] at room ⊢; omega)⟩)⟩
  | right le _ ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [trial,decide_eq_true_eq]
      exact ⟨rfl,le,.inr (.inr ⟨rfl,ih (by simp only [volume] at room ⊢; omega)⟩)⟩

def compareOut (s t : Target n) := trial (volume s + volume t + 1) s t

theorem compareOut_iff : compareOut s t = true ↔ Raises s t :=
  ⟨trial_sound,fun e => trial_complete e (Nat.lt_succ_self _)⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
