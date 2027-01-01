import MathProofs.HasseJump.BagLeafMessage

/-! # Synchronizing two expanded profiles

The two records agree on every mask and share its free capacity. Their
realizations can independently stretch nonterminal positions. Keeping
the extra copies on either side gives a common expansion. Count only
forks, so an added unary position costs one including its padding tip.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Guide

variable {n k : ℕ} {s t a b : Target n}

inductive Mate (k : ℕ) : Target n → Target n → Prop where
  | tip {C : Area n} {i j} : C.card + i + j ≤ k+1 → Mate k (.tip C i) (.tip C j)
  | fork {C : Area n} {i j a b c d} : C.card + i + j ≤ k+1 → Mate k a c → Mate k b d →
      Mate k (.fork C i a b) (.fork C j c d)

def volume : Target n → ℕ
  | .tip _ _ => 0
  | .fork _ _ l r => volume l + volume r + 1

theorem Mate.same (m : Mate k s t) :
    s.mask = t.mask ∧ s.boundary = t.boundary ∧ volume s = volume t := by
  induction m with
  | tip => exact ⟨rfl,rfl,rfl⟩
  | fork _ _ _ l r =>
    simp only [Target.mask,Target.boundary,volume,l.2.1,r.2.1,l.2.2,r.2.2,and_self]

theorem Mate.swap (m : Mate k s t) : Mate k t s := by
  induction m with
  | tip h => exact .tip (by omega)
  | fork h _ _ l r => exact .fork (by omega) l r

theorem Mate.pad (k : ℕ) : Mate (n := n) k (.tip ∅ 0) (.tip ∅ 0) := .tip (by simp)

/-- Each original fork is paid for once, even if both witnesses
repeat that position. No terminal needs another copy. -/
theorem align {s t a b : Target n} (m : Mate k s t) (l : Expansion s a) (r : Expansion t b) :
    ∃ u v, Expansion a u ∧ Expansion b v ∧ Mate k u v ∧
      volume u + volume s ≤ volume a + volume b := by
  let fuel := volume a + volume b
  have room : volume a + volume b ≤ fuel := le_rfl
  clear_value fuel
  induction fuel generalizing s t a b with
  | zero =>
    cases m with
    | tip h =>
      cases l
      cases r
      exact ⟨_,_,.tip _ _,.tip _ _,.tip h,le_rfl⟩
    | fork => cases l <;> simp only [volume] at room <;> omega
  | succ fuel ih =>
    cases m with
    | tip h =>
      cases l
      cases r
      exact ⟨_,_,.tip _ _,.tip _ _,.tip h,le_rfl⟩
    | fork h x y =>
      cases l with
      | fork la lb =>
        cases r with
        | fork ra rb =>
          obtain ⟨_,_,l₁,r₁,m₁,c₁⟩ := ih x la ra (by simp only [volume] at room ⊢; omega)
          obtain ⟨_,_,l₂,r₂,m₂,c₂⟩ := ih y lb rb (by simp only [volume] at room ⊢; omega)
          exact ⟨_,_,.fork l₁ l₂,.fork r₁ r₂,.fork h m₁ m₂,by simp only [volume]; omega⟩
        | more rr =>
          obtain ⟨_,_,lu,rv,m',c⟩ := ih (.fork h x y) (.fork la lb) rr (by simp only [volume] at room ⊢; omega)
          exact ⟨_,_,.more lu,.fork rv (.tip _ _),.fork h m' (.pad _),
            by simp only [volume] at c ⊢; omega⟩
      | more ll =>
        obtain ⟨_,_,lu,rv,m',c⟩ := ih (.fork h x y) ll r (by simp only [volume] at room ⊢; omega)
        cases r <;>
          exact ⟨_,_,.fork lu (.tip _ _),.more rv,.fork h m' (.pad _),
            by simp only [volume] at c ⊢; omega⟩

end HasseJump.Frontier.Detour.Leaf.Port
