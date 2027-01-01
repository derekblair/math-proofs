import MathProofs.HasseJump.BagLeafShape
import MathProofs.HasseJump.BagLeafMessage

/-! # Reading the active successors of an incoming record

A single surviving successor need not be the left one. The same
nonterminal can recur at this successor. Inactivity and a terminal
with empty mask and zero load are different cases, even at the root.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior

abbrev Slot (n : ℕ) := Option (Target n)

variable {n : ℕ} {p x y l r : Slot n} {s t : Target n} {C : Area n} {i : ℕ}

def load : Slot n → ℕ
  | none => 0
  | some (.tip _ j) | some (.fork _ j _ _) => j

def single (D : Area n) (j : ℕ) (a b z : Target n) :=
  decide (z = .fork D j a b ∨ (z = a ∧ b = .tip ∅ 0))

def follows : Slot n → Slot n → Slot n → Bool
  | none, none, none => true
  | some (.tip _ _), none, none => true
  | some (.fork D j a b), some z, none => single D j a b z
  | some (.fork D j a b), none, some z => single D j a b z
  | some (.fork _ _ a b), some u, some v => decide (u = a ∧ v = b)
  | _, _, _ => false

/-- Read one actual copy of the current position. -/
def expandAt (D : Area n) (j : ℕ) : Slot n → Slot n → Target n
  | none, none => .tip D j
  | some z, none | none, some z => .fork D j z (.tip ∅ 0)
  | some u, some v => .fork D j u v

def consume (p l r : Slot n) : Slot n :=
  p.map fun u => expandAt u.mask (load p) l r

inductive Reads : Slot n → Slot n → Prop where
  | off : Reads none none
  | on {u v} : Expansion u v → Reads (some u) (some v)

theorem single_expands {z u : Target n} (ok : single C i s t z = true)
    (e : Expansion z u) : Expansion (.fork C i s t) (.fork C i u (.tip ∅ 0)) := by
  unfold single at ok
  rw [decide_eq_true_eq] at ok
  rcases ok with rfl | ⟨rfl,rfl⟩
  · exact .more e
  exact .fork e (.tip _ _)

theorem consume_spec (ok : follows p x y = true) (a : Reads x l) (b : Reads y r) :
    Reads p (consume p l r) := by
  cases p with
  | none => exact .off
  | some p =>
    cases p with
    | tip D j =>
      cases a <;> cases b <;> first | exact .on (.tip _ _) | cases ok
    | fork D j u v =>
      cases a with
      | off =>
        cases b with
        | off => cases ok
        | on e => exact .on (single_expands ok e)
      | @on h g e =>
        cases b with
        | off => exact .on (single_expands ok e)
        | @on w z f =>
          have eq : h = u ∧ w = v := of_decide_eq_true ok
          obtain ⟨rfl,rfl⟩ := eq
          exact .on (.fork e f)

end HasseJump.Frontier.Detour.Leaf.Port.Interior
