import MathProofs.HasseJump.BagLeafInteriorRead

/-! # Restricting both inputs to the subtrees of the specified roots -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Discovery

variable {n : ℕ} {s t a b : Target n} {p x y : Slot n} {D : Area n} {j : ℕ}

def parts : Target n → List (Target n)
  | .tip C i => [.tip C i]
  | .fork C i l r => .fork C i l r :: (parts l ++ parts r)

def Within (s : Target n) : Slot n → Prop
  | none => True
  | some z => parts z ⊆ parts s

theorem within_self (s : Target n) : Within s (some s) := List.Subset.refl _

theorem within_children (h : Within s (some (.fork D j a b))) :
    Within s (some a) ∧ Within s (some b) := by
  change parts (.fork D j a b) ⊆ parts s at h
  rw [parts] at h
  exact ⟨fun _ m => h (List.mem_cons_of_mem _ (List.mem_append_left _ m)),
    fun _ m => h (List.mem_cons_of_mem _ (List.mem_append_right _ m))⟩

theorem within_single (h : Within s (some (.fork D j a b))) (ok : single D j a b t = true) :
    Within s (some t) := by
  unfold single at ok
  rcases of_decide_eq_true ok with rfl | ⟨rfl,_⟩
  · exact h
  exact (within_children h).1

theorem within_next (h : Within s p) (ok : follows p x y = true) :
    Within s x ∧ Within s y := by
  cases p with
  | none => cases x <;> cases y <;> first | exact ⟨trivial,trivial⟩ | cases ok
  | some p =>
    cases p with
    | tip => cases x <;> cases y <;> first | exact ⟨trivial,trivial⟩ | cases ok
    | fork C i l r =>
      cases x with
      | none =>
        cases y with
        | none => cases ok
        | some => exact ⟨trivial,within_single h ok⟩
      | some u =>
        cases y with
        | none => exact ⟨within_single h ok,trivial⟩
        | some w =>
          have eq : u = l ∧ w = r := of_decide_eq_true ok
          obtain ⟨rfl,rfl⟩ := eq
          exact within_children h

def slots (s : Target n) := none :: (parts s).map some

theorem mem_slots (h : Within s p) : p ∈ slots s := by
  cases p with
  | none => exact List.mem_cons_self
  | some v =>
    have m : v ∈ parts v := by cases v <;> simp [parts]
    change parts v ⊆ parts s at h
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,h m,rfl⟩)

end HasseJump.Frontier.Detour.Leaf.Port.Interior
