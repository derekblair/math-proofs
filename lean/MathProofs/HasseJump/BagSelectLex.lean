import MathProofs.HasseJump.BagGuideTree

/-! # Minimizing the counts from the largest size down

A family of finite trees can be infinite, and bag multiplicities can be
unbounded. Only the number of sizes to minimize has to be bounded.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness

variable {α : Type} {P : α → Prop}

theorem minimal_count (score : α → ℕ) (ne : ∃ g, P g) :
    ∃ g, P g ∧ ∀ h, P h → score g ≤ score h := by
  classical
  have attained : ∃ t, ∃ g, P g ∧ score g = t := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨score x,x,hx,rfl⟩
  obtain ⟨g,hg,eq⟩ := Nat.find_spec attained
  refine ⟨g,hg,?_⟩
  intro h hh
  rw [eq]
  exact Nat.find_min' attained ⟨h,hh,rfl⟩

/-- At any size at most n, agreement at larger sizes rules out a smaller count. -/
theorem minimal_counts (c : α → ℕ → ℕ) (n : ℕ) (ne : ∃ g, P g) :
    ∃ g, P g ∧ ∀ h, P h → ∀ m ≤ n, (∀ j > m, c h j = c g j) → c g m ≤ c h m := by
  induction n generalizing P with
  | zero =>
    obtain ⟨g,hg,least⟩ := minimal_count (fun x => c x 0) ne
    refine ⟨g,hg,?_⟩
    intro h hh m bound _
    rw [Nat.eq_zero_of_le_zero bound]
    exact least h hh
  | succ n ih =>
    obtain ⟨x,hx,least⟩ := minimal_count (fun x => c x (n+1)) ne
    obtain ⟨g,⟨hg,top⟩,lower⟩ := ih (P := fun y => P y ∧ c y (n+1) = c x (n+1))
      ⟨x,hx,rfl⟩
    refine ⟨g,hg,?_⟩
    intro h hh m bound same
    rcases Nat.eq_or_lt_of_le bound with eq | lt
    · rw [eq,top]
      exact least h hh
    exact lower h ⟨hh,(same (n+1) lt).trans top⟩ m (Nat.le_of_lt_succ lt) same

end HasseJump.Frontier.Detour.Select.Fatness
