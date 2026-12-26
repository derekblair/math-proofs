import MathProofs.ATSPCore.CellShare

/-! Direct execution of shared commands. Addresses are resolved at access time.
The two counters record ordinary steps and dynamic calls separately. -/
namespace ATSPCore.Cells

variable {A D ι P : Type}

abbrev Handler (A D ι P : Type) :=
  ι → (P → A) → Store D → Store D → ℕ → ℕ → Prop

variable [DecidableEq D]

inductive Exec (f : A → D) (H : Handler A D ι P) :
    SCmd A ι P → Store D → Store D → ℕ → ℕ → Prop
  | nop (s) : Exec f H .nop s s 0 0
  | gate (g a b d s) :
      Exec f H (.gate g a b d) s (Function.update s (f d) (g (s (f a)) (s (f b)))) 1 0
  | seq {p q s r z t u c d} :
      Exec f H p s r t c → Exec f H q r z u d → Exec f H (.seq p q) s z (t+u) (c+d)
  | yes {a p q s z t c} :
      s (f a) = true → Exec f H p s z t c → Exec f H (.test a p q) s z (t+1) c
  | no {a p q s z t c} :
      s (f a) = false → Exec f H q s z t c → Exec f H (.test a p q) s z (t+1) c
  | exit {k a p s} : s (f a) = false → Exec f H (.loop k a p) s s 1 0
  | step {k a p s r z t u c d} :
      s (f a) = true → Exec f H p s r t c → Exec f H (.loop k a p) r z u d →
      Exec f H (.loop (k+1) a p) s z (t+u+1) (c+d)
  | call {i ρ s z t c} : H i ρ s z t c → Exec f H (.call i ρ) s z t (c+1)

variable {f : A → D} {H : Handler A D ι P} {B : ι → Cmd (P ⊕ A)}
  {p : SCmd A ι P} {s z : Store D} {t c : ℕ}

def Implements (f : A → D) (H : Handler A D ι P) (B : ι → Cmd (P ⊕ A)) :=
  ∀ i ρ s z t, Runs ((B i).rename (f ∘ SCmd.bind ρ)) s z t ↔ ∃ c, H i ρ s z t c

theorem Exec.sound (h : Implements f H B) (r : Exec f H p s z t c) :
    Runs ((p.inline B).rename f) s z t := by
  induction r with
  | nop => exact .nop _
  | gate => exact .gate ..
  | seq _ _ x y => exact .seq x y
  | yes e _ x => exact .yes e x
  | no e _ x => exact .no e x
  | exit e => exact .exit e
  | step e _ _ x y => exact .step e x y
  | call r =>
    rw [SCmd.inline, Cmd.rename_rename]
    exact (h _ _ _ _ _).mpr ⟨_, r⟩

theorem exec_iff (h : Implements f H B) :
    Runs ((p.inline B).rename f) s z t ↔ ∃ c, Exec f H p s z t c := by
  refine ⟨?_, fun ⟨_, r⟩ => r.sound h⟩
  induction p generalizing s z t with
  | nop => intro r; cases r; exact ⟨_, .nop _⟩
  | gate => intro r; cases r; exact ⟨_, .gate ..⟩
  | seq p q x y =>
    intro r
    cases r with
    | seq a b =>
      obtain ⟨_, a'⟩ := x a
      obtain ⟨_, b'⟩ := y b
      exact ⟨_, .seq a' b'⟩
  | test a p q x y =>
    intro r
    cases r with
    | yes e a =>
      obtain ⟨_, a'⟩ := x a
      exact ⟨_, .yes e a'⟩
    | no e b =>
      obtain ⟨_, b'⟩ := y b
      exact ⟨_, .no e b'⟩
  | loop k a p x =>
    induction k generalizing s z t with
    | zero => intro r; cases r with | exit e => exact ⟨_, .exit e⟩
    | succ k y =>
      intro r
      cases r with
      | exit e => exact ⟨_, .exit e⟩
      | step e a b =>
        obtain ⟨_, a'⟩ := x a
        obtain ⟨_, b'⟩ := y b
        exact ⟨_, .step e a' b'⟩
  | call =>
    rw [SCmd.inline, Cmd.rename_rename]
    intro r
    obtain ⟨_, a⟩ := (h _ _ _ _ _).mp r
    exact ⟨_, .call a⟩

/-- Loop checks pay for repeated visits, even to a body with no gates. -/
theorem Exec.bound {k : ℕ}
    (h : ∀ i ρ s z t c, H i ρ s z t c → c ≤ (t+1)*k)
    (r : Exec f H p s z t c) : c ≤ (t+1)*(p.calls*(k+1)) := by
  induction r with
  | nop | gate | exit => exact Nat.zero_le _
  | call r =>
    rw [SCmd.calls, one_mul, Nat.mul_succ]
    have := h _ _ _ _ _ _ r
    omega
  | @seq p q _ _ _ _ _ _ _ _ _ x y =>
    rw [SCmd.calls, Nat.add_mul p.calls q.calls, Nat.mul_add]
    apply Nat.add_le_add (x.trans _) (y.trans _)
    all_goals apply Nat.mul_le_mul_right; omega
  | yes _ _ x =>
    rw [SCmd.calls]
    exact x.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))
  | no _ _ x =>
    rw [SCmd.calls]
    exact x.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))
  | step _ _ _ x y =>
    simp only [SCmd.calls] at y ⊢
    have e := Nat.add_le_add x y
    rw [← Nat.add_mul] at e
    exact e.trans (Nat.mul_le_mul_right _ (by omega))

def closed : Handler A D Empty Empty := fun i => nomatch i

/-- A leaf runs directly with the actual parameter map, even if arguments alias. -/
def leaf (f : A → D) (B : ι → Cmd (P ⊕ A)) : Handler A D ι P :=
  fun i ρ => Exec (f ∘ SCmd.bind ρ) closed (.ofCmd (B i))

theorem leaf_implements (f : A → D) (B : ι → Cmd (P ⊕ A)) :
    Implements f (leaf f B) B := by
  intro i ρ s z t
  have h : Implements (f ∘ SCmd.bind ρ) closed (fun j => nomatch j) :=
    fun j => nomatch j
  simpa only [SCmd.inline_ofCmd, leaf] using
    (exec_iff (p := .ofCmd (B i)) (s := s) (z := z) (t := t) h)

theorem leaf_zero (r : leaf f B (ι := ι) i ρ s z t c) : c = 0 := by
  have e := Exec.bound (k := 0) (fun j => nomatch j) r
  simpa [SCmd.calls_ofCmd] using e

def UniqueCalls (H : Handler A D ι P) :=
  ∀ i ρ s z z' t t' c c', H i ρ s z t c → H i ρ s z' t' c' → z = z' ∧ t = t' ∧ c = c'

theorem Exec.det (h : UniqueCalls H) {s₂ : Store D} {t₂ c₂ : ℕ}
    (h₁ : Exec f H p s z t c) (h₂ : Exec f H p s s₂ t₂ c₂) :
    z = s₂ ∧ t = t₂ ∧ c = c₂ := by
  induction h₁ generalizing s₂ t₂ c₂ with
  | nop => cases h₂; exact ⟨rfl,rfl,rfl⟩
  | gate => cases h₂; exact ⟨rfl,rfl,rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ b
      exact ⟨rfl,rfl,rfl⟩
  | yes ha _ ih =>
    cases h₂ with
    | yes _ b => obtain ⟨rfl,rfl,rfl⟩ := ih b; exact ⟨rfl,rfl,rfl⟩
    | no hb _ => rw [ha] at hb; contradiction
  | no ha _ ih =>
    cases h₂ with
    | yes hb _ => rw [ha] at hb; contradiction
    | no _ b => obtain ⟨rfl,rfl,rfl⟩ := ih b; exact ⟨rfl,rfl,rfl⟩
  | exit ha =>
    cases h₂ with
    | exit => exact ⟨rfl,rfl,rfl⟩
    | step hb _ _ => rw [ha] at hb; contradiction
  | step ha _ _ ih₁ ih₂ =>
    cases h₂ with
    | exit hb => rw [ha] at hb; contradiction
    | step _ a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ b
      exact ⟨rfl,rfl,rfl⟩
  | call a =>
    cases h₂ with
    | call b =>
      obtain ⟨rfl,rfl,rfl⟩ := h _ _ _ _ _ _ _ _ _ a b
      exact ⟨rfl,rfl,rfl⟩

theorem leaf_unique (f : A → D) (B : ι → Cmd (P ⊕ A)) : UniqueCalls (leaf f B) := by
  intro i ρ s z z' t t' c c' a b
  exact Exec.det (fun j => nomatch j) a b

end ATSPCore.Cells
