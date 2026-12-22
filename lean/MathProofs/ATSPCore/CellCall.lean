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

end ATSPCore.Cells
