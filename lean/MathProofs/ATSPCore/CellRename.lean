import MathProofs.ATSPCore.CellMachine

/-! Rename the cells of a command along an injective map. The renamed
command follows the original run on the renamed cells, in the same number
of steps, and leaves every other cell alone. Commands proved on their own
cell types can therefore share one larger store. -/
namespace ATSPCore.Cells

variable {A B : Type}

/-- Apply `f` to every cell that the command mentions. -/
def Cmd.rename (f : A → B) : Cmd A → Cmd B
  | .nop => .nop
  | .gate g a b c => .gate g (f a) (f b) (f c)
  | .seq p q => .seq (p.rename f) (q.rename f)
  | .test a p q => .test (f a) (p.rename f) (q.rename f)
  | .loop k a p => .loop k (f a) (p.rename f)

@[simp] lemma size_rename (f : A → B) (p : Cmd A) : (p.rename f).size = p.size := by
  induction p with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [Cmd.rename,Cmd.size,ihp,ihq]
  | test a p q ihp ihq => simp only [Cmd.rename,Cmd.size,ihp,ihq]
  | loop k a p ih => simp only [Cmd.rename,Cmd.size,ih]

lemma uses_rename {f : A → B} {Q : B → Prop} {p : Cmd A} (h : p.Uses fun a => Q (f a)) :
    (p.rename f).Uses Q := by
  induction p with
  | nop => trivial
  | gate g a b c => exact h
  | seq p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | test a p q ihp ihq => exact ⟨h.1,ihp h.2.1,ihq h.2.2⟩
  | loop k a p ih => exact ⟨h.1,ih h.2⟩

lemma into_rename {f : A → B} {Q : B → Prop} {p : Cmd A} (h : p.Into fun a => Q (f a)) :
    (p.rename f).Into Q := by
  induction p with
  | nop => trivial
  | gate g a b c => exact h
  | seq p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | test a p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | loop k a p ih => exact ih h

variable [DecidableEq A] [DecidableEq B]

/-- The renamed command mentions the renamed cells. -/
lemma cells_rename (f : A → B) (p : Cmd A) : (p.rename f).cells = p.cells.image f := by
  induction p with
  | nop => rfl
  | gate g a b c => simp [Cmd.rename,Cmd.cells,Finset.image_insert]
  | seq p q ihp ihq => simp [Cmd.rename,Cmd.cells,ihp,ihq,Finset.image_union]
  | test a p q ihp ihq => simp [Cmd.rename,Cmd.cells,ihp,ihq,Finset.image_union,Finset.image_insert]
  | loop k a p ih => simp [Cmd.rename,Cmd.cells,ih,Finset.image_insert]

/-- The renamed command runs on any store whose renamed cells hold the original store. -/
theorem Runs.rename {f : A → B} (hf : Function.Injective f) {p : Cmd A} {s s' : Store A}
    {t : ℕ} (h : Runs p s s' t) :
    ∀ S : Store B, (∀ x, S (f x) = s x) →
      ∃ S', Runs (p.rename f) S S' t ∧ (∀ x, S' (f x) = s' x) ∧
        ∀ z, (∀ x, f x ≠ z) → S' z = S z := by
  induction h with
  | nop s => exact fun S hS => ⟨S,.nop S,hS,fun _ _ => rfl⟩
  | gate g a b c s =>
    intro S hS
    refine ⟨_,Runs.gate g (f a) (f b) (f c) S,fun x => ?_,fun z hz =>
      Function.update_of_ne (hz c).symm ..⟩
    by_cases e : x = c
    · subst e
      rw [Function.update_self,Function.update_self,hS,hS]
    rw [Function.update_of_ne (hf.ne e),Function.update_of_ne e,hS]
  | seq _ _ ih₁ ih₂ =>
    intro S hS
    obtain ⟨S₁,r₁,e₁,k₁⟩ := ih₁ S hS
    obtain ⟨S₂,r₂,e₂,k₂⟩ := ih₂ S₁ e₁
    exact ⟨S₂,r₁.seq r₂,e₂,fun z hz => (k₂ z hz).trans (k₁ z hz)⟩
  | yes ha _ ih =>
    intro S hS
    obtain ⟨S',r,e,k⟩ := ih S hS
    exact ⟨S',.yes (by rw [hS,ha]) r,e,k⟩
  | no ha _ ih =>
    intro S hS
    obtain ⟨S',r,e,k⟩ := ih S hS
    exact ⟨S',.no (by rw [hS,ha]) r,e,k⟩
  | exit ha =>
    intro S hS
    exact ⟨S,.exit (by rw [hS,ha]),hS,fun _ _ => rfl⟩
  | step ha _ _ ih₁ ih₂ =>
    intro S hS
    obtain ⟨S₁,r₁,e₁,k₁⟩ := ih₁ S hS
    obtain ⟨S₂,r₂,e₂,k₂⟩ := ih₂ S₁ e₁
    exact ⟨S₂,.step (by rw [hS,ha]) r₁ r₂,e₂,fun z hz => (k₂ z hz).trans (k₁ z hz)⟩

end ATSPCore.Cells
