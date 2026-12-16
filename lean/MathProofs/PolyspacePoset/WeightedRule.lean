import MathProofs.PolyspacePoset.GuardedPrint

/-! A transition has a residue register and a stack of frames.
Every frame begins with a unary tag. The result is either a
new configuration with a leading zero or the final bit stream. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

abbrev Value (s : Sample) := Word (precision s.n)

def state {n : ℕ} (a : Word n) (r : Strip) := false::(wordFields a++r)

abbrev Action := (s : Sample) → Value s → Strip → Strip → Prop

def Compiles (r : Action) : Prop :=
  ∀ (X : Type) {W : Scope X} {s : X → Sample} {a : ∀ i, Value (s i)} {u v : X → Strip},
    Makes W (fun i => (s i).n) → Marked W (fun i => bits (a i)) →
    AtField W u → (∀ i, r (s i) (a i) (u i) (v i)) → Marked W v

variable {X : Type} {W : Scope X} {s : X → Sample} {a : ∀ i, Value (s i)}
  {u v : X → Strip}

theorem print_state {n : X → ℕ} {a : ∀ i, Word (n i)} (p : Marked W (fun i => bits (a i))) (q : Marked W u) :
    Marked W (fun i => state (a i) (u i)) :=
  ((marked_fields p).cat q).cons false

def Handles (r : ℕ → Action) : Prop :=
  ∀ (X : Type) {W : Scope X} {s : X → Sample} {a : ∀ i, Value (s i)} {u v : X → Strip} {k : X → ℕ},
    Makes W (fun i => (s i).n) → Marked W (fun i => bits (a i)) →
    AtField W u → Makes W k → (∀ i, r (k i) (s i) (a i) (u i) (v i)) → Marked W v

theorem only_rule {r : Action} (p : Compiles r) : Handles (fun _ => r) :=
  by
    intro X W s a u v k m b t _ h
    exact p X (s := s) (a := a) m b t h

theorem add_rule (j : ℕ) {r : Action} {f : ℕ → Action} (p : Compiles r) (q : Handles f) :
    Handles (fun k => if k = j then r else f k) := by
  intro X W s a u v k m b t g h
  dsimp only at h
  apply guarded (g.matchesNat (.const W j)) (fun i => k i = j) (by intro x; by_cases e : k x = j <;> simp [Bool.toNat,same_iff,e])
  · let e := @Subtype.val X (fun i => k i = j)
    have d := subset W e
    exact p _ (s := s ∘ e) (a := fun i => a (e i)) (m.pull d) (PrintsAt.pull b d)
      (field_pull t d) (fun i => by have z := h i.val; rw [ite_eq_left i.property] at z; exact z)
  · let e := @Subtype.val X (fun i => k i ≠ j)
    have d := subset W e
    exact q _ (s := s ∘ e) (a := fun i => a (e i)) (m.pull d) (PrintsAt.pull b d)
      (field_pull t d) (g.pull d) (fun i => by
        have z := h i.val
        rw [ite_eq_right i.property] at z
        exact z)

end Weighted

end PolyspacePoset.Store.Physical.Builder
