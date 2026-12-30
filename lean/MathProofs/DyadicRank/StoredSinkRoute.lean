import MathProofs.DyadicRank.StoredSinkPrepare
import MathProofs.DyadicRank.StoredBuildBlockMove

/-! A relocatable producer is indexed by its reference instruction
stream. It takes a naming map as an argument. Relocation composes
that map and does not rewrite a buffer of previously emitted gates. -/
noncomputable section
namespace DyadicRank.StoredSink
open Tape (Gate Code)
open StoredBuild.Block (move moveGate)
open StoredNumber (Reg)
variable {I J U : Type}

structure Driver (ps : Code I) where
  run : {n p k t : ℕ} → ℕ → (I → Reg n p k) → State t → State t
  sound : ∀ {n p k t : ℕ} (A : ℕ) (f : I → Reg n p k) (x : State t),
    run A f x = drain A (move f ps) x

namespace Driver
variable {ps qs : Code I}

def nil (I : Type) : Driver ([] : Code I) where
  run _ _ x := x
  sound _ _ _ := rfl

def cons (i : I) (g : Gate I) (v : Driver ps) : Driver ((i,g)::ps) where
  run A f x := v.run A f (send A (f i) (moveGate f g) x)
  sound A f x := v.sound A f (send A (f i) (moveGate f g) x)

def append (v : Driver ps) (w : Driver qs) : Driver (ps ++ qs) where
  run A f x := w.run A f (v.run A f x)
  sound := by
    intro n p k t A f x
    rw [v.sound,w.sound]
    simp only [move,List.map_append,drain_append]

theorem move_comp (f : I → J) (g : J → U) (ps : Code I) :
    move g (move f ps) = move (g ∘ f) ps := by
  induction ps with
  | nil => rfl
  | cons op ps ih =>
    obtain ⟨i,a⟩ := op
    have h : moveGate g (moveGate f a) = moveGate (g ∘ f) a := by cases a <;> rfl
    simp only [move,List.map_cons] at ih ⊢
    rw [ih,h]
    rfl

def route (v : Driver ps) (f : I → J) : Driver (move f ps) where
  run A g x := v.run A (g ∘ f) x
  sound := by
    intro n p k t A g x
    rw [v.sound,move_comp]

theorem move_id (ps : Code I) : move id ps = ps := by
  induction ps with
  | nil => rfl
  | cons op ps ih =>
    obtain ⟨i,g⟩ := op
    have h : moveGate id g = g := by cases g <;> rfl
    simp only [move,List.map_cons] at ih ⊢
    rw [h,ih]
    rfl

end Driver
end DyadicRank.StoredSink
