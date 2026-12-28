import MathProofs.DyadicRank.MomentKeyPlan
import MathProofs.DyadicRank.MomentKeyStack

/-! Charge one event per loop opening, per enumerated item, per
binary split and per terminal call. Reserve a full walk of the
pending frames at each terminal call, even for a rejected role set. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset Tape.Formula Tape.Ram
variable {n : ℕ} {I V J : Type}

structure Ticket (J : Type) where
  expr : Tape.Formula J
  events : ℕ

def loop (s : Finset V) (f : V → Ticket J) : Ticket J :=
  ⟨gather s (fun a => (f a).expr),1+∑ a ∈ s, ((f a).events+1)⟩

def both (a b : Ticket J) : Ticket J :=
  ⟨.node true a.expr b.expr,a.events+b.events+1⟩

variable [DecidableEq I]
variable (E : I → I → Prop)

def draw : Plan n → Finset I → List (Frame n I) → Ticket (I × Fin n)
  | .tip s, A, fs => ⟨MomentShore.tip (fun _ => []) E s A (test E fs),fs.length+1⟩
  | .fork D S l r, A, fs =>
    if A = ∅ then ⟨.lit 1,1⟩ else
    loop A.powerset fun B =>
      let C := A \ B
      loop (univ : Finset (Tuple (palette S B C) B C)) fun a =>
        both (draw l B (⟨D,C,get a⟩::fs)) (draw r C (⟨D,B,get a⟩::fs))

theorem draw_simple (p : Plan n) (A : Finset I) (fs : List (Frame n I)) :
    SimpleFormula (draw E p A fs).expr := by
  induction p generalizing A fs with
  | tip s => exact MomentShore.tip_simple _ _ _ _ _
  | fork D S l r hl hr =>
    rw [draw]
    split
    · exact Or.inr (Or.inl rfl)
    · apply simple_gather
      intro B
      apply simple_gather
      intro a
      exact ⟨hl _ _,hr _ _⟩

end DyadicRank.MomentKey
