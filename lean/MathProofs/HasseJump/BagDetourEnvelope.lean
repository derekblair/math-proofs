import MathProofs.HasseJump.BagDetourCandidate
import MathProofs.HasseJump.BagProfilePivot

/-! # A relation closed under choosing a pivot

The region and all its contacts may use edges of the relation.
This stronger form permits splitting along a clique.
-/

namespace HasseJump.Frontier.Detour
open Finset Exact.Completion

variable {n : ℕ}

structure Envelope (G : Fin n → Fin n → Bool) (k : ℕ) (H : Fin n → Fin n → Prop) : Prop where
  contains : ∀ x y, G x y = true → H x y
  sym : ∀ x y, H x y → H y x
  small : ∀ {B : Area n}, CliqueOn H B → B.card ≤ k+1
  pivot : ∀ {C B : Area n}, ConnectedSet H C → C.Nonempty → CliqueOn H B →
    (∀ b ∈ B, ∃ z ∈ C, H z b) → ∃ z ∈ C, CliqueOn H (insert z B)

def Rigid (H : Fin n → Fin n → Prop) (S : Area n) (f : Fin n → Bool) :=
  ∀ u v, H u v → u ∉ S → v ∉ S → f u = f v

def Stable (G : Fin n → Fin n → Bool) (H : Fin n → Fin n → Prop) :=
  ∀ (S : Area n) (f : Fin n → Bool), CliqueOn H S →
    Rigid (fun x y => G x y = true) S f → Rigid H S f

end HasseJump.Frontier.Detour
