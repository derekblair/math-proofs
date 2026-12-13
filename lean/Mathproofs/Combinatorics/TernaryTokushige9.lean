import Mathproofs.Combinatorics.TernaryTokushige9Shapes
import Mathproofs.Combinatorics.TernaryTokushige7BankFacts

/-!
# Tokushige's problem for k = 9: accepted 1D envelope shapes and remaining gap

`TokushigeProblem.Statement 9` asks, for all `u₁, …, u₂₈ ∈ 𝔽₃²⁸`, for a word `w` with
`g(uᵢ, w) < i` for every `i`. Here it is proved for every centre sequence whose first three
centres have a nine-type profile (`TokushigeProduct.profile`) of one of the 136 accepted 1D
envelope shapes (`acceptedShapes9`), as well as any coalescing of the nine types into blocks
whose block shape is accepted and whose balanced phases satisfy `FirstBands 9`:

* `statement9_accepted`: if `shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes9`, a good word
  exists. By a direct count outside Lean, these 136 shapes cover 253,638 of the 30,260,340 raw
  profiles of size 28.
* `statement9_blocks`: the same for a valid coalescing `(β, φ)` of types into blocks.
* `statement9_iff_remaining`: `Statement 9` is equivalent to `Remaining9`, the same statement
  restricted to centre sequences whose profile shape is not in `acceptedShapes9`.

Each accepted shape is verified by a kernel-checked 1D adjoint upper-envelope chain
(`TernaryTokushige9Shapes`, `TernaryTokushige1DEnv`) reusing the already-verified base-`2^36`
one-colour banks `Tokushige7.bankOf7` (`s = 1..22`, `Tokushige7.bankFacts_all`).
-/

namespace Tokushige9

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks
open Tokushige7 Tokushige1DEnv

/-- **Statement 9 for the 136 accepted 1D envelope shapes.** -/
theorem statement9_accepted (u : Fin 28 → Word) (hu : ∀ j, (u j).length = 28)
    (hacc : shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes9) :
    ∃ w : Word, w.length = 28 ∧ ∀ j : Fin 28, g3 28 (u j) w < 3 * (j.val + 1) :=
  statement_of_env1DCerts 9 (by decide) bankOf7 bankFacts_all winKernels9 winKernels9_eq
    accepted9 accepted9_ok u hu (acceptedShapes9_eq ▸ hacc)

/-- **Statement 9 for a coalescing into blocks of an accepted 1D envelope shape.** -/
theorem statement9_blocks (u : Fin 28 → Word) (hu : ∀ j, (u j).length = 28)
    (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat)
    (hacc : shapeOf (blockSize (profile (u 0) (u 1) (u 2)) β) ∈ acceptedShapes9)
    (hband : FirstBands 9 (profile (u 0) (u 1) (u 2)) β
      (fun b => balVec (blockSize (profile (u 0) (u 1) (u 2)) β b) (φ b))) :
    ∃ w : Word, w.length = 28 ∧ ∀ j : Fin 28, g3 28 (u j) w < 3 * (j.val + 1) :=
  statement_of_env1DBlocks 9 (by decide) bankOf7 bankFacts_all winKernels9 winKernels9_eq
    accepted9 accepted9_ok u hu β φ (acceptedShapes9_eq ▸ hacc) hband

/-- A profile of size 28 is certified by the 136 1D envelope shapes either directly or via a valid
coalescing of its types. -/
def Certified9 (n : Fin 9 → Nat) : Prop :=
  shapeOf n ∈ acceptedShapes9 ∨
    ∃ (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat), shapeOf (blockSize n β) ∈ acceptedShapes9 ∧
      FirstBands 9 n β (fun b => balVec (blockSize n β b) (φ b))

/-- **Statement 9 for certified profiles.** -/
theorem statement9_certified (u : Fin 28 → Word) (hu : ∀ j, (u j).length = 28)
    (h : Certified9 (profile (u 0) (u 1) (u 2))) :
    ∃ w : Word, w.length = 28 ∧ ∀ j : Fin 28, g3 28 (u j) w < 3 * (j.val + 1) := by
  rcases h with h | ⟨β, φ, hacc, hband⟩
  · exact statement9_accepted u hu h
  · exact statement9_blocks u hu β φ hacc hband

/-- The part of Statement 9 not proved here: the centre sequences whose profile shape is not
among the 136 accepted 1D envelope shapes. -/
def Remaining9 : Prop :=
  ∀ u : Fin 28 → Word, (∀ j, (u j).length = 28) →
    shapeOf (profile (u 0) (u 1) (u 2)) ∉ acceptedShapes9 →
    ∃ w : Word, w.length = 28 ∧ ∀ j : Fin 28, g3 28 (u j) w < 3 * (j.val + 1)

/-- **The exact remaining gap for k = 9** relative to the 136 accepted 1D envelope shapes. -/
theorem statement9_iff_remaining : Statement 9 ↔ Remaining9 := by
  unfold Statement Remaining9
  constructor
  · intro h u hu _
    exact h u hu
  · intro h u hu
    by_cases hacc : shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes9
    · exact statement9_accepted u hu hacc
    · exact h u hu hacc

end Tokushige9

#print axioms Tokushige9.statement9_accepted
#print axioms Tokushige9.statement9_blocks
#print axioms Tokushige9.statement9_certified
#print axioms Tokushige9.statement9_iff_remaining
