import Mathproofs.Combinatorics.TernaryTokushige8Shapes
import Mathproofs.Combinatorics.TernaryTokushige7BankFacts

/-!
# Tokushige's problem for k = 8: accepted 1D envelope shapes and remaining gap

`TokushigeProblem.Statement 8` asks, for all `u₁, …, u₂₅ ∈ 𝔽₃²⁵`, for a word `w` with
`g(uᵢ, w) < i` for every `i`. Here it is proved for every centre sequence whose first three
centres have a nine-type profile (`TokushigeProduct.profile`) of one of the 180 accepted 1D
envelope shapes (`acceptedShapes8`), as well as any coalescing of the nine types into blocks
whose block shape is accepted and whose balanced phases satisfy `FirstBands 8`:

* `statement8_accepted`: if `shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes8`, a good word
  exists. By a direct count outside Lean, these 180 shapes cover 450,288 of the 13,884,156 raw
  profiles of size 25.
* `statement8_blocks`: the same for a valid coalescing `(β, φ)` of types into blocks.
* `statement8_iff_remaining`: `Statement 8` is equivalent to `Remaining8`, the same statement
  restricted to centre sequences whose profile shape is not in `acceptedShapes8`.

Each accepted shape is verified by a kernel-checked 1D adjoint upper-envelope chain
(`TernaryTokushige8Shapes`, `TernaryTokushige1DEnv`) reusing the already-verified base-`2^36`
one-colour banks `Tokushige7.bankOf7` (`s = 1..22`, `Tokushige7.bankFacts_all`).
-/

namespace Tokushige8

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks
open Tokushige7 Tokushige1DEnv

/-- **Statement 8 for the 180 accepted 1D envelope shapes.** -/
theorem statement8_accepted (u : Fin 25 → Word) (hu : ∀ j, (u j).length = 25)
    (hacc : shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes8) :
    ∃ w : Word, w.length = 25 ∧ ∀ j : Fin 25, g3 25 (u j) w < 3 * (j.val + 1) :=
  statement_of_env1DCerts 8 (by decide) bankOf7 bankFacts_all winKernels8 winKernels8_eq
    accepted8 accepted8_ok u hu (acceptedShapes8_eq ▸ hacc)

/-- **Statement 8 for a coalescing into blocks of an accepted 1D envelope shape.** -/
theorem statement8_blocks (u : Fin 25 → Word) (hu : ∀ j, (u j).length = 25)
    (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat)
    (hacc : shapeOf (blockSize (profile (u 0) (u 1) (u 2)) β) ∈ acceptedShapes8)
    (hband : FirstBands 8 (profile (u 0) (u 1) (u 2)) β
      (fun b => balVec (blockSize (profile (u 0) (u 1) (u 2)) β b) (φ b))) :
    ∃ w : Word, w.length = 25 ∧ ∀ j : Fin 25, g3 25 (u j) w < 3 * (j.val + 1) :=
  statement_of_env1DBlocks 8 (by decide) bankOf7 bankFacts_all winKernels8 winKernels8_eq
    accepted8 accepted8_ok u hu β φ (acceptedShapes8_eq ▸ hacc) hband

/-- A profile of size 25 is certified by the 180 1D envelope shapes either directly or via a valid
coalescing of its types. -/
def Certified8 (n : Fin 9 → Nat) : Prop :=
  shapeOf n ∈ acceptedShapes8 ∨
    ∃ (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat), shapeOf (blockSize n β) ∈ acceptedShapes8 ∧
      FirstBands 8 n β (fun b => balVec (blockSize n β b) (φ b))

/-- **Statement 8 for certified profiles.** -/
theorem statement8_certified (u : Fin 25 → Word) (hu : ∀ j, (u j).length = 25)
    (h : Certified8 (profile (u 0) (u 1) (u 2))) :
    ∃ w : Word, w.length = 25 ∧ ∀ j : Fin 25, g3 25 (u j) w < 3 * (j.val + 1) := by
  rcases h with h | ⟨β, φ, hacc, hband⟩
  · exact statement8_accepted u hu h
  · exact statement8_blocks u hu β φ hacc hband

/-- The part of Statement 8 not proved here: the centre sequences whose profile shape is not
among the 180 accepted 1D envelope shapes. -/
def Remaining8 : Prop :=
  ∀ u : Fin 25 → Word, (∀ j, (u j).length = 25) →
    shapeOf (profile (u 0) (u 1) (u 2)) ∉ acceptedShapes8 →
    ∃ w : Word, w.length = 25 ∧ ∀ j : Fin 25, g3 25 (u j) w < 3 * (j.val + 1)

/-- **The exact remaining gap for k = 8** relative to the 180 accepted 1D envelope shapes. -/
theorem statement8_iff_remaining : Statement 8 ↔ Remaining8 := by
  unfold Statement Remaining8
  constructor
  · intro h u hu _
    exact h u hu
  · intro h u hu
    by_cases hacc : shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes8
    · exact statement8_accepted u hu hacc
    · exact h u hu hacc

end Tokushige8

#print axioms Tokushige8.statement8_accepted
#print axioms Tokushige8.statement8_blocks
#print axioms Tokushige8.statement8_certified
#print axioms Tokushige8.statement8_iff_remaining
