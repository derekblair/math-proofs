import MathProofs.DyadicRank.StoredBuildSieveSize
import MathProofs.DyadicRank.StoredCutPolynomial

/-! The leaf builder receives only expressions indexed by vertices.
Its agreement with the independent-role sum implies literal semantics
for every assignment, including assignments over dual numbers. -/
namespace DyadicRank.StoredBuild
open Tape Tape.Formula Tape.Ram
open StoredJet (Site literal)
open StoredCut (grow multiplier leafSum polynomial apply_poly)
open Sieve.Pinned (middleInputs)
variable {n p L : ℕ} {R : Type} [CommRing R]

theorem sieve_literal (N : Route.Input n) (v : Site n p → R)
    (F : List (Fin n → Formula (Site n p)) → Block (Site n p))
    (hf : ∀ zs, Block.eval v (F zs) = leafSum N v (zs.map fun z x => value v (z x))) :
    Block.eval v (sieve p (middleInputs n p) F) = polynomial N p R v := by
  rw [sieve_eval v p _ F (leafSum N v) hf,apply_poly]
  exact literal N v (leafSum N v) (fun _ => rfl)

theorem sieve_bound (F : List (Fin n → Formula (Site n p)) → Block (Site n p))
    (hf : ∀ zs, zs.length ≤ p →
      (∀ z ∈ zs, ∀ x, SimpleFormula (z x) ∧ (z x).size ≤ grow p 2) →
      (F zs).Simple ∧ (F zs).cost ≤ L) :
    (sieve p (middleInputs n p) F).Simple ∧
      (sieve p (middleInputs n p) F).cost ≤ (L+1)*multiplier p :=
  sieve_spec (a := 2) p (middleInputs n p) F (fun _ _ => ⟨True.intro,le_rfl⟩)
    (le_refl (grow p 2)) hf

end DyadicRank.StoredBuild
