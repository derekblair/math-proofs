import MathProofs.DyadicRank.StoredDagProfile
import MathProofs.DyadicRank.PairAlphabet

/-! The shared compiler introduces only one new literal, the unit
for the final copy. Three residue codes suffice for the pair sieve. -/
noncomputable section
namespace DyadicRank.StoredDag
open Tape Tape.Ram
open Sieve.Pinned (circuit pair_simple)
open scoped Classical
variable {I : Type}

theorem simple_once (U s : Finset (Formula I)) (a : Formula I) (g : Gate (Space U))
    (h : Simple g) : SimpleCode (once U s a g) := by
  unfold once
  split
  · simp [SimpleCode]
  · exact SimpleCode.single _ _ h

theorem simple_body (U s : Finset (Formula I)) (a : Formula I) (h : SimpleFormula a) :
    SimpleCode (emit U a s) := by
  induction a generalizing s with
  | leaf i => simp [emit,SimpleCode]
  | lit z => rw [emit]; exact simple_once _ _ _ _ h
  | node m a b ia ib =>
    rw [SimpleFormula] at h
    rw [emit]
    refine (ia _ h.1).append ((ib _ h.2).append (simple_once _ _ _ _ ?_))
    cases m <;> exact True.intro

theorem simple_compile (a : Formula I) (h : SimpleFormula a) : SimpleCode (compile a) := by
  unfold compile
  refine (simple_body _ _ _ h).append ?_
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact Or.inr (Or.inl rfl)
  · rw [List.mem_singleton.mp ht]
    exact True.intro

theorem simple_sites {n : ℕ} (N : Fin n → List (Fin n)) (p : ℕ) :
    SimpleCode (program (circuit N p)).code :=
  simple_compile _ (simple_gather _ _ (pair_simple N p))

end DyadicRank.StoredDag
