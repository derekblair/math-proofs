import MathProofs.DyadicRank.StoredJetLeaf

/-! A correctness target for a single weight-independent program.
Testing it on a marked dual input recovers precisely the corresponding
signed pin. This identity does not implement or size a program. -/
noncomputable section
namespace DyadicRank.StoredJet
open Finset TrivSqZeroExt Sieve.Pinned
variable {n p : ℕ}

def contract (q : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (R : ℕ) (v : Role p × Fin n → DualNumber (ZMod q)) :=
  eliminate p (mids v) (leaf q o N R v)

theorem contract_eq (q : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (hn : ∀ x, x ∉ N x) (hg : q.Coprime (Sparse.common N (depth o) o.vertices))
    (R : ℕ) (v : Role p × Fin n → DualNumber (ZMod q)) :
    contract q o N R v = ∑ x, ∑ y, ∑ f : Fin p → Fin n, term N v x y f :=
  literal N v _ (leaf_eq q o N hn hg R v)

theorem pin (q : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (hn : ∀ x, x ∉ N x) (hg : q.Coprime (Sparse.common N (depth o) o.vertices))
    (R : ℕ) (w : Rows n p) (j : Role p × Fin n) :
    (contract q o N R (Tape.jet (weights (ZMod q) w) (Tape.mark (weights (ZMod q) w) j))).snd =
      (entry N w j.1 j.2 : ZMod q) := by
  obtain ⟨s,a⟩ := j
  rw [contract_eq q o N hn hg,entry]
  simp only [snd_sum,term_jet,term_cast,Int.cast_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun f _ => ?_
  split <;> simp

end DyadicRank.StoredJet
