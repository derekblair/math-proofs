import MathProofs.DyadicRank.StoredJetPins
import MathProofs.DyadicRank.PairRecovery

/-! A tape can share registers and overwrite old products. Its only
semantic obligation is at the output register, on dual inputs with a
blank scratch file. No condition on other registers at exit is needed. -/
noncomputable section
namespace DyadicRank.StoredJet
open Sieve.Pinned (Role Rows weights entry circuit value_circuit)
open Tape (Code run stacked jet mark stacked_spec profile_entry)
open Tape.Formula (File slot initial)
variable {n p q R : ℕ} {o : Order (Fin n)} {N : Fin n → List (Fin n)}

abbrev Site (n p : ℕ) := Role p × Fin n

structure Program (n p : ℕ) where
  k : ℕ
  code : Code (File (Site n p) k)

def Implements (q : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (R : ℕ) (P : Program n p) :=
  ∀ v : Site n p → DualNumber (ZMod q),
    run P.code (initial P.k v) (slot (Site n p) P.k 0) = contract q o N R v

def reference (N : Fin n → List (Fin n)) (p : ℕ) : Program n p :=
  let a := circuit N p
  ⟨a.peak,a.emit a.peak 0⟩

theorem reference_length (N : Fin n → List (Fin n)) (p : ℕ) :
    (reference N p).code.length = (circuit N p).size :=
  Tape.Formula.emit_length _ _ _

theorem reference_ok [Fact q.Prime] (hn : ∀ x, x ∉ N x)
    (hg : q.Coprime (Sparse.common N (depth o) o.vertices)) (R p : ℕ) :
    Implements q o N R (reference N p) := by
  intro v
  let a := circuit N p
  rw [contract_eq q o N hn hg,← value_circuit]
  exact (Tape.Formula.emit_spec a.peak a 0 (initial a.peak v) (Nat.zero_add _).le).1

theorem scaled [Fact q.Prime] {P : Program n p} (hn : ∀ x, x ∉ N x)
    (hg : q.Coprime (Sparse.common N (depth o) o.vertices))
    (hP : Implements q o N R P) (w : Rows n p) (i : Site n p) :
    let x := weights (ZMod q) w
    let y := stacked (slot (Site n p) P.k 0) P.code (initial P.k x)
    x i * y.2.1 (.inl i) = (entry N w i.1 i.2 : ZMod q) := by
  let x := weights (ZMod q) w
  let u := initial P.k x
  have he : jet u (mark u (.inl i)) = initial P.k (jet x (mark x i)) := by
    funext j
    cases j <;> apply TrivSqZeroExt.ext <;> simp [u,initial,jet,mark]
  change u (.inl i) * (stacked (slot (Site n p) P.k 0) P.code u).2.1 (.inl i) = _
  rw [(stacked_spec _ _ _).2.1,profile_entry,he,hP _]
  exact pin q o N hn hg R w i

end DyadicRank.StoredJet
