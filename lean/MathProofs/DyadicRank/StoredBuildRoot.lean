import MathProofs.DyadicRank.StoredBuildTree
import MathProofs.DyadicRank.StoredBuildTreeSize
import MathProofs.DyadicRank.StoredBuildSieveRoot
import MathProofs.DyadicRank.StoredBuildBlockProgram
import MathProofs.DyadicRank.StoredFastLiteral

/-! The generator needs no rank oracle, pivot certificates, walk
reference, input weights or candidate search. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Route (Input)
open StoredJet (Site)
open Sieve.Pinned (middleInputs)
open StoredCut (grow price spend multiplier)
variable {n p b : ℕ} {N : Input n}

def build (o : Order (Fin n)) (N : Input n) (p b : ℕ) (q : Radix.PrimeTape.Entry) :
    Block (Site n p) :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  sieve p (middleInputs n p) fun zs =>
    tree q.val b N zs (depth o) o.vertices 0 (fun _ => [])

def family (o : Order (Fin n)) (N : Input n) (p _r b : ℕ) : StoredJet.Family n p :=
  fun q => (build o N p b q).program

theorem rank_independent (o : Order (Fin n)) (N : Input n) (p r r' b : ℕ) :
    family o N p r b = family o N p r' b := rfl

theorem literal (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (p r : ℕ)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    StoredFast.Literal q.val N (family o N p r b q) := by
  let : Fact q.val.Prime := ⟨q.property⟩
  intro v
  change StoredSynth.result (build o N p b q).program v = _
  rw [Block.program_eq,build]
  refine sieve_literal N v _ (fun zs => ?_)
  have he : Outside N v o.vertices.toFinset 0 (fun _ => []) := by
    rw [o.covers]
    intro z
    refine ⟨le_rfl,?_⟩
    intro x _ y _
    simp [Hier.entry,readCols,walk]
  rw [tree_eq hq N v zs (depth o) o.vertices 0 (fun _ => []) o.nodup (Nat.le_pow_clog (by decide) _) he,
    o.covers,pairs_eq hn]

def allowance (o : Order (Fin n)) (N : Input n) (p b : ℕ) :=
  spend N (price N (6*b+1) (grow p 2)) p (depth o) o.vertices 0

theorem build_spec (o : Order (Fin n)) (N : Input n) (p b : ℕ) (q : Radix.PrimeTape.Entry) :
    (build o N p b q).Simple ∧
      (build o N p b q).cost ≤ (4*allowance o N p b+1)*multiplier p := by
  let : Fact q.val.Prime := ⟨q.property⟩
  unfold build allowance
  refine sieve_bound _ (fun zs hl hz => ?_)
  exact tree_spec q.val b N zs hl hz (depth o) o.vertices 0 0 (fun _ => []) le_rfl
    (fun _ _ _ h => (List.not_mem_nil h).elim)

end DyadicRank.StoredBuild
