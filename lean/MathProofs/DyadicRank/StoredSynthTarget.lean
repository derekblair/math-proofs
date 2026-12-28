import MathProofs.DyadicRank.StoredSynthEmit
import MathProofs.DyadicRank.WalkLayout

/-! Use the discovered forest both to evaluate the target and
to supply code directly when the pair program fits. The walk
buckets already give explicit orders for all finite sums. -/
namespace DyadicRank.StoredSynth
open Tape Tape.Formula Tape.Ram
open Sieve.Pinned (circuit value_circuit)
open Sieve.Pinned.Discovery (trees)
open StoredJet (Program Site)
variable {R : Type} [CommRing R] {n p : ℕ}

def target (N : Fin n → List (Fin n)) (p : ℕ) : Formula (Site n p) :=
  collect id (trees p (Sieve.Pinned.Discovery.discover N p).1)

theorem target_eq (N : Fin n → List (Fin n)) (v : Site n p → R) :
    value v (target N p) = value v (circuit N p) :=
  (Sieve.Pinned.Discovery.discover_spec N p).value v

theorem target_size (N : Fin n → List (Fin n)) (p : ℕ) :
    (target N p).size = (circuit N p).size := by
  rw [target,size_collect,circuit,size_gather]
  exact congrArg (1+·) ((Sieve.Pinned.Discovery.discover_spec N p).fold (fun f => f.size+1)
    (fun _ _ e => congrArg Nat.succ e.length))

theorem target_simple (N : Fin n → List (Fin n)) (p : ℕ) : SimpleFormula (target N p) :=
  (collect_simple_iff id _).mpr fun f hf => ((Sieve.Pinned.Discovery.discover_spec N p).bounds f hf).2.2

def baseline (N : Fin n → List (Fin n)) (p : ℕ) : Program n p :=
  let f := target N p
  let k := f.peak
  ⟨k,emitTo k f 0 []⟩

theorem baseline_eq (N : Fin n → List (Fin n)) (v : Site n p → R) :
    result (baseline N p) v = StoredCut.polynomial N p R v := by
  let f := target N p
  rw [StoredCut.apply_poly,← value_circuit,← target_eq]
  simp only [result,baseline,emitTo_eq,List.append_nil]
  exact (emit_spec f.peak f 0 (initial f.peak v) (Nat.zero_add _).le).1

theorem baseline_spec (N : Fin n → List (Fin n)) (p : ℕ) :
    let P := baseline N p
    SimpleCode P.code ∧ P.code.length = (circuit N p).size ∧ P.k+1 ≤ P.code.length := by
  simp only [baseline,emitTo_eq,List.append_nil,emit_length]
  exact ⟨simple_emit _ _ _ (target_simple N p),target_size N p,scratch _⟩

end DyadicRank.StoredSynth
