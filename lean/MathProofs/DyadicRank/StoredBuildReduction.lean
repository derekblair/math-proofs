import MathProofs.DyadicRank.StoredBuildCorrectionCost
import MathProofs.DyadicRank.StoredBuildJoinRun
import MathProofs.DyadicRank.StoredPhysicalSource

/-! The sole supplied program may use any simple instructions
and need only a product of independent sums, with distinct endpoints. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset
open Route (Input)
open MomentLocal (quota quota_base)
open StoredJet (Site Program ends restrictRow)
open Radix.PrimeTape (Entry)
variable {n p r b H : ℕ} {N : Input n}

theorem free_rows {V I : Type} (j : ℕ) (w : StoredChain.Inputs V I j) :
    freeRows j w = List.ofFn w := by
  induction j with
  | zero => simp [freeRows]
  | succ j ih => rw [freeRows,List.ofFn_succ,ih]

theorem free_eq {K : Type} [CommRing K] (N : Input n) (v : Site n p → K) :
    freeTerm N v = ∑ x, ∑ y, ends v x y *
      ∏ i : Fin p, ∑ a, restrictRow (Sieve.Pinned.allowed N x y) (fun z => v (.inr i,z)) a := by
  simp only [freeTerm,free_rows,StoredCut.leafSum,StoredJet.independent,List.map_ofFn,
    Fin.prod_ofFn,Function.comp_apply,Sieve.Pinned.middleInputs,Tape.Formula.value]

def Independent (N : Input n) (L q : ℕ) (P : Program n p) :=
  (∀ v : Site n p → DualNumber (ZMod q), StoredSynth.result P v = freeTerm N v) ∧
    Tape.Ram.SimpleCode P.code ∧ P.code.length ≤ L ∧ P.k+1 ≤ L

theorem reduce_free (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ht : p ≤ 11) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Entry) (hq : q.val ≤ 2^b) (P : Program n p)
    (hf : Independent N (quota n (Arena.entries N) r p * H) q.val P) :
    StoredPhysical.Valid N (quota n (Arena.entries N) r p * (coefficient (depth o) p b + H + 1))
      q.val (joinTape P (correction o N p b q)) := by
  have hu := (Nat.succ_pos n).trans_le (quota_base n (Arena.entries N) hr hp).1
  obtain ⟨hs,hc⟩ := correction_spec o hr hp ht ha b q
  obtain ⟨hv,htape,hl,hk⟩ := hf
  obtain ⟨ht',he,he'⟩ := join_spec P _ htape hs
  refine ⟨?_,ht',?_,?_⟩
  · intro v
    exact (join_eq P _ v).trans ((congrArg (· + _) (hv v)).trans (correction_eq o hn q hq v))
  · rw [he,Nat.mul_add,Nat.mul_add,mul_one]
    omega
  · rw [he',Nat.mul_add,Nat.mul_add,mul_one]
    omega

end DyadicRank.StoredBuild
