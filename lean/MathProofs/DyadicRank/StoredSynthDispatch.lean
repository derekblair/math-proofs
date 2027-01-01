import MathProofs.DyadicRank.StoredSynthFit
import MathProofs.DyadicRank.StoredSynthCap

/-! Share the discovered program across all primes. A fit uses
no field table or search. A miss uses the same program to build
the reference table in each requested characteristic. -/
namespace DyadicRank.StoredSynth
open StoredJet (Program Family)
open StoredFast (Literal coefficient)
open MomentLocal (quota)
open Tape.Ram (SimpleCode)
variable {n p b r L : ℕ} {N : Fin n → List (Fin n)}

def chooseCode (T : Program n p) (L : ℕ) : ℕ → Program n p × ℕ :=
  if T.code.length ≤ L then fun _ => (T,0)
  else fun q => limited T L q

def dispatch (N : Fin n → List (Fin n)) (p L : ℕ) : Family n p :=
  let f := chooseCode (baseline N p) L
  fun a => (f a.val).1

theorem dispatch_ready (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hl : quota n (Arena.entries N) r p * coefficient (depth o) p b ≤ L)
    (a : Radix.PrimeTape.Entry) (hq : a.val ≤ 2^b) (ho : (16 : ZMod a.val) ≠ 0) :
    let P := dispatch N p L a
    Literal a.val N P ∧ SimpleCode P.code ∧ P.code.length ≤ L ∧ P.k+1 ≤ L := by
  by_cases h : (baseline N p).code.length ≤ L
  · have e : dispatch N p L a = baseline N p := by
      simp only [dispatch,chooseCode,ite_eq_left h]
    rw [e]
    obtain ⟨hs,_,hk⟩ := baseline_spec N p
    exact ⟨fun v => baseline_eq N v,hs,h,hk.trans h⟩
  · let : NeZero a.val := ⟨a.property.ne_zero⟩
    have ht := ready o hn hr hp ha hl a hq ho
    have he := (generate_spec (q := a.val) N p).2.2.1
    have hk : (generate N p a.val).1.k+2 ≤ L := he.ge.trans ht.2.2.1
    have e : dispatch N p L a = family N p a := by
      simp only [dispatch,chooseCode,ite_eq_right h,limited_eq hk,family]
    rw [e]
    exact ht

theorem no_search (d b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hw : Sieve.Pinned.walks N ≤ quota n (Arena.entries N) r p) :
    let L := quota n (Arena.entries N) r p * coefficient d p b
    chooseCode (baseline N p) L = fun _ => (baseline N p,0) := by
  have hQ := (MomentLocal.quota_base n (Arena.entries N) hr hp).1
  dsimp only [chooseCode]
  rw [ite_eq_left (bypass d b (by omega : 0 < p) ((show 1 ≤ n+1 by omega).trans hQ) hw)]

end DyadicRank.StoredSynth
