import MathProofs.DyadicRank.MomentResidentGate

/-! The answer covers all writes of the selector. Both refusals
include the setup allowance. The unit count is unchanged. -/
noncomputable section
namespace DyadicRank.MomentResident
open Batch (bits)
open MomentLocal (reduced quota)
open MomentReuse (Answer)
open MomentWire (Cells)
open MomentRediscover (request boundary units surcharge base extra_bound solve_spec carry
  fee_le request_le)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def Correct (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :=
  request o N M w ≤ s.length → Answer N M w s (boundary o N M w) (run o N M w s).1

def runRate (h u p : ℕ) := surcharge h + rate h p + MomentFusion.rate h u p

set_option maxHeartbeats 1500000 in
theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    Correct o N M w s ∧ (run o N M w s).2 ≤ units o N M w * runRate (bits n) (bits M) p := by
  let G := reduced N M w
  obtain ⟨hu,hv⟩ := base o N M w
  have he : Arena.entries G ≤ Arena.entries N := MomentPrune.entries_le _ _
  have hx := extra_bound G hu (he.trans hv)
  have ht := traffic o G p _ hu
  unfold Correct
  rw [runRate,Nat.mul_add,Nat.mul_add]
  by_cases h : space o G p ≤ s.length
  · have hk := (scan_spec o G p h).2.1
    obtain ⟨ha,hc⟩ := solve_spec o N hn M w hm hw hp (scan o G p s).tape
    rw [proceed o N w hw s h]
    exact ⟨fun hr => carry hk (overlay o G hm hp) (ha (hr.trans_eq hk.size.symm)),
      Nat.add_le_add (Nat.add_le_add hx ht) hc⟩
  · have hf : 3*s.length+1 ≤ moves o G p := by unfold moves; omega
    rw [short o N w hw s (lt_of_not_ge h)]
    exact ⟨fun hr => (h ((stack_le o N w hm hp).trans hr)).elim,
      Nat.add_le_add (Nat.add_le_add hx (hf.trans ht)) (fee_le o N w hw)⟩

def jointRate (h u p : ℕ) :=
  runRate h u p + (MomentLocal.ioRate h u p + MomentChoice.totalRate h u p)

theorem joint (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    (run o N M w s).2 + request o N M w ≤ units o N M w * jointRate (bits n) (bits M) p := by
  rw [jointRate,Nat.mul_add]
  exact Nat.add_le_add (run_spec o N hn M w hm hw hp s).2 (request_le o N hn M w hm hw hp)

theorem of_units {o : Order (Fin n)} {N : Input n} {w : Rows n p} {c r : ℕ}
    (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (h : units o N M w ≤ c*quota n (Arena.entries N) r p) (s : Cells) :
    ((run o N M w s).1 ≠ none ↔ request o N M w ≤ s.length) ∧ Correct o N M w s ∧
      (run o N M w s).2 + request o N M w ≤
        c*quota n (Arena.entries N) r p * jointRate (bits n) (bits M) p :=
  ⟨run_iff o N w hm hw hp s,(run_spec o N hn M w hm hw hp s).1,
    (joint o N hn M w hm hw hp s).trans (Nat.mul_le_mul_right _ h)⟩

end DyadicRank.MomentResident
