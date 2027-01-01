import MathProofs.DyadicRank.MomentRediscoverGate

/-! On admission the answer overwrites the entire selector stack.
The protected suffix therefore starts at the same cell as before. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Batch (bits)
open MomentLocal (reduced)
open MomentReuse (Answer Keeps)
open MomentWire (Cells answerBits)
open MomentPost (space scan)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

theorem carry {N : Input n} {w : Rows n p} {s t : Cells} {a F : ℕ}
    (hk : Keeps a s t) (ha : a ≤ answerBits n M p) {y}
    (hy : Answer N M w t F y) : Answer N M w s F y := by
  obtain ⟨z,hz,he,hs,hb,ht⟩ := hy
  refine ⟨z,hz,he,hs,hb,?_⟩
  have h := hk.chain ht
  rw [max_eq_right (ha.trans (le_max_right F _))] at h
  exact h

def Correct (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :=
  request o N M w ≤ s.length → Answer N M w s (boundary o N M w) (run o N M w s).1

def rate (h u p : ℕ) :=
  surcharge h + MomentPost.rate h p + MomentFusion.rate h u p

theorem fee_le (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hw : ∀ j, small M (w j)) :
    MomentFusion.fee o N M w ≤ units o N M w * MomentFusion.rate (bits n) (bits M) p := by
  obtain ⟨hu,hv⟩ := base o N M w
  exact ((Nat.le_add_right _ _).trans (MomentFusion.setup_bound o N hw hu hv)).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

set_option maxHeartbeats 1500000 in
theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    Correct o N M w s ∧ (run o N M w s).2 ≤ units o N M w * rate (bits n) (bits M) p := by
  let G := reduced N M w
  obtain ⟨hu,hv⟩ := base o N M w
  have he : Arena.entries G ≤ Arena.entries N := MomentPrune.entries_le _ _
  have hx := extra_bound G hu (he.trans hv)
  have ht := MomentPost.traffic o G p _ hu
  unfold Correct
  rw [rate,Nat.mul_add,Nat.mul_add]
  by_cases h : space o G p ≤ s.length
  · have hk := (MomentPost.scan_spec o G p h).2.1
    obtain ⟨ha,hc⟩ := solve_spec o N hn M w hm hw hp (scan o G p s).tape
    rw [proceed o N w hw s h]
    exact ⟨fun hr => carry hk (MomentPost.overlay o G hm hp) (ha (hr.trans_eq hk.size.symm)),
      Nat.add_le_add (Nat.add_le_add hx ht) hc⟩
  · have hf : 3*s.length+1 ≤ moves o G p := by unfold moves; omega
    rw [short o N w hw s (lt_of_not_ge h)]
    exact ⟨fun hr => (h ((stack_le o N w hm hp).trans hr)).elim,
      Nat.add_le_add (Nat.add_le_add hx (hf.trans ht)) (fee_le o N w hw)⟩

def jointRate (h u p : ℕ) := rate h u p + (MomentLocal.ioRate h u p + MomentChoice.totalRate h u p)

theorem joint (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    (run o N M w s).2 + request o N M w ≤ units o N M w * jointRate (bits n) (bits M) p := by
  rw [jointRate,Nat.mul_add]
  exact Nat.add_le_add (run_spec o N hn M w hm hw hp s).2 (request_le o N hn M w hm hw hp)

end DyadicRank.MomentRediscover
