import MathProofs.DyadicRank.MomentTwinChoice

/-! Charge both surveys and the masked selection. Pool the same rank
allowance across either job count, retaining only the unmet part. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open MomentPrune (build build_spec buildPrice prune selected)
open MomentTail (window walkPrice)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

def Maps.writer (C : Maps n) (N : Input n) (D : Fin n → Bool) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let B := augment N D
  let a := build N M w
  let y := C.solve B a.1 M w old
  (y.1,a.2 + selectFee B a.1 + y.2)

def price (n e h u r p : ℕ) :=
  buildPrice n e h u p + selectPrice n e h + both n e h u p (window n e r p)

def Maps.costUnits (C : Maps n) (N : Input n) (D : Fin n → Bool) (M : ℕ) (w : Rows n p) :=
  C.score (augment N D) (prune (selected N M w) N)

theorem both_le (n e h u r p v : ℕ) :
    both n e h u p v ≤ both n e h u p (window n e r p) +
      (v - window n e r p)*(walkPrice h u p + rate h u p) := by
  have hv : v ≤ window n e r p + (v - window n e r p) := by omega
  unfold both
  rw [Nat.add_assoc (MomentTail.basePrice _ _ _ _ _ + fixed _ _ _ _),← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _

set_option maxHeartbeats 1200000 in
theorem Maps.writer_tail (C : Maps n) (N : Input n) (D : Fin n → Bool)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (r : ℕ)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := C.writer N D M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧ y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (bits M) r p +
        (C.costUnits N D M w - window n (Arena.entries N) r p)*
          (walkPrice (bits n) (bits M) p + rate (bits n) (bits M) p) := by
  obtain ⟨ha,hb⟩ := build_spec N hw
  obtain ⟨he,hs,hc⟩ := C.solve_spec N D o hn w hm hw hp old
  dsimp only [Maps.writer,price]
  rw [ha,Nat.add_assoc (buildPrice _ _ _ _ _ + selectPrice _ _ _)]
  exact ⟨he,hs,Nat.add_le_add (Nat.add_le_add hb (select_bound N D (selected N M w)))
    (hc.trans (both_le _ _ _ _ r _ _))⟩

set_option maxHeartbeats 800000 in
theorem Maps.writer_rank (C : Maps n) (N : Input n) (D : Fin n → Bool)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (old : InitialBank (WordSieve.bound n M p))
    (h : C.costUnits N D M w ≤ window n (Arena.entries N) r p) :
    let y := C.writer N D M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n) (bits M) r p := by
  obtain ⟨he,hs,hc⟩ := C.writer_tail N D o hn w hm hw hp r old
  rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.add_zero (price n (Arena.entries N) (bits n) (bits M) r p)] at hc
  exact ⟨he,hs,hc⟩

end DyadicRank.MomentTwin
