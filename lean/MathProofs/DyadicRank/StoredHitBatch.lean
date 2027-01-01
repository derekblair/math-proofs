import MathProofs.DyadicRank.StoredHitBudget
import MathProofs.DyadicRank.StoredHitWidth
import MathProofs.DyadicRank.StoredPivotBudget

/-! A fixed pair of banks can be shared by batches of different
heights. Keep the original row names, including at deficient merges. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (active ids batch keep)
variable {I J : Type} [LinearOrder I] [LinearOrder J]
variable {A b q c k D : ℕ} [Fact q.Prime] {m s : Bank}

structure Fits (A b c k D : ℕ) (m s : Bank) : Prop where
  pos : 0 < A
  matrix : c+D*(D*b) ≤ m.size
  endMatrix : c+D*(D*b) < 2^A
  endList : k+D*A < 2^A
  list : k+D*A ≤ s.size

theorem Fits.next {u v : Bank} (h : Fits A b c k D m s)
    (hu : Window c (c+D*(D*b)) m u) (hv : Window k (k+D*A) s v) :
    Fits A b c k D u v :=
  { h with matrix := h.matrix.trans_eq hu.size.symm, list := h.list.trans_eq hv.size.symm }

structure Result (I : Type) where
  names : Finset I
  mem : Bank
  buf : Bank
  fee : ℕ

def compress (A b q c k : ℕ) [Fact q.Prime] (R : I → Finset J) (t : Finset I)
    (m s : Bank) : Result I :=
  let T := fun i : t => R i.val
  let z := run A b q c k (fun j i => decide (j ∈ T i)) ((active T).sort (· ≤ ·)) m s
  ⟨(ids z.1).image Subtype.val,z.2.1,z.2.2.1,z.2.2.2⟩

set_option maxHeartbeats 1000000 in
theorem compress_spec (hq : q ≤ 2^b) (R : I → Finset J) (t : Finset I)
    (ht : t.card ≤ D) (h : Fits A b c k D m s) :
    let z := compress A b q c k R t m s
    z.names = keep (ZMod q) R t ∧ Window c (c+D*(D*b)) m z.mem ∧
      Window k (k+D*A) s z.buf ∧ z.fee ≤ batch (ZMod q) R t * rate A b := by
  let T := fun i : t => R i.val
  have hd : Fintype.card t ≤ D := (Fintype.card_coe t).trans_le ht
  have hm := Nat.add_le_add_left (Nat.mul_le_mul hd (Nat.mul_le_mul_right b hd)) c
  have hs := Nat.add_le_add_left (Nat.mul_le_mul_right A hd) k
  obtain ⟨he,hu,hv,hf⟩ := run_spec hq T (fun j i => decide (j ∈ T i))
    (fun j i => decide_eq_true_iff) h.pos (hm.trans h.matrix) (hm.trans_lt h.endMatrix)
    (hs.trans_lt h.endList) (hs.trans h.list)
  refine ⟨?_,hu.widen le_rfl hm,hv.widen le_rfl hs,hf⟩
  exact congrArg (fun w => (ids w).image Subtype.val) he

end DyadicRank.StoredHit
