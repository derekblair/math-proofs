import MathProofs.DyadicRank.StoredHitMerge

/-! Rescan the retained rows in the same two banks and use the resulting
transcript for interpolation. The fee still covers only image writes,
flag compaction and the addressed sums, not interpolation itself. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (active mat project replay plan batch)
variable {I J : Type} [LinearOrder I] [LinearOrder J]
variable {A b q c k D : ℕ} [Fact q.Prime] {m s : Bank}

def finish (A b q c k : ℕ) [Fact q.Prime] (R : I → Finset J) (t : Finset I)
    (m s : Bank) :=
  let T := fun i : t => R i.val
  let z := run A b q c k (fun j i => decide (j ∈ T i)) ((active T).sort (· ≤ ·)) m s
  let P : Matrix I t (ZMod q) := Matrix.of fun x =>
    replay (mat (ZMod q) T) ((mat (ZMod q) R).row x) z.1 0
  (P,z.2)

set_option maxHeartbeats 1000000 in
theorem finish_spec (hq : q ≤ 2^b) (R : I → Finset J) (t : Finset I)
    (ht : t.card ≤ D) (h : Fits A b c k D m s) :
    let z := finish A b q c k R t m s
    z.1 = project (ZMod q) R t ∧ Window c (c+D*(D*b)) m z.2.1 ∧
      Window k (k+D*A) s z.2.2.1 ∧ z.2.2.2 ≤ batch (ZMod q) R t * rate A b := by
  let T := fun i : t => R i.val
  have hd : Fintype.card t ≤ D := (Fintype.card_coe t).trans_le ht
  have hm := Nat.add_le_add_left (Nat.mul_le_mul hd (Nat.mul_le_mul_right b hd)) c
  have hs := Nat.add_le_add_left (Nat.mul_le_mul_right A hd) k
  obtain ⟨he,hu,hv,hf⟩ := run_spec hq T (fun j i => decide (j ∈ T i))
    (fun j i => decide_eq_true_iff) h.pos (hm.trans h.matrix) (hm.trans_lt h.endMatrix)
    (hs.trans_lt h.endList) (hs.trans h.list)
  refine ⟨?_,hu.widen le_rfl hm,hv.widen le_rfl hs,hf⟩
  exact congrArg (fun w => Matrix.of fun x =>
    replay (mat (ZMod q) T) ((mat (ZMod q) R).row x) w 0) he

end DyadicRank.StoredHit
