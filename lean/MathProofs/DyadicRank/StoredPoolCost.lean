import MathProofs.DyadicRank.StoredPoolRaw

/-! Use a common log bound for all descendants. This makes the
allowance additive in the initial source length and raw volume. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)

open Batch (bits bits_mono)
open Project (allowance)

variable {r L x v d : ℕ} {N : Rows} {xs : List ℕ} {u : Level}

theorem rate (w : ℕ) (ha : x ≤ r^2*x)
    (hm : (u.sizes.map Prod.snd).sum ≤ v) (hv : u.seen ≤ v)
    (hx : (u.sizes.map Prod.fst).sum ≤ x)
    (hc : (u.sizes.map fun p => 1+p.1*p.2+p.1^3).sum ≤ x+2*r*v+(2*r)^2*x)
    (hl : bits v ≤ L) : charge w u ≤ 3*allowance w r L x v := by
  have hs := (sortCharge_le _ hm).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hl)
  have hb := meter_sum u.sizes
  have hd := Nat.mul_le_mul_left (6*L) hm
  have he := Project.extras w L u ((bits_mono hm).trans hl)
  unfold charge gatherFee allowance
  refine (Nat.add_le_add (Nat.add_le_add he (le_refl _)) (le_refl _)).trans ?_
  rw [show (u.sizes.map Prod.fst).sum*(3*w) = w*(3*(u.sizes.map Prod.fst).sum) by ring,
    ← Nat.mul_add,← Nat.mul_add,← Nat.mul_assoc 3 w,Nat.mul_comm 3 w,Nat.mul_assoc w]
  apply Nat.mul_le_mul_left
  unfold localFee support
  rw [Nat.mul_pow, Nat.mul_assoc 2 r, Nat.mul_assoc (2 ^ 2)] at hc
  rw [Nat.mul_assoc 2 v] at hs
  rw [Nat.mul_assoc 6 L, Nat.mul_assoc 6 L] at hd
  rw [Nat.mul_comm v L] at hs
  rw [Nat.mul_assoc 6 L, Nat.mul_assoc (49+2*L), Nat.mul_add 3,
    Nat.add_mul 49, Nat.add_mul 9, Nat.mul_assoc 48, Nat.mul_assoc 18]
  omega

theorem charge_le (w : ℕ) (hr : 1 ≤ r) (h : Bounds r N xs u)
    (hv : volume N xs ≤ v) (hl : bits v ≤ L) :
    charge w u ≤ 3*allowance w r L xs.length v := by
  have hm := h.hits.trans (h.scanned.trans hv)
  exact rate w (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 r hr)) hm
    (h.scanned.trans hv) h.candidates
    (batches_le r xs.length v u.sizes h.cap h.count hm h.candidates) hl

theorem layers_le (w : ℕ) (hr : 1 ≤ r) {f : ℕ → Level} (h : ∀ i, Bounds r N xs (f i))
    (hv : volume N xs ≤ v) (hl : bits v ≤ L) :
    layers w d f ≤ d*(3*allowance w r L xs.length v) := by
  induction d generalizing f with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [layers,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun i => h (i+1))) (charge_le w hr (h 0) hv hl)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
