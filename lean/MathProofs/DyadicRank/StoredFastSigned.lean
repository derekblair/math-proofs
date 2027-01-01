import MathProofs.DyadicRank.StoredBatchLoad
import MathProofs.DyadicRank.SignedArray

/-! Write the staged signed coordinates to a separate bit slice.
The order of the input sites and the bias encoding are given.
Each transfer from the staged words is charged once. -/
noncomputable section
namespace DyadicRank.StoredFast
open Batch (bits lt_two_pow)
open Cache (bias readInt bias_ok)
open Cache.Slots (transfer)
open MomentPacked (view seed_spec)
open StoredBatch.Packed (port copy_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {k h : ℕ} {a : Bank}

def outCost (k m h : ℕ) :=
  port (bits (k+m*(h+1))) m (h+1) + transfer (bits m) (h+1)

def output (k h : ℕ) (z : I → ℤ) (a : Bank) :=
  let m := Fintype.card I
  let A := bits (k+m*(h+1))
  let f := fun j => bias h (z ((Fintype.equivFin I).symm j))
  let u := MomentPacked.Cursor.fill A k f a m
  (u.1,MomentStream.price A u + m*transfer (bits m) (h+1))

def answer (k h : ℕ) (a : Bank) (i : I) :=
  readInt (view k (Fintype.card I) (h+1) a (Fintype.equivFin I i))

theorem output_spec (z : I → ℤ) (hz : ∀ i, |z i| < ((2^h : ℕ) : ℤ))
    (ha : k+Fintype.card I*(h+1) ≤ a.size) :
    let t := output k h z a
    Window k (k+Fintype.card I*(h+1)) a t.1 ∧ (∀ i, answer k h t.1 i = z i) ∧
      t.2 = Fintype.card I*outCost k (Fintype.card I) h := by
  let m := Fintype.card I
  let f := fun j => bias h (z ((Fintype.equivFin I).symm j))
  obtain ⟨hw,hv,_⟩ := seed_spec (k := k) (a := a) f ha
  have he := copy_eq (k := k) (n := m) (w := h+1) (lt_two_pow (k+m*(h+1))) f a m le_rfl
  simp only [output]
  rw [he]
  refine ⟨hw,?_,?_⟩
  · intro i
    change readInt (view k m (h+1) (MomentPacked.seed k f a).1 (Fintype.equivFin I i)) = _
    rw [hv]
    simp only [f,Equiv.symm_apply_apply]
    exact bias_ok _ _ (hz i)
  · simp only [MomentStream.price,outCost,port]
    ring

end DyadicRank.StoredFast
