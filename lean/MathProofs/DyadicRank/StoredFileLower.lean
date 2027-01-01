import MathProofs.DyadicRank.StoredFilePop
import MathProofs.DyadicRank.StoredBatchDrain

/-! The reverse pass reads the packed frame bank and changes only
the file interval. Each successful pop makes at most six accesses. -/
noncomputable section
namespace DyadicRank.StoredFile
open Arena (Word)
open Batch (bits)
open Cache.Slots (transfer)
open Radix.PrimeTape (retreat)
open Tape.Ram (addrBits framePort)
open StoredBatch.Packed (port stop frame)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {k A b : ℕ} {d : Bank} {r : Array (Word b)}

def lower (I : Type) [Fintype I] (A k b q B l n : ℕ) (a : Bank) :
    ℕ → Word (bits n) → Bank → Bank × ℕ
  | 0, _, d => (d,0)
  | fuel+1, i, d =>
    let e := retreat i
    match e.1 with
    | none => (d,e.2+1)
    | some j =>
      let t := frame I b B l n a j
      match t.1 with
      | none => (d,e.2+1+t.2)
      | some f =>
        let w := addrBits I
        let y := pop A k b q d (Tape.Ram.expand f)
        let z := lower I A k b q B l n a fuel j y.1
        (z.1,z.2+(y.2+(6*transfer w b+framePort b w (bits n)+e.2+1))+t.2)

set_option maxHeartbeats 1000000 in
theorem lower_spec (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A)
    (q B l n : ℕ) (a : Bank) (fuel : ℕ) (i : Word (bits n)) :
    let x := lower I A k b q B l n a fuel i d
    let y := StoredBatch.Packed.lower I q B l n a fuel i r
    Image I k x.1 y.1 ∧ Window k (stop k (Fintype.card I) b) d x.1 ∧
      x.2 ≤ y.2 + fuel*(6*port A (Fintype.card I) b) := by
  induction fuel generalizing r d i with
  | zero => exact ⟨h,Window.refl _ _ _,Nat.zero_le _⟩
  | succ fuel ih =>
    cases he : (retreat i).1 with
    | none =>
      simp only [lower,StoredBatch.Packed.lower,he]
      exact ⟨h,Window.refl _ _ _,Nat.le_add_right _ _⟩
    | some j =>
      cases hf : (frame I b B l n a j).1 with
      | none =>
        simp only [lower,StoredBatch.Packed.lower,he,hf]
        exact ⟨h,Window.refl _ _ _,Nat.le_add_right _ _⟩
      | some f =>
        obtain ⟨hi,hw,hc⟩ := pop_spec h ha q (Tape.Ram.expand f)
        obtain ⟨hx,hy,ht⟩ := ih (i := j) hi
        simp only [lower,StoredBatch.Packed.lower,he,hf,Nat.succ_mul fuel]
        exact ⟨hx,hw.trans hy,by omega⟩

end DyadicRank.StoredFile
