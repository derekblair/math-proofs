import MathProofs.DyadicRank.StoredFileIssue

/-! Replace the word file in the packed forward pass. The altered
record bank and bounded cursor match the reference exactly, even
if the input does not encode a valid program. -/
noncomputable section
namespace DyadicRank.StoredFile
open Arena (Word)
open Batch (bits)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (advance)
open Tape.Ram (addrBits framePort encodeFrame)
open StoredBatch.Packed (port stop replace)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {k A b : ℕ} {d : Bank} {r : Array (Word b)}

structure State (n : ℕ) where
  file : Bank
  bank : Bank
  pos : Word (bits n)
  cost : ℕ

def rise (I : Type) [Fintype I] (A k b q B l n : ℕ) :
    ℕ → Bank → Bank → Word (bits n) → State n
  | 0, d, a, i => ⟨d,a,i,0⟩
  | fuel+1, d, a, i =>
    let w := addrBits I
    let F := framePort b w (bits n)
    let t := fetch I A k b q B l n d a i
    match t.1 with
    | none => ⟨d,a,i,1+F+t.2⟩
    | some (j,y) =>
      let u := replace B l n i (encodeFrame y.2) a
      let e := advance (bits n) i.val 1
      let v := put A k b d j y.1.1
      let z := rise I A k b q B l n fuel v.1 u.1 e.1
      let c := y.1.2 + (3*transfer w b + F + e.2 + 1)
      {z with cost := z.cost+c+F+t.2+u.2+v.2}

set_option maxHeartbeats 1200000 in
theorem rise_spec (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A)
    (q B l n fuel : ℕ) (a : Bank) (i : Word (bits n)) :
    let x := rise I A k b q B l n fuel d a i
    let y := StoredBatch.Packed.rise I q B l n fuel r a i
    Image I k x.file y.file ∧ Window k (stop k (Fintype.card I) b) d x.file ∧
      x.bank = y.bank ∧ x.pos = y.pos ∧
      x.cost ≤ y.cost+fuel*(3*port A (Fintype.card I) b) := by
  induction fuel generalizing r d a i with
  | zero => exact ⟨h,Window.refl _ _ _,rfl,rfl,Nat.zero_le _⟩
  | succ fuel ih =>
    obtain ⟨he,hc⟩ := fetch_spec h ha q B l n a i
    cases hf : (StoredBatch.Packed.fetch I q B l n r a i).1 with
    | none =>
      simp only [rise,StoredBatch.Packed.rise,he,hf,Nat.succ_mul fuel]
      exact ⟨h,Window.refl _ _ _,by trivial,by trivial,by omega⟩
    | some v =>
      obtain ⟨j,y⟩ := v
      obtain ⟨hi,hw,hp⟩ := put_spec h ha j y.1.1
      obtain ⟨hx,hy,hu,hv,ht⟩ := ih (a := (replace B l n i (encodeFrame y.2) a).1)
        (i := (advance (bits n) i.val 1).1) hi
      simp only [rise,StoredBatch.Packed.rise,he,hf,Nat.succ_mul fuel]
      exact ⟨hx,hw.trans hy,hu,hv,by omega⟩

end DyadicRank.StoredFile
