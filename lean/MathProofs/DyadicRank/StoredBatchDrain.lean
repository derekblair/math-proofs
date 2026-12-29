import MathProofs.DyadicRank.StoredBatchPlay

/-! The reverse loop reads the modified bit bank. A failed
decrement ends the loop before any memory access. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Arena (Word)
open Batch (bits)
open Cache.Slots (transfer)
open Radix.PrimeTape (retreat)
open Tape.Ram (Store addrBits decodeFrame fetchFrame framePort pop drain)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {A k n b : ℕ} {d : Bank} {m : Store I b}

def frame (I : Type) [Fintype I] (b A k n : ℕ) (d : Bank) (i : Word (bits n)) :=
  let t := peek I b A k n i d
  (t.1.bind decodeFrame,t.2)

theorem frame_spec (h : Image k n d m) (ha : stop k n (stride b (addrBits I)) < 2^A)
    (i : Word (bits n)) :
    let t := frame I b A k n d i
    t.1 = fetchFrame m i.val ∧ t.2 ≤ access A n (stride b (addrBits I)) := by
  obtain ⟨he,hc⟩ := peek_spec h ha i
  refine ⟨?_,hc⟩
  simp only [frame,he,fetchFrame] <;> cases m[i.val]? <;> rfl

def lower (I : Type) [Fintype I] (q A k n : ℕ) (d : Bank) :
    ℕ → Word (bits n) → Array (Word b) → Array (Word b) × ℕ
  | 0, _, r => (r,0)
  | fuel+1, i, r =>
    let e := retreat i
    match e.1 with
    | none => (r,e.2+1)
    | some j =>
      let t := frame I b A k n d j
      match t.1 with
      | none => (r,e.2+1+t.2)
      | some f =>
        let a := addrBits I
        let y := pop q r (Tape.Ram.expand f)
        let z := lower I q A k n d fuel j y.1
        (z.1,z.2+(y.2+(6*transfer a b+framePort b a (bits n)+e.2+1))+t.2)

theorem lower_spec (h : Image k n d m) (ha : stop k n (stride b (addrBits I)) < 2^A)
    (q fuel : ℕ) (i : Word (bits n)) (r : Array (Word b)) :
    let x := lower I q A k n d fuel i r
    let y := drain q (addrBits I) m fuel i r
    x.1 = y.1 ∧ x.2 ≤ y.2+fuel*access A n (stride b (addrBits I)) := by
  induction fuel generalizing i r with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ fuel ih =>
    cases he : (retreat i).1 with
    | none =>
      simp only [lower,drain,he]
      exact ⟨by trivial,Nat.le_add_right _ _⟩
    | some j =>
      obtain ⟨ht,hc⟩ := frame_spec h ha j
      cases hf : fetchFrame m j.val with
      | none =>
        simp only [lower,drain,he,ht,hf,Nat.succ_mul fuel]
        exact ⟨by trivial,Nat.add_le_add_left (hc.trans (Nat.le_add_left _ _)) _⟩
      | some f =>
        obtain ⟨hr,hu⟩ := ih j (pop q r (Tape.Ram.expand f)).1
        simp only [lower,drain,he,ht,hf,Nat.succ_mul fuel]
        exact ⟨hr,by omega⟩

end DyadicRank.StoredBatch.Packed
