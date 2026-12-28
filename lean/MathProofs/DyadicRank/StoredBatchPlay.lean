import MathProofs.DyadicRank.StoredBatchAccess

/-! A packed forward pass without access to the original gate list.
The frame replacing an instruction uses the very same bit interval.
The surcharge allows a read and a write per unit of forward fuel. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Arena (Word)
open Batch (bits)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (advance)
open Tape.Ram (Store addrBits issue fetchCode framePort encodeFrame set play)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {A k n b : ℕ} {d : Bank} {m : Store I b}

def fetch (I : Type) [Fintype I] (q A k n : ℕ) (r : Array (Word b))
    (d : Bank) (i : Word (bits n)) :=
  let t := peek I b A k n i d
  (t.1.bind (issue q r),t.2)

theorem fetch_spec (h : Image k n d m) (ha : stop k n (stride b (addrBits I)) < 2^A)
    (q : ℕ) (r : Array (Word b)) (i : Word (bits n)) :
    let t := fetch I q A k n r d i
    t.1 = fetchCode q r m i.val ∧ t.2 ≤ access A n (stride b (addrBits I)) := by
  obtain ⟨he,hc⟩ := peek_spec h ha i
  refine ⟨?_,hc⟩
  simp only [fetch,he,fetchCode] <;> cases m[i.val]? <;> rfl

structure State (b n : ℕ) where
  file : Array (Word b)
  bank : Bank
  pos : Word (bits n)
  cost : ℕ

def rise (I : Type) [Fintype I] (q A k n : ℕ) :
    ℕ → Array (Word b) → Bank → Word (bits n) → State b n
  | 0, r, d, i => ⟨r,d,i,0⟩
  | fuel+1, r, d, i =>
    let a := addrBits I
    let F := framePort b a (bits n)
    let t := fetch I q A k n r d i
    match t.1 with
    | none => ⟨r,d,i,1+F+t.2⟩
    | some (j,y) =>
      let u := replace A k n i (encodeFrame y.2) d
      let e := advance (bits n) i.val 1
      let z := rise I q A k n fuel (set r j y.1.1) u.1 e.1
      let c := y.1.2 + (3*transfer a b + F + e.2 + 1)
      {z with cost := z.cost+c+F+t.2+u.2}

set_option maxHeartbeats 1200000 in
theorem rise_spec (h : Image k n d m) (ha : stop k n (stride b (addrBits I)) < 2^A)
    (q fuel : ℕ) (r : Array (Word b)) (i : Word (bits n)) :
    let x := rise I q A k n fuel r d i
    let y := play q (addrBits I) fuel r m i
    x.file = y.1.file ∧ x.pos = y.1.pos ∧ Image k n x.bank y.1.frames ∧
      Window k (stop k n (stride b (addrBits I))) d x.bank ∧
      x.cost ≤ y.1.fee+y.2+fuel*(2*access A n (stride b (addrBits I))) := by
  induction fuel generalizing r i m d with
  | zero => exact ⟨rfl,rfl,h,Window.refl _ _ _,Nat.zero_le _⟩
  | succ fuel ih =>
    obtain ⟨he,hc⟩ := fetch_spec h ha q r i
    cases hf : fetchCode q r m i.val with
    | none =>
      simp only [rise,he,hf,play]
      refine ⟨by trivial,by trivial,h,Window.refl _ _ _,?_⟩
      rw [Nat.succ_mul fuel]
      omega
    | some v =>
      obtain ⟨j,y⟩ := v
      obtain ⟨hm,hw,hu⟩ := replace_spec h ha i (encodeFrame y.2)
      obtain ⟨hr,hi,hd,hz,hb⟩ := ih hm (set r j y.1.1) (advance (bits n) i.val 1).1
      simp only [rise,he,hf,play]
      refine ⟨hr,hi,hd,hw.trans hz,?_⟩
      rw [Nat.succ_mul fuel]
      omega

end DyadicRank.StoredBatch.Packed
