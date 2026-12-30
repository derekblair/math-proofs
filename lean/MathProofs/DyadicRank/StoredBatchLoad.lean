import MathProofs.DyadicRank.StoredBatchRecord

/-! Copy the staged store, including its final stop, into a dirty
slice. Retain the exact address-column count even when the record
is shorter than its index. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Arena (Word)
open Batch (bits)
open Tape.Ram (Store addrBits framePort halt)
open MomentPacked (seed_spec)
open MomentPacked.Cursor (fill columns set_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window meterCopy cell store)
variable {I : Type} [Fintype I] {A k n w b : ℕ} {d : Bank}

theorem copy_eq (ha : stop k n w < 2^A) (f : Fin n → Word w)
    (d : Bank) (j : ℕ) (hj : j ≤ n) :
    fill A k f d j =
      ((meterCopy k id (Array.ofFn f) d j).1,j*w,j*columns A (bits n) w) := by
  induction j with
  | zero => simp only [fill,meterCopy,Nat.zero_mul]
  | succ j ih =>
    have h : j < n := hj
    have hi : j < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact h
    have he : cell id (Array.ofFn f) j = f ⟨j,h⟩ := by
      rewrite [cell,Array.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,
        Array.getElem_ofFn]; rfl
    have hs : k+n*w < 2^A := ha
    rw [fill,dite_eq_left h,meterCopy,he,ih (Nat.le_of_lt h)]
    simp only [MomentPacked.Cursor.bind,set_eq _ _ _ hs,Nat.succ_mul,MomentPacked.edit,store]

def source (n : ℕ) (m : Store I b) (i : Fin n) :=
  encode (m[i.val]?.getD (halt I b))

def load (A k n : ℕ) (m : Store I b) (d : Bank) :=
  let y := fill A k (source n m) d n
  (y.1,MomentStream.price A y+n*framePort b (addrBits I) (bits n))

def port (A n w : ℕ) := w*(A+2)+columns A (bits n) w

theorem load_spec (m : Store I b) (hm : m.size = n)
    (ha : stop k n (stride b (addrBits I)) < 2^A)
    (hd : stop k n (stride b (addrBits I)) ≤ d.size) :
    let y := load A k n m d
    Image k n y.1 m ∧ Window k (stop k n (stride b (addrBits I))) d y.1 ∧
      y.2 = n*(port A n (stride b (addrBits I)) + framePort b (addrBits I) (bits n)) := by
  obtain ⟨hw,hv,_⟩ := seed_spec (k := k) (a := d) (source n m) hd
  simp only [load,copy_eq ha _ _ n le_rfl,MomentStream.price]
  refine ⟨⟨hm,hd.trans_eq hw.size.symm,?_⟩,hw,?_⟩
  · intro i
    change m[i.val]? = some (decode I b
      (MomentPacked.view k n _ (MomentPacked.seed k (source n m) d).1 i))
    have hi : i.val < m.size := i.isLt.trans_eq hm.symm
    rw [hv,source,Array.getElem?_eq_getElem hi,Option.getD_some,readback]
  · unfold port
    ring

end DyadicRank.StoredBatch.Packed
