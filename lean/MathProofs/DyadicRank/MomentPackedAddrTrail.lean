import MathProofs.DyadicRank.MomentPackedAddrBoot

/-! Every successor is loaded from the bank just updated. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Arena (Word narrow)
open Batch (bits)
open MomentLink (Ptr address pointer)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A k : ℕ}

def walk (A k : ℕ) (b : Ptr n) (j : Fin n) : ℕ → Ptr n → Bank → Meter Bank
  | 0, _, a => (a,0,0)
  | _+1, none, a => (a,0,0)
  | m+1, some x, a =>
    bind (writeAt A k x (address (some j)) a) fun u =>
    if m = 0 then writeAt A (links k n) x (address b) u
    else bind (readAt A (links k n) (bits n) x u) fun t =>
      walk A k b j m (pointer n t) u

theorem walk_bill (hk : stop k n < 2^A) (b : Ptr n) (j : Fin n)
    (m : ℕ) (p : Ptr n) (a : Bank) :
    Bill A (walk A k b j m p a) (follow k b j m p a).1 (follow k b j m p a).2 := by
  obtain ⟨ht,_,hl⟩ := bounds hk
  induction m generalizing p a with
  | zero => exact free A a
  | succ m ih =>
    cases p with
    | none => exact free A a
    | some x =>
      rw [walk,follow]
      by_cases he : m = 0
      · simp only [ite_eq_left he,two_mul]
        apply Bill.next (write_bill ht le_rfl _ _ _)
        exact write_bill hl le_rfl _ _ _
      · simp only [ite_eq_right he]
        let u := putTag k x j a
        let q := (see k n u).link x
        refine Bill.cost (c := bits n+(bits n+(follow k b j m q u).2)) ?_ (by ring)
        apply Bill.next (write_bill ht le_rfl _ _ _)
        apply Bill.next (read_bill hl le_rfl _ _)
        exact ih q u

def close (A k : ℕ) (i j : Fin n) (p : Ptr n) (v : Word (bits n)) (a : Bank) :=
  bind (writeAt A (heads k n) i (address (n := n) none) a) fun u =>
  bind (writeAt A (heads k n) j (address p) u) fun t =>
  bind (writeAt A (sizes k n) i (narrow (bits n) 0) t) fun y =>
    writeAt A (sizes k n) j v y

theorem close_bill (hk : stop k n < 2^A) (i j : Fin n) (p : Ptr n)
    (v : Word (bits n)) (a : Bank) :
    Bill A (close A k i j p v a) (finish k i j p v a) (4*bits n) := by
  have hh := (bounds hk).2.1
  have hs : sizes k n+n*bits n < 2^A := hk
  refine Bill.cost (c := bits n+(bits n+(bits n+bits n))) ?_ (by ring)
  unfold close
  apply Bill.next (write_bill hh le_rfl _ _ _)
  apply Bill.next (write_bill hh le_rfl _ _ _)
  apply Bill.next (write_bill hs le_rfl _ _ _)
  exact write_bill hs le_rfl _ _ _

end DyadicRank.MomentPacked.Cursor
