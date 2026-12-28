import MathProofs.DyadicRank.MomentPackedAddrBill

/-! Initialize the four columns from the same codes as the indexed
schedule. Each write computes its own starting address. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Arena (Word)
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank meterCopy cell)
variable {n A k w : ℕ}

def fill (A k : ℕ) (f : Fin n → Word w) (a : Bank) : ℕ → Meter Bank
  | 0 => (a,0,0)
  | j+1 =>
    if h : j < n then
      bind (fill A k f a j) fun b => writeAt A k (⟨j,h⟩ : Fin n) (f ⟨j,h⟩) b
    else fill A k f a j

theorem fill_bill (hk : k+n*w < 2^A) (hw : bits n ≤ w) (f : Fin n → Word w)
    (a : Bank) (m : ℕ) (hm : m ≤ n) :
    Bill A (fill A k f a m) (meterCopy k id (Array.ofFn f) a m).1 (m*w) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact free A a
  | succ j ih =>
    have hj : j < n := hm
    have hi : j < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact hj
    rw [fill,dite_eq_left hj,Nat.succ_mul]
    have he : cell id (Array.ofFn f) j = f ⟨j,hj⟩ := by
      rw [cell,Array.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,Array.getElem_ofFn] <;> rfl
    rw [meterCopy,he]
    apply Bill.next (ih (by omega))
    exact write_bill hk hw ⟨j,hj⟩ (f ⟨j,hj⟩) _

theorem seed_bill (hk : k+n*w < 2^A) (hw : bits n ≤ w)
    (f : Fin n → Word w) (a : Bank) :
    Bill A (fill A k f a n) (seed k f a).1 (n*w) :=
  fill_bill hk hw f a _ le_rfl

theorem bounds (hk : stop k n < 2^A) :
    k+n*bits n < 2^A ∧ heads k n+n*bits n < 2^A ∧ links k n+n*bits n < 2^A := by
  simp only [stop,sizes,links,heads] at hk ⊢
  omega

def boot (A k n : ℕ) (a : Bank) : Meter Bank :=
  bind (fill A k (selfCode (n := n)) a n) fun b =>
  bind (fill A (heads k n) (selfCode (n := n)) b n) fun c =>
  bind (fill A (links k n) (nullCode (n := n)) c n) fun d =>
    fill A (sizes k n) (oneCode (n := n)) d n

theorem boot_bill (hk : stop k n < 2^A) (a : Bank) :
    Bill A (boot A k n a) (start k n a).1 (4*n*bits n) := by
  obtain ⟨ht,hh,hl⟩ := bounds hk
  refine Bill.cost (c := n*bits n+(n*bits n+(n*bits n+n*bits n))) ?_ (by ring)
  unfold boot
  apply Bill.next (seed_bill ht le_rfl _ _)
  apply Bill.next (seed_bill hh le_rfl _ _)
  apply Bill.next (seed_bill hl le_rfl _ _)
  exact seed_bill (show sizes k n+n*bits n < 2^A from hk) le_rfl _ _

end DyadicRank.MomentPacked.Cursor
