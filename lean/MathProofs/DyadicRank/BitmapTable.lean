import MathProofs.DyadicRank.BitmapLedger
import MathProofs.DyadicRank.PoolScope

/-! A ticket stores positions, lengths and a peak, never the payload
arrays. The caller chooses a table slot. An empty slot and an absent
slot are distinguished at insertion time. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Reservation (Lengths Banks)
open Packed (Table headWidth dataWidth)
variable {n : ℕ}

structure Ticket (n : ℕ) where
  base : Lengths n
  stop : Lengths n
  count : Lengths n
  peak : Arena.Word (Forward.width n)

abbrev Ticket.h0 (t : Ticket n) := t.base.heads
abbrev Ticket.h1 (t : Ticket n) := t.stop.heads
abbrev Ticket.d0 (t : Ticket n) := t.base.data
abbrev Ticket.d1 (t : Ticket n) := t.stop.data

structure Sized (t : Ticket n) : Prop where
  heads : t.h1.val = t.h0.val+t.count.heads.val
  data : t.d1.val = t.d0.val+t.count.data.val

structure Heap (n : ℕ) where
  mem : Table n
  heads : Array Bool
  data : Array Bool
  book : Array (Option (Ticket n))

def slot (a : Heap n) (i : ℕ) := a.book[i]?.getD none

structure Valid (a : Heap n) : Prop where
  heads : a.heads.size < 2^headWidth n
  data : a.data.size < 2^dataWidth n
  left : a.heads.size = a.mem.headers.size
  right : a.data.size = a.mem.images.size
  headers : Ledger a.heads (slot a) Ticket.h0 Ticket.h1
  images : Ledger a.data (slot a) Ticket.d0 Ticket.d1
  lengths : ∀ i t, slot a i = some t → Sized t

def init (a : Banks n) (m : ℕ) : Heap n :=
  ⟨a.table,Array.replicate a.table.headers.size false,
    Array.replicate a.table.images.size false,Array.replicate m none⟩

theorem init_slot (a : Banks n) (m i : ℕ) : slot (init a m) i = none := by
  by_cases h : i < m <;> simp [slot,init,Array.getElem?_replicate,h]

theorem init_valid (a : Banks n) (m : ℕ) : Valid (init a m) := by
  refine ⟨?_,?_,?_,?_,blank _ (init_slot a m) _ _,blank _ (init_slot a m) _ _,?_⟩
  · simpa [init] using a.heads
  · simpa [init] using a.data
  · simp [init]
  · simp [init]
  · simp [init_slot]

variable {a b : Heap n} {i : ℕ} {t : Ticket n}

theorem slot_bound (h : slot a i = some t) : i < a.book.size := by
  by_contra hn
  simp [slot,Array.getElem?_eq_none (le_of_not_gt hn)] at h

theorem edit_slot {x y : Option (Ticket n)} (hx : slot a i = x)
    (hi : i < a.book.size) (hb : b.book = a.book.setIfInBounds i y) :
    Edit (slot a) (slot b) i x y := by
  refine ⟨hx,?_,?_⟩
  · simp [slot,hb,Array.getElem?_setIfInBounds,hi]
  · intro l hl
    simp only [slot,hb,Array.getElem?_setIfInBounds,ite_eq_left hi]
    split_ifs <;> first | rfl | omega

/-- The same handles refer to the same word ranges throughout a
sequence of edits at other slots. -/
structure Keeps (a b : Heap n) (i : ℕ) : Prop where
  same : slot b i = slot a i
  left : ∀ t, slot a i = some t → ∀ j, t.h0.val ≤ j → j < t.h1.val →
    b.mem.headers[j]? = a.mem.headers[j]?
  right : ∀ t, slot a i = some t → ∀ j, t.d0.val ≤ j → j < t.d1.val →
    b.mem.images[j]? = a.mem.images[j]?

theorem Keeps.trans {c : Heap n} (h : Keeps a b i) (k : Keeps b c i) : Keeps a c i :=
  ⟨k.same.trans h.same,
    fun s hs j hl hr => (k.left s (h.same.trans hs) j hl hr).trans (h.left s hs j hl hr),
    fun s hs j hl hr => (k.right s (h.same.trans hs) j hl hr).trans (h.right s hs j hl hr)⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
