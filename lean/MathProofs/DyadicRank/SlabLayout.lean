import MathProofs.DyadicRank.SlabRows
import MathProofs.DyadicRank.PageOccupancy

/-! Bounded contiguous storage for the page words, free numbers and
cursor. A mirror relates a single bank to the old two-array model. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {n m k : ℕ} {orig a : Bank} {r : PageStore n m}

def idsAt (n m k : ℕ) := k + m*pageWidth n
def topAt (n m k : ℕ) := idsAt n m k + m*cursorWidth m
def stop (n m k : ℕ) := topAt n m k + cursorWidth m

theorem stop_eq (n m k : ℕ) :
    stop n m k = k + (m*(pageBits n + cursorWidth m) + cursorWidth m) := by
  unfold stop topAt idsAt
  rw [pageWidth_eq,Nat.mul_add]
  omega

structure Mirror (k : ℕ) (orig a : Bank) (r : PageStore n m) : Prop where
  frame : Window k (stop n m k) orig a
  fits : stop n m k ≤ a.size
  words : r.words.size = m
  count : r.ids.size = m
  pages : Tracks k m id r.words a
  ids : Tracks (idsAt n m k) m (indexCode m).write r.ids a
  cursor : load (cursorWidth m) (topAt n m k) a = r.cursor

def page (n k : ℕ) (a : Bank) (i : Fin m) :=
  decodePage n (load (pageWidth n) (k+i.val*pageWidth n) a)

def top (n m k : ℕ) (a : Bank) := (load (cursorWidth m) (topAt n m k) a).val

def nextId (m base j : ℕ) (a : Bank) : Option (Fin m) :=
  if j < m then
    (indexCode m).read (load (cursorWidth m) (base+j*cursorWidth m) a)
  else none

def peek (n m k : ℕ) (a : Bank) := nextId m (idsAt n m k) (top n m k a) a

theorem Mirror.page_eq (h : Mirror k orig a r) (i : Fin m) :
    page n k a i = r.read i := by
  have hi := i.isLt.trans_eq h.words.symm
  rw [page,h.pages i.val i.isLt,PageStore.read]
  simp only [cell,Array.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,id_eq]

theorem Mirror.top_eq (h : Mirror k orig a r) : top n m k a = r.cursor.val :=
  congrArg Fin.val h.cursor

theorem Mirror.peek_eq (h : Mirror k orig a r) : peek n m k a = r.stack.peek := by
  change peek n m k a = r.ids[r.cursor.val]?
  simp only [peek,nextId,h.top_eq]
  split
  next hj =>
    have hi := hj.trans_eq h.count.symm
    rw [h.ids _ hj,cell,Array.getElem?_eq_getElem hi]
    exact (indexCode m).law _
  next hj =>
    exact (Array.getElem?_eq_none (h.count.trans_le (le_of_not_gt hj))).symm

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
