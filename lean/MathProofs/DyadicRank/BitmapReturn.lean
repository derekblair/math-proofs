import MathProofs.DyadicRank.BitmapRates

/-! When no edit intervenes between acquisition and release, the
metadata return exactly to their entry values. The packed words
themselves may remain dirty in free intervals. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
variable {n i : ℕ} {a b c : Heap n} {t : Ticket n}

private theorem same_bits {α : Type} {D : ℕ} {f : ℕ → Option α} {lo hi : α → Arena.Word D}
    {u v : Array Bool} (hu : Ledger u f lo hi) (hv : Ledger v f lo hi)
    (hs : u.size = v.size) : u = v := by
  apply Array.ext hs
  intro j hj hk
  have iff' := (hu.busy j).trans (hv.busy j).symm
  rw [Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem hk] at iff'
  cases h : u[j] <;> cases k : v[j] <;> first | rfl | simp [h,k] at iff'

private theorem same_book (h : slot a = slot b) (hs : a.book.size = b.book.size) :
    a.book = b.book := by
  apply Array.ext hs
  intro j hj hk
  have he := congrFun h j
  simpa only [slot,Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem hk,Option.getD_some]
    using he

structure Returned (a c : Heap n) : Prop where
  valid : Valid c
  book : c.book = a.book
  heads : c.heads = a.heads
  data : c.data = a.data
  keeps : ∀ j, Keeps a c j

theorem returned {N : Route.Input n} {p : ℕ} (ha : Valid a) (hx : a.book[i]? = some none)
    (hp : Placed a b i t N p) (hf : Freed b c i t) : Returned a c := by
  have hk : ∀ j, Keeps a c j := by
    intro j
    by_cases e : j = i
    · subst j
      have h0 : slot a i = none := by simp [slot,hx]
      refine ⟨by simp [slot,hf.empty,hx],?_,?_⟩ <;> simp [h0]
    exact (hp.others j e).trans (hf.others j e)
  have he : slot c = slot a := funext fun j => (hk j).same
  have hh := hf.valid.headers
  have hd := hf.valid.images
  rw [he] at hh hd
  have sh : c.heads.size = a.heads.size := by
    rw [hf.valid.left,hf.mem,← hp.valid.left,hp.heads]
  have sd : c.data.size = a.data.size := by
    rw [hf.valid.right,hf.mem,← hp.valid.right,hp.data]
  exact ⟨hf.valid,same_book he (hf.size.trans hp.size),same_bits hh ha.headers sh,
    same_bits hd ha.images sd,hk⟩

theorem Returned.bits_eq (h : Returned a c) (ha : Valid a) : bits c = bits a := by
  simp only [footprint h.valid,footprint ha,h.book,h.heads,h.data]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
