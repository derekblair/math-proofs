import MathProofs.DyadicRank.BitmapUniversal

/-! Dedicate one universal heap to each outstanding request.
After any release both first-fit scans start their run at zero.
Thus even on a large page the scans cost only the actual lengths. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request)
variable {n p : ℕ} {a b : Heap n} {N : Input n} {t : Ticket n}

abbrev PageReady (a : Heap n) := Ready (universal n) a

theorem page_empty (ha : PageReady a) : slot a 0 = none ↔ a.book[0]? = some none := by
  have hs : a.book.size = 1 := ha.slots
  have hi : 0 < a.book.size := by omega
  simp only [slot,Array.getElem?_eq_getElem hi,Option.getD_some,Option.some.injEq]

theorem page_acquire (ha : PageReady a) (he : slot a 0 = none) (N : Input n) (p : ℕ) :
    ∃ b t, acquire a 0 N p = (some (fees N p),b) ∧ PageReady b ∧
      Resident b 0 t N p ∧ t.h0.val = 0 ∧ t.d0.val = 0 := by
  have hw := universal_within N p
  have hv := ha.available ((page_empty ha).mp he) hw
  obtain ⟨b,t,hb,hp,ht⟩ := acquire_spec ha.valid hv
  refine ⟨b,t,hb,ha.place hw hp,hp.reader,?_⟩
  have hs : a.book.size = 1 := ha.slots
  have zero {D : ℕ} (lo hi : Ticket n → Arena.Word D) (k : ℕ) :
      barrier a lo hi k = 0 := by
    have one : Finset.range 1 = {0} := by decide
    rw [barrier,hs,one,Finset.sum_singleton,he,loss]
  have hl := (ha.valid.headers.reads_le t.count.heads ha.valid.heads).trans (min_le_right _ _)
  have hr := (ha.valid.images.reads_le t.count.data ha.valid.data).trans (min_le_right _ _)
  have hk := hp.valid.lengths 0 t hp.reader.ticket
  have hsite : Site a 0 t.count t.base := by
    rw [hp.reader.count,ht]
    exact found ha.valid hv
  have hbase : t.base = base a t.count := by rw [hp.reader.count,ht]
  obtain ⟨hh,hd⟩ := probes ha.valid hsite hk hbase
  rw [hh,hk.heads,zero] at hl
  rw [hd,hk.data,zero] at hr
  omega

def pageFee (N : Input n) (p : ℕ) :=
  let e := (eligible N p).card
  let u := Packed.imageCount N p
  tariff n 1 e u e u

theorem page_charge (ha : PageReady a) (hr : Resident a 0 t N p)
    (hh : t.h0.val = 0) (hd : t.d0.val = 0) :
    charge a.book.size t = pageFee N p := by
  have hs : a.book.size = 1 := ha.slots
  have hk := ha.valid.lengths 0 t hr.ticket
  rw [pageFee,charge,hs,hk.heads,hk.data,hh,hd,zero_add,zero_add,hr.count,
    (Pool.request_eq N p).1,(Pool.request_eq N p).2]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
