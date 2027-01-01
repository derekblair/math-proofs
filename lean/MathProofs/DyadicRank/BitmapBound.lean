import MathProofs.DyadicRank.BitmapOccupancy
import MathProofs.DyadicRank.BitmapRecovery

/-! A query-specific upper bound from the occupancy before allocation.
A sparse bitmap can give a much shorter search than the capacity bound. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request)
variable {n i p : ℕ} {a b : Heap n} {t : Ticket n} {N : Input n}

theorem enough (a : Heap n) (i : ℕ) (N : Input n) (p : ℕ) (hi : a.book[i]? = some none)
    (hh : ((used a.heads).card+1)*(eligible N p).card ≤ a.heads.size)
    (hd : ((used a.data).card+1)*Packed.imageCount N p ≤ a.data.size) :
    Available a i (request N p) := by
  obtain ⟨x,hx,_⟩ := block hh
  obtain ⟨y,hy,_⟩ := block hd
  rw [Available,(Pool.request_eq N p).1,(Pool.request_eq N p).2]
  exact ⟨hi,⟨x,hx⟩,⟨y,hy⟩⟩

def budget (a : Heap n) (N : Input n) (p : ℕ) :=
  let e := (eligible N p).card
  let u := Packed.imageCount N p
  tariff n a.book.size (reach a.heads e) (reach a.data u) e u

theorem Placed.charge_le (hp : Placed a b i t N p) (ha : Valid a)
    (h : Available a i (request N p)) (he : t.base = base a (request N p)) :
    charge b.book.size t ≤ budget a N p := by
  have hs := hp.valid.lengths i t hp.reader.ticket
  have ht : Site a i t.count t.base := by
    rw [hp.reader.count,he]
    exact found ha h
  have eq : t.base = base a t.count := by rw [hp.reader.count,he]
  obtain ⟨hh,hd⟩ := probes ha ht hs eq
  have hl := search_reads a.heads t.count.heads ha.heads
  have hr := search_reads a.data t.count.data ha.data
  rw [hh,hp.reader.count,(Pool.request_eq N p).1] at hl
  rw [hd,hp.reader.count,(Pool.request_eq N p).2] at hr
  simp only [charge,budget,hp.size,hp.reader.count,(Pool.request_eq N p).1,
    (Pool.request_eq N p).2,tariff,searchFee_eq]
  gcongr

theorem budget_le (a : Heap n) (N : Input n) (p : ℕ) (h : Available a i (request N p)) :
    budget a N p ≤ limit a := by
  obtain ⟨x,hx⟩ := h.2.1
  obtain ⟨y,hy⟩ := h.2.2
  have he : (eligible N p).card ≤ a.heads.size := by
    rw [← (Pool.request_eq N p).1]
    exact (Nat.le_add_left _ _).trans hx.1
  have hu : Packed.imageCount N p ≤ a.data.size := by
    rw [← (Pool.request_eq N p).2]
    exact (Nat.le_add_left _ _).trans hy.1
  have hl : reach a.heads (eligible N p).card ≤ a.heads.size := min_le_left _ _
  have hr : reach a.data (Packed.imageCount N p) ≤ a.data.size := min_le_left _ _
  simp only [budget,limit,tariff,searchFee_eq,writeFee]
  gcongr

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
