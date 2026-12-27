import MathProofs.DyadicRank.BitmapAllocate
import MathProofs.DyadicRank.BitmapBound

/-! Use the better of the cell and interval bounds on each port.
They price the same scan. Neither bound is evaluated at runtime. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request)
open Packed (imageCount)
variable {n p i : ℕ} {a b : Heap n} {t : Ticket n} {N : Input n} {P : Plan}

def intervalFee (a : Heap n) (N : Input n) (p : ℕ) :=
  let e := (eligible N p).card
  let u := imageCount N p
  tariff n a.book.size
    (min (reach a.heads e) (barrier a Ticket.h0 Ticket.h1 e + e))
    (min (reach a.data u) (barrier a Ticket.d0 Ticket.d1 u + u)) e u

theorem Issued.charge_le (h : Issued P a b i t N p) (ha : Ready P a) :
    charge b.book.size t ≤ intervalFee a N p := by
  have hr := h.placed.reader
  have hs := h.ready.valid.lengths i t hr.ticket
  have ht : Site a i t.count t.base := by
    rw [hr.count,h.start]
    exact found ha.valid h.available
  have he : t.base = base a t.count := by rw [hr.count,h.start]
  obtain ⟨hh,hd⟩ := probes ha.valid ht hs he
  have hl := le_min (search_reads a.heads t.count.heads ha.valid.heads)
    ((ha.valid.headers.reads_le t.count.heads ha.valid.heads).trans (min_le_right _ _))
  have hu := le_min (search_reads a.data t.count.data ha.valid.data)
    ((ha.valid.images.reads_le t.count.data ha.valid.data).trans (min_le_right _ _))
  rw [hh,hr.count,(Pool.request_eq N p).1] at hl
  rw [hd,hr.count,(Pool.request_eq N p).2] at hu
  simp only [charge,intervalFee,h.placed.size,hr.count,(Pool.request_eq N p).1,
    (Pool.request_eq N p).2,tariff,searchFee_eq]
  gcongr

theorem intervalFee_le (a : Heap n) (N : Input n) (p : ℕ) :
    intervalFee a N p ≤ budget a N p := by
  have scan_le (D r s : ℕ) : searchFee D (min r s) ≤ searchFee D r := by
    rw [searchFee_eq,searchFee_eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (min_le_left _ _)) _
  simp only [intervalFee,budget,tariff]
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (scan_le _ _ _) _) (scan_le _ _ _)) _

def Plan.fee (P : Plan) (n : ℕ) :=
  tariff n P.slots P.H P.A P.heads P.data + pickLimit n P.slots

theorem Ready.fee (ha : Ready P a) (hw : Within P N p) :
    intervalFee a N p + (selectSlot a).cost ≤ P.fee n := by
  unfold Plan.fee
  refine Nat.add_le_add ((intervalFee_le a N p).trans ?_) ((selectSlot_le a).trans_eq ?_)
  · have hl : reach a.heads (eligible N p).card ≤ P.H := (min_le_left _ _).trans_eq ha.heads
    have hr : reach a.data (imageCount N p) ≤ P.A := (min_le_left _ _).trans_eq ha.data
    obtain ⟨he,hu⟩ := hw
    simp only [budget,ha.slots,tariff,searchFee_eq,writeFee]
    gcongr
  · rw [ha.slots]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
