import MathProofs.DyadicRank.ReservationReplay
import MathProofs.DyadicRank.ScratchSpace

/-! Separate the occupied prefixes from the caller's spare cells.
The whole loan counts against space. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Route (Input)
open Packed (imageCount payloadBits)
open Scratch (padded)
variable {n p : ℕ} {N : Input n} {a : Banks n}

def slack (a : Banks n) (N : Input n) (p : ℕ) :=
  payloadBits n (a.table.headers.size - (eligible N p).card)
    (a.table.images.size - imageCount N p)

theorem tails (ha : Enough a N p) :
    let z := output a N p
    (∀ i, (eligible N p).card ≤ i → z.heads.data[i]? = a.table.headers[i]?) ∧
    (∀ i, imageCount N p ≤ i → z.data.data[i]? = a.table.images[i]?) := by
  have h := output_spec ha
  have hc := Forward.covers N p
  have hh := h.heads.tail
  have hx := h.data.tail
  rw [Packed.directory_length,hc.count] at hh
  rw [Packed.contents_eq hc] at hx
  exact ⟨hh,hx⟩

theorem space (ha : Enough a N p) :
    let z := output a N p
    payloadBits n z.heads.data.size z.data.data.size =
      Forward.destination N p + slack a N p := by
  have h := output_spec ha
  dsimp only
  rw [h.heads.size,h.data.size,Forward.destination_eq]
  unfold slack payloadBits
  rw [Nat.sub_mul,Nat.sub_mul]
  have hh := Nat.mul_le_mul_right (Packed.headBits n) ha.1
  have hx := Nat.mul_le_mul_right (Cache.Slots.Deferred.cursorWidth n) ha.2
  omega

theorem sweep_space (ha : Enough a N p) (hp : 0 < p) {s : Scratch.Store n}
    (hs : Scratch.Sized s (Scratch.survey (padded N p))) :
    let z := output a N p
    Neighbor.storedBits (padded N p) + (Linked.scratchBits n s.nodes.size s.live.size +
      payloadBits n z.heads.data.size z.data.data.size) ≤ Growth.allowance N p + slack a N p := by
  dsimp only
  rw [space ha,← Nat.add_assoc _ (Forward.destination N p) (slack a N p),← Nat.add_assoc]
  exact Nat.add_le_add_right (Scratch.sweep_space N hp hs) _

end DyadicRank.Sieve.Pinned.Discovery.Reservation
