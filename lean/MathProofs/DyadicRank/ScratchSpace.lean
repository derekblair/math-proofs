import MathProofs.DyadicRank.ScratchReserve
import MathProofs.DyadicRank.GrowthSpace

/-! Reservation for this layout. In a loopless host every event
uses a node, even for endpoints that will be dropped later. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Linked (Heads Blank arcs scratchBits)
open Neighbor (storedBits)
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ} {h : Heads n} {s : Store n}

theorem loopless_cursor (N : Input n) (hp : p ≠ 0) (hn : ∀ x, x ∉ N x)
    (hh : Blank n h) (hs : Sized s (survey (padded N p))) (x : Fin n) :
    (collect (padded N p) x s h).nodes.pos.val = demand N x := by
  have hl : ∀ y, y ∉ Forward.mirror N y := by
    simpa only [Forward.mirror,List.mem_reverse] using hn
  have hc := (collect_spec N hp x hh hs).nodes.cursor
  rw [padded,Growth.collect_eq N hp,Neighbor.collect_eq (Forward.source_spec N hp).1] at hc
  have he := (Linked.gather_spec _ x (events_spec (Forward.mirror N) x).1 hh).2.2
  exact hc.trans (he.trans (Linked.loopless_row _ hl x))

theorem slots_iff (N : Input n) (hp : p ≠ 0) (hn : ∀ x, x ∉ N x)
    (hh : Blank n h) (hs : Sized s (survey (padded N p))) (k : ℕ) :
    slots N p ≤ k ↔ ∀ x, (collect (padded N p) x s h).nodes.pos.val ≤ k := by
  simp only [slots,ite_eq_right hp,survey_iff N hp,loopless_cursor N hp hn hh hs]

theorem payload (N : Input n) (hp : p ≠ 0) (hs : Sized s (survey (padded N p))) :
    let b := slots N p
    scratchBits n s.nodes.size s.live.size =
      cursorWidth n * (3*n + 3*b + min n b) := by
  simp only [slots,ite_eq_right hp,scratchBits,hs.1,hs.2,clip_spec]
  ring

theorem payload_le (N : Input n) (hp : p ≠ 0) (hs : Sized s (survey (padded N p))) :
    scratchBits n s.nodes.size s.live.size ≤ scratchBits n (min (arcs N) (walks N)) n := by
  have hb := hs.1.trans_le (survey_le N hp)
  have ht := hs.2.trans_le ((clip_spec n _).trans_le (min_le_left _ _))
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)
    (Nat.mul_le_mul_right _ ht)

/-- Applies at every source boundary, also with the fresh reservation.
The destination still carries its logical payload charge. -/
theorem sweep_space (N : Input n) (hp : 0 < p) (hs : Sized s (survey (padded N p))) :
    storedBits (padded N p) + (scratchBits n s.nodes.size s.live.size + Forward.destination N p) ≤
      Growth.allowance N p := by
  have hi := Growth.stored_le N hp
  rw [Growth.allowance,ite_eq_right hp.ne',Forward.destination_eq]
  exact (Nat.add_le_add hi (Nat.add_le_add (payload_le N hp.ne' hs)
    (Packed.payload_degree N hp))).trans (le_max_right _ (Growth.sweepLimit N p))

end DyadicRank.Sieve.Pinned.Discovery.Scratch
