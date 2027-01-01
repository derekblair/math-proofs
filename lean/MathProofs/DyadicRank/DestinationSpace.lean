import MathProofs.DyadicRank.DestinationPrefix
import MathProofs.DyadicRank.DestinationCost
import MathProofs.DyadicRank.ScratchSpace

/-! A header move can coexist with the image allocation, or an
image move with the header allocation. The two moves are serial. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Route (Input)
open Packed (payloadBits imageCount directory_length contents_eq)
open Linked (scratchBits arcs)
open Neighbor (storedBits indexBits)
variable {n p : ℕ} {N : Input n} {w : Writer n}

def retained (w : Writer n) :=
  payloadBits n w.heads.block.data.size w.data.block.data.size

def envelope (w : Writer n) :=
  max (payloadBits n w.heads.block.meter.peak w.data.block.data.size)
    (payloadBits n w.heads.block.data.size w.data.block.meter.peak)

private theorem payload_mono {e f u v : ℕ} (he : e ≤ f) (hu : u ≤ v) :
    payloadBits n e u ≤ payloadBits n f v :=
  Nat.add_le_add (Nat.mul_le_mul_right _ he) (Nat.mul_le_mul_right _ hu)

theorem header_space {us vs : List (Job n)} (h : Covers N p (us ++ vs))
    (hw : Written w (us ++ vs)) :
    let z := us.foldl emit (start n)
    payloadBits n z.heads.block.meter.peak z.data.block.data.size ≤ envelope w := by
  obtain ⟨hh,hd⟩ := header_prefix h hw
  exact (payload_mono (n := n) hh hd).trans (le_max_left _ _)

theorem image_space {us vs : List (Job n)} {j : Job n}
    (h : Covers N p (us ++ j::vs)) (hw : Written w (us ++ j::vs))
    (xs ys : List (Fin n)) (hj : j.2 = xs ++ ys) :
    let z := us.foldl emit (start n)
    let r := xs.foldl accept (beginRow z.data)
    payloadBits n z.heads.block.data.size r.data.block.meter.peak ≤ envelope w := by
  obtain ⟨hh,hd⟩ := image_prefix h hw xs ys hj
  exact (payload_mono (n := n) hh hd).trans (le_max_right _ _)

theorem space (N : Input n) (p : ℕ) :
    let z := output N p
    let e := (eligible N p).card
    let u := imageCount N p
    retained z = payloadBits n (Growth.capacity e) (Growth.capacity u) ∧
    retained z ≤ 2*payloadBits n e u ∧ envelope z ≤ 3*payloadBits n e u := by
  have hw := output_spec N p
  have hc := Forward.covers N p
  obtain ⟨hh,_,_,he,ha⟩ := hw.heads.totals
  obtain ⟨hd,_,_,hu,hb⟩ := hw.data.totals
  rw [directory_length,hc.count] at hh he ha
  rw [contents_eq hc] at hd hu hb
  refine ⟨by rw [retained,hh,hd],(payload_mono (n := n) he hu).trans_eq ?_,?_⟩
  · unfold payloadBits
    ring
  · have he' := he.trans (Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide))
    have hu' := hu.trans (Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide))
    refine (max_le (payload_mono (n := n) ha hu') (payload_mono he' hb)).trans_eq ?_
    unfold payloadBits
    ring

def sweepLimit (N : Input n) (p : ℕ) :=
  indexBits n (2*arcs N) + (scratchBits n (min (arcs N) (walks N)) n +
    3*payloadBits n (walks N/p) (walks N))

theorem sweep_space (N : Input n) (hp : 0 < p) {s : Scratch.Store n}
    (hs : Scratch.Sized s (Scratch.survey (Scratch.padded N p))) :
    storedBits (Scratch.padded N p) +
      (scratchBits n s.nodes.size s.live.size + envelope (output N p)) ≤ sweepLimit N p := by
  have hd := (space N p).2.2.trans (Nat.mul_le_mul_left 3 (Packed.payload_degree N hp))
  exact Nat.add_le_add (Growth.stored_le N hp)
    (Nat.add_le_add (Scratch.payload_le N hp.ne' hs) hd)

theorem zero_space (N : Input n) :
    envelope (output N 0) ≤ 3*payloadBits n (eligible N 0).card 0 := by
  simpa only [imageCount,ite_true] using (space N 0).2.2

end DyadicRank.Sieve.Pinned.Discovery.Destination
