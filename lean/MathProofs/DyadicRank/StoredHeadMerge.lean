import MathProofs.DyadicRank.StoredHeadSweep

/-! The input lists appear only in the invariant. Every poll reads
one word per candidate, including stops, with no free end test. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open Batch (bits)
open MomentStream (inputCost)
open StoredStream (pick heads peel)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [LinearOrder I] [Fintype I] {n A : ℕ}
variable {d : Bank} {c : I → Option (Word A)} {L : I → List (Fin n)}

theorem sweep_spec (k : ℕ) (h : Ready d c L) :
    let a := StoredStream.merge k L
    let z := sweep n d k c
    z.1 = a.1 ∧ z.2 ≤ a.2 + (a.1.length+1)*(Fintype.card I*inputCost A (bits n)) := by
  induction k generalizing c L with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    simp only [unfold_sweep,h.heads_eq,h.traffic_eq,StoredStream.merge]
    cases e : (pick (heads L)).1 with
    | none =>
      refine ⟨rfl,?_⟩
      simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
      exact (Nat.add_comm _ _).le
    | some j =>
      obtain ⟨hh,hp⟩ := h.peel_eq j
      obtain ⟨he,hc⟩ := ih (h.next j)
      simp only [hh,hp,he,List.length_cons]
      refine ⟨by trivial,(Nat.add_le_add_left hc _).trans_eq ?_⟩
      ring

end DyadicRank.StoredHead
