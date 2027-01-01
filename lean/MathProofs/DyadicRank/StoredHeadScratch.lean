import MathProofs.DyadicRank.StoredHeadPolls
import MathProofs.DyadicRank.StoredHeadPackets

/-! Use a representative scratch array in the pure generator.
Every sufficiently large dirty array has exactly the same behavior,
including the measured cost. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word narrow)
open Batch (bits lt_two_pow)
open StoredStream (width sorted packet)
open StoredPivot (active scanFee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [LinearOrder I] [Fintype I] {n A : ℕ} {d s : Bank}

def pointerWidth (A n : ℕ) := bits (shelf A n)

def staged (n : ℕ) (d : Bank) (c : I → Option (Word A)) :=
  let s := Array.replicate (shelf A n) (narrow 1 0)
  buffered n (pointerWidth A n) d n s c

omit [LinearOrder I] in
theorem scratch_fit (A : ℕ) (hi : Fintype.card I ≤ n) :
    shelf A (Fintype.card I) ≤ shelf A n := Nat.mul_le_mul_right _ hi

theorem staged_eq (hi : Fintype.card I ≤ n) (hs : shelf A n ≤ s.size)
    (c : I → Option (Word A)) :
    staged n d c = buffered n (pointerWidth A n) d n s c := by
  have hz : shelf A n = (Array.replicate (shelf A n) (narrow 1 0)).size := by simp
  have hb : shelf A (Fintype.card I) < 2^pointerWidth A n :=
    (scratch_fit A hi).trans_lt (lt_two_pow _)
  rw [staged,buffered_eq d n c ((scratch_fit A hi).trans_eq hz) hb,
    buffered_eq d n c ((scratch_fit A hi).trans hs) hb]

def readCost (A n : ℕ) :=
  width n + MomentStream.inputCost A (bits n) + toll A (pointerWidth A n)

theorem staged_spec (q : ℕ) [Fact q.Prime] (R : I → Finset (Fin n)) (hi : Fintype.card I ≤ n)
    {c : I → Option (Word A)} (h : Ready d c (sorted R)) :
    let a := staged n d c
    a.1 = ((active R).sort (· ≤ ·)).map (packet R) ∧
      a.2 ≤ scanFee (ZMod q) R * readCost A n := by
  have hz : shelf A n = (Array.replicate (shelf A n) (narrow 1 0)).size := by simp
  have hb : shelf A (Fintype.card I) < 2^pointerWidth A n :=
    (scratch_fit A hi).trans_lt (lt_two_pow _)
  obtain ⟨he,ht⟩ := packets q R h
  dsimp only [staged]
  rw [buffered_eq d n c ((scratch_fit A hi).trans_eq hz) hb]
  refine ⟨he,?_⟩
  rw [readCost,Nat.mul_add]
  refine Nat.add_le_add ht ?_
  simp only [he,List.length_map,Finset.length_sort,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (min_le_right _ _)).trans
    (slots_le q R))

end DyadicRank.StoredHead
