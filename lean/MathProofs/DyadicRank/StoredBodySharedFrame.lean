import MathProofs.DyadicRank.StoredBodySharedPlan
import MathProofs.DyadicRank.StoredBodyRoom

/-! The compressed variant can allocate from the actual record count.
It requires neither the survey nor the original body in memory. -/
noncomputable section
namespace DyadicRank.StoredBody.Runs
open StoredBit StoredLift
open StoredWalk (Graph)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable (s : Shape) (N : Graph s.n) (a : Fin s.n) (z : Pattern.Weight s.p s.n)

def build : Family s :=
  let t := emitBody s.p N a
  ⟨a,fun q => lower q t.1,fun _ => t.2⟩

def span := first s.p s.n + 6*(emitBody s.p N a).1.length
def word := max s.digits (Batch.bits (span s N a))
def bank : Bank := Array.replicate (span s N a * word s N a) 0

theorem span_le : span s N a ≤ cells s.p N :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 6 (count_le s.p N a)) _

theorem room_le : (bank s N a).size ≤ (allocate s (StoredWalk.walks N)).size := by
  have h := (span_le s N a).trans (cells_le s.p N)
  rw [bank,allocate,Array.size_replicate,Array.size_replicate]
  exact Nat.mul_le_mul h (max_le_max le_rfl (Batch.bits_mono h))

theorem fits (hp : 0 < s.p) :
    certified (build s N a) z (bank s N a) (word s N a) N := by
  intro q _
  have hs : Stream.cursor ((make q s.p N a).body ++ blank (make q s.p N a)) = span s N a :=
    lower_cursor q (fun _ => 0) _ _
  refine ⟨valid N a s.p q,grouped_make (q := q) N a z hp,?_,?_⟩
  · exact hs.trans_lt ((Batch.lt_two_pow _).trans_le
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  · exact (Nat.mul_le_mul_right _ hs.le).trans_eq (by rw [bank,Array.size_replicate])

def shared := frame (build s N a) z (bank s N a) (word s N a)

theorem shared_spec (hp : 0 < s.p) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (j : Request s.p s.n) :
    Pins.read s.radius (shared s N a z) (position j) = (target N z j,wide s) :=
  frame_spec (build s N a) z (bank s N a) (word s N a) N hN hz
    (le_max_left _ _) (fits s N a z hp) j

end DyadicRank.StoredBody.Runs
