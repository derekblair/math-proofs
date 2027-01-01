import MathProofs.DyadicRank.StoredBodyFrame
import MathProofs.DyadicRank.StoredWalkReserve

/-! Use the walk survey to choose an allocation. The address width
continues to depend on the input dimensions alone. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open StoredWalk (Graph raw walks walks_le)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

def capacity (p n W : ℕ) := first p n + 6*((2*p+2)*W)

theorem cells_le {n : ℕ} (p : ℕ) (N : Graph n) :
    cells p N ≤ capacity p n (walks N) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 6 (size_le p N)) _

variable (s : Shape) (N : Graph s.n) (a : Fin s.n) (z : Pattern.Weight s.p s.n)

theorem capacity_le (he : raw N = s.e) : capacity s.p s.n (walks N) ≤ s.cells := by
  let Q := s.e*(s.n+1)+(s.n+1)*(s.n+1)^s.p
  have hn : s.n + 1 ≤ (s.n+1)*(s.n+1)^s.p :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hw := walks_le N
  rw [he,Nat.mul_comm s.n] at hw
  have h₁ : walks N ≤ Q := by unfold Q; rw [Nat.mul_succ s.e]; omega
  have h₂ : s.n+1 ≤ Q := by unfold Q; omega
  have hx : (s.p+2)*s.n ≤ 2*(Q*(s.p+1)) := by
    rw [Nat.mul_comm (s.p+2), Nat.mul_left_comm 2]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hy : (2*s.p+2)*walks N ≤ 2*(Q*(s.p+1)) := by
    rw [Nat.mul_comm (2*s.p+2), Nat.mul_left_comm 2]
    exact Nat.mul_le_mul h₁ (by omega)
  have hc : capacity s.p s.n (walks N) ≤ 2308 + 2*((s.p+2)*s.n) + 20*(Q*(s.p+1)) := by
    unfold capacity first width
    rw [Nat.mul_left_comm (s.p+2) 2]
    omega
  refine hc.trans (le_trans (Nat.add_le_add_left ?_ _) (Nat.le_add_left _ (words s.n s.e)))
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.factorial_pos s.p))
  rw [Nat.mul_left_comm 20 Q]
  exact Nat.mul_le_mul_left Q (le_trans (Nat.mul_le_mul_right (s.p+1)
    (show 20 ≤ 10^7 by decide)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos
      (show 0 < s.height by unfold Shape.height; omega))))

def family : Family s :=
  let t := generate s.p N a
  ⟨a,fun q => lower q t.1,fun _ => t.2⟩

def allocate (s : Shape) (W : ℕ) : Bank :=
  Array.replicate (capacity s.p s.n W*s.machine.word) 0

def output := frame (family s N a) z (allocate s (walks N))

theorem certificate (hp : 0 < s.p) (he : raw N = s.e) :
    certified (family s N a) z (allocate s (walks N)) N := by
  intro q _
  refine ⟨supplied_program q s.p N a,grouped_program N a z hp,?_,?_⟩
  · exact (program_cursor q s.p N a).trans_le ((cells_le s.p N).trans (capacity_le s N he))
  · exact (Nat.mul_le_mul_right s.machine.word
      ((program_cursor q s.p N a).trans_le (cells_le s.p N))).trans_eq Array.size_replicate.symm

theorem output_spec (hp : 0 < s.p) (he : raw N = s.e) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (j : Request s.p s.n) :
    Pins.read s.radius (output s N a z) (position j) = (target N z j,s.machine.word) :=
  frame_spec _ _ _ _ hN hz (certificate s N a z hp he) j

end DyadicRank.StoredBody
