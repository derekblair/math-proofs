import MathProofs.DyadicRank.MomentPostProof
import MathProofs.DyadicRank.MomentFusionPlan

/-! The walking threshold comes from distinct degrees. The root
cell from the physical traversal replaces the capped survey value. -/
noncomputable section
namespace DyadicRank.MomentPost
open Batch (bits)
open MomentWire (Cells)
open MomentKey (books plan)
open MomentTwin (walkCount counted)
open Cache.Slots.Deferred.Direct (surveyPins)
open Sieve.Pinned (walks)
open Route (Input)
variable {n : ℕ}

def block (G : Input n) (p : ℕ) := span (2+p) (walkCount (surveyPins G).1)

def space (o : Order (Fin n)) (G : Input n) (p : ℕ) := depth o * block G p

def scan (o : Order (Fin n)) (G : Input n) (p : ℕ) :=
  visit (2+p) (walkCount (surveyPins G).1) (plan (depth o) o.vertices (books o G)).1

theorem exact_fit (o : Order (Fin n)) (G : Input n) (p m : ℕ) :
    Fits (block G p) (plan (depth o) o.vertices (books o G)).1 m ↔ space o G p ≤ m := by
  rw [fits_iff,(dimensions _ _ _).1,space]

theorem scan_spec (o : Order (Fin n)) (G : Input n) (p : ℕ) {s : Cells}
    (hs : space o G p ≤ s.length) :
    let z := scan o G p s
    z.row[2+p]! = MomentFusion.score o G p ∧
      MomentReuse.Keeps (space o G p) s z.tape ∧
      z.moves = (2^depth o-1)*(8*block G p) := by
  have hf := (exact_fit o G p (space o G p)).mpr le_rfl
  obtain ⟨he,hk,hc⟩ := visit_spec (2+p) (walkCount (surveyPins G).1) _ s hf hs
  have hn := (dimensions (depth o) o.vertices (books o G)).2
  have ht : forks (plan (depth o) o.vertices (books o G)).1 = 2^depth o-1 := by omega
  rw [ht] at hc
  exact ⟨congrArg (fun x : Array ℕ => x[2+p]!) he,hk,hc⟩

def width (h p : ℕ) := (2+p+1)*(3*h)

theorem block_le (G : Input n) (p : ℕ) : block G p ≤ width (bits n) p := by
  rw [block,counted]
  exact Nat.mul_le_mul_left _ (MomentChoice.walks_digits G)

theorem space_le (o : Order (Fin n)) (G : Input n) (p : ℕ) :
    space o G p ≤ bits n * width (bits n) p :=
  Nat.mul_le_mul (MomentLevel.level_le o) (block_le G p)

def rate (h p : ℕ) := 3*(h*width h p)+1+2*(8*width h p)

theorem traffic (o : Order (Fin n)) (G : Input n) (p z : ℕ) (hz : n+1 ≤ z) :
    3*space o G p+1 + (2^depth o-1)*(8*block G p) ≤ z*rate (bits n) p := by
  have ht : 2^depth o-1 ≤ z*2 :=
    (Nat.sub_le _ _).trans ((MomentShore.tree_rows o).trans (Nat.mul_le_mul_right _ hz))
  rw [rate,Nat.mul_add z,← Nat.mul_assoc z 2]
  exact Nat.add_le_add ((Nat.succ_le_succ (Nat.mul_le_mul_left 3 (space_le o G p))).trans
    (Nat.le_mul_of_pos_left _ (by omega))) (Nat.mul_le_mul ht (Nat.mul_le_mul_left _ (block_le G p)))

end DyadicRank.MomentPost
