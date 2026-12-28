import MathProofs.DyadicRank.MomentKeyProgram
import MathProofs.DyadicRank.MomentEmitDirectory

/-! Logical transfers in local tables. A frame check allows a row
and a membership path per partner. The enumeration allowance assumes
a finite-product iterator with one digit per active role. -/
noncomputable section
namespace DyadicRank.MomentKey
open Batch (bits)
open Cache.Slots (transfer)
open Cache (readInts)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p g : ℕ}

def unitCost (h : ℕ) := transfer (h+1) (h+1)

/-- One initial presence table, three transfers for each ID at
each level, then the plan with each touched mark cleared. -/
def setupCost (n h d t : ℕ) := (n+1+3*n*d+t)*unitCost h

def eventCost (h k : ℕ) := (k+1)*(8*unitCost h + 2*(h+1) + k+2)

def extra (n h k g : ℕ) :=
  setupCost n h h (planLimit n h) + (n+1)*g*(h+1)*eventCost h k

def cost (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  setupCost n (bits n) (depth o) (plan (depth o) o.vertices (books o N)).2 +
    (program o N p).events*eventCost (bits n) (2+p)

theorem cost_le (o : Order (Fin n)) (N : Input n) (p : ℕ)
    (hl : (program o N p).expr.size ≤ (n+1)*g) :
    cost o N p ≤ extra n (bits n) (2+p) g := by
  have hd := MomentLevel.level_le o
  have hp := plan_bound o (books o N)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _
    ((events_le o N p).trans (Nat.mul_le_mul_right _ hl)))
  exact Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _) hp)

def price (n e h g u p : ℕ) := extra n h (2+p) g + MomentEmit.price n e h g u p

def write (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let x := program o N p
  let y := MomentEmit.run (3*depth o+2) M (MomentEmit.sizeUp x.expr) w old
  (y.1,cost o N p + ((MomentLevel.directory o N).2+y.2))

set_option maxHeartbeats 800000 in
theorem write_bound (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (hl : (MomentShore.program o N p).size ≤ (n+1)*g) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n) g (bits M) p := by
  have hs := (length_eq o N p).le.trans hl
  obtain ⟨he,hy,hc⟩ := MomentEmit.run_bound o N hn M w hm hw old
    (MomentEmit.sizeUp_ok (program o N p).expr) (agrees o N p) (simple o N p) (peak_le o N p) hs
  exact ⟨he,hy,Nat.add_le_add (cost_le o N p hs)
    (Nat.add_le_add (MomentLevel.directory_cost o N) hc)⟩

end DyadicRank.MomentKey
