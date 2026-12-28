import HassePairedProjection

/-! Sum a statistic of both endpoints of a stack on every original
instruction. The compact calculation visits each stored block once.
It does not need to expand the private runs, even for a statistic
which charges a positive amount on an unchanged stack. -/
namespace HasseCounting.Stack.Replay.Projection

variable {E : Type}

def total (f : E → ℕ) (bs : Blocks E) : ℕ :=
  (bs.map fun b => b.1 * f b.2).sum

private theorem repeat_sum (f : E → ℕ) (e : E) (n a : ℕ) :
    (List.replicate n e).foldl (fun z x => z + f x) a = a + n * f e := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, Nat.succ_mul]
    omega

theorem total_spec (f : E → ℕ) (bs : Blocks E) (a : ℕ) :
    (decode bs).foldl (fun z x => z + f x) a = a + total f bs := by
  induction bs generalizing a with
  | nil => simp [decode, total]
  | cons b bs ih =>
    rw [total, List.map_cons, List.sum_cons]
    change (List.replicate b.1 b.2 ++ decode bs).foldl (fun z x => z + f x) a =
      a + (b.1 * f b.2 + total f bs)
    rw [List.foldl_append, repeat_sum, ih, Nat.add_assoc]

end HasseCounting.Stack.Replay.Projection

namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def portCost (k : Bus) (f : List Bool → List Bool → ℕ) : Event → ℕ
  | .direct e => f (e.1.stk k) (e.2.stk k)
  | .inside _ s t => f (s k) (t k)

private theorem read_port (k : Bus) (off : activePort k = false)
    (f : List Bool → List Bool → ℕ) (e : PairedEdge) :
    portCost k f (observeEdge e) = f (e.1.stk k) (e.2.stk k) := by
  unfold observeEdge
  cases e.1.l.bind pairedSite.read <;> simp [eventAt, portCost, caller, off]

/-- In particular, source length sums count bit-steps. A comparison
of the two words counts changes even when their lengths agree. -/
theorem paired_port_total (I : Input) (k : Bus) (off : activePort k = false)
    (f : List Bool → List Bool → ℕ) :
    total (portCost k f) (pairedBlocks I) =
      (walkPaired I (fun z c d => z + f (c.stk k) (d.stk k)) 0).1.2 := by
  have eq := paired_block_fold (A := ℕ) I (fun z e => z + portCost k f e) 0
  rw [total_spec (portCost k f), Nat.zero_add] at eq
  have same : (fun (z : ℕ) (c d : Config Bus (Label pairedBody.Lbl)) =>
      z + portCost k f (observeEdge (c,d))) =
      (fun z c d => z + f (c.stk k) (d.stk k)) := by
    funext z c d
    rw [read_port k off f]
  rw [same] at eq
  exact eq

end HasseCounting.Stack.SampleSweep.Segment
