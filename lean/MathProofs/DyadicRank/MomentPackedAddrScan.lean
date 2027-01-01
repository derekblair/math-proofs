import MathProofs.DyadicRank.MomentPackedAddrVisit

/-! Replay the incoming arc order with the addressed splices.
The existing move potential controls the resulting address work. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Route (Input)
open Sieve.Pinned.Discovery (Key)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A k : ℕ}

def traverseArcs (A k : ℕ) : Bank → List (Key n) → Meter Bank
  | a, [] => (a,0,0)
  | a, e :: es => bind (arc A k a e.1 e.2) fun b => traverseArcs A k b es

theorem traverse_bill (hk : stop k n < 2^A) (a : Bank) (es : List (Key n)) :
    Bill A (traverseArcs A k a es) (sweep k a es).1 (sweep k a es).2.1 := by
  induction es generalizing a with
  | nil => exact free A a
  | cons e es ih =>
    rw [traverseArcs,sweep]
    apply Bill.next (arc_bill hk a e.1 e.2)
    exact ih _

def discover (A k : ℕ) (N : Input n) (a : Bank) :=
  bind (boot A k n a) fun b => traverseArcs A k b (MomentLink.arcs N)

theorem discover_bill (hk : stop k n < 2^A) (N : Input n) (a : Bank)
    (ha : stop k n ≤ a.size) :
    Bill A (discover A k N a) (scan k N a).1 (scanProbes N) := by
  have hb := boot_bill hk a
  have ht := traverse_bill hk (start k n a).1 (MomentLink.arcs N)
  have he := congrArg Prod.fst (scan_spec N ha).2.2
  rw [← show (scan k N a).2.1 = scanProbes N from he]
  simp only [discover,scan,(start_spec ha).2.2]
  apply Bill.next hb
  exact ht

end DyadicRank.MomentPacked.Cursor
