import MathProofs.DyadicRank.StoredWordPanelNet
import MathProofs.DyadicRank.StoredNetSupply

/-! Route once outside the prime loop. The word scan, replay and
numeral emission give the same code for every fitting prime. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Input route)
open Radix.PrimeTape (Entry)
variable {n p b r : ℕ}

def builder (n p b : ℕ) : StoredPad.Builder n p := fun o N =>
  let B := (StoredBuild.prepare N).1
  let T := (route B.rows (depth o) o.vertices).1
  fun q =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    StoredNet.program (compile (p := p) q.val b B (depth o) o.vertices T 0 (fun _ => []))

theorem builder_eq (o : Order (Fin n)) (N : Input n) (p : ℕ) (q : Entry)
    (hq : q.val ≤ 2^b) : builder n p b o N q = StoredNet.builder n p b o N q := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  exact congrArg StoredNet.program (compile_eq (p := p) hq N (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => []))

theorem supplies (n b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    StoredPad.Supplies (builder n p b) r (StoredNet.allowance n p b) b := by
  intro o N hn ha q hq ho
  rw [builder_eq o N p q hq]
  exact StoredNet.supplies n b hr hp o N hn ha q hq ho

def routing (n e : ℕ) := Route.height n * Route.level n n e

theorem routing_le (o : Order (Fin n)) (N : Input n) :
    (route (clean N) (depth o) o.vertices).2 ≤ routing n (Arena.entries N) := by
  have he : (∑ x, (clean N x).length) ≤ Arena.entries N := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [clean_eq,Finset.length_sort]
    exact (N x).toFinset_card_le
  refine (Route.order_cost (clean N) o).trans ?_
  unfold Route.allowance routing Route.level
  gcongr

end DyadicRank.StoredStream
