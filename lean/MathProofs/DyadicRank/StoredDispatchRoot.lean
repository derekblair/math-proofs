import MathProofs.DyadicRank.StoredDispatchCompile
import MathProofs.DyadicRank.StoredBuildVisitRounds
import MathProofs.DyadicRank.StoredWordPanelSupply

/-! A rate for one complete independent program, including the two
full projection filters and all three counter walks in each direction. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open MomentLocal (quota)
open StoredHead (envelope)
open StoredStream (clean width)
open StoredBuild (prepare)
open Route (Input route)
open Radix.PrimeTape (Entry)
variable {n p b r q U : ℕ} [Fact q.Prime] {N : Input n} {x : Work} {f : Source n}

def factor (n h p b r U : ℕ) :=
  StoredPivot.rate h * cutRate n b r U +
    StoredBuild.visitRate h p * (width n+1) +
    4*test n p (envelope n h) + 4*bits n*h

theorem limit_le (o : Order (Fin n)) (N : Input n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (b U : ℕ) :
    let h := depth o
    limit (envelope n h) b q r U N (prepare N).1 p h o.vertices 0 ≤
      quota n (Arena.entries N) r p * factor n h p b r U := by
  let Q := quota n (Arena.entries N) r p
  have hn : n ≤ Q := (Nat.le_succ n).trans (MomentLocal.quota_base _ _ hr hp).1
  have hc := Nat.mul_le_mul_right (cutRate n b r U)
    (StoredPivot.quota_bound (q := q) o N hr hp ha)
  have ht := Nat.mul_le_mul_right (width n+1)
    (StoredBuild.visits_root (q := q) o N hr hp ha)
  have hd := (StoredHead.choices_le o p).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 hn))
  have hw := Nat.mul_le_mul_right (depth o) (Nat.mul_le_mul_right (bits n)
    (Nat.mul_le_mul_left 4 ((Arena.length_eq o).trans_le hn)))
  dsimp only [limit]
  rw [StoredStream.inspection_eq]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc ht) hd) hw).trans_eq ?_
  unfold factor test Q
  ring

def start (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (f : Source n) :
    (Entry → Work → StoredJet.Program n p × Work × ℕ) × ℕ :=
  let B := prepare N
  let T := route B.1.rows (depth o) o.vertices
  let F := fun (q : Entry) (x : Work) =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    let z := compile (p := p) (envelope n (depth o)) b q.val r f B.1 (depth o)
      o.vertices T.1 0 (fun _ => []) x
    (StoredNet.program z.1,z.2)
  (F,B.2+T.2)

def setup (n e : ℕ) :=
  2*MomentTwin.transposePrice n e (bits n) + StoredStream.routing n e

theorem start_le (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (f : Source n) :
    (start o N p b r f).2 ≤ setup n (Arena.entries N) :=
  Nat.add_le_add (StoredBuild.prepare_bound N) (StoredStream.routing_le o N)

set_option maxHeartbeats 1600000 in
theorem start_spec (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Entry) (hq : q.val ≤ 2^b)
    (hf : @Covers n N q.val U ⟨q.property⟩ f) (hx : Ready n b r x) :
    let z := (start o N p b r f).1 q x
    z.1 = StoredNet.builder n p b o N q ∧ Kept n b r x z.2.1 ∧
      z.2.2 ≤ quota n (Arena.entries N) r p * factor n (depth o) p b r U := by
  let : Fact q.val.Prime := ⟨q.property⟩
  have hk : 0+(depth o+1)*n+1 ≤ envelope n (depth o) := by simp [envelope]
  obtain ⟨he,hw,hc⟩ := compile_spec (p := p) hq hf hr (prepare N).1 _ _ 0
    (fun _ => []) o.nodup ha hk hx
  exact ⟨congrArg StoredNet.program he,hw,hc.trans (limit_le o N hr hp ha b U)⟩

end DyadicRank.StoredDispatch
