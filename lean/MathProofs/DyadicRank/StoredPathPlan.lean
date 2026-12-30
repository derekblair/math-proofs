import MathProofs.DyadicRank.StoredPathCompile
import MathProofs.DyadicRank.StoredPathSupply

/-! The machine retains the prepared input and two bank images.
A prime starts a fresh root cursor. Its producer and charge are
computed with the very same choices of bases and rectangle bodies. -/
noncomputable section
namespace DyadicRank.StoredPath
open Batch (bits)
open StoredSink (Driver Circuit)
open StoredDispatch (Work Source Covers Kept Ready factor)
open StoredJet (Program)
open StoredIndex (Space address)
open Route (Input)
open MomentLocal (quota)
open Radix.PrimeTape (Entry)
variable {n e p b r U : ℕ} {N : Input n} {s : Space} {x : Work} {f : Source n}

structure Product (n p : ℕ) where
  out : Program n p × Work × ℕ
  driver : Driver out.1.code

structure Plan (n p : ℕ) where
  atPrime : Entry → Work → Product n p
  cost : ℕ

def plan (o : Order (Fin n)) (N : Input n) (e p b r : ℕ) (f : Source n)
    (s : Space) : Plan n p :=
  let B := StoredBuild.prepare N
  let a := install o B.1.rows e s
  let A := address n e
  let F := fun (q : Entry) (x : Work) =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    let z := compile (p := p) A a.1.mem (StoredHead.envelope n (depth o)) b q.val r f B.1
      (depth o) o.vertices (start a.2.bank) 0 (fun _ => []) x
    let fee := z.out.1.2.2*scale A+z.out.2.fee
    Product.mk (StoredNet.program z.out.1.1,z.out.1.2.1,fee) (Circuit.program z.producer)
  ⟨F,B.2+(a.1.fee+a.2.fee)⟩

def creation (n e : ℕ) := 2*MomentTwin.transposePrice n e (bits n)+setup n e

theorem plan_le (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (f : Source n)
    (hs : Fits n (Arena.entries N) s) :
    (plan o N (Arena.entries N) p b r f s).cost ≤ creation n (Arena.entries N) :=
  Nat.add_le_add (StoredBuild.prepare_bound N) (install_spec o N hs).2.2.1

set_option maxHeartbeats 2200000 in
theorem plan_spec (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Entry) (hq : q.val ≤ 2^b) (hf : @Covers n N q.val U ⟨q.property⟩ f)
    (hs : Fits n (Arena.entries N) s) (hx : Ready n b r x) :
    let e := Arena.entries N
    let z := ((plan o N e p b r f s).atPrime q x).out
    z.1 = StoredNet.builder n p b o N q ∧ Kept n b r x z.2.1 ∧
      z.2.2 ≤ quota n e r p * factor n (depth o) p b r U * scale (address n e)+roots n e := by
  let : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨u,hi,hc⟩ := (install_spec o N hs).2.2.2
  obtain ⟨he,hw,ht⟩ := StoredDispatch.start_spec o hr hp ha q hq hf hx
  have hv := compile_eq (p := p) (StoredHead.envelope n (depth o)) b q.val r f
    (StoredBuild.prepare N).1 (depth o) o.vertices _ hi 0 (fun _ => []) x
  dsimp only [plan]
  dsimp only [StoredDispatch.start] at he hw ht
  dsimp only [StoredBuild.prepare,StoredStream.clean] at hv ⊢
  rw [hv]
  exact ⟨he,hw,Nat.add_le_add (Nat.mul_le_mul_right _ ht) hc⟩

end DyadicRank.StoredPath
