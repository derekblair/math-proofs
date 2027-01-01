import MathProofs.DyadicRank.StoredMeterImage

/-! Preserve the returned frame bank for the packet feed. The old
logical compilation fee is paid once, plus the two measured directory
allowances and the actual root reader charge. -/
noncomputable section
namespace DyadicRank.StoredMeter
open StoredPath (Plan Product start)
open StoredThread (Scratch)
open StoredIndex (Space address)
open StoredDispatch (Work Source Covers Ready Kept factor)
open StoredSink (Circuit)
open StoredStream (clean)
open MomentLocal (quota)
open Route (Input)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r b U : ℕ} {s : Space} {d : Bank} {x : Work} {N : Input n}
  {f : Bank → Source n}

def plan (o : Order (Fin n)) (N : Input n) (e p b r : ℕ)
    (f : Bank → Source n) (s : Space) (d : Bank) : Plan n p × Scratch :=
  let B := StoredBuild.prepare N
  let a := StoredThread.install o B.1.rows e s d
  let A := address n e
  let F := fun (q : Entry) (x : Work) =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    let z := compile (p := p) A a.1.1.mem (StoredHead.envelope n (depth o)) b q.val r
      (f a.2.mem) B.1 (depth o) o.vertices (start a.1.2.bank) 0 (fun _ => []) x
    let t := z.result.out
    let price := t.1.2.2+fee A z+t.2.fee
    Product.mk (StoredNet.program t.1.1,t.1.2.1,price) (Circuit.program z.result.producer)
  (⟨F,B.2+(a.1.1.fee+a.1.2.fee)⟩,a.2)

theorem plan_le (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (f : Bank → Source n)
    (hs : StoredPath.Fits n (Arena.entries N) s) (hd : StoredThread.slots n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let z := plan o N e p b r f s d
    z.1.cost ≤ StoredPath.creation n e ∧ z.2.cost ≤ StoredThread.extra n e := by
  obtain ⟨he,_,hc⟩ := StoredThread.install_spec o N hs hd
  refine ⟨?_,hc⟩
  dsimp only [plan,StoredBuild.prepare,clean] at he ⊢
  rw [he]
  exact Nat.add_le_add (StoredBuild.prepare_bound N) (StoredPath.install_spec o N hs).2.2.1

set_option maxHeartbeats 2300000 in
theorem plan_spec (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Entry) (hq : q.val ≤ 2^b)
    (hf : ∀ d' : Bank, d'.size = d.size → @Covers n N q.val U ⟨q.property⟩ (f d'))
    (hs : StoredPath.Fits n (Arena.entries N) s)
    (hd : StoredThread.slots n (Arena.entries N) ≤ d.size) (hx : Ready n b r x) :
    let e := Arena.entries N
    let z := ((plan o N e p b r f s d).1.atPrime q x).out
    z.1 = StoredNet.builder n p b o N q ∧ Kept n b r x z.2.1 ∧
      z.2.2 ≤ quota n e r p * factor n (depth o) p b r U +
        reserve n e (depth o) p r + StoredPath.roots n e := by
  let : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨hi,hsize,_⟩ := StoredThread.install_spec o N hs hd
  obtain ⟨u,ht,hc⟩ := (StoredPath.install_spec o N hs).2.2.2
  have hf' := hf _ hsize.size
  obtain ⟨he,hw,hv⟩ := StoredDispatch.start_spec o hr hp ha q hq hf' hx
  have hk : 0+(depth o+1)*n+1 ≤ StoredHead.envelope n (depth o) :=
    by simp [StoredHead.envelope]
  obtain ⟨hb,hm⟩ := counters (p := p) hq hf' hr (StoredBuild.prepare N).1 _ _ 0
    (fun _ => []) o.nodup ha hk hx ht
  have hu := charge_le o N ha _ hb hm
  have hz := compile_eq (p := p) (StoredHead.envelope n (depth o)) b q.val r
    (f (StoredThread.install o (clean N) (Arena.entries N) s d).2.mem)
    (StoredBuild.prepare N).1 (depth o) o.vertices _ ht 0 (fun _ => []) x
  dsimp only [StoredDispatch.start] at he hw hv
  dsimp only [plan,StoredBuild.prepare,clean] at hi hz ⊢
  rw [hi,hz]
  exact ⟨he,hw,Nat.add_le_add (Nat.add_le_add hv hu) hc⟩

end DyadicRank.StoredMeter
