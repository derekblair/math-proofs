import MathProofs.DyadicRank.StoredThreadInstall
import MathProofs.DyadicRank.StoredPathLaunch

/-! Reclaim the frames for packet staging. Bind the source to the
returned image. No restoration or clearing pass precedes the first
candidate pool. -/
noncomputable section
namespace DyadicRank.StoredThread
open StoredPath (Plan Product start compile scale source)
open StoredDispatch (Source Work)
open StoredSink (Circuit Driver)
open StoredIndex (Space address)
open StoredPad (hostList)
open Route (Input)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n : ℕ} {s : Space} {d : Bank}

def plan (o : Order (Fin n)) (N : Input n) (e p b r : ℕ)
    (f : Bank → Source n) (s : Space) (d : Bank) : Plan n p × Scratch :=
  let B := StoredBuild.prepare N
  let z := install o B.1.rows e s d
  let a := z.1
  let A := address n e
  let F := fun (q : Entry) (x : Work) =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    let t := compile (p := p) A a.1.mem (StoredHead.envelope n (depth o)) b q.val r
      (f z.2.mem) B.1 (depth o) o.vertices (start a.2.bank) 0 (fun _ => []) x
    let fee := t.out.1.2.2*scale A+t.out.2.fee
    Product.mk (StoredNet.program t.out.1.1,t.out.1.2.1,fee) (Circuit.program t.producer)
  (⟨F,B.2+(a.1.fee+a.2.fee)⟩,z.2)

theorem plan_spec (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (f : Bank → Source n)
    (hs : StoredPath.Fits n (Arena.entries N) s) (hd : slots n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let z := plan o N e p b r f s d
    z.1 = StoredPath.plan o N e p b r (f z.2.mem) s ∧
      Window 1 (slots n e) d z.2.mem ∧ z.2.cost ≤ extra n e := by
  obtain ⟨he,hw,hc⟩ := install_spec o N hs hd
  refine ⟨?_,hw,hc⟩
  dsimp only [plan,StoredPath.plan,StoredBuild.prepare,StoredStream.clean] at he ⊢
  rw [he]

def wrap {p : ℕ} (a : Fin n) (t : Plan (n+n) p) : Plan n p :=
  let F := fun q x =>
    let v := t.atPrime q x
    let z := StoredNet.wrap a v.out.1
    Product.mk (z.1,v.out.2.1,v.out.2.2+z.2) (Driver.wrap a v.driver)
  ⟨F,t.cost⟩

def launch (o : Order (Fin n)) (N : Input n) (e p b r : ℕ)
    (d : Bank) (s : Space) : Plan n p × Scratch :=
  if h : 0 < n then
    let a : Fin n := ⟨0,h⟩
    let t := plan (StoredPad.order o) (hostList N a) (e+2*n) p b r (source n e) s d
    (wrap a t.1,t.2)
  else (⟨fun _ x => ⟨(StoredPad.empty n p,x,0),Driver.empty n p⟩,0⟩,⟨d,0⟩)

theorem launch_spec (o : Order (Fin n)) (N : Input n) (p b r : ℕ)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s)
    (hd : slots (n+n) (Arena.entries N+2*n) ≤ d.size) :
    let e := Arena.entries N
    let z := launch o N e p b r d s
    z.1 = StoredPath.launch o N e p b r z.2.mem s ∧
      Window 1 (slots (n+n) (e+2*n)) d z.2.mem ∧ z.2.cost ≤ extra (n+n) (e+2*n) := by
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    have ht := plan_spec (StoredPad.order o) (hostList N a) p b r (source n (Arena.entries N))
      (s := s) (by rw [StoredPad.entries_eq]; exact hs)
      (d := d) (by rw [StoredPad.entries_eq]; exact hd)
    rw [StoredPad.entries_eq] at ht
    obtain ⟨he,hw,hc⟩ := ht
    dsimp only
    rw [launch,dite_eq_left h,StoredPath.launch,dite_eq_left h]
    exact ⟨congrArg (wrap a) he,hw,hc⟩
  · dsimp only
    rw [launch,StoredPath.launch,dite_eq_right h,dite_eq_right h]
    exact ⟨rfl,Window.refl _ _ _,Nat.zero_le _⟩

end DyadicRank.StoredThread
