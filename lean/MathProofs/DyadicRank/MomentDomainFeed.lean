import MathProofs.DyadicRank.MomentDomainSweep
import MathProofs.DyadicRank.SegmentRecovery

/-! Feed the scaled coordinates to the joint CRT, retaining the frame
array across primes. Scale only once per coordinate and prime. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Tape.Ram Cache.Slots Sieve Sieve.Pinned
open MomentTwin (Plan Bank)
variable {n p b M : ℕ}

def feed (P : Plan n) (N : Route.Input n) (b M : ℕ) (w : Rows n p) :
    Radix.Joint.Feed (Role p × Fin n) (Bank n p b) :=
  fun q m =>
    let z := convertWeight b q.val M w
    let y := sweep P N p q.val (fun j => (z j).1) m
    let point := fun j =>
      let a := scale q.val y.1 j
      (a.1,(z j).2+a.2+2*transfer (regWidth n (p+2)) b)
    ⟨point,initFee n (p+2) b+y.2,y.1.mem⟩

set_option maxHeartbeats 800000 in
theorem feed_good {P : Plan n} {N : Route.Input n} (h : P.Sound N) (hp : 0 < p) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun m : Bank n p b => m.size = depthLimit n (p+2))
      (feed P N b M w) (fun j => entry N w j.1 j.2)
      (initFee n (p+2) b + cap P N p b) (segmentPoint n (p+2) b M) q := by
  intro m hm
  let : Fact q.val.Prime := ⟨q.property⟩
  let x := weights (ZMod q.val) w
  have hx : (fun j => (convertWeight b q.val M w j).1) = Tape.Words.regs x :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  obtain ⟨hs,hc⟩ := sweep_spec hq h hp x (m := m) hm
  simp only [feed,hx]
  refine ⟨hs.1,Nat.add_le_add_left hc _,?_⟩
  rintro ⟨s,a⟩
  have hy := hs.scale_eq hq (s,a)
  have hv : ((circuit N p).all x).1 (s,a) = (entry N w s a : ZMod q.val) :=
    all_entries N w s a
  rw [hv] at hy
  have ht := congrArg₂ Nat.add (congrArg Prod.snd (convertWeight_spec hq w hw (s,a)))
    (congrArg Prod.snd hy)
  exact ⟨congrArg Prod.fst hy,Nat.add_le_add_right ht.le _⟩

end DyadicRank.MomentDomain
