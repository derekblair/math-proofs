import MathProofs.DyadicRank.StoredRetainedQueue

/-! A consumer of finished plans. The only graph-dependent argument
is the finite list of issues. The final state agrees with the signed
controller, including the spent bank and all attached counters. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBit StoredLift
open StoredBody (State wide chain pack)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {s : Shape} (z : Pattern.Weight s.p s.n)

def playOne (w : ℕ) (d : Issue) (r : State (wide s)) : State (wide s) :=
  let c := d.plan
  let v := weights d.q z
  let t := StoredReuse.Machine.run (schedule c v) r.bank w
  let y := pack w s.p s.n (combine c v (partitions s.p) t.answers) t.bank
  let pair := fun (i : ℕ) => (if i = 0 then 1 else v ((i-1)/s.n,(i-1)%s.n),
    Stream.field d.q w y.1 i)
  ⟨y.1,Pins.turn s.digits (wide s) s.radius ((s.p+2)*s.n+1) d.q pair r.result,
    4*c.body.length + t.moves + y.2 + r.transfers⟩

def playback (b : Bank) (w : ℕ) (ds : List Issue) : State (wide s) :=
  let init := Pins.scan s.digits (wide s) s.radius ((s.p+2)*s.n+1) (fun _ _ => (0,0)) []
  ds.foldr (playOne (s := s) z w) ⟨b,init,0⟩

def deliver (ds : List Issue) :=
  let C := peak ds
  let w := max s.digits (Batch.bits C)
  playback (s := s) z (Array.replicate (C*w) 0) w ds

namespace Input
variable (x : Input s.n)

theorem playback_eq (b : Bank) (w : ℕ) (qs : List ℕ) :
    playback (s := s) z b w (qs.map (x.issue (s := s))) =
      chain (x.family (s := s)) z b w qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,chain]
    exact congrArg (playOne (s := s) z w (x.issue (s := s) q)) ih

theorem deliver_eq : deliver (s := s) z (x.issues (s := s)) = x.serve (s := s) z := by
  unfold deliver
  rw [x.issue_peak]
  exact playback_eq z x _ _ _

end Input
end DyadicRank.StoredRetained
