import MathProofs.DyadicRank.StoredTransitCache
import MathProofs.DyadicRank.StoredSinkDriverCall
import MathProofs.DyadicRank.StoredOffsetTree

/-! A leaf compiles only its private initialization and return.
Open the same read-only image at each leaf. The ordinary charge
stays in the sink and the second counter measures transport. -/
noncomputable section
namespace DyadicRank.StoredTransit
open StoredSink (State drain drain_append Driver)
open StoredPad (space port positions initRow copyOut)
open StoredJet (Site Program)
open StoredNumber (Reg width)
open StoredOffset (Frame route)
open StoredBind (Aux fill)
open StoredBuild.Block (move)
open Tape (Code Formula)
open Tape.Formula (File slot)
variable {n m p k b : ℕ} {I : Type} {P : Program m p}

structure Pass (Q : Program n p) (f : ℕ → ℕ) (calls : ℕ) where
  run : {k t : ℕ} → ℕ → Frame k Q.k → State t → State t × ℕ
  sound : ∀ {k t : ℕ} (A : ℕ) (a : Frame k Q.k) (s : State t),
    run A a s = (drain A (move (route a) Q.code) s,calls*f (width n p k))

theorem fill_append (g : Aux b → Formula I) (xs : List (Aux b)) (ys : Code (File I k)) :
    fill k g xs ys = fill k g xs [] ++ ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [fill,fill,StoredSynth.emitTo_eq,StoredSynth.emitTo_eq,ih,List.append_assoc]

set_option maxHeartbeats 1200000 in
def call (z : Cache P) (h : ℕ) (g : Site m p → Formula (Site n p)) :
    Pass (StoredPad.call h P g) (fee z) 1 :=
  let d := space m p P.k h
  let e : Reg m p P.k → Reg n p d := port (Site n p) d
  let i := slot (Site n p) d 0
  let j := e (slot (Site m p) P.k 0)
  let xs := positions (Fintype.card (Reg m p P.k))
  let start := Driver.fill (initRow P.k g) xs (Driver.nil (Reg n p d))
  let tail := Driver.copy i j
  { run := fun A a s =>
      let x := start.run A (route a) s
      let y := replay z A n a x
      (tail.run A (route a) y.1,y.2)
    sound := by
      intro k t A a s
      change Frame k d at a
      change (_,_) = (drain A (move (route a)
        (fill d (initRow P.k g) xs (move e P.code ++ copyOut i j))) s,_)
      rw [start.sound,replay_eq,tail.sound,fill_append (initRow P.k g) xs
        (move e P.code ++ copyOut i j),StoredOffset.split,
        StoredOffset.split,drain_append,drain_append,Driver.move_comp,Nat.one_mul]
      rfl }

end DyadicRank.StoredTransit
