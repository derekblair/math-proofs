import URMSieveWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

open Routing
open Memory.Frame (marks)
variable {n m r : ℕ}

theorem opening_eq (t b : List Bool) (len : t.length = tapeBits n m r) :
    openingWork (sizes n m) t b = r*Mill.coreCost n m := by
  have u : Kit.mk (marks (cellBits n m)) (marks m) (marks (2+(n+1))) (marks r) =
      kit n m r := rfl
  simp only [openingWork,sizes,Extent.recover_eq t len,u,Mill.play_cost]

def plan (n g : ℕ) (s : Dense.Streams m) : List Event :=
  if (HeadTape.screen g s.input false).1 then []
  else .opening (s.steps*Mill.coreCost n m) ::
    List.replicate m (.exclusion (perProbe n m s.steps))

theorem check_events (B g : ℕ) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request)
    (fee : ℕ) (input : s.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : s.tape.length = tapeBits (Nat.log 2 m+1+B) m s.steps) :
    events (Machine.check (m:=m) (marks B) s.tape s.input (List.ofFn s.force)
      (List.ofFn s.permit) (List.ofFn k) a fee) = plan (Nat.log 2 m+1+B) g s := by
  let n := Nat.log 2 m+1+B
  let b := (HeadTape.screen g s.input false).2
  let p := setup B n m g+markerWork m
  have screen := screenBits_eq B g s.input s.force input
  cases bad : (HeadTape.screen g s.input false).1 with
  | true =>
    rw [events]
    simp only [step,localEvents,walkScreen_eq,screen,bad,if_true,events_halt,
      List.nil_append,plan]
  | false =>
    have before := (walkBoot_spec s.tape b k p code).1
    have result := boot_eq s.tape b k p code
    dsimp only [n,b,p] at before result
    rw [events]
    simp only [step,localEvents,walkScreen_eq,screen,bad,Bool.false_eq_true,if_false,
      masks,decisions_eq,before,result,opening_eq s.tape (HeadTape.screen g s.input false).2 code,installed_events,
      List.singleton_append,plan]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.opening_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.check_events
