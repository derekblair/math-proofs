import URMSieveScreen

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

open Routing
open Memory.Frame (marks)
open URMTreewidth Forest.Stream Linker

variable {m : ℕ}

theorem send_events (B g : ℕ) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request)
    (input : s.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : s.tape.length = tapeBits (Nat.log 2 m+1+B) m s.steps) :
    events (.send (marks B) s k a) = plan (Nat.log 2 m+1+B) g s := by
  rw [events]
  simp only [step,localEvents,Delivery.sendTape_eq,sendWord_eq,List.nil_append]
  exact check_events B g s k a _ input code

/-- The number and order of the calls are derived from the named
input and the transitions, including when the program has no blocks. -/
theorem named_events {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Request) :
    let m := td.introEdges.card
    let p := (Handoff.named t B td a Q D).1.previous.result
    events (Machine.build t B td.nodeCount (Fintype.card V)
      (Allocation.namedInput B td a Q D) (marks B) k v) =
      plan (Nat.log 2 m+1+B) p.guard p.program.value := by
  intro m p
  rw [events]
  simp only [step,localEvents,List.nil_append]
  exact send_events B p.guard p.program.value k v (input_size valid B a Q D)
    (Extent.named_length valid B a Q D)

def session (n g : ℕ) (s : Dense.Streams m) := sumWork (plan n g s)

theorem sum_replicate (j : ℕ) (x : Event) :
    sumWork (List.replicate j x) = j*x.price := by
  induction j with
  | zero => exact (zero_mul _).symm
  | succ j ih =>
    rw [List.replicate_succ,Nat.succ_mul,add_comm (j*x.price),← ih] <;>
      simp only [sumWork,List.map_cons,List.sum_cons]

theorem session_eq (n g : ℕ) (s : Dense.Streams m) :
    session n g s = if (HeadTape.screen g s.input false).1 then 0
      else s.steps*Mill.coreCost n m + m*perProbe n m s.steps := by
  unfold session plan
  split
  · rfl
  · have h (a : Event) (l : List Event) : sumWork (a::l) = a.price+sumWork l := by
      simp only [sumWork,List.map_cons,List.sum_cons]
    rw [h,sum_replicate] <;> rfl

theorem session_split (n g : ℕ) (s : Dense.Streams m) :
    session n g s = Mill.sessionCost n g s +
      (if (HeadTape.screen g s.input false).1 then 0 else m*cost n m) := by
  rw [session_eq,Mill.sessionCost]
  split
  · rfl
  · unfold perProbe
    ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.send_events
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.named_events
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.sum_replicate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.session_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.session_split
