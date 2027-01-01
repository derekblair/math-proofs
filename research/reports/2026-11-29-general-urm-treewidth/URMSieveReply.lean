import URMMillTotal
import URMSieveFilter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

open Routing
open Memory.Frame (marks)

variable {n m : ℕ}

/-- Retain the original port charge and return the filter work
separately. The reply uses the value produced by that filter. -/
def respond (c : Context) (a : Patched) (y : PlayedBits) (released : List Bool) :
    (ReplyBits × ℕ) × ℕ :=
  let u := Spindle.scoreHeads ⟨y.next.socket,[]⟩ ⟨y.bits,[]⟩
  let w := Spindle.ForkStep.execute .copy ⟨c.objective,[]⟩ [] [] []
  let k := Spindle.ForkStep.execute .copy ⟨c.selector,[]⟩ [] [] []
  let z := filterBits w.made.live k.made.live (Spindle.strips u.output)
  let p := c.tapes.paid+(allowance y+64*(a.reads+1))
  let t : Supply := ⟨renewSocket y.next u.socket.live,a.timer,y.code,a.original,p⟩
  ((⟨z.1,⟨w.kept.live,k.kept.live,t⟩,released⟩,u.work+w.work+k.work),z.2)

theorem respond_eq (w : Bus (n+1)) (k : Bus (m+1)) (s : Supply)
    (a : Patched) (y : PlayedBits) (f : List Bool) (x : Cell n m)
    (clock : y.next.socket = marks (2+(n+1))) (out : y.bits = record (cellLayout n m) x) :
    let c : Context := ⟨List.ofFn w,List.ofFn k,s⟩
    respond c a y f = (filteredReply c a y f,cost n m) := by
  have l := (Spindle.copyHead_eq ⟨List.ofFn w,[]⟩ [] [] []).2.1
  have r := (Spindle.copyHead_eq ⟨List.ofFn k,[]⟩ [] [] []).2.1
  have u := (Spindle.scoreHeads_spec ⟨marks (2+(n+1)),[]⟩
    ⟨record (cellLayout n m) x,[]⟩).2.1
  simp only [respond,filteredReply,Spindle.ForkStep.execute_copy,clock,out,l,r,u,parts_eq,filterBits_eq]

theorem respond_play (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (a : Patched) (z f : List Bool) :
    let c := context w k r t b p
    let y := (measuredPlay (kit n m r) t z).1
    respond c a y f = (filteredReply c a y f,cost n m) := by
  intro c y
  refine respond_eq w k c.tapes a y f (evaluate n m r t z).out.value ?_ ?_
  · simp only [y,(measuredPlay_spec n m r t z).1,playBits_eq,socket_eq]
  · simp only [y,(measuredPlay_spec n m r t z).1,playBits_eq,output_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.respond_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.respond_play
