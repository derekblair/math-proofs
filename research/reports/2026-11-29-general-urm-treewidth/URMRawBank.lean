import URMRawPlay
import URMRawShift

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def patchBits (socket timer bank q d : List Bool) : Patched :=
  let x := Spindle.read timer ⟨[],bank⟩
  let a := updateBank q d socket ⟨x.bits,[],0,0⟩
  let y := HeadTape.restore a.1.saved [] a.1.work
  ⟨y.1,home x.head,a.2,x.timer,x.reads,a.1.gates⟩

theorem patchBits_eq (socket timer bank : List Bool) (q d : Bus m) :
    patchBits socket timer bank (List.ofFn q) (List.ofFn d) =
      patch socket timer bank q d := by
  simp only [patchBits,Spindle.read_eq,patch,emit_spec,List.append_nil]

def allowance (y : PlayedBits) := 64*(y.reads+y.writes+y.count+2)

theorem allowance_eq (n m r : ℕ) (t b : List Bool) :
    allowance (playBits (kit n m r) t b) = reserve n m r := by
  obtain ⟨a,c⟩ := traffic n m r t b
  simp only [allowance,playBits_eq,a,c,reserve]

structure Context where
  objective : List Bool
  selector : List Bool
  tapes : Supply

def context (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool) (p : ℕ) : Context :=
  ⟨List.ofFn w,List.ofFn k,ready n m r t b p⟩

structure ReplyBits where
  count : List Bool
  next : Context
  released : List Bool

/-- A probe forks the target score and histogram selector. It
retains the original bank and releases the conditioned one. -/
def probeBits (c : Context) (q d : List Bool) : ReplyBits :=
  let s := c.tapes
  let a := patchBits s.timers.socket s.bankTimer s.bank q d
  let y := playBits (renewSocket s.timers a.socket) s.code a.bits
  let u := duplicate y.next.socket
  let w := duplicate c.objective
  let k := duplicate c.selector
  let z := filterCore w.made k.made (parts u.made y.bits)
  let p := s.paid+(allowance y+64*(a.reads+1))
  let t : Supply := ⟨renewSocket y.next u.kept,a.timer,y.code,a.original,p⟩
  ⟨z.bits,⟨w.kept,k.kept,t⟩,clearTape y.bank⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.patchBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.allowance_eq
