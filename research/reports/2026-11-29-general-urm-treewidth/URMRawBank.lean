import URMRawPlay
import URMRawShift
import URMRawLoad

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def patchBits (socket timer bank q d : List Bool) : Patched :=
  let x := loadBank socket bank q
  let a := updateBank x.mask d x.timer ⟨x.data,[],0,0⟩
  let y := HeadTape.restore a.1.saved [] a.1.work
  ⟨y.1,x.original,a.2,timer,x.data.length,a.1.gates⟩

theorem patchBits_eq (n : ℕ) (b : List Bool) (q d : Bus m) :
    patchBits (marks (2+(n+1))) (marks (bankSize n m)) b (List.ofFn q) (List.ofFn d) =
      patch (marks (2+(n+1))) (marks (bankSize n m)) b q d := by
  obtain ⟨data,orig,timer,mask,_⟩ := loadBank_spec (2+(n+1)) b (List.ofFn q)
  rw [List.length_ofFn] at data
  have back := (HeadTape.draw_spec (bankSize n m) ⟨[],b⟩).2.2.1
  simp only [patchBits,data,orig,timer,mask,List.length_ofFn,patch,field_eq,
    emit_spec,List.append_nil,home_eq,back] <;> rfl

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
