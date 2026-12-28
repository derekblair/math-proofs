import URMSpanRetain
import URMSieveRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing Decision
open Memory.Frame (marks)
variable {n m r : ℕ}

/-- The arguments of the two calls to Sieve.play, before
extracting the target or answering the probe. -/
def initialCall (n m r : ℕ) (u : Sizes) (t b : List Bool) :=
  let x := Extent.recover u.exponent u.recoverEdges t
  Span.Full n m r ⟨u.cell,u.edges,u.socket,x.steps⟩ x.code b

def probeCall (n m r : ℕ) (c : Context) (q d : List Bool) :=
  let s := c.tapes
  let x := walkLoad s.timers.socket s.bank q
  let a := conditionRead s.bankTimer d x
  Span.Full n m r (renewSocket s.timers a.socket) s.code a.bits

def roundCall (n m r : ℕ) (c : Context) (s q d : List Bool) :=
  let a := Decision.advance s c.tapes
  let h := stage a.1.1 q d
  probeCall n m r {c with tapes := a.1.2.2} h.1.required h.1.allowed

theorem initial_ok {t b : List Bool} (tc : t.length = tapeBits n m r)
    (bc : b.length = bankSize n m) : initialCall n m r (sizes n m) t b := by
  simp only [initialCall,sizes,Extent.recover_eq t tc]
  exact Span.full tc bc

theorem probe_ok (w : Bus (n+1)) (k : Bus (m+1)) (t b : List Bool) (p : ℕ) (q d : Bus m)
    (tc : t.length = tapeBits n m r) :
    probeCall n m r (context w k r t b p) (List.ofFn q) (List.ofFn d) := by
  let a := patchBits (marks (2+(n+1))) (marks (bankSize n m)) b (List.ofFn q) (List.ofFn d)
  have width : a.bits.length = bankSize n m := by
    simp only [a,patchBits_eq,patch_eq,frames_length] <;> rfl
  have clock : renewSocket (kit n m r) a.socket = kit n m r := by
    simp only [a,patchBits_eq,patch_eq,renew_eq]
  simp only [probeCall,walkLoad_eq]
  change Span.Full n m r (renewSocket (kit n m r) a.socket) t a.bits
  rw [clock]
  exact Span.full tc width

theorem round_ok (w : Bus (n+1)) (k : Bus (m+1)) (t b : List Bool) (p : ℕ) (s : List Bool)
    (q d : Bus m) (tc : t.length = tapeBits n m r) :
    roundCall n m r (context w k r t b p) s (List.ofFn q) (List.ofFn d) := by
  have tapes : (context w k r t b p).tapes = ready n m r t b p := rfl
  have same : ({(context w k r t b p) with tapes := ready n m r t b p} : Context) =
      context w k r t b p := rfl
  simp only [roundCall,tapes,Decision.advance_eq,shiftMarker_eq,Decision.stage_eq,same,required_eq,allowed_eq]
  exact probe_ok w k t b p q (Pulse.clearAt (Pulse.shift m s).1 d) tc

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.initial_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.probe_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.round_ok
