import URMRibbonPatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks)
variable {n m : ℕ}

def renewSocket (k : Kit) (xs : List Bool) := {k with socket := xs}

theorem renew_eq (n m r : ℕ) : renewSocket (kit n m r) (marks (2+(n+1))) = kit n m r := rfl

theorem socket_eq (n m r : ℕ) : (kit n m r).socket = marks (2+(n+1)) := rfl

structure Supply where
  timers : Kit
  bankTimer : List Bool
  code : List Bool
  bank : List Bool
  paid : ℕ

def ready (n m r : ℕ) (t b : List Bool) (p : ℕ) : Supply :=
  ⟨kit n m r,marks (bankSize n m),t,b,p⟩

structure Reply (m : ℕ) where
  test : Measured (Bus (m+1))
  next : Supply
  released : List Bool

/-- The original bank is returned before playing the conditioned
bank. Discard that entire temporary bank when the probe returns. -/
def ask (w : Bus (n+1)) (k : Bus (m+1)) (s : Supply) (q d : Bus m) : Reply m :=
  let x := patch s.timers.socket s.bankTimer s.bank q d
  let p := play n m (renewSocket s.timers x.socket) s.code x.bits
  let y := p.out
  let c := countProbe w k y.result.out.value
  let v := s.paid+(debit p+64*(x.reads+1))
  ⟨⟨⟨c.1.value,x.gates+y.result.out.gates+c.1.gates⟩,
    x.reads+y.result.reads,x.reads+y.result.writes⟩,
    ⟨p.next,x.timer,y.code,x.original,v⟩,clearTape y.bank⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.renew_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.socket_eq
