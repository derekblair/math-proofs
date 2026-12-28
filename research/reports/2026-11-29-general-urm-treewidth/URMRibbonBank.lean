import URMRibbonReserve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks)
variable {n m : ℕ}

structure BankRead (n m : ℕ) where
  value : Bank n m
  original : List Bool
  timer : List Bool
  reads : ℕ

def getBank (n m : ℕ) (timer b : List Bool) : BankRead n m :=
  let a := takeField timer ⟨[],b⟩
  ⟨(fetch (bankLayout n m) a.bits).value,home a.head,a.timer,a.reads⟩

theorem getBank_eq (n m : ℕ) (b : List Bool) :
    getBank n m (marks (bankSize n m)) b =
      ⟨(fetch (bankLayout n m) b).value,b,marks (bankSize n m),bankSize n m⟩ := by
  have h : bankSize n m = spanBits (2+(n+1)) m := (spanBits_eq _ _).symm
  rw [h]
  have back := (HeadTape.draw_spec (spanBits (2+(n+1)) m) ⟨[],b⟩).2.2.1
  simp only [getBank,field_eq,decode,port_value,home_eq,back] <;> rfl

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
  let x := getBank n m s.bankTimer s.bank
  let a := streamBank x.value q d
  let p := play n m s.timers s.code a.bits
  let y := p.out
  let c := countProbe w k y.result.out.value
  let v := s.paid+(debit p+64*(x.reads+1))
  ⟨⟨⟨c.1.value,a.gates+y.result.out.gates+c.1.gates⟩,
    x.reads+y.result.reads,x.reads+y.result.writes⟩,
    ⟨p.next,x.timer,y.code,x.original,v⟩,clearTape y.bank⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.getBank_eq
