import URMRosterSide
import URMSieveFilter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits
open Sequential.Serial Sequential.Serial.Ribbon Sequential.Serial.Ribbon.Raw.Storage
open Sequential.Serial.Ribbon.Raw.Storage.Decision

/-- Compare strictly by starting the subtraction with no carry.
Preserve both ports and drain even the discarded low word. -/
def below (target source : List Bool) (enabled : Bool) : Bool × ℕ :=
  let x := portCopy target
  let y := portCopy source
  let r := Shuttle.word .subtract x.made y.made false
  let v := DrainStep.emptyHead ⟨r.bits,[]⟩
  (enabled && r.carry,x.extra+y.extra+r.work+v.2+1)

variable {d : ℕ}

theorem below_eq (x y : Bus d) (a : Bool) :
    below (List.ofFn x) (List.ofFn y) a =
      (a && (Linker.distance x y).value.2,59*d+10) := by
  have h (l : List Bool) := (Spindle.drain_eq ⟨l,[]⟩).2.1
  simp only [below,portCopy_eq,duplicate_eq,Shuttle.word_eq,pair_eq,
    DrainStep.emptyHead_eq,h,expected,Linker.distance,List.length_ofFn,
    forkFee,Decision.pairFee,Decision.gates]
  congr 1 <;> omega

/-- Copy a zero word of matching width, then add with the pulse
as carry. There is no table of zero words. -/
def advance (xs : List Bool) (b : Bool) : List Bool × ℕ :=
  let k := Sieve.seedHeads ⟨xs,[]⟩
  let r := Shuttle.word .plus k.1.live k.2.1.live b
  (r.bits,k.2.2+r.work)

theorem advance_eq (x : Bus d) (b : Bool) :
    advance (List.ofFn x) b =
      (List.ofFn (ripple d x (zero d) b).value.1,37*d+5) := by
  simp only [advance,Sieve.seedHeads_eq,Shuttle.word_eq,pair_eq,
    expected,Decision.pairFee,Decision.gates,forkFee]
  congr 1 <;> omega

structure Probe where
  active : Bool
  word : List Bool

def pulses (x : List Bool) : List Probe → List Bool → ℕ → List Bool × ℕ
  | [], t, p => (t,p+1)
  | y::ys, t, p =>
    let c := below x y.word y.active
    pulses x ys (c.1::t) (p+c.2+2)

def replay : List Bool → List Bool → ℕ → List Bool × ℕ
  | [], u, p => (u,p+1)
  | b::bs, u, p =>
    let z := advance u b
    replay bs z.1 (p+3+z.2)

variable {I : Type} (a : I → Bool) (w : I → Bus d)

def probe (i : I) : Probe := ⟨a i,List.ofFn (w i)⟩

/-- Last position first. The suffix and its meter can be nonempty.
Every emitted pulse, even a zero, executes a full increment pass. -/
theorem replay_eq (x : Bus d) (xs : List I) (t : List Bool) (p : ℕ) :
    let z := pulses (List.ofFn x) (xs.map (probe a w)) t p
    replay z.1 (List.ofFn (digits (d+1) 0)) z.2 =
      replay t (List.ofFn (rankCount a w x xs).value) (p+xs.length*(96*d+57)+1) := by
  induction xs generalizing t p with
  | nil => simp [pulses,rankCount]
  | cons i xs ih =>
    have enabled : (probe a w i).active = a i := rfl
    have bits : (probe a w i).word = List.ofFn (w i) := rfl
    simp only [List.map_cons,pulses,enabled,bits,below_eq,ih,replay,advance_eq,
      List.length_cons,Nat.succ_mul,rankCount]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.below_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.advance_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.replay_eq
