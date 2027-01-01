import URMDirectSourceTag
import URMWidthHalf

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half
open Returns (Head putBit)
open TableTape.WidthBank (halve)
open KeyBits (tag)

structure Result where
  odd : Bool
  src : Head
  dst : Head
  paid : ℕ

/-- Read one bit for three units. The second mark of a pair
also triggers one push for two units. No quotient length or
input length is used to drive the pass. -/
def walk : List Bool → List Bool → Bool → Head → ℕ → Result
  | [], f, a, w, p => ⟨a,⟨[],f⟩,w,p⟩
  | false::s, f, a, w, p => ⟨a,⟨s,false::f⟩,w,p+3⟩
  | true::s, f, false, w, p => walk s (true::f) true w (p+3)
  | true::s, f, true, w, p => walk s (true::f) false (putBit true w) (p+3+2)

def view (x : Result) : TableTape.WidthBank.Step :=
  ⟨x.odd,x.src.live,x.dst.live,x.paid⟩

theorem walk_eq : ∀ (xs f : List Bool) (w : Head) (p : ℕ),
    view (walk xs f false w p) =
      let y := halve xs w.live
      ⟨y.low,y.rest,y.quotient,p+y.cost⟩
  | [], _, _, _ => rfl
  | false::_, _, _, _ => rfl
  | [true], _, _, _ => rfl
  | true::false::_, _, _, _ => rfl
  | true::true::xs, f, w, p => by
    rw [walk,walk,walk_eq xs (true::true::f) (putBit true w) (p+3+3+2)]
    simp only [halve,putBit]
    congr 1 <;> omega

def divide (xs : List Bool) := view (walk xs [] false ⟨[false],[]⟩ 0)

theorem divide_eq (xs : List Bool) : divide xs = halve xs [false] := by
  simp only [divide,walk_eq,zero_add] <;> rfl

/-- The latch separates the read of a complete pair from the
write of its quotient mark. The stop consumes exactly one bit. -/
inductive Phase where
  | read (odd : Bool)
  | give
  | done (odd : Bool)

structure State where
  pc : Phase
  src : Head
  dst : Head
  paid : ℕ

def finish (r : Result) : State := ⟨.done r.odd,r.src,r.dst,r.paid⟩

inductive Move : State → State → Prop where
  | stop (a : Bool) (s f : List Bool) (w : Head) (p : ℕ) :
      Move ⟨.read a,⟨false::s,f⟩,w,p⟩ ⟨.done a,⟨s,false::f⟩,w,p+3⟩
  | first (s f : List Bool) (w : Head) (p : ℕ) :
      Move ⟨.read false,⟨true::s,f⟩,w,p⟩ ⟨.read true,⟨s,true::f⟩,w,p+3⟩
  | second (s f : List Bool) (w : Head) (p : ℕ) :
      Move ⟨.read true,⟨true::s,f⟩,w,p⟩ ⟨.give,⟨s,true::f⟩,w,p+3⟩
  | write (s w : Head) (p : ℕ) :
      Move ⟨.give,s,w,p⟩ ⟨.read false,s,putBit true w,p+2⟩

inductive Route : State → State → Prop where
  | idle (x : State) : Route x x
  | next {x y z : State} : Move x y → Route y z → Route x z

theorem follow (n : ℕ) (s f : List Bool) (a : Bool) (w : Head) (p : ℕ) :
    Route ⟨.read a,⟨tag n s,f⟩,w,p⟩ (finish (walk (tag n s) f a w p)) := by
  induction n generalizing f a w p with
  | zero => exact .next (.stop a s f w p) (.idle _)
  | succ n ih =>
    cases a with
    | false =>
      exact .next (.first (tag n s) f w p) (ih (true::f) true w (p+3))
    | true =>
      exact .next (.second (tag n s) f w p) (.next (.write _ w _)
        (ih (true::f) false (putBit true w) (p+3+2)))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half.walk_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half.divide_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half.follow
