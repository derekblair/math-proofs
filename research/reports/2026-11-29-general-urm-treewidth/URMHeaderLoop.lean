import URMHeaderPass

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Returns (Head putBit)
open KeyBits (tag)
open TableTape.WidthBank (halve passCost)

def leading : List Bool → ℕ
  | true::s => leading s + 1
  | _ => 0

def more : List Bool → Bool
  | true::_ => true
  | _ => false

theorem leading_tag (k : ℕ) (t : List Bool) : leading (tag k t) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem leading_halve : ∀ (xs : List Bool) (k : ℕ) (t : List Bool),
    leading (halve xs (tag k t)).quotient = k + leading xs / 2
  | [], k, t => leading_tag k t
  | false::_, k, t => leading_tag k t
  | [true], k, t => leading_tag k t
  | true::false::_, k, t => leading_tag k t
  | true::true::xs, k, t => by
    change leading (halve xs (tag (k+1) t)).quotient = k + (leading xs+1+1)/2
    rw [leading_halve xs (k+1) t]
    omega

/-- This measure appears only in the termination proof. All control
tests inspect one bit, even on a tape with no delimiter. -/
theorem shorter (x y : Head) (p : ℕ) (h : more (divide x y p).dst.live = true) :
    leading (divide x y p).dst.live < leading x.live := by
  have eq : (divide x y p).dst.live = (halve x.live (tag 0 y.live)).quotient :=
    congrArg TableTape.WidthBank.Step.quotient
      (Source.Half.walk_eq x.live x.free (putBit false y) (p+2))
  have pos (l : List Bool) (yes : more l = true) : 0 < leading l := by
    cases l with
    | nil => simp [more] at yes
    | cons b s => cases b <;> simp [more,leading] at yes ⊢
  have a := pos _ h
  rw [eq,leading_halve] at a ⊢
  omega

structure File where
  input : Head
  spare : Head
  saved : Head
  paid : ℕ

def swap (v : File) : File := ⟨v.spare,v.input,v.saved,v.paid⟩

def retire : Head → Head
  | ⟨b::s,f⟩ => ⟨s,b::f⟩
  | x => x

/-- Execute at least one pass, even for zero. The only continuation
bit is the top of the new quotient. Swap the roles, never the tapes.
Returning in caller order names the two physical heads. -/
def roll (x y a : Head) (p : ℕ) : File :=
  let z := divide x y p
  let d := putBit z.odd a
  if h : more z.dst.live = true then
    swap (roll z.dst z.src d (z.paid+3))
  else ⟨z.src,retire z.dst,d,z.paid+5⟩
termination_by leading x.live
decreasing_by exact shorter x y p h

theorem roll_more (x y a : Head) (p : ℕ) (go : more (divide x y p).dst.live = true) :
    roll x y a p = swap (roll (divide x y p).dst (divide x y p).src
      (putBit (divide x y p).odd a) ((divide x y p).paid+3)) := by
  rw [roll]
  simp only [dif_pos go]

theorem roll_stop (x y a : Head) (p : ℕ) (stop : more (divide x y p).dst.live ≠ true) :
    roll x y a p = ⟨(divide x y p).src,retire (divide x y p).dst,
      putBit (divide x y p).odd a,(divide x y p).paid+5⟩ := by
  rw [roll]
  simp only [dif_neg stop]

def bill (n : ℕ) : ℕ :=
  passCost n + 5 + if n/2 = 0 then 2 else bill (n/2)
termination_by n
decreasing_by omega

theorem bill_le (n : ℕ) : bill n ≤ 16*n+10 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bill,passCost]
    split
    · omega
    · have a := ih (n/2) (by omega)
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.leading_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.leading_halve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.roll_more
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.roll_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.bill_le
