import URMDirectSourceHalfSpace
import URMDirectSetupClock
import URMFrameDepth

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source
open Sequential.Serial.Memory.Frame (marks_succ digitsNeeded halve_digits discard discard_eq)
open KeyBits (tag)
open TableTape.WidthBank (halve halve_eq passCost)

/-- Each positive pass inspects the source, pops a fuel mark,
pushes the next stop and saves the parity bit. The halving pass
charges separately for the consumed word and the quotient ones.
The terminal pass disposes of any unused fuel. -/
def sweep : List Bool → List Bool → List Bool → ℕ → List Bool × ℕ
  | [], _, ys, p => (ys,p+4)
  | _::f, true::s, ys, p =>
    let z := Half.divide (true::s)
    sweep f z.quotient (z.low::ys) (p+z.cost+10)
  | x::f, _, ys, p => (ys,discard (x::f) (p+3))

def meter : ℕ → ℕ → ℕ
  | 0, _ => 4
  | k+1, 0 => 3+3*(k+1)+1
  | k+1, n+1 => passCost (n+1)+10+meter k ((n+1)/2)

theorem meter_le (k n : ℕ) : meter k n ≤ 3*k+20*n+4 := by
  induction k generalizing n with
  | zero => rw [meter]; omega
  | succ k ih =>
    cases n with
    | zero => rw [meter]; omega
    | succ n =>
      have h := ih ((n+1)/2)
      rw [meter,passCost]
      omega

theorem sweep_eq (k n : ℕ) (ys : List Bool) (p : ℕ) (fit : n ≤ k) :
    sweep (Sequential.Serial.Memory.Frame.marks k) (tag n []) ys p =
      ((List.ofFn (digits (digitsNeeded n) n)).reverse ++ ys,p+meter k n) := by
  induction k generalizing n ys p with
  | zero =>
    have h : n = 0 := by omega
    subst n
    simp [Sequential.Serial.Memory.Frame.marks,sweep,digitsNeeded,meter]
  | succ k ih =>
    cases n with
    | zero =>
      have z : sweep (Sequential.Serial.Memory.Frame.marks (k+1)) (tag 0 []) ys p =
          (ys,discard (Sequential.Serial.Memory.Frame.marks (k+1)) (p+3)) := by rw [marks_succ,tag,sweep]
      rw [z,discard_eq]
      simp [digitsNeeded,meter,add_assoc]
    | succ n =>
      have eq : halve (true::tag n []) [false] =
          ⟨decide ((n+1)%2 = 1),[],tag ((n+1)/2) [],passCost (n+1)⟩ := by
        simpa only [zero_add,tag] using halve_eq (n+1) 0 [] []
      have h := ih ((n+1)/2) (decide ((n+1)%2 = 1)::ys) (p+passCost (n+1)+10) (by omega)
      rw [marks_succ,tag,sweep,Half.divide_eq,eq]
      change sweep (Sequential.Serial.Memory.Frame.marks k) (tag ((n+1)/2) []) (decide ((n+1)%2 = 1)::ys)
        (p+passCost (n+1)+10) = _
      rw [h,halve_digits]
      simp only [digits,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,
        List.reverse_cons,List.append_assoc,List.singleton_append,meter,add_assoc]

/-- Inspect the top before the first pass. An empty count still
requires a single binary zero, pushed here for two extra units. -/
def initial : List Bool → List Bool × ℕ
  | true::_ => ([],1)
  | _ => ([false],3)

def squeeze (fuel xs : List Bool) := sweep fuel xs (initial xs).1 (initial xs).2

theorem squeeze_eq (q : ℕ) :
    squeeze (Sequential.Serial.Memory.Frame.marks q) (tag q []) =
      ((Setup.word q).live.reverse,(if q = 0 then 3 else 1)+meter q q) := by
  rw [squeeze,sweep_eq q q _ _ le_rfl]
  cases q with
  | zero => simp [digitsNeeded,Setup.word,digits,List.ofFn_succ,initial,tag]
  | succ n =>
    simp only [tag,initial,digitsNeeded,if_neg (Nat.succ_ne_zero n),Setup.word,List.append_nil]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.meter_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.sweep_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.squeeze_eq
