import URMKeyBitsRow

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
open KeyBits

structure Step where
  low : Bool
  rest : List Bool
  quotient : List Bool
  cost : ℕ

/-- Consume the unary source in pairs. One bit costs a read,
a move and a test. Each complete pair also pushes a quotient bit.
The destination already has its stop. -/
def halve : List Bool → List Bool → Step
  | [], q => ⟨false,[],q,0⟩
  | false::s, q => ⟨false,s,q,3⟩
  | [true], q => ⟨true,[],q,3⟩
  | true::false::s, q => ⟨true,s,q,6⟩
  | true::true::s, q =>
    let z := halve s (true::q)
    ⟨z.low,z.rest,z.quotient,z.cost+8⟩

def passCost (n : ℕ) := 3*(n+1)+2*(n/2)

theorem halve_eq (n k : ℕ) (s t : List Bool) :
    halve (tag n s) (tag k t) =
      ⟨decide (n%2 = 1),s,tag (k+n/2) t,passCost n⟩ := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have h := ih n (by omega) (k+1)
        have q : k+1+n/2 = k+n.succ.succ/2 := by omega
        have r : n%2 = n.succ.succ%2 := by omega
        have p : passCost n+8 = passCost n.succ.succ := by unfold passCost; omega
        rw [tag,tag,halve,show true::tag k t = tag (k+1) t from rfl,h]
        simp only [q,r,p]

/-- Push a stop on the other stack and deliver the parity bit
to the next port. Only the predetermined port count controls
how many passes are made. -/
def emit : (w : ℕ) → List Bool → Bus w × ℕ
  | 0, _ => (fun _ => false,0)
  | w+1, xs =>
    let z := halve xs [false]
    let tail := emit w z.quotient
    (Fin.cases z.low tail.1,z.cost+4+tail.2)

def passes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => passCost n+4+passes w (n/2)

theorem emit_eq (w n : ℕ) : emit w (tag n []) = (digits w n,passes w n) := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    have step : halve (tag n []) [false] =
        ⟨decide (n%2 = 1),[],tag (n/2) [],passCost n⟩ := by
      simpa only [zero_add] using halve_eq n 0 [] []
    simp only [emit,step,ih,digits,passes]

theorem passes_le (w n : ℕ) : passes w n ≤ w*(5*n+7) := by
  induction w generalizing n with
  | zero => simp [passes]
  | succ w ih =>
    have h := (ih (n/2)).trans (Nat.mul_le_mul_left w (show 5*(n/2)+7 ≤ 5*n+7 by omega))
    rw [passes,Nat.succ_mul,passCost]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.halve_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.emit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.passes_le
