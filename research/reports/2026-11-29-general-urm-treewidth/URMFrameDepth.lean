import URMFrameSeed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits

def digitsNeeded (n : ℕ) := if n = 0 then 0 else Nat.log 2 n + 1

theorem halve_digits (n : ℕ) :
    digitsNeeded (n+1) = digitsNeeded ((n+1)/2) + 1 := by
  by_cases z : (n+1)/2 = 0
  · have a : n = 0 := by omega
    subst n
    simp [digitsNeeded]
  · let q := (n+1)/2
    have l : 2^(Nat.log 2 q) ≤ q := Nat.pow_log_le_self 2 (by dsimp only [q]; omega)
    have r : q < 2^(Nat.log 2 q+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    have low : 2^(Nat.log 2 q+1) ≤ n+1 := by
      rw [pow_succ]
      have hq : q = (n+1)/2 := rfl
      omega
    have high : n+1 < 2^(Nat.log 2 q+1+1) := by
      rw [pow_succ]
      have hq : q = (n+1)/2 := rfl
      omega
    have size : Nat.log 2 (n+1) = Nat.log 2 q+1 := Nat.log_eq_of_pow_le_of_lt_pow low high
    rw [digitsNeeded,if_neg (Nat.succ_ne_zero n),digitsNeeded,if_neg z,size]

/-- A nonzero word pays for a quotient stop, a parity pass,
one fuel pop and one extra mark on the depth tape. The fuel
bounds recursion. The word itself determines the last pass. -/
def reduceWord : List Bool → List Bool → List Bool → ℕ → List Bool × ℕ
  | [], _, d, p => (d,p+4)
  | _::f, true::s, d, p =>
    let z := WidthBank.halve (true::s) [false]
    reduceWord f z.quotient (true::d) (p+z.cost+10)
  | x::f, _, d, p => (d,discard (x::f) (p+3))

theorem reduceWord_spec (k n j p : ℕ) (fit : n ≤ k) :
    let z := reduceWord (marks k) (tag n []) (marks j) p
    z.1 = marks (j+digitsNeeded n) ∧ z.2 ≤ p+k*(5*k+16)+4 := by
  induction k generalizing n j p with
  | zero =>
    have h : n = 0 := by omega
    subst n
    simp [marks,reduceWord,digitsNeeded]
  | succ k ih =>
    cases n with
    | zero =>
      have e : reduceWord (marks (k+1)) (tag 0 []) (marks j) p =
          (marks j,discard (marks (k+1)) (p+3)) := by rw [marks_succ,tag,reduceWord]
      rw [e]
      refine ⟨rfl,?_⟩
      simp only [discard_eq]
      have h := Nat.mul_le_mul_left (k+1) (show 3 ≤ 5*(k+1)+16 by omega)
      omega
    | succ n =>
      have h := ih ((n+1)/2) (j+1) (p+WidthBank.passCost (n+1)+10) (by omega)
      have eq : WidthBank.halve (true::tag n []) [false] =
          ⟨decide ((n+1)%2 = 1),[],tag ((n+1)/2) [],WidthBank.passCost (n+1)⟩ := by
        simpa only [zero_add,tag] using WidthBank.halve_eq (n+1) 0 [] []
      have step : reduceWord (marks (k+1)) (tag (n+1) []) (marks j) p =
          reduceWord (marks k) (tag ((n+1)/2) []) (marks (j+1))
            (p+WidthBank.passCost (n+1)+10) := by
        rw [marks_succ,tag,reduceWord,eq,marks_succ j]
      rw [step]
      constructor
      · rw [h.1,halve_digits,show j+1+digitsNeeded ((n+1)/2) =
          j+(digitsNeeded ((n+1)/2)+1) by omega]
      · apply h.2.trans
        have le := Nat.mul_le_mul_left k (show 5*k+16 ≤ 5*(k+1)+16 by omega)
        rw [Nat.succ_mul k (5*(k+1)+16)]
        unfold WidthBank.passCost
        omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.halve_digits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.reduceWord_spec
