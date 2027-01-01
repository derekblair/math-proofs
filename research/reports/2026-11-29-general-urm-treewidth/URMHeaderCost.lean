import URMHeaderWord

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
/-- Number of set bits in the delivered word. -/
def weight : List Bool → ℕ
  | [] => 0
  | x::xs => (if x then 1 else 0) + weight xs

/-- A set bit saves five units in the geometric sum of the
successive source and quotient lengths. Zero includes one pass. -/
theorem bill_exact (q : ℕ) :
    bill q + 5*weight (Setup.word q).live = 8*q + 8*(Nat.log 2 q+1) + 2 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rw [bill,TableTape.WidthBank.passCost]
    by_cases stop : q/2 = 0
    · have e : q = 0 ∨ q = 1 := by omega
      rw [if_pos stop]
      rcases e with rfl | rfl <;>
        simp [Setup.word,digits,List.ofFn_succ,weight]
    · have eq := ih (q/2) (by omega)
      rw [if_neg stop,word_more q stop,width_more q stop,weight]
      simp only [decide_eq_true_eq]
      split <;> omega

theorem fee_exact (q : ℕ) :
    fee q + 5*weight (Setup.word q).live = 8*q + 13*(Nat.log 2 q+1) + 3 := by
  have h := bill_exact q
  unfold fee
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.bill_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.fee_exact
