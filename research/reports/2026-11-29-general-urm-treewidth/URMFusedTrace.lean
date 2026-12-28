import URMFusedStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open OperandTape Linker Returns
variable {w h n m : ℕ}

/-- Agreement at every visited transition. The comparison path is
the waiting tape traversal, whose state the paired linker preserves. -/
def Matches (b : ℕ) : ℕ → Device w h n m → Prop
  | 0, _ => True
  | i+1, z => advance b z = Attach.advance b z ∧ Matches b i (advanceTape b z)

theorem matches_add (b i j : ℕ) (z : Device w h n m) :
    Matches b (i+j) z ↔ Matches b i z ∧ Matches b j (march b i z) := by
  induction i generalizing z with
  | zero => simp only [zero_add,Matches,march,true_and]
  | succ i ih => rw [Nat.succ_add,Matches,ih,Matches,march,and_assoc]

theorem matches_one (b : ℕ) (z : Device w h n m) :
    Matches b 1 z ↔ advance b z = Attach.advance b z := by
  simp only [Matches,and_true]

theorem matches_done (b i : ℕ) (out : Tally (Sequential.Readout (Output (Pool w h n m))))
    (l r : List Bool) (saved : Saved) (extra : ℕ) (f : List Bool) :
    Matches b i (.done out l r saved extra,f) := by
  induction i with
  | zero => trivial
  | succ i ih => exact ⟨rfl,ih⟩

def sample (b : ℕ) : ℕ → Device w h n m → Attach.Reading w h n m
  | 0, z => (((z,0),0),0)
  | i+1, z =>
    let a := advance b z
    let r := sample b i a.1.1.1
    (((r.1.1.1,a.1.1.2+r.1.1.2),a.1.2+r.1.2),a.2+r.2)

theorem sample_eq (b i : ℕ) (z : Device w h n m) (ok : Matches b i z) :
    sample b i z = Attach.sample b i z := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [Matches] at ok
    obtain ⟨same,more⟩ := ok
    have state : (Attach.advance b z).1.1.1 = advanceTape b z := by
      rw [Attach.advance_eq,(IndexTape.advance_agrees b z).1]
      rfl
    simp only [sample,Attach.sample,same,state,ih _ more]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.matches_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.matches_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.matches_done
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.sample_eq
