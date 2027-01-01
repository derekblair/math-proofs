import URMRibbonSetup

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks)

/-- Work here is the new allowance only. Recovery and the two
nested unary loops retain the earlier Extent allowance. -/
structure Initial (n m : ℕ) where
  answer : Result n m
  tapes : Supply

def launch (n m : ℕ) (u : Sizes) (t b : List Bool) (p : ℕ) : Initial n m :=
  let x := Extent.recover u.exponent u.recoverEdges t
  let y := play n m ⟨u.cell,u.edges,u.socket,x.steps⟩ x.code b
  ⟨y.out.result,⟨y.next,u.bank,y.out.code,y.out.bank,p+debit y⟩⟩

theorem launch_eq {n m r : ℕ} (t b : List Bool) (p : ℕ)
    (len : t.length = tapeBits n m r) :
    launch n m (sizes n m) t b p =
      ⟨evaluate n m r t b,ready n m r t b (p+reserve n m r)⟩ := by
  have k : Kit.mk (marks (cellBits n m)) (marks m) (marks (2+(n+1))) (marks r) =
      kit n m r := rfl
  simp only [launch,sizes,Extent.recover_eq t len,k]
  rw [debit_eq,play_eq] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.launch_eq
