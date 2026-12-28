import URMDecisionReplay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

namespace SerialPair

def due (o : Mode) : State → ℕ
  | .read x => (14+gates o)*x.left.live.length+5*x.temp.live.length+2
  | .deliver x => 5*x.temp.live.length+1
  | .done _ => 0

def missing : State → ℕ
  | .read x => x.left.live.length-x.right.live.length
  | _ => 0

/-- The failed right observation replaces one successful pop.
The zero still goes through the same gates and both pushes. -/
theorem tick_price (o : Mode) (s : State) :
    (data (tick o s)).work+due o (tick o s)+2*missing s =
      (data s).work+due o s+2*missing (tick o s) := by
  cases s with
  | done => rfl
  | read x =>
    obtain ⟨⟨l,f⟩,⟨r,g⟩,t,c,w⟩ := x
    cases l <;> cases r <;>
      simp only [tick,getBit,Spindle.popZero,putBit,data,due,missing,List.length_cons,
        List.length_nil,Nat.mul_succ,mul_zero] <;> omega
  | deliver x =>
    obtain ⟨l,r,⟨t,f⟩,c,w⟩ := x
    cases t <;> simp only [tick,getBit,data,due,missing,List.length_cons,List.length_nil] <;>
      omega

theorem after_price (o : Mode) (j : ℕ) (s : State) :
    let v := after o j s
    (data v).work+due o v+2*missing s = (data s).work+due o s+2*missing v := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    have a := tick_price o s
    have b := ih (tick o s)
    simp only [after]
    omega

theorem pair_price (o : Mode) (l r : Head) (k : List Bool) (c : Bool) :
    (pairHeads o l r k c).work + 2*(l.live.length-r.live.length) =
      pairFee o l.live.length := by
  have a := after_price o (2*l.live.length+2) (initial l r k c)
  dsimp only at a
  rw [pair_path] at a
  simpa only [data,due,missing,initial,List.length_nil,mul_zero,add_zero,zero_add,pairFee] using a

end SerialPair

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.tick_price
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.after_price
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.pair_price
