import URMSerialSocket

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n m : ℕ}

/-- The two mask tapes have the same length. Use the first
end test and count the final unsuccessful test as well. -/
def sendAll (s : ℕ) : List Bool → List Bool → Relay → Relay
  | q::qs, d::ds, u => sendAll s qs ds (send s q d u)
  | _, _, u => { u with work := u.work+1 }

theorem sendAll_eq (b : Bank n m) (q d : Bus m) (t z : List Bool) (g p : ℕ) :
    sendAll (n+1) (List.ofFn q) (List.ofFn d)
        ⟨frames (socketLayout n) b ++ t,z,g,p⟩ =
      ⟨t,(frames (socketLayout n) (condition b q d).value).reverse ++ z,
        g+2*m,p+m*sendFee (n+1)+1⟩ := by
  induction m generalizing z g p with
  | zero =>
    have empty (a : Bank n 0) : frames (socketLayout n) a = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [frames_length,zero_mul]
    simp only [List.ofFn_zero,empty,List.nil_append,sendAll,List.reverse_nil,
      mul_zero,zero_mul,add_zero]
  | succ m ih =>
    simp only [List.ofFn_succ,frames_cons,List.append_assoc,sendAll,send_eq,ih,
      List.reverse_append,condition,revised,Nat.succ_mul]
    congr 1 <;> omega

structure BankOut where
  bits : List Bool
  tail : List Bool
  gates : ℕ
  work : ℕ

def changeBank (n : ℕ) (xs qs ds : List Bool) : BankOut :=
  let a := sendAll (n+1) qs ds ⟨xs,[],0,0⟩
  let y := HeadTape.restore a.saved [] a.work
  ⟨y.1,a.src,a.gates,y.2⟩

theorem changeBank_eq (b : Bank n m) (q d : Bus m) (t : List Bool) :
    changeBank n (frames (socketLayout n) b ++ t) (List.ofFn q) (List.ofFn d) =
      ⟨frames (socketLayout n) (condition b q d).value,t,2*m,
        m*sendFee (n+1)+1+5*bankSize n m+1⟩ := by
  simp only [changeBank,sendAll_eq,HeadTape.restore_eq,List.append_nil,List.reverse_reverse,
    List.length_reverse,frames_length,zero_add,bankSize]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.sendAll_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.changeBank_eq
