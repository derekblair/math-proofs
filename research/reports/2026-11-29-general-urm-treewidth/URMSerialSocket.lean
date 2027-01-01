import URMSerialReplay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n : ℕ}

structure Relay where
  src : List Bool
  saved : List Bool
  gates : ℕ
  work : ℕ

/-- One end test, a pop and a push per bit. The score extent
is supplied. Include the terminating test. -/
def copyScore : ℕ → Relay → Relay
  | 0, u => { u with work := u.work+1 }
  | s+1, u => copyScore s ⟨u.src.tail,u.src.headD false::u.saved,u.gates,u.work+5⟩

theorem copyScore_eq {s : ℕ} (x : Bus s) (t z : List Bool) (g p : ℕ) :
    copyScore s ⟨List.ofFn x ++ t,z,g,p⟩ =
      ⟨t,(List.ofFn x).reverse ++ z,g,p+5*s+1⟩ := by
  induction s generalizing z p with
  | zero => simp [copyScore]
  | succ s ih =>
    have first (b : Bool) (xs : List Bool) : (b::xs).headD false = b := rfl
    simp only [List.ofFn_succ,List.cons_append,copyScore,List.tail_cons,first,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 <;> omega

theorem socket_bits (x : Socket n) :
    record (socketLayout n) x = x.required :: x.allowed :: List.ofFn x.weight := by
  change List.ofFn (concatenate
    (concatenate (flagBit.write x.required) (flagBit.write x.allowed)) x.weight) = _
  have one (b : Bool) : List.ofFn (flagBit.write b) = [b] := by
    rw [List.ofFn_succ,List.ofFn_zero] <;> rfl
  rw [Assembly.list_concat,Assembly.list_concat,one,one] <;> rfl

/-- Test for another row, pop both mask bits, then pop and
replace both flags. The rest of the record is copied verbatim. -/
def send (s : ℕ) (q d : Bool) (u : Relay) : Relay :=
  let a := u.src.headD false || q
  let b := u.src.tail.headD false && d
  copyScore s ⟨u.src.tail.tail,b::a::u.saved,u.gates+2,u.work+13⟩

def revised (x : Socket n) (q d : Bool) : Socket n :=
  ⟨x.required || q,x.allowed && d,x.weight⟩

def sendFee (s : ℕ) := 5*s+14

theorem send_eq (x : Socket n) (q d : Bool) (t z : List Bool) (g p : ℕ) :
    send (n+1) q d ⟨record (socketLayout n) x ++ t,z,g,p⟩ =
      ⟨t,(record (socketLayout n) (revised x q d)).reverse ++ z,
        g+2,p+sendFee (n+1)⟩ := by
  have first (b : Bool) (xs : List Bool) : (b::xs).headD false = b := rfl
  simp only [send,socket_bits,List.cons_append,List.tail_cons,first,copyScore_eq,
    List.reverse_cons,List.append_assoc,List.singleton_append,revised,sendFee]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.copyScore_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.socket_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.send_eq
