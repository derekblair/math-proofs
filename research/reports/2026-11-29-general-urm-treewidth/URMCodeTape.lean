import URMCodeProduct
import URMSequentialBits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Routing (raw spanBits_eq)
open Sequential (Readout fetch fetch_record record emit_spec)
variable {E : Type} [Fintype E] {b q d : ℕ} (a : Fin b → Bool) (f : Fin q ≃ E)

/-- Each raw proposal has a fixed-width word even at inactive slots.
No pointer into the generator is passed to the admission tests. -/
def fields (d : ℕ) (c : Code (Pins a E)) (i : Fin (b+q)) :=
  digits d (Program.array a f c (finSumFinEquiv.symm i))

def unpack (z : Fin (b+q) → Bus d) : Code (Pins a E) :=
  fun i => readIndex (Fintype.card (Pins a E)) (z (finSumFinEquiv (address a f i)))

theorem unpack_fields (room : Fintype.card (Pins a E) < 2^d) (c : Code (Pins a E)) :
    unpack a f (fields a f d c) = c := by
  funext i
  have atPin : Program.array a f c (address a f i) = (c i).val := by
    cases i with
    | inl x => simp [Program.array,address,x.property]
    | inr y => simp [Program.array,address]
  have fit := (Nat.le_of_lt_succ (c i).isLt).trans_lt room
  apply Fin.ext
  simp only [unpack,fields,Equiv.symm_apply_apply,atPin,readIndex,
    number_digits _ _ fit,Nat.mod_eq_of_lt (c i).isLt]

def tape (d : ℕ) : List (Code (Pins a E)) → List Bool
  | [] => []
  | c::cs => record ((raw d).vector (b+q)) (fields a f d c) ++ tape d cs

theorem tape_length (d : ℕ) (cs : List (Code (Pins a E))) :
    (tape a f d cs).length = cs.length * ((b+q)*d) := by
  induction cs with
  | nil => simp [tape]
  | cons c cs ih =>
    rw [tape,List.length_append,ih,List.length_cons,Nat.succ_mul]
    rw [record,List.length_ofFn,spanBits_eq,add_comm]

/-- The caller supplies the number of proposals, so even a zero-width
record consumes exactly one step and never borrows a bit from the suffix. -/
def receive (d : ℕ) : ℕ → List Bool → Readout (List (Code (Pins a E)))
  | 0, s => ⟨[],s,0⟩
  | n+1, s =>
    let h := fetch ((raw d).vector (b+q)) s
    let t := receive d n h.rest
    ⟨unpack a f h.value :: t.value,t.rest,t.reads+h.reads⟩

theorem receive_tape (room : Fintype.card (Pins a E) < 2^d)
    (cs : List (Code (Pins a E))) (s : List Bool) :
    receive a f d cs.length (tape a f d cs ++ s) =
      ⟨cs,s,cs.length * ((b+q)*d)⟩ := by
  induction cs with
  | nil => simp [tape,receive]
  | cons c cs ih =>
    simp only [List.length_cons,tape,List.append_assoc,receive,fetch_record,
      ih,unpack_fields a f room,Nat.succ_mul,spanBits_eq]

def transfer (d : ℕ) (cs : List (Code (Pins a E))) :=
  let w := Sequential.emit [] (tape a f d cs)
  let z := receive a f d cs.length w.1
  (z.value,w.2+z.reads)

theorem transfer_eq (room : Fintype.card (Pins a E) < 2^d) (cs : List (Code (Pins a E))) :
    transfer a f d cs = (cs,cs.length*(2*((b+q)*d))) := by
  simp only [transfer,emit_spec,receive_tape a f room,tape_length,two_mul,mul_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.unpack_fields
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.tape_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.receive_tape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.transfer_eq
