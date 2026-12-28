import URMShuttlePrefix

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (cells)
open Routing

variable {d : ℕ}

/-- Appending an unread suffix to the right input does not
change any of the operations timed by the left head. -/
theorem feed_suffix (o : Mode) (x y : Bus d) (t g h : List Bool) (s : Head) (c : Bool) :
    feed o ⟨List.ofFn x,g⟩ ⟨List.ofFn y ++ t,h⟩ s c =
      {feed o ⟨List.ofFn x,g⟩ ⟨List.ofFn y,h⟩ s c with
        right := ⟨t,(List.ofFn y).reverse ++ h⟩} := by
  induction d generalizing g h s c with
  | zero => simp only [List.ofFn_zero,List.nil_append,List.reverse_nil] <;> rfl
  | succ d ih =>
    simp only [feed] at ih
    simp only [feed,List.ofFn_succ,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.cons_append,feedBits,Spindle.popZero,getBit,ih]

theorem pair_suffix (o : Mode) (x y : Bus d) (t g h k : List Bool) (c : Bool) :
    pairHeads o ⟨List.ofFn x,g⟩ ⟨List.ofFn y ++ t,h⟩ k c =
      {pairHeads o ⟨List.ofFn x,g⟩ ⟨List.ofFn y,h⟩ k c with
        right := ⟨t,(List.ofFn y).reverse ++ h⟩} := by
  rw [pairHeads,feed_suffix] <;> rfl

structure Reader where
  acc : Head
  tape : Head
  spare : List Bool
  work : ℕ

/-- One selector pop and one paired pass. Ignore the final
carry and reuse the vacated temporary head for the next field. -/
def nextField (a : Bool) (u : Reader) : Reader :=
  let z := Shuttle.pass (.joint true a) u.acc u.tape u.spare false
  ⟨z.left,z.right,z.temp.free,u.work+3+z.work⟩

theorem nextField_eq (a : Bool) (x y : Bus d) (t g h k : List Bool) (p : ℕ) :
    ∃ f : List Bool, f.length = max k.length d ∧
      nextField a ⟨⟨List.ofFn x,g⟩,⟨List.ofFn y ++ t,h⟩,k,p⟩ =
        ⟨⟨List.ofFn (add d x (mask d a y).value).value,g⟩,
          ⟨t,(List.ofFn y).reverse ++ h⟩,f,p+(21*d+5)⟩ := by
  let o := Mode.joint true a
  let z := pairHeads o ⟨List.ofFn x,g⟩ ⟨List.ofFn y,h⟩ k false
  have space := scratch_end o ⟨List.ofFn x,g⟩ ⟨List.ofFn y,h⟩ k false
  simp only [List.length_ofFn] at space
  obtain ⟨l,_,_,_,paid,_⟩ := pairHeads_spec o x y false g h k
  have same : (mask d true x).value = x := by funext i; simp [mask]
  refine ⟨z.temp.free,space,?_⟩
  unfold o at l paid
  simp only [nextField,Shuttle.pass_eq,pair_suffix,l,paid,expected,same,add,pairFee,Decision.gates,z,o]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.feed_suffix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.pair_suffix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.nextField_eq
