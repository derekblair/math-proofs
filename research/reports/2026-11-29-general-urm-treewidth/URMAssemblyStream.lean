import URMAssemblySelectors

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open Routing URMTreewidth

theorem list_concat {d e : ℕ} (x : Bus d) (y : Bus e) :
    List.ofFn (concatenate x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  by_cases h : i < d
  · rw [List.getElem_append_left (by simpa using h : i < (List.ofFn x).length)]
    simp [concatenate,h]
  · have le : (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [List.getElem_append_right le]
    simp [concatenate,h]

section Records
variable {V : Type} [DecidableEq V] {n m r : ℕ}

/-- Start with the output pin as a suffix. Prepend one record at a
time, newest first, so no step traverses the accumulated suffix. -/
def prependCode (es : Fin m → Sym2 V) :
    {j : ℕ} → Code V n m j → List Bool → List Bool
  | _, .empty, tail => tail
  | _, .push prev op, tail =>
    prependCode es prev (List.ofFn ((blockLayout n m _).write (renderBlock es op)) ++ tail)

def serialize (es : Fin m → Sym2 V) (c : Machine V n m) : List Bool :=
  prependCode es c.code (List.ofFn ((pinLayout n m c.length).write (renderPin es c.pin)))

variable {E : Finset (Sym2 V)} (f : Fin E.card ≃ ↥E)

theorem prependCode_eq (c : Code V n E.card r) (tail : List Bool) :
    prependCode (edgeArray f) c tail = List.ofFn (assemble (address f) c) ++ tail := by
  induction c generalizing tail with
  | empty => simp [prependCode,assemble]
  | push prev op ih =>
    rw [prependCode,ih,assemble,list_concat,renderBlock_eq,List.append_assoc]

theorem serialize_eq (c : Machine V n E.card) :
    serialize (edgeArray f) c = List.ofFn (tape (address f) c) := by
  rw [serialize,prependCode_eq,tape,list_concat,renderPin_eq]

/-- Count selector positions separately from payload and opcode bits.
Even a literal with two zero vectors pays for every position. -/
def controls (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => controls m j + 2*(m+j)

theorem controls_eq (m r : ℕ) :
    controls m r + (m+r) = (2*r+1)*m + r*r := by
  induction r with
  | zero => simp [controls]
  | succ r ih =>
    rw [controls,show ∀ x : ℕ, x + 2*(m+r) + (m+(r+1)) =
      (x+(m+r)) + (2*(m+r)+1) by intro x; ring,ih]
    ring

theorem serialize_length (c : Machine V n E.card) :
    (serialize (edgeArray f) c).length =
      2*c.length + (2*c.length+1)*cellBits n E.card +
        (controls E.card c.length + (E.card+c.length)) := by
  rw [serialize_eq,List.length_ofFn,tapeBits_eq,controls_eq]
  ring

end Records

theorem stream_eq {V : Type} [LinearOrder V] (t B : ℕ) (td : NiceTD V)
    (g : Fin td.introEdges.card ≃ ↥td.introEdges) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    serialize (edgeArray g) (prepare t n td).machine = List.ofFn (generate t B td g).bits :=
  serialize_eq g _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.list_concat
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.prependCode_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.serialize_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.controls_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.serialize_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.stream_eq
