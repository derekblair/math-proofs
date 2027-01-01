import URMSequentialGuard

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing Assembly URMTreewidth
/-- The extra required bits precede the ordinary socket array. A failed
test leaves the program untouched and writes a disabled answer. -/
def guarded (n m r k : ℕ) (t x : List Bool) : Result n m :=
  let h := pull k x
  let g := anySet k h.value
  if g.value then
    let y : Cell n m := ⟨false,loadValue n (0,0)⟩
    let w := emit [] (record (cellLayout n m) y)
    ⟨⟨y,g.gates⟩,w.1,t,h.reads,w.2⟩
  else
    let z := evaluate n m r t h.rest
    ⟨⟨z.out.value,g.gates+z.out.gates⟩,z.bits,z.rest,h.reads+z.reads,z.writes⟩

variable {n m k : ℕ}

theorem guarded_cost (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m) (u : Bus k) :
    let y := guarded n m r k (List.ofFn t) (List.ofFn u ++ frames (socketLayout n) b)
    y.bits = record (cellLayout n m) y.out.value ∧
    y.out.gates = k + (if (anySet k u).value then 0 else price n m r) ∧
    y.reads = k + (if (anySet k u).value then 0 else readCost n m r) ∧
    y.writes = (if (anySet k u).value then cellBits n m else writeCost n m r) := by
  intro y
  unfold y
  cases h : (anySet k u).value <;>
    simp [guarded,pull_spec,h,anySet_gates,evaluate_exact,target,evalBits_gates,
      emit_spec,record_length]

variable {V : Type} [LinearOrder V] [Fintype V]

def fullInput (n : ℕ) (E : Finset (Sym2 V)) (a : Input V) :=
  List.ofFn (extraBits E a.required) ++
    frames (socketLayout n) (loadBank (numbering E) a n)

theorem bank_suffix (n : ℕ) (E : Finset (Sym2 V)) (a : Input V) :
    (pull (outside E).card (fullInput n E a)).rest =
      frames (socketLayout n) (loadBank (numbering E) a n) := by
  rw [fullInput,pull_spec]

theorem fullInput_size (n : ℕ) (E : Finset (Sym2 V)) (a : Input V) :
    (fullInput n E a).length ≤ Fintype.card V * Fintype.card V + bankSize n E.card := by
  rw [fullInput,List.length_append,List.length_ofFn,frames_length]
  exact Nat.add_le_add_right (outside_size E) _

theorem guarded_eq (E : Finset (Sym2 V)) (a : Input V) (z : Packet n E.card) :
    (guarded n E.card z.steps (outside E).card (List.ofFn z.bits)
      (fullInput n E a)).out.value = checked E a z := by
  simp only [guarded,fullInput,pull_spec,extraBits_iff,evaluate_exact,target,checked,inputBits]
  by_cases sub : a.required ⊆ E
  · simp only [sub,not_true_eq_false,if_false,if_true]
  · simp only [sub,not_false_eq_true,if_true,if_false]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.guarded_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.bank_suffix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.fullInput_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.guarded_eq
