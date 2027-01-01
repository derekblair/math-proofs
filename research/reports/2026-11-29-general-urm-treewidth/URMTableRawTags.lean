import URMTableWordFrame

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open KeyBits Sequential
variable {α : Type} {d h : ℕ}

/-- The delimiter is read but does not advance the registers. -/
def unary (step : α → Output α) : α → List Bool → Output (Readout α)
  | a, [] => ⟨⟨a,[],0⟩,0⟩
  | a, false::xs => ⟨⟨a,xs,1⟩,0⟩
  | a, true::xs =>
    let z := step a
    let t := unary step z.value xs
    ⟨⟨t.value.value,t.value.rest,t.value.reads+1⟩,z.gates+t.gates⟩

theorem unary_le (step : α → Output α) (a : α) (xs : List Bool) :
    (unary step a xs).value.rest.length ≤ xs.length := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons y ys ih =>
    cases y with
    | false => exact Nat.le_succ _
    | true => exact (ih (step a).value).trans (Nat.le_succ _)

theorem unary_eq (step : α → Output α) (reg : ℕ → α) (g n i : ℕ)
    (ok : ∀ j, j < i+n → step (reg j) = ⟨reg (j+1),g⟩) (xs tail : List Bool) :
    unary step (reg i) (tag n xs ++ tail) = ⟨⟨reg (i+n),xs ++ tail,n+1⟩,g*n⟩ := by
  induction n generalizing i with
  | zero => simp only [tag,List.cons_append,unary,add_zero,mul_zero]
  | succ n ih =>
    have next : i+1+n = i+n.succ := by omega
    simp only [tag,List.cons_append,unary,ok i (by omega),
      ih (i+1) (by rw [next]; exact ok),next,Nat.mul_succ]
    <;> congr 1 <;> omega

def increment (x : Bus d) := CounterTape.low x (digits d 1)

theorem increment_eq {j : ℕ} (fit : j+1 < 2^d) :
    increment (digits d j) = ⟨digits d (j+1),5*d⟩ := by
  rw [increment,CounterTape.low_eq]
  rw [← add_digits fit,← add_gates d (digits d j) (digits d 1)]

/-- Count a second-tag one and grow the fixed length in parallel. -/
def extend (stride : Bus h) (x : Bus d × Bus h) : Output (Bus d × Bus h) :=
  let a := increment x.1
  let z := CounterTape.low x.2 stride
  ⟨(a.value,z.value),a.gates+z.gates⟩

theorem first_eq (u : ℕ) (fit : u < 2^d) (xs tail : List Bool) :
    unary increment (digits d 0) (tag u xs ++ tail) =
      ⟨⟨digits d u,xs ++ tail,u+1⟩,5*d*u⟩ := by
  simpa only [zero_add] using unary_eq increment (digits d) (5*d) u 0
    (fun j hj => increment_eq (by omega)) xs tail

theorem second_eq (v base stride : ℕ) (fit : v < 2^d) (room : base+v*stride < 2^h)
    (xs tail : List Bool) :
    unary (extend (digits h stride)) (digits d 0,digits h base) (tag v xs ++ tail) =
      ⟨⟨(digits d v,digits h (base+v*stride)),xs ++ tail,v+1⟩,(5*d+5*h)*v⟩ := by
  let reg := fun j => (digits d j,digits h (base+j*stride))
  have ok (j : ℕ) (hj : j < 0+v) :
      extend (digits h stride) (reg j) = ⟨reg (j+1),5*d+5*h⟩ := by
    have small : j+1 < 2^d := by omega
    have le := Nat.mul_le_mul_right stride (show j+1 ≤ v by omega)
    rw [Nat.succ_mul] at le
    have cap : base+j*stride+stride < 2^h := by omega
    simp only [extend,reg,increment_eq small,CounterTape.low_eq,add_digits cap,add_gates,Nat.succ_mul,add_assoc]
  simpa only [reg,zero_add,zero_mul,add_zero] using
    unary_eq (extend (digits h stride)) reg (5*d+5*h) v 0 ok xs tail

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.unary_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.unary_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.increment_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.first_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.second_eq
