import URMCounterReturn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
open Sequential
variable {d : ℕ}

/-- One write and one advance per supplied bit, including the
left markers and stop. This interface assumes ordered input ports. -/
def supply : (k : ℕ) → Bus k → Bus k → List Bool × List Bool × ℕ
  | 0, _, _ => ([false],[],2)
  | k+1, x, y =>
    let a := supply k (fun i => x i.succ) (fun i => y i.succ)
    (true::x 0::a.1,y 0::a.2.1,a.2.2+6)

theorem supply_eq (x y : Bus d) :
    supply d x y = (track (List.ofFn x) [],List.ofFn y,6*d+2) := by
  induction d with
  | zero => simp only [supply,List.ofFn_zero,track,mul_zero,zero_add]
  | succ d ih =>
    simp only [supply,ih,List.ofFn_succ,track]
    <;> congr 2 <;> omega

theorem empty_tails (x y : Bus d) (c : Bool) :
    let z := ripple d x y c
    execute (track (List.ofFn x) []) (List.ofFn y) [] [] c =
      ⟨[],[],[],List.ofFn z.value.1,z.value.2,z.gates,18*d+8⟩ := by
  simpa only [List.append_nil] using execute_eq x y c [] [] [] []

theorem read_sum (x : Bus d) : Sequential.pull d (List.ofFn x) = ⟨x,[],d⟩ := by
  simpa only [List.append_nil] using pull_spec d x []

def run (x y : Bus d) (c : Bool) : Output (Bus d × Bool) × ℕ :=
  let a := supply d x y
  let z := execute a.1 a.2.1 [] [] c
  let out := Sequential.pull d z.out
  (⟨(out.value,z.carry),z.gates⟩,a.2.2+z.extra+2*out.reads)

theorem run_eq (x y : Bus d) (c : Bool) :
    run x y c = (ripple d x y c,26*d+10) := by
  have eq : 6*d+2+(18*d+8)+2*d = 26*d+10 := by omega
  simp only [run,supply_eq,empty_tails,read_sum,eq] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.supply_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.empty_tails
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.read_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.run_eq
