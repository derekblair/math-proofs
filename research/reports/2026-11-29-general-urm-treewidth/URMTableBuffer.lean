import URMTableQuery

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape

/-- Take the renderer's output in order, then pop it onto the query
stack. Only the second shift reads a stored copy. -/
def stageQuery (key : List Bool) : Tally (List Bool) :=
  let x := shiftBits key [] 0
  let y := shiftBits x.1 [] 0
  ⟨y.1,0,x.2+2*y.2,(x.2+1)+(y.2+1)⟩

theorem stageQuery_eq (key : List Bool) :
    stageQuery key = ⟨key,0,3*key.length,2*(key.length+1)⟩ := by
  simp only [stageQuery,shiftBits_eq,List.append_nil,List.reverse_reverse,List.length_reverse]
  congr 1 <;> omega

def discardBits : List Bool → ℕ → ℕ
  | [], n => n
  | _::xs, n => discardBits xs (n+1)

theorem discardBits_eq (xs : List Bool) (n : ℕ) :
    discardBits xs n = n+xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => rw [discardBits,ih,List.length_cons]; omega

/-- A hit consumes the restored query without touching the suffix. -/
def dropQuery (key tail : List Bool) : Tally (List Bool) :=
  let n := discardBits key 0
  ⟨tail,0,n,n+1⟩

theorem dropQuery_eq (key tail : List Bool) :
    dropQuery key tail = ⟨tail,0,key.length,key.length+1⟩ := by
  simp only [dropQuery,discardBits_eq,zero_add]

/-- On a miss consume the old stop, write a fresh stop and shift
the query twice to put it in front of the stop. Add the marker last.
The two passes include their final exhaustion tests. -/
def installQuery (key tail : List Bool) : Tally (List Bool) :=
  let x := shiftBits key [] 0
  let y := shiftBits x.1 (false::tail) 0
  ⟨true::y.1,0,2*x.2+2*y.2+3,(x.2+1)+(y.2+1)+1⟩

theorem installQuery_eq (key tail : List Bool) :
    installQuery key tail =
      ⟨true::(key ++ (false::tail)),0,4*key.length+3,2*(key.length+1)+1⟩ := by
  simp only [installQuery,shiftBits_eq,List.append_nil,List.reverse_reverse,List.length_reverse]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.stageQuery_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.discardBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.dropQuery_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.installQuery_eq
