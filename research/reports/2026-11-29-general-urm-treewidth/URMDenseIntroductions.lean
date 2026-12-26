import URMDenseEndpoint

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open KeyBits URMTreewidth
variable {V : Type}

/-- Keep both positions in the order given by each introduction. -/
def endpoints : NiceTD V → List (V × V)
  | .leaf => []
  | .introV _ t => endpoints t
  | .forgetV _ t => endpoints t
  | .introE x y t => (x,y)::endpoints t
  | .join l r => endpoints l ++ endpoints r

theorem endpoints_map (td : NiceTD V) :
    (endpoints td).map (fun z => s(z.1,z.2)) = occurrences td := by
  induction td <;> simp_all [endpoints,occurrences]

def orientList (k : ℕ) : List (Bus (k+1) × Bus (k+1)) → Output (List (Bus ((k+1)+(k+1))))
  | [] => ⟨[],0⟩
  | a::xs =>
    let z := orient k a.1 a.2
    let t := orientList k xs
    ⟨z.value::t.value,t.gates+z.gates⟩

theorem orientList_gates (k : ℕ) (xs : List (Bus (k+1) × Bus (k+1))) :
    (orientList k xs).gates = xs.length*(12*(k+1)) := by
  induction xs with
  | nil => simp [orientList]
  | cons a xs ih => simp only [orientList,orient_gates,ih,List.length_cons,Nat.succ_mul]

variable [LinearOrder V] [Fintype V]

def twoWords (z : V × V) := ((vertexCode V).bits z.1,(vertexCode V).bits z.2)

theorem orientList_value (xs : List (V × V)) :
    (orientList (vertexLog V) (xs.map twoWords)).value =
      (xs.map (fun z => s(z.1,z.2))).map (Selector.edgeField (vertexCode V)).bits := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,orientList,List.map_cons,List.map_cons]
    simp only [ih,twoWords,orient_value]

theorem orientList_spec (td : NiceTD V) :
    orientList (vertexLog V) ((endpoints td).map twoWords) =
      ⟨(occurrences td).map (Selector.edgeField (vertexCode V)).bits,
        (occurrences td).length*(12*(vertexLog V+1))⟩ := by
  have same := orientList_value (endpoints td)
  rw [endpoints_map] at same
  have len := congrArg List.length (endpoints_map td)
  rw [List.length_map] at len
  have cost := orientList_gates (vertexLog V) ((endpoints td).map twoWords)
  rw [List.length_map,len] at cost
  rw [← same,← cost]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.endpoints_map
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.orientList_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.orientList_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.orientList_spec
