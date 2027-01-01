import URMAllocationCorrect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open URMTreewidth Sequential

variable {d : ℕ}

/-- Preorder with vertex names and no identifiers for slots. The
vertex width is fixed for the whole decomposition. -/
def treeBits : NiceTD (Bus d) → List Bool
  | .leaf => [false,false]
  | .join l r => false::true::(treeBits l ++ treeBits r)
  | .introV v c => true::false::false::(List.ofFn v ++ treeBits c)
  | .forgetV v c => true::false::true::(List.ofFn v ++ treeBits c)
  | .introE u v c => true::true::(List.ofFn u ++ (List.ofFn v ++ treeBits c))

def readTree (d : ℕ) : ℕ → List Bool → Readout (NiceTD (Bus d))
  | _n+1, false::false::s => ⟨.leaf,s,2⟩
  | n+1, false::true::s =>
    let l := readTree d n s
    let r := readTree d n l.rest
    ⟨.join l.value r.value,r.rest,l.reads+r.reads+2⟩
  | n+1, true::false::drop::s =>
    let x := Sequential.pull d s
    let c := readTree d n x.rest
    ⟨if drop then .forgetV x.value c.value else .introV x.value c.value,
      c.rest,x.reads+c.reads+3⟩
  | n+1, true::true::s =>
    let x := Sequential.pull d s
    let y := Sequential.pull d x.rest
    let c := readTree d n y.rest
    ⟨.introE x.value y.value c.value,c.rest,x.reads+y.reads+c.reads+2⟩
  | _, s => ⟨.leaf,s,0⟩

theorem read_tree (td : NiceTD (Bus d)) (n : ℕ) (le : td.nodeCount ≤ n)
    (tail : List Bool) :
    readTree d n (treeBits td ++ tail) = ⟨td,tail,(treeBits td).length⟩ := by
  revert n le tail
  induction td with
  | leaf =>
    intro n le tail
    cases n with
    | zero => simp [NiceTD.nodeCount] at le
    | succ n => rfl
  | introV v c ih =>
    intro n le tail
    cases n with
    | zero => simp [NiceTD.nodeCount] at le
    | succ n =>
      have sub : c.nodeCount ≤ n := Nat.le_of_succ_le_succ le
      simp only [treeBits,List.cons_append,List.append_assoc,readTree,pull_spec,
        ih n sub,Bool.false_eq_true,if_false,List.length_cons,List.length_append,
        List.length_ofFn] <;> congr 1 <;> omega
  | forgetV v c ih =>
    intro n le tail
    cases n with
    | zero => simp [NiceTD.nodeCount] at le
    | succ n =>
      have sub : c.nodeCount ≤ n := Nat.le_of_succ_le_succ le
      simp only [treeBits,List.cons_append,List.append_assoc,readTree,pull_spec,
        ih n sub,if_true,List.length_cons,List.length_append,List.length_ofFn]
        <;> congr 1 <;> omega
  | introE u v c ih =>
    intro n le tail
    cases n with
    | zero => simp [NiceTD.nodeCount] at le
    | succ n =>
      have sub : c.nodeCount ≤ n := Nat.le_of_succ_le_succ le
      simp only [treeBits,List.cons_append,List.append_assoc,readTree,pull_spec,ih n sub,
        List.length_cons,List.length_append,List.length_ofFn] <;> congr 1 <;> omega
  | join l r il ir =>
    intro n le tail
    cases n with
    | zero => simp [NiceTD.nodeCount] at le
    | succ n =>
      have sub : l.nodeCount + r.nodeCount ≤ n := Nat.le_of_succ_le_succ le
      have hl := (Nat.le_add_right _ _).trans sub
      have hr := (Nat.le_add_left _ _).trans sub
      simp only [treeBits,List.cons_append,List.append_assoc,readTree,il n hl,ir n hr,
        List.length_cons,List.length_append] <;> congr 1 <;> omega

theorem tree_length (td : NiceTD (Bus d)) (pos : 1 ≤ d) :
    (treeBits td).length ≤ td.nodeCount * (2+2*d) := by
  induction td <;> simp only [treeBits,NiceTD.nodeCount,List.length_cons,List.length_nil,
    List.length_append,List.length_ofFn,add_mul,one_mul] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.read_tree
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.tree_length
