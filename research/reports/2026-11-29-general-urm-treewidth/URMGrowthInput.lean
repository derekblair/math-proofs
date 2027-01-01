import URMGrowthTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
open URMTreewidth Dense Producer Finset

theorem tree_lower {d : ℕ} (td : NiceTD (Bus d)) :
    td.nodeCount ≤ (treeBits td).length := by
  induction td <;> simp only [treeBits,NiceTD.nodeCount,List.length_cons,List.length_nil,
    List.length_append,List.length_ofFn] <;> omega

theorem triangle_lower {α : Type} (xs : List α) :
    xs.length ≤ (triangle xs).length := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs =>
    rw [triangle,List.length_append,List.length_map]
    exact Nat.le_add_right _ _

variable {V : Type} [LinearOrder V] [Fintype V]

theorem vertices_lower (V : Type) [LinearOrder V] [Fintype V] :
    Fintype.card V ≤ (allPairs V).card := by
  have len := congrArg List.length (triangle_eq (V := V))
  rw [List.length_map,List.length_map,ordered_length] at len
  have h := (triangle_lower (vertices V)).trans len.le
  simpa only [vertices,List.length_ofFn,card_univ] using h

/-- Even when the decomposition has no edges, each vertex has a
diagonal record. The dense fields cover both q and m. -/
theorem dimensions_le (B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    td.nodeCount + Fintype.card V + td.introEdges.card ≤ (namedInput B td a Q D).length := by
  have nodes := tree_lower (named td)
  rw [named_nodes] at nodes
  have verts := vertices_lower V
  have edges : td.introEdges.card ≤ (allPairs V).card :=
    card_le_card (fun e _ => allPairs_mem e)
  let n := Nat.log 2 td.introEdges.card + 1 + B
  have count : Fintype.card V + td.introEdges.card ≤
      (allPairs V).card * ((2+(n+1))+2) := by
    apply (Nat.add_le_add verts edges).trans
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [namedInput,List.length_append,dense_length,add_assoc td.nodeCount]
  exact Nat.add_le_add nodes count

/-- B is the supplied precision, even for an empty graph. Move the
width out of the polynomial base and into the parameter factor. -/
theorem size_bound (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (dims t B td).size ≤ ((namedInput B td a Q D).length+B+2)*2^(t+1) := by
  let L := (namedInput B td a Q D).length+B+2
  have h := dimensions_le B td a Q D
  have base : (dims t B td).size ≤ t+L := by
    simp only [Dims.size,dims]
    unfold L
    omega
  have le : t ≤ L*t := le_mul_of_one_le_left (Nat.zero_le _) (by unfold L; omega)
  apply base.trans
  apply (Nat.add_le_add_right le L).trans
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := t+1)).le

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.tree_lower
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.triangle_lower
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.vertices_lower
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.dimensions_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.size_bound
