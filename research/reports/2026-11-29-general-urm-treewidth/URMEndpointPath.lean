import URMEndpointSupply

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
open URMTreewidth
open Forest.Stream.Returns (Head)
open Forest.Stream.OperandTape (getWord_eq)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {b k : ℕ}

theorem read_path (xs : List Bool) :
    Motion.Path (Motion.fresh xs.reverse) (2*xs.length) ⟨[],xs⟩ := by
  obtain ⟨n,path,fee⟩ := Motion.pop xs.reverse.length (xs.reverse ++ []) [] [] 0
  rw [getWord_eq] at path fee
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil,zero_add] at path fee
  rw [fee]
  exact path

/-- The returned free side is still resident. The physical
movements are a subcharge of the fifth-tape meter. -/
def Route (e : ℕ) (x : Head) (p : ℕ) : Prop :=
  Motion.Path (Motion.fresh []) (4*e) x ∧ cells x = e ∧ 4*e ≤ p ∧
    ∀ (y : Head) (i j : ℕ), Motion.Path (Motion.fresh []) i y → Motion.Path y j x →
      i+j = 4*e → cells y ≤ e ∧ i ≤ p

theorem route_eq (ps : List (Pair k)) :
    Route (stream ps).length ⟨[],stream ps⟩ (price ps) := by
  let e := (stream ps).length
  have a := Motion.sending (stream ps) []
  rw [send_eq,List.append_nil] at a
  have path := Motion.Path.chain a (read_path (stream ps))
  have paid : 4*e ≤ price ps := by unfold price e; omega
  have size : cells ⟨[],stream ps⟩ = e := by simp [cells,e]
  refine ⟨?_,size,paid,?_⟩
  · rw [show 4*(stream ps).length = 2*e+2*e by unfold e; omega]
    exact path
  intro y i j _ right total
  exact ⟨right.grows.trans size.le,(Nat.le_add_right _ _).trans (total.le.trans paid)⟩

theorem supplied_path (c : NiceTD (Bus (k+1))) (r : Bank (b+1) (k+1))
    (tail f g : List Bool) :
    let z := (supplyPairs r ⟨treeBits c ++ tail,f⟩ g).2
    Route (stream z.1).length z.2.1 z.2.2 := by
  simp only [supplyPairs_eq]
  exact route_eq _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.read_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.route_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.supplied_path
