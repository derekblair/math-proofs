import URMReverseBankSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Ribbon.Spindle.ForkStep (size after)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (entry turn_room)
variable {w : ℕ}

/-- Capture can stop at any prefix. A scratch tape can start
growing only if at least one tag was available. Allow pauses
inside the comparisons, including the last return. -/
def EdgePause (es : List (Bus (w+1))) (H k : ℕ) : Prop :=
  let s := words es
  let x := Motion.fresh s.reverse
  (∃ u i, Motion.Path u i x ∧ k = cells u) ∨
  (0 < H ∧ ∃ (key : Bus (w+1)) (g : List Bool), g.length ≤ s.length ∧
    let z := scan w key x ⟨[],g⟩ ⟨false,0⟩ 0
    (∃ u v i j, Motion.Path u i z.source ∧ Motion.Path v j z.scratch ∧ k = cells u+cells v) ∨
    (∃ i, k = size (after .copy i (entry z.scratch z.source))))

theorem edge_pause {es : List (Bus (w+1))} {H k : ℕ} (h : EdgePause es H k) :
    let E := (words es).length
    k ≤ E + (if H = 0 then 0 else E) := by
  intro E
  rcases h with ⟨u,i,a,rfl⟩ | ⟨pos,key,g,fit,z⟩
  · have le := a.grows
    apply le.trans
    simp only [cells,Motion.fresh,List.length_reverse,List.length_nil,add_zero,E]
    exact Nat.le_add_right _ _
  · obtain ⟨_,_,_,_,_,_,path,turn⟩ := cuts es key g fit
    have bound : k ≤ 2*E := by
      rcases z with ⟨u,v,i,j,a,b,rfl⟩ | ⟨i,rfl⟩
      · exact path u v i j a b
      · exact turn i
    rw [if_neg (Nat.ne_of_gt pos),← two_mul]
    exact bound

/-- Include the original head throughout the row loop. Tags
can still be in transit while the dense head is turned. -/
def RowPause (ts ds f : List Bool) (k : ℕ) : Prop :=
  ∃ t i, Motion.Path t i ⟨[],ts⟩ ∧
    ((∃ j, k = cells t + size (after .copy j (entry ⟨ds,f⟩ (Motion.fresh [])))) ∨
      ∃ x j, Motion.Path x j ⟨[],ds⟩ ∧ k = cells t + cells x + cells ⟨[],ds.reverse ++ f⟩)

theorem row_pause {ts ds f : List Bool} {k : ℕ} (h : RowPause ts ds f k) :
    k ≤ ts.length+2*ds.length+f.length := by
  obtain ⟨t,i,path,h⟩ := h
  have a : cells t ≤ 0+ts.length := path.grows
  rcases h with ⟨j,rfl⟩ | ⟨x,j,p,rfl⟩
  · have b := (turn_room ⟨ds,f⟩ (Motion.fresh []) j).2.2.2
    apply (Nat.add_le_add a b).trans
    simp only [Motion.fresh,cells,List.length_nil,zero_add]
    omega
  · have b : cells x ≤ 0+ds.length := p.grows
    have c : cells ⟨[],ds.reverse ++ f⟩ = ds.length+f.length := by simp [cells]
    rw [c]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.edge_pause
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.row_pause
