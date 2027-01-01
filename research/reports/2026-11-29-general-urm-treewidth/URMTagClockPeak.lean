import URMTagClockCuts
import URMReverseBankPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.Stream.Spool.Direct
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open ReverseBank (RowPause EdgePause)
variable {w : ℕ}

theorem row_max (ts ds f : List Bool) :
    Attains (RowPause ts ds f) (ts.length+2*ds.length+f.length) := by
  refine ⟨⟨⟨[],ts⟩,0,.idle _,.inr ⟨⟨[],ds⟩,0,.idle _,?_⟩⟩,fun _ h => ReverseBank.row_pause h⟩
  simp only [cells,List.length_nil,List.length_append,List.length_reverse]
  omega

theorem edge_max (es : List (Bus (w+1))) (H : ℕ) :
    let E := (words es).length
    Attains (EdgePause es H) (E+(if H = 0 then 0 else E)) := by
  intro E
  refine ⟨?_,fun _ h => ReverseBank.edge_pause h⟩
  by_cases empty : H = 0
  · refine .inl ⟨_,0,.idle _,?_⟩
    simp [Motion.fresh,cells,empty,E]
  · let key : Bus (w+1) := fun _ => false
    have size := (cuts es key [] (Nat.zero_le _)).2.2.2.2.1
    refine .inr ⟨Nat.pos_of_ne_zero empty,key,[],Nat.zero_le _,.inl ⟨_,_,0,0,.idle _,.idle _,?_⟩⟩
    rw [if_neg empty,← two_mul]
    exact size.symm

/-- Independent cuts through the three node tapes and register,
four adder tapes, three row tapes and two edge tapes. -/
def Joint (d N H : ℕ) (ts ds f : List Bool) (es : List (Bus (w+1))) (i : ℕ) : Prop :=
  ∃ a b c e, NodeCut N a ∧ SerialCut d b ∧ RowPause ts ds f c ∧ EdgePause es H e ∧ i = a+b+c+e

def high (d N H T D E : ℕ) :=
  Header.NodeClock.room N+(6*d+2)+ReverseBank.total T D E H

theorem joint_max (d N H : ℕ) (ts ds f : List Bool) (es : List (Bus (w+1))) (pos : 0 < d) :
    Attains (Joint d N H ts ds f es)
      (high d N H ts.length ds.length (words es).length+f.length) := by
  obtain ⟨a,ha⟩ := node_max N
  obtain ⟨b,hb⟩ := serial_max d pos
  obtain ⟨c,hc⟩ := row_max ts ds f
  obtain ⟨e,he⟩ := edge_max es H
  constructor
  · refine ⟨_,_,_,_,a,b,c,e,?_⟩
    unfold high ReverseBank.total
    omega
  · intro i h
    obtain ⟨s,t,u,v,x,y,z,r,rfl⟩ := h
    have i₁ := ha s x
    have i₂ := hb t y
    have i₃ := hc u z
    have i₄ := he v r
    unfold high ReverseBank.total
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.row_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.edge_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.joint_max
