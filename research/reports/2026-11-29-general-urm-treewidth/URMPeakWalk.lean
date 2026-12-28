import URMPeakStamp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks)
open KeyBits (tag tag_length)

/-- Observe the two passes in Stride.walk. Include the growing save
stack during each width call and keep the finished timer on the final
rewind. A literal pop or test before a save uses no additional cells. -/
def walkCut (i : ℕ) : Bool → List Bool → List Bool → List Bool → Head → List Bool → ℕ
  | _, [], f, k, d, t =>
    turnCut ⟨k,[]⟩ ⟨[],f⟩ i+cells d+t.length
  | true, false::xs, f, k, d, t =>
    turnCut ⟨k,[]⟩ ⟨false::xs,f⟩ i+cells d+t.length
  | true, true::xs, f, k, d, t =>
    let u := Stride.edge d t
    max (cells ⟨xs,true::f⟩+(true::k).length+strideCut true d t i)
      (walkCut i true xs (true::f) (true::k) u.1 u.2.1)
  | false, x::xs, f, k, d, t =>
    let u := Stride.bag d t
    max (cells ⟨xs,x::f⟩+(x::k).length+strideCut false d t i)
      (walkCut i false xs (x::f) (x::k) u.1 u.2.1)

theorem walkBag_le (xs f k : List Bool) (d : Head) (j i : ℕ) :
    walkCut i false xs (k ++ f) k d (marks j) ≤
      cells ⟨xs,k ++ f⟩+(k.length+xs.length)+cells d+3*d.live.length+
        (xs.length*(2+d.live.length)+j) := by
  induction xs generalizing k j with
  | nil =>
    have t := turnCut_le ⟨k,[]⟩ ⟨[],k ++ f⟩ i f rfl
    simp only [walkCut,cells,marks,List.length_replicate,List.length_nil,zero_mul] at t ⊢
    omega
  | cons x xs ih =>
    have tail := ih (x::k) (2+d.live.length+j)
    have here := bagCut_le d j i
    rw [walkCut,Stride.bag_eq]
    simp only [cells,List.cons_append,List.length_cons,Nat.succ_mul] at here tail ⊢
    omega

theorem walkEdge_le (m : ℕ) (xs f k : List Bool) (d : Head) (j i : ℕ) :
    walkCut i true (tag m xs) (k ++ f) k d (marks j) ≤
      cells ⟨tag m xs,k ++ f⟩+(k.length+m)+cells d+3*d.live.length+
        (m*(1+3*d.live.length)+j) := by
  induction m generalizing k j with
  | zero =>
    have t := turnCut_le ⟨k,[]⟩ ⟨false::xs,k ++ f⟩ i f rfl
    simp only [tag,walkCut,cells,marks,List.length_replicate,List.length_nil,zero_mul] at t ⊢
    omega
  | succ m ih =>
    have tail := ih (true::k) (1+3*d.live.length+j)
    have here := edgeCut_le d j i
    rw [tag,walkCut,Stride.edge_eq]
    simp only [tag,cells,List.cons_append,List.length_cons,Nat.succ_mul] at here tail ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.walkBag_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.walkEdge_le
