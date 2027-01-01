import URMEmitBounds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

def tape : ℕ → List Bool
  | 0 => []
  | i+1 => row ++ tape i

theorem tape_size (i : ℕ) : (tape i).length = 12*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tape,List.length_append,show row.length = 12 from rfl,ih,Nat.mul_succ,add_comm]

def building (b i : ℕ) (l r u v : Head) : Frame :=
  ⟨.build,⟨marks b,marks i⟩,⟨tape i,[]⟩,l,r,u,v,false,false,true,13*i,27*i,0⟩

def reading (i : ℕ) (t : Head) (g : List Bool) (l r u v : Head)
    (x y o : Bool) (j w k : ℕ) : Frame :=
  ⟨.first,t,⟨tape i,g⟩,l,r,u,v,x,y,o,j,w,k⟩

def ready (b : ℕ) (l r u v : Head) :=
  reading b ⟨[],marks b⟩ [] l r u v false false true (13*b+1) (27*b+1) 0

/-- The timer head loses a mark. The program gains exactly one
row without displacing the part already on the head. -/
theorem write_row (b i : ℕ) (l r u v : Head) :
    after 13 (building (b+1) i l r u v) = building b (i+1) l r u v := by
  simp only [building,marks_succ,tape,Nat.mul_succ] <;> rfl

theorem generation (b i : ℕ) (l r u v : Head) :
    run (building b i l r u v) = run (ready (i+b) l r u v) := by
  induction b generalizing i with
  | zero =>
    rw [run_after _ 1] <;> rfl
  | succ b ih =>
    rw [run_after _ 13,write_row,ih,show i+1+b = i+b.succ by omega]

/-- Replay one emitted row. The four mask heads need not be fresh.
Neither scratch flag has any influence on the new flags. -/
theorem read_row (i : ℕ) (t : Head) (g : List Bool)
    (a b c d : Bool) (l r u v f h m n : List Bool)
    (x y o : Bool) (j w k : ℕ) :
    let bit := Bool.xor (Bool.xor a b || (c && d)) true
    after 21 (reading (i+1) t g ⟨a::l,f⟩ ⟨b::r,h⟩ ⟨c::u,m⟩ ⟨d::v,n⟩ x y o j w k) =
      reading i t (row.reverse ++ g) ⟨l,a::f⟩ ⟨r,b::h⟩ ⟨u,c::m⟩ ⟨v,d::n⟩
        bit (c && d) (o && bit) (j+21) (w+53) (k+5) := by
  rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.tape_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.write_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.generation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.read_row
