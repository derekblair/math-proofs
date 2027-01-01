import URMShuttleAction

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

/-- A short right operand changes the pop charge but still
passes zero through the selected gates. -/
theorem read_path (o : Mode) (x c : Bool) (xs f : List Bool) (r t : Head) :
    let b := Spindle.popZero r
    let v := signal o x b.bit c
    Path o ⟨.read c,⟨x::xs,f⟩,r,t⟩ (4+gates o) (6+b.work+gates o)
      ⟨.read v.2,⟨xs,x::f⟩,b.head,putBit v.1 t⟩ := by
  let l : Head := ⟨xs,x::f⟩
  let a := Spindle.popZero r
  have first : step o ⟨.read c,⟨x::xs,f⟩,r,t⟩ =
      some (3,⟨.selectOp x c,l,r,t⟩) := rfl
  have choose : step o ⟨.selectOp x c,l,r,t⟩ =
      some (1,⟨.right (root o x c),l,r,t⟩) := rfl
  have pop : step o ⟨.right (root o x c),l,r,t⟩ =
      some (a.work,⟨.applyGate (column x a.bit c o),l,a.head,t⟩) := by
    obtain ⟨ys,g⟩ := r
    cases ys <;> rfl
  have tr := Path.cons first (Path.cons choose (Path.cons pop
    (logic_path o (column x a.bit c o) l a.head t)))
  rw [column_eq,column_length,show 1+(1+(1+(gates o+1))) = 4+gates o by omega,
    show 3+(1+(a.work+(gates o+2))) = 6+a.work+gates o by omega] at tr
  exact tr

def frame : SerialPair.State → Frame
  | .read v => ⟨.read v.carry,v.left,v.right,v.temp⟩
  | .deliver v => ⟨.deliver v.carry,v.left,v.right,v.temp⟩
  | .done v => ⟨.done v.carry,v.left,v.right,v.temp⟩

def actions (o : Mode) : SerialPair.State → ℕ
  | .read v => (6+gates o)*v.left.live.length+2*v.temp.live.length+2
  | .deliver v => 2*v.temp.live.length+1
  | .done _ => 0

def Refines (o : Mode) (s u : SerialPair.State) :=
  ∃ i p, Path o (frame s) i p (frame u) ∧
    actions o s = i+actions o u ∧ (SerialPair.data u).work = (SerialPair.data s).work+p

theorem cycle (o : Mode) (s : SerialPair.State) : Refines o s (SerialPair.tick o s) := by
  cases s with
  | done v => exact ⟨0,0,Path.nil _,rfl,rfl⟩
  | read v =>
    obtain ⟨⟨l,f⟩,r,t,c,w⟩ := v
    cases l with
    | nil =>
      have go : step o ⟨.read c,⟨[],f⟩,r,t⟩ = some (1,⟨.deliver c,⟨[],f⟩,r,t⟩) := rfl
      refine ⟨_,_,Path.cons go (Path.nil _),?_,rfl⟩
      simp only [SerialPair.tick,getBit,actions,List.length_nil,mul_zero]
      omega
    | cons x xs =>
      refine ⟨_,_,read_path o x c xs f r t,?_,rfl⟩
      simp only [SerialPair.tick,getBit,actions,putBit,List.length_cons,Nat.mul_succ]
      omega
  | deliver v =>
    obtain ⟨l,r,⟨t,f⟩,c,w⟩ := v
    cases t with
    | nil =>
      have go : step o ⟨.deliver c,l,r,⟨[],f⟩⟩ = some (1,⟨.done c,l,r,⟨[],f⟩⟩) := rfl
      exact ⟨_,_,Path.cons go (Path.nil _),rfl,rfl⟩
    | cons b bs =>
      have go : step o ⟨.deliver c,l,r,⟨b::bs,f⟩⟩ =
          some (3,⟨.give b c,l,r,⟨bs,b::f⟩⟩) := rfl
      have give : step o ⟨.give b c,l,r,⟨bs,b::f⟩⟩ =
          some (2,⟨.deliver c,putBit b l,r,⟨bs,b::f⟩⟩) := rfl
      refine ⟨_,_,Path.cons go (Path.cons give (Path.nil _)),?_,rfl⟩
      simp only [SerialPair.tick,getBit,actions,List.length_cons]
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.read_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.cycle
