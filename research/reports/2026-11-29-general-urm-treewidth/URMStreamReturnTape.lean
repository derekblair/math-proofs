import URMStreamReturnSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns

/-- The first list ends at the head, nearest bit first. The second
starts under the head and extends implicitly by blank cells. -/
structure Head where
  live : List Bool
  free : List Bool

def putBit (x : Bool) (p : Head) : Head := ⟨x::p.live,p.free.tail⟩

def getBit : Head → Option (Bool × Head)
  | ⟨[],_⟩ => none
  | ⟨x::l,r⟩ => some (x,⟨l,x::r⟩)

def putPair (x y : Bool) (p : Head) := putBit x (putBit y p)

def getPair (p : Head) : Option (Bool × Bool × Head) := do
  let (x,q) ← getBit p
  let (y,z) ← getBit q
  return (x,y,z)

theorem put_pair (x y : Bool) (l r : List Bool) :
    putPair x y ⟨l,r⟩ = ⟨x::y::l,r.tail.tail⟩ := rfl

/-- Two successive left steps release the pair in physical order,
which reverses the order in which the dispatcher sees the bits. -/
theorem get_pair (x y : Bool) (l r : List Bool) :
    getPair ⟨x::y::l,r⟩ = some (x,y,⟨l,y::x::r⟩) := rfl

theorem overwrite (x y a d : Bool) (l r : List Bool) :
    putPair a d ⟨l,y::x::r⟩ = ⟨a::d::l,r⟩ := rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.put_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.get_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.overwrite
