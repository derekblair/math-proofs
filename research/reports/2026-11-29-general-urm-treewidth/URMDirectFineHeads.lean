import URMDirectFineInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
open Linker.Allocation.Preorder
open Sequential.Serial.Ribbon
open OperandTape (vacate vacate_length)
variable {α : Type}

/-- The five local heads. The source, whose free side is shared with
the allocator, is accounted for separately. -/
structure File where
  stack : List Bool
  outClock : List Bool
  backClock : List Bool
  slots : List Bool
  endpoints : List Bool

def blank : File := ⟨[],[],[],[],[]⟩

/-- Fixed physical identities. The second word interchanges the roles
of the clocks. Finishing the names leaves that head in place. -/
def live : State α → File
  | .down _ s c _ | .up _ s c _ | .done _ s c _ | .scan _ _ s c _ =>
    ⟨s,c,[],[],[]⟩
  | .word true _ s c d _ => ⟨s,c,d,[],[]⟩
  | .word false _ s c d _ => ⟨s,d,c,[],[]⟩
  | .pop (.single _) _ s c a _ => ⟨s,c,[],a,[]⟩
  | .pop .names _ s c a _ => ⟨s,c,[],[],a⟩
  | .pop (.slots w) _ s c a _ => ⟨s,c,[],a,w⟩
  | .invalid => blank

/-- Pop a prefix, then write the new prefix in reverse order. -/
def Edit (x y : List Bool) (p : ℕ) : Prop :=
  ∃ a b t : List Bool, x = a ++ t ∧ y = b ++ t ∧ p = 2*(a.length+b.length)

theorem keep (x : List Bool) : Edit x x 0 := ⟨[],[],x,rfl,rfl,rfl⟩

theorem takeOff (a x : List Bool) : Edit (a ++ x) x (2*a.length) :=
  ⟨a,[],x,rfl,rfl,rfl⟩

theorem putOn (b x : List Bool) : Edit x (b ++ x) (2*b.length) :=
  ⟨[],b,x,rfl,rfl,by simp⟩

theorem drain (x : List Bool) : Edit x [] (2*x.length) :=
  ⟨x,[],[],(List.append_nil x).symm,rfl,rfl⟩

theorem turnJoin (x : List Bool) : Edit (false::true::x) (true::false::x) 8 :=
  ⟨[false,true],[true,false],x,rfl,rfl,rfl⟩

/-- No interior of this edit can be larger than the final extent,
since every motion only increases the number of allocated cells. -/
def Transfer (x f y g : List Bool) (p : ℕ) : Prop :=
  Motion.Path ⟨x,f⟩ p ⟨y,g⟩ ∧ y.length+g.length = max (x.length+f.length) y.length

theorem Edit.transfer {x y : List Bool} {p : ℕ} (e : Edit x y p) (f : List Bool) :
    ∃ g, Transfer x f y g p := by
  obtain ⟨a,b,t,rfl,rfl,rfl⟩ := e
  let r := a.reverse ++ f
  refine ⟨vacate b.reverse r,?_,?_⟩
  · have tail := Motion.push b.reverse t r
    rw [List.reverse_reverse,List.length_reverse] at tail
    rw [Nat.mul_add]
    exact .chain (read_bits a t f) tail
  · simp only [vacate_length,r,List.length_append,List.length_reverse]
    omega

theorem Transfer.interior {x f y g : List Bool} {p : ℕ} (h : Transfer x f y g p)
    (u : Returns.Head) (i : ℕ) (tail : Motion.Path u i ⟨y,g⟩) :
    Spindle.cells u ≤ max (x.length+f.length) y.length :=
  tail.grows.trans h.2.le

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.live
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.Edit.transfer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.Transfer.interior
