import URMMillControl

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

structure Words where
  src : List Bool
  digits : List Bool
  base : List Bool
  acc : List Bool
  saved : List Bool
  out : List Bool

def empty : Words := ⟨[],[],[],[],[],[]⟩

def mount (p : Phase) (a f : Words) : State :=
  ⟨p,⟨a.src,f.src⟩,⟨a.digits,f.digits⟩,⟨a.base,f.base⟩,
    ⟨a.acc,f.acc⟩,⟨a.saved,f.saved⟩,⟨a.out,f.out⟩⟩

/-- Quantify over stale cells only at entry. Composition passes
the actual returned free sides to the next segment. -/
def Segment (p : Phase) (a : Words) (j w : ℕ) (q : Phase) (b : Words) :=
  ∀ f, ∃ g, Path (mount p a f) j w (mount q b g)

variable {p q r : Phase} {a b c : Words} {j w k t : ℕ}

theorem single (go : ∀ f, ∃ g, move (mount p a f) = some (w,mount q b g)) :
    Segment p a 1 w q b := by
  intro f
  obtain ⟨g,h⟩ := go f
  exact ⟨g,Path.cons h (Path.nil _)⟩

theorem Segment.join (x : Segment p a j w q b) (y : Segment q b k t r c) :
    Segment p a (j+k) (w+t) r c := by
  intro f
  obtain ⟨g,h⟩ := x f
  obtain ⟨u,v⟩ := y g
  exact ⟨u,h.join v⟩

theorem Segment.count (x : Segment p a j w q b) (steps : j = k) (fee : w = t) :
    Segment p a k t q b := by
  rw [← steps,← fee]
  exact x

theorem load_path (ys bs xs : List Bool) :
    Segment .load ⟨ys,bs,xs,[],[],[]⟩ (ys.length+1) (5*ys.length+1)
      .seed ⟨[],ys.reverse ++ bs,xs,[],[],[]⟩ := by
  induction ys generalizing bs with
  | nil => exact single fun f => ⟨f,rfl⟩
  | cons b ys ih =>
    have h : Segment .load ⟨b::ys,bs,xs,[],[],[]⟩ 1 5
        .load ⟨ys,b::bs,xs,[],[],[]⟩ :=
      single fun f => ⟨{f with src := b::f.src, digits := f.digits.tail},rfl⟩
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.join (ih (b::bs))).count (by omega) (by omega)

theorem clear_path (xs zs : List Bool) :
    Segment .clear ⟨[],[],xs,zs,[],[]⟩ (xs.length+1) (3*xs.length+1)
      .halt ⟨[],[],[],zs,[],[]⟩ := by
  induction xs with
  | nil => exact single fun f => ⟨f,rfl⟩
  | cons x xs ih =>
    have h : Segment .clear ⟨[],[],x::xs,zs,[],[]⟩ 1 3 .clear ⟨[],[],xs,zs,[],[]⟩ :=
      single fun f => ⟨{f with base := x::f.base},rfl⟩
    rw [List.length_cons]
    exact (h.join ih).count (by omega) (by omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.single
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Segment.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Segment.count
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.load_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.clear_path
