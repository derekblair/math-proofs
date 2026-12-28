import URMMillTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

/-- A column ends with a push and a carry for the next read.
Every internal node latches just one gate output. -/
inductive Logic where
  | save (bit carry : Bool)
  | gate (op : Mill.Op) (x y : Bool) (k : Bool → Logic)

def full (x y c : Bool) : Logic :=
  .gate .xor x y fun p =>
  .gate .xor p c fun z =>
  .gate .both x y fun a =>
  .gate .both p c fun b =>
  .gate .either a b fun t => .save z t

def column (x y c : Bool) : Mode → Logic
  | .raiseBit => .gate .either y x fun z => .save z c
  | .lowerBit => .gate .xor x true fun p => .gate .both y p fun z => .save z c
  | .switch a =>
    .gate .xor x y fun p =>
    .gate .both a p fun q =>
    .gate .xor y q fun z => .save z c
  | .subtract => .gate .xor y true fun v => full x v c
  | .credit a => .gate .both a x fun u => full u y c
  | .plus => full x y c
  | .joint a b =>
    .gate .both a x fun u => .gate .both b y fun v => full u v c

def eval (t : Logic) : Bool × Bool :=
  match t with
  | .save b c => (b,c)
  | .gate g a b k => eval (k (Mill.bitOp g a b))
termination_by structural t

def length (t : Logic) : ℕ :=
  match t with
  | .save .. => 0
  | .gate g a b k => length (k (Mill.bitOp g a b))+1
termination_by structural t

theorem column_eq (o : Mode) (x y c : Bool) :
    eval (column x y c o) = signal o x y c := by
  cases o with
  | lowerBit => cases x <;> rfl
  | raiseBit | switch | subtract | credit | plus | joint => rfl

theorem column_length (o : Mode) (x y c : Bool) :
    length (column x y c o) = gates o := by
  cases o <;> rfl

def root (o : Mode) (x c : Bool) (v : Option Bool) := column x (v.getD false) c o

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.column_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.column_length
