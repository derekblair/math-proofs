import URMMillControl

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

inductive Port where
  | src | digits | base | acc | saved | out

def readHead (s : State) : Port → Head
  | .src => s.src
  | .digits => s.digits
  | .base => s.base
  | .acc => s.acc
  | .saved => s.saved
  | .out => s.out

def writeHead (s : State) (v : Head) : Port → State
  | .src => {s with src := v}
  | .digits => {s with digits := v}
  | .base => {s with base := v}
  | .acc => {s with acc := v}
  | .saved => {s with saved := v}
  | .out => {s with out := v}

inductive Op where
  | xor | both | either

def bitOp (g : Op) (a b : Bool) : Bool :=
  match g with
  | .xor => Bool.xor a b
  | .both => a && b
  | .either => a || b

/-- Each continuation branches on at most one observation.
No command has an address, a length or an arbitrary word operand. -/
inductive Code where
  | exit (p : Phase)
  | pop (i : Port) (k : Option Bool → Code)
  | push (i : Port) (b : Bool) (next : Code)
  | gate (op : Op) (a b : Bool) (k : Bool → Code)

def adder (a b c : Bool) (k : Bool → Bool → Code) : Code :=
  .gate .xor a b fun p =>
  .gate .xor p c fun s =>
  .gate .both a b fun u =>
  .gate .both p c fun v =>
  .gate .either u v fun t => k s t

def logic (b h l x z : Bool) : Code :=
  adder z z h fun a h' =>
    .gate .both b x fun w =>
      adder a w l fun t l' =>
        .push .saved x (.push .out t (.exit (.row b h' l')))

/-- A fixed dispatch table. In particular the same eleven gates
handle every column, independently of both input lengths. -/
def code : Phase → Code
  | .load => .pop .src fun
    | none => .exit .seed
    | some b => .push .digits b (.exit .load)
  | .seed => .pop .base fun
    | none => .exit .back
    | some x => .push .saved x (.push .out false (.exit .seed))
  | .back => .pop .saved fun
    | none => .exit .pick
    | some x => .pop .out fun z =>
        .push .base x (.push .acc (z.getD false) (.exit .back))
  | .pick => .pop .digits fun
    | none => .exit .clear
    | some b => .exit (.row b false false)
  | .row b h l => .pop .base fun
    | none => .exit .back
    | some x => .pop .acc fun z => logic b h l x (z.getD false)
  | .clear => .pop .base fun
    | none => .exit .halt
    | some _ => .exit .clear
  | .halt => .exit .halt

def bill (p : ℕ) (z : State × ℕ) : State × ℕ := (z.1,p+z.2)

def execute (c : Code) (s : State) : State × ℕ :=
  match c with
  | .exit p => ({s with phase := p},0)
  | .pop i k =>
    match getBit (readHead s i) with
    | none => bill 1 (execute (k none) s)
    | some (b,v) => bill 3 (execute (k (some b)) (writeHead s v i))
  | .push i b c => bill 2 (execute c (writeHead s (putBit b (readHead s i)) i))
  | .gate g a b k => bill 1 (execute (k (bitOp g a b)) s)
termination_by structural c

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
