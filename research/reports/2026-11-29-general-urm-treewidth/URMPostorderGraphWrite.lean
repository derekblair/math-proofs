import URMPostorderGraphSerial

/-!
Write the numbered preorder from five prepared stacks. The last node
comes first. At an edge the second slot is on top, both slot fields
use terminated unary, and the signed column is high bit first.
The input has one tag per node and no command frames or file header.
Neither a tree nor an address is inspected by a transition.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Write
open Trial Script URMSeparator.Slots
variable {p w t : Nat}

inductive Tag where
  | pair (join : Bool)
  | edit (drop : Bool)
  | arc
  deriving DecidableEq, Repr

structure Fields where
  tags : List Tag := []
  slots : Word := []
  required : Word := []
  allowed : Word := []
  scores : Word := []
  deriving DecidableEq, Repr

inductive Field where
  | edit (drop : Bool) | second | first
  deriving DecidableEq, Repr

inductive Mode where
  | read | tag (a b : Bool) | lead (a : Bool) | which (drop : Bool)
  | score | back | mark (k : Field) | slot (k : Field)
  | allowed | required | header
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  data : Fields
  clock : Nat
  spent : Nat
  width : Nat
  out : Serial.Tape
  deriving DecidableEq, Repr

def next : Field → Mode
  | .edit d => .which d
  | .second => .mark .first
  | .first => .allowed

def step (s : State) : Option State :=
  let f := s.data
  match s.pc with
  | .read => match f.tags with
    | [] => some {s with pc := .header, out := some false::s.out}
    | .pair b::u => some {s with pc := .tag false b, data := {f with tags := u}, out := none::s.out}
    | .edit b::u => some {s with pc := .mark (.edit b), data := {f with tags := u}, out := none::s.out}
    | .arc::u => some {s with pc := .score, data := {f with tags := u}, out := none::s.out}
  | .tag a b => some {s with pc := .lead a, out := some b::s.out}
  | .lead a => some {s with pc := .read, out := some a::s.out}
  | .which d => some {s with pc := .tag true false, out := some d::s.out}
  | .score => match f.scores,s.clock with
    | [],_ => none
    | x::xs,n+1 => some {s with data := {f with scores := xs}, out := some x::s.out,
                                clock := n, spent := s.spent+1}
    | x::xs,0 => some {s with pc := .back, data := {f with scores := xs}, out := some x::s.out}
  | .back => match s.spent with
    | n+1 => some {s with clock := s.clock+1, spent := n}
    | 0 => some {s with pc := .mark .second}
  | .mark k => some {s with pc := .slot k, out := some false::s.out}
  | .slot k => match f.slots with
    | [] => none
    | true::xs => some {s with data := {f with slots := xs}, out := some true::s.out}
    | false::xs => some {s with pc := next k, data := {f with slots := xs}}
  | .allowed => match f.allowed with
    | [] => none
    | x::xs => some {s with pc := .required, data := {f with allowed := xs}, out := some x::s.out}
  | .required => match f.required with
    | [] => none
    | x::xs => some {s with pc := .tag true true, data := {f with required := xs}, out := some x::s.out}
  | .header => match s.width,s.clock with
    | n+1,_ => some {s with width := n, out := some true::s.out}
    | 0,n+1 => some {s with clock := n}
    | 0,0 => none

def Fields.size (f : Fields) :=
  f.tags.length+f.slots.length+f.required.length+f.allowed.length+f.scores.length

/-- Three-bit units cover a tag, a tape symbol or a mark.
Two further units reserve the finite control. -/
def cells (s : State) :=
  s.data.size+s.clock+s.spent+s.width+s.out.length+2

theorem growth (s z : State) (e : step s = some z) : cells z ≤ cells s + 1 := by
  simp only [step] at e
  split at e <;> repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    simp only [cells,Fields.size,*,List.length_cons,List.length_nil]
    omega

/-- Specification of the five stacks for a single command. -/
def push (w : Nat) (c : Cmd t) (f : Fields) : Fields :=
  match c with
  | .leaf => {f with tags := .pair false::f.tags}
  | .join => {f with tags := .pair true::f.tags}
  | .one (.add i) => {f with tags := .edit false::f.tags, slots := Tape.slot i ++ f.slots}
  | .one (.drop i) => {f with tags := .edit true::f.tags, slots := Tape.slot i ++ f.slots}
  | .one (.edge i j r a v) =>
    ⟨.arc::f.tags,Tape.slot j ++ (Tape.slot i ++ f.slots),r::f.required,a::f.allowed,
      (word (BitVec.ofInt (w+1) v)).reverse ++ f.scores⟩

def feed : Code p w t → Fields → Fields
  | .leaf,f => push w (.leaf : Cmd t) f
  | .join l r,f => feed r (feed l (push w (.join : Cmd t) f))
  | .add _ i d,f => feed d (push w (.one (.add i)) f)
  | .drop _ i d,f => feed d (push w (.one (.drop i)) f)
  | .edge e i j d,f => feed d (push w (edge i j e) f)

def price (w : Nat) : Cmd t → Nat
  | .leaf | .join => 3
  | .one (.add i) | .one (.drop i) => i.val+6
  | .one (.edge i j _ _ _) => 2*w+j.val+i.val+11

def cost : Code p w t → Nat
  | .leaf => 3
  | .join l r => cost r + cost l + 3
  | .add _ i d => cost d + price w (.one (.add i))
  | .drop _ i d => cost d + price w (.one (.drop i))
  | .edge e i j d => cost d + price w (edge i j e)

private theorem slot (k : Field) (i : Fin (t+1)) (f : Fields) (w b : Nat) (o : Serial.Tape) :
    Run step ⟨.mark k,{f with slots := Tape.slot i ++ f.slots},w,0,b,o⟩ (i.val+2)
      ⟨next k,f,w,0,b,(Tape.slot i).map some ++ o⟩ := by
  have run (n : Nat) (u : Serial.Tape) :
      Run step ⟨.slot k,{f with slots := Packet.unary n ++ f.slots},w,0,b,u⟩ (n+1)
        ⟨next k,f,w,0,b,(List.replicate n true).map some ++ u⟩ := by
    induction n generalizing u with
    | zero => exact .one rfl
    | succ n ih =>
      rw [Serial.unary_succ,List.replicate_succ',List.map_append,List.append_assoc]
      exact .next rfl (ih _)
  have shape : (Tape.slot i).map some ++ o =
      (List.replicate i.val true).map some ++ some false::o := by
    rw [Tape.slot,Packet.unary,List.map_append,List.append_assoc]; rfl
  rw [shape]
  exact .next rfl (run _ _)

private theorem score (f : Fields) (x : Word) (n m b : Nat) (o : Serial.Tape)
    (hx : x.length = n+1) :
    Run step ⟨.score,{f with scores := x ++ f.scores},n,m,b,o⟩ (n+1)
      ⟨.back,f,0,m+n,b,x.reverse.map some ++ o⟩ := by
  induction n generalizing x m o with
  | zero =>
    cases x with
    | nil => contradiction
    | cons a xs =>
      have h : xs = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hx)
      subst xs
      exact .one rfl
  | succ n ih =>
    cases x with
    | nil => contradiction
    | cons a xs =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,
        show m+(n+1) = m+1+n by omega]
      exact .next rfl (ih xs _ _ (Nat.succ.inj hx))

private theorem back (f : Fields) (n m b : Nat) (o : Serial.Tape) :
    Run step ⟨.back,f,n,m,b,o⟩ (m+1) ⟨.mark .second,f,n+m,0,b,o⟩ := by
  induction m generalizing n with
  | zero => exact .one rfl
  | succ m ih =>
    rw [show n+(m+1) = n+1+m by omega]
    exact .next rfl (ih _)

private theorem edit (i : Fin (t+1)) (d : Bool) (f : Fields) (w b : Nat) (o : Serial.Tape) :
    Run step ⟨.read,{f with tags := .edit d::f.tags, slots := Tape.slot i ++ f.slots},w,0,b,o⟩
      (i.val+6) ⟨.read,f,w,0,b,some true::some false::some d::((Tape.slot i).map some ++ none::o)⟩ := by
  have u := slot (.edit d) i f w b (none::o)
  have v : Run step ⟨.which d,f,w,0,b,(Tape.slot i).map some ++ none::o⟩ 3
      ⟨.read,f,w,0,b,some true::some false::some d::((Tape.slot i).map some ++ none::o)⟩ :=
    .next rfl (.next rfl (.one rfl))
  exact .next rfl (u.append v)

private theorem arc (i j : Fin (t+1)) (r a : Bool) (v : Int) (f : Fields)
    (w b : Nat) (o : Serial.Tape) :
    let c := Cmd.one (.edge i j r a v)
    Run step ⟨.read,push w c f,w,0,b,o⟩ (price w c)
      ⟨.read,f,w,0,b,Serial.node w t c ++ o⟩ := by
  intro c
  let x := word (BitVec.ofInt (w+1) v)
  let g := {f with required := r::f.required, allowed := a::f.allowed}
  let h := {g with slots := Tape.slot i ++ g.slots}
  let u := {h with slots := Tape.slot j ++ h.slots}
  let y := x.map some ++ none::o
  let z := (Tape.slot j).map some ++ y
  let s := (Tape.slot i).map some ++ z
  have first := score u x.reverse w 0 b (none::o)
    (by rw [List.length_reverse]; exact length_word _)
  rw [Nat.zero_add,List.reverse_reverse] at first
  have restore := back u 0 w b y
  rw [Nat.zero_add] at restore
  have second := slot .second j h w b y
  have last := slot .first i g w b z
  have flags : Run step ⟨.allowed,g,w,0,b,s⟩ 4
      ⟨.read,f,w,0,b,some true::some true::some r::some a::s⟩ :=
    .next rfl (.next rfl (.next rfl (.one rfl)))
  have out : Serial.node w t c ++ o = some true::some true::some r::some a::s := by
    simp only [c,Serial.node,Tape.write,List.map_cons,List.map_append,
      List.cons_append,List.append_assoc,List.singleton_append]
    rfl
  rw [out]
  have rest := (((first.append restore).append second).append last).append flags
  unfold c
  rw [price,show 2*w+j.val+i.val+11 = (w+1+(w+1)+(j.val+2)+(i.val+2)+4)+1 by omega]
  exact .next rfl rest

theorem node (w b : Nat) (c : Cmd t) (f : Fields) (o : Serial.Tape) :
    Run step ⟨.read,push w c f,w,0,b,o⟩ (price w c)
      ⟨.read,f,w,0,b,Serial.node w t c ++ o⟩ := by
  cases c with
  | leaf | join => exact .next rfl (.next rfl (.one rfl))
  | one op =>
    cases op with
    | add i =>
      simp only [Serial.node,Tape.write,List.map_cons,List.cons_append,List.append_assoc,
        List.singleton_append]
      exact edit i false f w b o
    | drop i =>
      simp only [Serial.node,Tape.write,List.map_cons,List.cons_append,List.append_assoc,
        List.singleton_append]
      exact edit i true f w b o
    | edge i j r a v => exact arc i j r a v f w b o

theorem tree (d : Code p w t) (f : Fields) (b : Nat) (o : Serial.Tape) :
    Run step ⟨.read,feed d f,w,0,b,o⟩ (cost d)
      ⟨.read,f,w,0,b,Serial.body d ++ o⟩ := by
  induction d generalizing f o with
  | leaf => exact node w b (.leaf : Cmd t) f o
  | add _ i d ih =>
    rw [feed,cost,Serial.body,List.append_assoc]
    exact (ih _ _).append (node w b (.one (.add i)) f _)
  | drop _ i d ih =>
    rw [feed,cost,Serial.body,List.append_assoc]
    exact (ih _ _).append (node w b (.one (.drop i)) f _)
  | edge e i j d ih =>
    rw [feed,cost,Serial.body,List.append_assoc]
    exact (ih _ _).append (node w b (edge i j e) f _)
  | join l r il ir =>
    rw [feed,cost,Serial.body,List.append_assoc,List.append_assoc]
    exact ((ir _ _).append (il _ _)).append (node w b (.join : Cmd t) f _)

private theorem header (b w : Nat) (o : Serial.Tape) :
    Run step ⟨.read,{},w,0,b,o⟩ (b+w+1)
      ⟨.header,{},0,0,0,(Packet.unary b).map some ++ o⟩ := by
  have pushMarks (n : Nat) (u : Serial.Tape) :
      Run step ⟨.header,{},w,0,n,u⟩ n
        ⟨.header,{},w,0,0,(List.replicate n true).map some ++ u⟩ := by
    induction n generalizing u with
    | zero => exact .nil _
    | succ n ih =>
      rw [List.replicate_succ',List.map_append,List.append_assoc]
      exact .next rfl (ih _)
  have clear (n : Nat) (u : Serial.Tape) :
      Run step ⟨.header,{},n,0,0,u⟩ n ⟨.header,{},0,0,0,u⟩ := by
    induction n with
    | zero => exact .nil _
    | succ n ih => exact .next rfl ih
  rw [Packet.unary,List.map_append,List.append_assoc]
  exact .next rfl ((pushMarks b (some false::o)).append (clear w _))

def start (d : Code p w t) : State := ⟨.read,feed d {},w,0,t+1,[]⟩
def finish (d : Code p w t) : State := ⟨.header,{},0,0,0,Serial.preorder d⟩
def time (d : Code p w t) := cost d + (t+1+w+1)

theorem produce (d : Code p w t) : Run step (start d) (time d) (finish d) := by
  have u := tree d {} (t+1) []
  rw [List.append_nil] at u
  exact u.append (header (t+1) w (Serial.body d))

theorem stop (d : Code p w t) : step (finish d) = none := rfl

def rate (w t : Nat) := 2*w+2*t+11

private theorem push_bound (w : Nat) (c : Cmd t) (f : Fields) :
    (push w c f).size ≤ f.size + price w c ∧ price w c ≤ rate w t := by
  cases c with
  | one op =>
    cases op <;> simp [push,Fields.size,price,Tape.slot,Packet.unary,length_word,rate] <;> omega
  | _ => simp [push,Fields.size,price,rate] <;> omega

theorem bound (d : Code p w t) (f : Fields) :
    (feed d f).size ≤ f.size + cost d ∧ cost d ≤ d.nodes * rate w t := by
  induction d generalizing f with
  | leaf =>
    rw [feed,cost,Tree.nodes,Nat.one_mul]
    exact push_bound w (.leaf : Cmd t) f
  | add _ i d ih =>
    let c : Cmd t := .one (.add i)
    have := push_bound w c f
    have u := ih (push w c f)
    rw [feed,cost,Tree.nodes,Nat.succ_mul]
    omega
  | drop _ i d ih =>
    let c : Cmd t := .one (.drop i)
    have := push_bound w c f
    have u := ih (push w c f)
    rw [feed,cost,Tree.nodes,Nat.succ_mul]
    omega
  | edge e i j d ih =>
    have := push_bound w (edge i j e) f
    have u := ih (push w (edge i j e) f)
    rw [feed,cost,Tree.nodes,Nat.succ_mul]
    omega
  | join l r il ir =>
    let g := push w (.join : Cmd t) f
    have small : g.size ≤ f.size + 3 ∧ 3 ≤ rate w t := push_bound w (.join : Cmd t) f
    have u := il g
    have v := ir (feed l g)
    rw [feed,cost,Tree.nodes,Nat.succ_mul,Nat.add_mul]
    omega

def budget (w t D : Nat) := D*rate w t + (t+1+w+1)

theorem pass (d : Code p w t) :
    let B := budget w t d.nodes
    time d ≤ B ∧ Span step cells (2*B+1) (start d) (time d) (finish d) := by
  intro B
  obtain ⟨len,le⟩ := bound d {}
  have small : (feed d {}).size ≤ 0 + cost d := len
  have cap : time d ≤ B := Nat.add_le_add_right le _
  refine ⟨cap,(produce d).span growth ?_⟩
  simp only [cells,start,List.length_nil,time,B,budget] at *
  omega

end URMBitRun.Graph.Write

#print axioms URMBitRun.Graph.Write.step
#print axioms URMBitRun.Graph.Write.growth
#print axioms URMBitRun.Graph.Write.node
#print axioms URMBitRun.Graph.Write.tree
#print axioms URMBitRun.Graph.Write.produce
#print axioms URMBitRun.Graph.Write.stop
#print axioms URMBitRun.Graph.Write.bound
#print axioms URMBitRun.Graph.Write.pass
