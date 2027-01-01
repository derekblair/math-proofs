import URMPostorderGraphOccupy
import URMPostorderGraphWrite

/-!
Emit add or drop descriptors from the output of the least-free
scan. The selection bits arrive in junction order. Rebuild the
reversed slot file while emitting so a junction can be used again.
The outside and child incidence tests supplying the bits are separate.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Edits
open URMSeparator.Slots Script
open Trial (Word)
open Write (Fields)
variable {p w t : Nat}

inductive Phase where
  | turn | ask | slot (keep : Bool) | done
  deriving DecidableEq, Repr

structure State where
  pc : Phase
  drop : Bool
  file : Word
  back : Word
  flags : Word
  data : Fields
  deriving DecidableEq, Repr

def seed (d keep : Bool) (f : Fields) :=
  if keep then {f with tags := .edit d::f.tags, slots := false::f.slots} else f

def step (s : State) : Option State :=
  match s.pc with
  | .turn => match s.file with
    | x::xs => some {s with file := xs, back := x::s.back}
    | [] => some {s with pc := .ask}
  | .ask => match s.flags with
    | x::xs => some {s with pc := .slot x, flags := xs, data := seed s.drop x s.data}
    | [] => some {s with pc := .done}
  | .slot k => match s.back with
    | true::xs =>
      let f := s.data
      some {s with file := true::s.file, back := xs,
                   data := if k then {f with slots := true::f.slots} else f}
    | false::xs => some {s with pc := .ask, file := false::s.file, back := xs}
    | [] => none
  | .done => none

def cells (s : State) :=
  s.file.length+s.back.length+s.flags.length+s.data.size+2

theorem growth (s z : State) (e : step s = some z) : cells z ≤ cells s + 1 := by
  simp only [step,seed] at e
  split at e <;> repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    simp only [cells,Fields.size, *,List.length_cons,List.length_nil]
    omega

def put (d : Bool) (i : Fin (t+1)) (f : Fields) :=
  {f with tags := .edit d::f.tags, slots := Tape.slot i ++ f.slots}

def write (d : Bool) (r : Map t) : List Nat → Fields → Fields
  | [],f => f
  | x::xs,f => write d r xs (put d (r x) f)

private theorem turn (d : Bool) (x y u : Word) (f : Fields) :
    Run step ⟨.turn,d,x,y,u,f⟩ (x.length+1) ⟨.ask,d,[],x.reverse++y,u,f⟩ := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons a x ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact .next rfl (ih _)

private theorem slot (d k : Bool) (n : Nat) (x y u : Word) (f : Fields) :
    Run step ⟨.slot k,d,x,Packet.unary n ++ y,u,f⟩ (n+1)
      ⟨.ask,d,(Packet.unary n).reverse ++ x,y,u,
        if k then {f with slots := List.replicate n true ++ f.slots} else f⟩ := by
  induction n generalizing x f with
  | zero =>
    cases k <;> exact .one rfl
  | succ n ih =>
    rw [Serial.unary_succ,List.reverse_cons,List.append_assoc,List.replicate_succ',
      List.append_assoc]
    cases k <;> exact .next rfl (ih _ _)

private theorem one (d k : Bool) (i : Fin (t+1)) (x y u : Word) (f : Fields) :
    Run step ⟨.ask,d,x,Tape.slot i ++ y,k::u,f⟩ (i.val+2)
      ⟨.ask,d,(Tape.slot i).reverse ++ x,y,u,if k then put d i f else f⟩ := by
  have h := slot d k i.val x y u (seed d k f)
  cases k
  · exact .next rfl h
  · have eq : Tape.slot i ++ f.slots = List.replicate i.val true ++ false::f.slots := by
      rw [Tape.slot,Packet.unary,List.append_assoc]; rfl
    simp only [put,eq]
    exact .next rfl h

private theorem scan (d : Bool) (r : Map t) (j : List Nat) (keep : Nat → Bool)
    (x : Word) (f : Fields) :
    Run step ⟨.ask,d,x,Allot.words r j,j.map keep,f⟩
      ((Allot.words r j).length+j.length+1)
      ⟨.done,d,(Allot.words r j).reverse ++ x,[],[],write d r (j.filter keep) f⟩ := by
  induction j generalizing x f with
  | nil => exact .one rfl
  | cons a j ih =>
    have eq : Allot.words r (a::j) = Tape.slot (r a) ++ Allot.words r j := rfl
    have len : (Tape.slot (r a)).length = (r a).val+1 := by
      simp [Tape.slot,Packet.unary]
    have first := one d (keep a) (r a) x (Allot.words r j) (j.map keep) f
    rw [eq,List.map_cons,List.length_append,len,List.length_cons,List.reverse_append,
      List.append_assoc,List.filter_cons,
      show (r a).val+1+(Allot.words r j).length+(j.length+1)+1 =
        (r a).val+2+((Allot.words r j).length+j.length+1) by omega]
    cases hk : keep a <;> rw [hk] at first <;> exact first.append (ih _ _)

def start (d : Bool) (r : Map t) (j : List Nat) (keep : Nat → Bool) (f : Fields) : State :=
  ⟨.turn,d,(Allot.words r j).reverse,[],j.map keep,f⟩

def finish (d : Bool) (r : Map t) (j : List Nat) (keep : Nat → Bool) (f : Fields) : State :=
  ⟨.done,d,(Allot.words r j).reverse,[],[],write d r (j.filter keep) f⟩

def time (r : Map t) (j : List Nat) := 2*(Allot.words r j).length+j.length+2

theorem pass (d : Bool) (r : Map t) (j : List Nat) (keep : Nat → Bool) (f : Fields) :
    Run step (start d r j keep f) (time r j) (finish d r j keep f) := by
  have a := turn d (Allot.words r j).reverse [] (j.map keep) f
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at a
  have b := scan d r j keep [] f
  rw [List.append_nil] at b
  have eq : time r j = (Allot.words r j).length+1+((Allot.words r j).length+j.length+1) := by
    unfold time; omega
  rw [eq]
  exact a.append b

theorem budget (d : Bool) (r : Map t) (j : List Nat) (keep : Nat → Bool) (f : Fields) :
    time r j ≤ j.length*(2*t+3)+2 ∧
    Span step cells (f.size+j.length*(3*t+5)+4) (start d r j keep f) (time r j)
      (finish d r j keep f) := by
  have len : (Allot.words r j).length ≤ j.length*(t+1) := by
    induction j with
    | nil => simp [Allot.words]
    | cons a j ih =>
      unfold Allot.words at *
      rw [List.flatMap_cons,List.length_append,Tape.slot,Packet.unary,List.length_append,
        List.length_replicate,List.length_singleton,List.length_cons,Nat.succ_mul]
      have := (r a).isLt
      omega
  refine ⟨?_,(pass d r j keep f).span growth ?_⟩
  all_goals
    simp only [time,cells,start,List.length_reverse,List.length_map,List.length_nil,
      Nat.mul_add,Nat.mul_one,Nat.mul_left_comm j.length 2,Nat.mul_left_comm j.length 3] at *
    omega

theorem adds (d : Code p w t) (r : Map t) (xs : List Nat) (f : Fields) :
    Write.feed (URMSeparator.Slots.adds r xs d) f = Write.feed d (write false r xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [write]
    exact ih (put false (r x) f)

theorem drops (d : Code p w t) (r : Map t) (xs : List Nat) (f : Fields) :
    Write.feed (URMSeparator.Slots.drops r xs d) f = Write.feed d (write true r xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [write]
    exact ih (put true (r x) f)

/-- Run a filtered sweep directly after the assignment. Only the
selection bits and the descriptor stacks wait for the slot file. -/
inductive Stage where
  | allot (d : Bool) (flags : Word) (f : Fields) (s : Occupy.State)
  | sweep (s : State)
  deriving DecidableEq, Repr

def move : Stage → Option Stage
  | .allot d flags f s => match Occupy.step s with
    | some u => some (.allot d flags f u)
    | none => match s with
      | .run (.done file) => some (.sweep ⟨.turn,d,file,[],flags,f⟩)
      | _ => none
  | .sweep s => (step s).map .sweep

def area : Stage → Nat
  | .allot _ flags f s => Occupy.cells s+flags.length+f.size+1
  | .sweep s => cells s+1

theorem area_step (s z : Stage) (e : move s = some z) : area z ≤ area s + 1 := by
  cases s with
  | sweep s =>
    obtain ⟨u,a,rfl⟩ := Option.map_eq_some_iff.mp e
    have := growth _ _ a
    simp only [area]; omega
  | allot d flags f s =>
    simp only [move] at e
    split at e
    · rename_i u a
      cases e
      have := Occupy.growth _ _ a
      simp only [area]; omega
    · split at e
      · cases e
        simp only [area,cells,Occupy.cells,Allot.cells,List.length_nil]; omega
      · contradiction

private theorem assignRun (d : Bool) (flags : Word) (f : Fields) {n : Nat} {s z : Occupy.State}
    (a : Run Occupy.step s n z) :
    Run move (.allot d flags f s) n (.allot d flags f z) := by
  induction a with
  | nil => exact .nil _
  | next e _ ih => exact .next (by simp only [move,e]) ih

private theorem sweepRun {n : Nat} {s z : State} (a : Run step s n z) :
    Run move (.sweep s) n (.sweep z) := by
  induction a with
  | nil => exact .nil _
  | next e _ ih => exact .next (by simp only [move,e,Option.map_some]) ih

def limit (q t : Nat) := Occupy.time q t + (q*(2*t+3)+2+1)

theorem assignSweep (d : Bool) (r : Map t) (j out : List Nat) (keep : Nat → Bool)
    (f : Fields) (nd : j.Nodup) (room : j.length ≤ t+1) :
    let s := assign j out r
    let init := Stage.allot d (j.map keep) f (Occupy.start j out r)
    let dest := finish d s j keep f
    let B := limit j.length t
    ∃ n, n ≤ B ∧ Span move area (j.length*(t+2)+t+6+j.length+f.size+B)
      init n (.sweep dest) ∧ move (.sweep dest) = none := by
  intro s init dest B
  obtain ⟨n,b,u⟩ := Occupy.pass j out r nd room
  have a := assignRun d (j.map keep) f u
  have z := sweepRun (pass d s j keep f)
  have trace : Run move init (n+(time s j+1)) (.sweep dest) :=
    a.append (.next rfl z)
  have le : n+(time s j+1) ≤ B :=
    Nat.add_le_add b (Nat.succ_le_succ (budget d s j keep f).1)
  refine ⟨_,le,trace.span area_step ?_,rfl⟩
  have := Allot.size j out r
  simp only [init,area,Occupy.start,Occupy.cells,List.length_nil,List.length_map]
  omega

open URMSeparator

/-- List specification for the routing that remains to be implemented.
Only endpoints affect the two descriptor stacks. All mask and signed
bits can be taken directly from columns in the trimmed leaf order. -/
def pair (b : Bool) (f : Fields) : Fields := {f with tags := .pair b::f.tags}

def arc (i j : Fin (t+1)) (f : Fields) : Fields :=
  {f with tags := .arc::f.tags, slots := Tape.slot j ++ (Tape.slot i ++ f.slots)}

def route : List Nat → Map t → Shape (Row p w) → Fields → Fields
  | _,_,.nil,f => pair false f
  | out,r,.edge e,f =>
    let j := Shape.distinct [(names e).1,(names e).2]
    let s := assign j out r
    let g := write true s (j.filter fun x => decide (x ∉ out)) f
    pair false (write false s j (arc (s (names e).1) (s (names e).2) g))
  | out,r,.fork a b,f =>
    let j := Shape.junction out (a.verts names) (b.verts names)
    let s := assign j out r
    let g := pair true (write true s (j.filter fun x => decide (x ∉ out)) f)
    let h := route (out ++ b.verts names) s a
      (write false s (j.filter fun x => decide (x ∉ a.verts names)) g)
    route (out ++ a.verts names) s b
      (write false s (j.filter fun x => decide (x ∉ b.verts names)) h)

def attach (f : Fields) (c : Columns) : Fields :=
  {f with required := c.required, allowed := c.allowed, scores := c.score}

private theorem edit_attach (d : Bool) (s : Map t) (xs : List Nat) (f : Fields) (c : Columns) :
    write d s xs (attach f c) = attach (write d s xs f) c := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (put d (s x) f)

private theorem arc_attach (i j : Fin (t+1)) (e : Row p w) (f : Fields) (c : Columns) :
    Write.push w (Script.edge i j e) (attach f c) =
      attach (arc i j f) (URMBitRun.Graph.push e c) := by
  simp only [Script.edge,Write.push,BitVec.ofInt_toInt,attach,arc,URMBitRun.Graph.push]

theorem routed (q : Shape (Row p w)) (out : List Nat) (r : Map t) (f : Fields) (c : Columns) :
    Write.feed (build names out r q) (attach f c) =
      attach (route out r q f) (q.rows.reverse.foldr URMBitRun.Graph.push c) := by
  induction q generalizing out r f c with
  | nil => rfl
  | edge e =>
    rw [build,lower,drops,edit_attach,Write.feed,arc_attach,adds,edit_attach,route]
    rfl
  | fork a b il ir =>
    have join (f : Fields) :
        Write.push w (.join : Cmd t) (attach f c) = attach (pair true f) c := rfl
    rw [build,lower,drops,edit_attach,Write.feed,join,raise,raise,adds,adds,
      edit_attach,il,edit_attach,ir,Shape.rows,List.reverse_append,List.foldr_append,route]

def prepared (q : Shape (Row p w)) : Write.State :=
  let t := q.width names
  let f := route [] (fun _ => (0 : Fin (t+1))) q {}
  ⟨.read,attach f (columns q.rows),w,0,t+1,[]⟩

theorem numbered (q : Shape (Row p w)) :
    let d := number names q
    let B := Write.budget w (q.width names) d.nodes
    Write.time d ≤ B ∧ Span Write.step Write.cells (2*B+1) (prepared q) (Write.time d)
      (Write.finish d) := by
  have eq : prepared q = Write.start (number names q) := by
    have h := routed q [] (fun _ => (0 : Fin (q.width names+1))) {} {}
    exact congrArg (fun f => Write.State.mk .read f w 0 (q.width names+1) []) h.symm
  rw [eq]
  exact Write.pass _

end URMBitRun.Graph.Edits

#print axioms URMBitRun.Graph.Edits.step
#print axioms URMBitRun.Graph.Edits.growth
#print axioms URMBitRun.Graph.Edits.pass
#print axioms URMBitRun.Graph.Edits.budget
#print axioms URMBitRun.Graph.Edits.adds
#print axioms URMBitRun.Graph.Edits.drops
#print axioms URMBitRun.Graph.Edits.move
#print axioms URMBitRun.Graph.Edits.area_step
#print axioms URMBitRun.Graph.Edits.assignSweep
#print axioms URMBitRun.Graph.Edits.routed
#print axioms URMBitRun.Graph.Edits.numbered
