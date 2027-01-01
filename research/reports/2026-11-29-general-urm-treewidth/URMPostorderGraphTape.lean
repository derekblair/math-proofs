import URMPostorderGraphCount

/-!
A bounded script representation. Only weights that actually come
from the graph packet need to round-trip. Slot numbers are terminated
unary fields. The decoder is a semantic view, not a transition.
-/
namespace URMBitRun.Graph.Tape
open Trial Script
variable {p w t : Nat}

def slot (i : Fin (t+1)) : Word := Packet.unary i.val

def split : Word → Nat × Word
  | [] => (0,[])
  | false::xs => (0,xs)
  | true::xs => let z := split xs; (z.1+1,z.2)

def takeSlot (t : Nat) (xs : Word) : Fin (t+1) × Word :=
  let z := split xs
  (if h : z.1 < t+1 then ⟨z.1,h⟩ else 0,z.2)

theorem get (i : Fin (t+1)) (xs : Word) :
    takeSlot t (slot i ++ xs) = (i,xs) := by
  have take (n : Nat) : split (Packet.unary n ++ xs) = (n,xs) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change split (true::(Packet.unary n ++ xs)) = _
      rw [split,ih]
  simp only [takeSlot,slot,take,dite_eq_left i.isLt]

def write (w : Nat) : Cmd t → Word
  | .leaf => [false,false]
  | .join => [false,true]
  | .one (.add i) => true::false::false::slot i
  | .one (.drop i) => true::false::true::slot i
  | .one (.edge i j r a v) =>
    true::true::r::a::(slot i ++ (slot j ++ word (BitVec.ofInt (w+1) v)))

def read (w t : Nat) : Word → Cmd t
  | [false,true] => .join
  | true::false::false::xs => .one (.add (takeSlot t xs).1)
  | true::false::true::xs => .one (.drop (takeSlot t xs).1)
  | true::true::r::a::xs =>
    let (i,ys) := takeSlot t xs
    let (j,zs) := takeSlot t ys
    .one (.edge i j r a (top (w+1) zs.reverse).toInt)
  | _ => .leaf

theorem read_edge (i j : Fin (t+1)) (e : Row p w) :
    read w t (write w (edge i j e)) = edge i j e := by
  have score : top (w+1) (word e.2.2.2).reverse = e.2.2.2 := by
    simpa using top_word e.2.2.2 []
  simp only [edge,write,BitVec.ofInt_toInt,read,get,score]

private theorem read_emit (d : Code p w t) (xs : List (Cmd t)) :
    ((emit d xs).map (write w)).map (read w t) =
      emit d ((xs.map (write w)).map (read w t)) := by
  have here (i : Fin (t+1)) : (takeSlot t (slot i)).1 = i := by
    simpa using congrArg Prod.fst (get i [])
  induction d generalizing xs with
  | leaf => rfl
  | add _ i d ih => rw [emit,ih,emit]; simp only [List.map_cons,write,read,here]
  | drop _ i d ih => rw [emit,ih,emit]; simp only [List.map_cons,write,read,here]
  | edge e i j d ih => rw [emit,ih,emit,List.map_cons,List.map_cons,read_edge]
  | join l r il ir => rw [emit,il,ir]; rfl

def unpack : Lookup.Tape → Word → List Word
  | [], _ => []
  | none::zs, x => x::unpack zs []
  | some b::zs, x => unpack zs (b::x)

theorem unframe (xs : List Word) : unpack (Lookup.encode xs) [] = xs := by
  have turn (x y : Word) (zs : Lookup.Tape) :
      unpack (x.map some ++ zs) y = unpack zs (x.reverse ++ y) := by
    induction x generalizing y with
    | nil => rfl
    | cons b x ih =>
      rw [List.map_cons,List.cons_append,unpack,ih,List.reverse_cons,List.append_assoc]
      rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change unpack (Lookup.frame x ++ Lookup.encode xs) [] = _
    rw [Lookup.frame,List.append_assoc,turn,List.reverse_reverse,List.append_nil,
      List.singleton_append,unpack,ih]

def file (d : Code p w t) := Lookup.encode ((emit d []).map (write w))
def view (w t : Nat) (s : Lookup.Tape) := (unpack s []).map (read w t)

theorem recover (d : Code p w t) : view w t (file d) = emit d [] := by
  rw [view,file,unframe,read_emit]; rfl

theorem bound (d : Code p w t) :
    (file d).length ≤ d.nodes * (2*(t+1)+w+6) := by
  have one (c : Cmd t) : (Lookup.frame (write w c)).length ≤ 2*(t+1)+w+6 := by
    cases c with
    | one u => cases u <;> simp [Lookup.frame,write,slot,Packet.unary,length_word] <;> omega
    | _ => simp [Lookup.frame,write] <;> omega
  have all (cs : List (Cmd t)) :
      (Lookup.encode (cs.map (write w))).length ≤ cs.length * (2*(t+1)+w+6) := by
    induction cs with
    | nil => simp [Lookup.encode]
    | cons c cs ih =>
      unfold Lookup.encode at *
      rw [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have := one c
      omega
  simpa only [file,length_emit,List.length_nil,Nat.add_zero] using all (emit d [])

end URMBitRun.Graph.Tape

#print axioms URMBitRun.Graph.Tape.get
#print axioms URMBitRun.Graph.Tape.read_edge
#print axioms URMBitRun.Graph.Tape.unframe
#print axioms URMBitRun.Graph.Tape.recover
#print axioms URMBitRun.Graph.Tape.bound
