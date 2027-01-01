import URMPostorderPacketTime

/-!
Five bit stacks for the graph packet. Records arrive in file order.
Within each column the newest record is on top, high bit first.
The typed view below is an interpretation of those tapes. The physical
reader does not manipulate a list of records or a numerical endpoint.
-/
namespace URMBitRun.Graph

open Packet
abbrev Row (p w : Nat) := (BitVec p × BitVec p) × Bool × Bool × BitVec (w+1)

variable {p w n : Nat}

def names (e : Row p w) := (e.1.1.toNat,e.1.2.toNat)

def word (x : BitVec n) := List.ofFn (fun i : Fin n => x.getLsbD i.val)

theorem length_word (x : BitVec n) : (word x).length = n := List.length_ofFn

def record (e : Row p w) : Bits :=
  word e.1.1 ++ (word e.1.2 ++ (e.2.1 :: e.2.2.1 :: word e.2.2.2))

def payload (es : List (Row p w)) := es.flatMap record

def packet (es : List (Row p w)) := file p w es.length (payload es)

theorem length_payload (es : List (Row p w)) :
    (payload es).length = es.length * stride p w := by
  induction es with
  | nil => simp [payload]
  | cons e es ih =>
    change (record e ++ payload es).length = _
    simp only [record,List.length_append,List.length_cons,length_word,ih,Nat.succ_mul,stride]
    omega

structure Columns where
  x : Bits := []
  y : Bits := []
  required : Bits := []
  allowed : Bits := []
  score : Bits := []
  deriving DecidableEq, Repr

def Columns.bits (c : Columns) :=
  c.x.length + c.y.length + c.required.length + c.allowed.length + c.score.length

def push (e : Row p w) (c : Columns) : Columns :=
  ⟨(word e.1.1).reverse ++ c.x, (word e.1.2).reverse ++ c.y,
    e.2.1 :: c.required, e.2.2.1 :: c.allowed, (word e.2.2.2).reverse ++ c.score⟩

def columns (es : List (Row p w)) : Columns := es.reverse.foldr push {}

theorem push_bits (e : Row p w) (c : Columns) :
    (push e c).bits = stride p w + c.bits := by
  simp only [push,Columns.bits,List.length_append,List.length_reverse,List.length_cons,
    length_word,stride]
  omega

theorem column_length (es : List (Row p w)) :
    (columns es).bits = (payload es).length := by
  rw [length_payload,columns,← List.length_reverse]
  generalize es.reverse = rs
  induction rs with
  | nil => simp [Columns.bits]
  | cons e rs ih => rw [List.foldr_cons,push_bits,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Outside a correctly sized column a short field defaults to zero.
No malformed-input test is required of the representation theorem. -/
def top (n : Nat) (xs : Bits) : BitVec n :=
  let bs := (xs.take n).reverse
  if h : bs.length = n then (BitVec.ofBoolListLE bs).cast h else 0

theorem top_word (x : BitVec n) (xs : Bits) : top n ((word x).reverse ++ xs) = x := by
  have len : (word x).reverse.length = n := by rw [List.length_reverse,length_word]
  simp only [top,List.take_left' len,List.reverse_reverse,dite_eq_left (length_word x)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [word,List.getD_eq_getElem?_getD,hi]

def pop (p w : Nat) (c : Columns) : Row p w × Columns :=
  (((top p c.x,top p c.y),c.required.headD false,c.allowed.headD false,top (w+1) c.score),
   ⟨c.x.drop p,c.y.drop p,c.required.tail,c.allowed.tail,c.score.drop (w+1)⟩)

theorem pop_push (e : Row p w) (c : Columns) : pop p w (push e c) = (e,c) := by
  have len {k} (x : BitVec k) : (word x).reverse.length = k := by
    rw [List.length_reverse,length_word]
  simp only [pop,push,top_word,List.drop_left' (len _),List.tail_cons,List.headD_cons]

def view (p w : Nat) : Nat → Columns → List (Row p w)
  | 0, _ => []
  | m+1, c =>
    let r := pop p w c
    r.1 :: view p w m r.2

def rows (p w m : Nat) (c : Columns) := (view p w m c).reverse

theorem recover (es : List (Row p w)) : rows p w es.length (columns es) = es := by
  have inv (rs : List (Row p w)) : view p w rs.length (rs.foldr push {}) = rs := by
    induction rs with
    | nil => rfl
    | cons e rs ih => rw [List.length_cons,List.foldr_cons,view,pop_push]; exact congrArg _ ih
  rw [rows,columns,← List.length_reverse,inv,List.reverse_reverse]

end URMBitRun.Graph

#print axioms URMBitRun.Graph.length_payload
#print axioms URMBitRun.Graph.column_length
#print axioms URMBitRun.Graph.top_word
#print axioms URMBitRun.Graph.pop_push
#print axioms URMBitRun.Graph.recover
