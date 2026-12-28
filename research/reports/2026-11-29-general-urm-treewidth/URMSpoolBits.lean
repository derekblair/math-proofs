import URMStreamWordTree
import URMTableSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open KeyBits

/-- Live stack, nearest bit first. A marked cell consists of a
continuation followed by its bit. A zero ends a segment. -/
def cells : List Bool → List Bool → List Bool
  | [], s => s
  | x::xs, s => true::x::cells xs s

theorem cells_append (xs ys s : List Bool) :
    cells (xs ++ ys) s = cells xs (cells ys s) := by
  induction xs <;> simp_all only [List.nil_append,List.cons_append,cells]

/-- The counter is only a meter. Charge one move per bit read or
written, and a test on each marker, including the final zero. -/
structure Transfer where
  out : List Bool
  rest : List Bool
  cost : ℕ

/-- Receive bits in delivery order. Each push writes the data bit
first, then the continuation. No traversal of the old stack. -/
def put : List Bool → List Bool → ℕ → List Bool × ℕ
  | [], s, n => (s,n)
  | x::xs, s, n => put xs (true::x::s) (n+4)

theorem put_eq (xs s : List Bool) (n : ℕ) :
    put xs s n = (cells xs.reverse s,n+4*xs.length) := by
  induction xs generalizing s n with
  | nil => simp [put,cells]
  | cons x xs ih =>
    simp only [put,ih,List.reverse_cons,cells_append,cells,List.length_cons]
    congr 1 <;> omega

/-- The destination format is fixed at each call site. Marked
output uses two writes, plain output one. Neither tests the payload. -/
def turn (marked : Bool) : List Bool → List Bool → ℕ → Transfer
  | false::s, t, n => ⟨t,s,n+3⟩
  | true::x::s, t, n =>
    if marked then turn marked s (true::x::t) (n+9)
    else turn marked s (x::t) (n+7)
  | _, t, n => ⟨t,[],n⟩

theorem turn_marked (xs s t : List Bool) (n : ℕ) :
    turn true (cells xs (false::s)) t n =
      ⟨cells xs.reverse t,s,n+9*xs.length+3⟩ := by
  induction xs generalizing t n with
  | nil => rfl
  | cons x xs ih =>
    simp only [cells,turn,if_true,if_pos (rfl : true = true),ih,List.reverse_cons,cells_append,List.length_cons]
    congr 1 <;> omega

theorem turn_plain (xs s t : List Bool) (n : ℕ) :
    turn false (cells xs (false::s)) t n =
      ⟨xs.reverse ++ t,s,n+7*xs.length+3⟩ := by
  induction xs generalizing t n with
  | nil => rfl
  | cons x xs ih =>
    simp only [cells,turn,Bool.false_eq_true,if_false,ih,List.reverse_cons,
      List.append_assoc,List.cons_append,List.nil_append,List.length_cons]
    congr 1 <;> omega

/-- Temporary reversal of just one incoming field. -/
def prependField (xs s : List Bool) (n : ℕ) :=
  let a := put xs [false] (n+2)
  turn true a.1 s a.2

theorem prependField_eq (xs s : List Bool) (n : ℕ) :
    prependField xs s n = ⟨cells xs s,[],n+13*xs.length+5⟩ := by
  simp only [prependField,put_eq,turn_marked,List.reverse_reverse,List.length_reverse]
  congr 1 <;> omega

/-- Keep each arriving key bit just long enough to push it to
both the pile and the field temporary. No second source pass. -/
def duplicate : List Bool → List Bool → List Bool → ℕ → List Bool × List Bool × ℕ
  | [], l, r, n => (l,r,n)
  | x::xs, l, r, n => duplicate xs (true::x::l) (true::x::r) (n+8)

theorem duplicate_eq (xs l r : List Bool) (n : ℕ) :
    duplicate xs l r n = (cells xs.reverse l,cells xs.reverse r,n+8*xs.length) := by
  induction xs generalizing l r n with
  | nil => simp [duplicate,cells]
  | cons x xs ih =>
    simp only [duplicate,ih,List.reverse_cons,cells_append,cells,List.length_cons]
    congr 1 <;> congr 1 <;> omega

def copyKey (xs pile body : List Bool) (n : ℕ) :=
  let z := duplicate xs (true::true::pile) [false] (n+6)
  let t := turn true z.2.1 body z.2.2
  (z.1,t.out,t.cost)

theorem copyKey_eq (xs pile body : List Bool) (n : ℕ) :
    copyKey xs pile body n =
      (cells (true::xs).reverse pile,cells xs body,n+17*xs.length+9) := by
  simp only [copyKey,duplicate_eq,turn_marked,List.reverse_reverse,List.length_reverse,
    List.reverse_cons,cells_append,cells]
  congr 1 <;> congr 1 <;> omega

/-- Pop plain unary marks through their own stop. Place the output
terminator on the body before starting this loop. -/
def marks : List Bool → List Bool → ℕ → Transfer
  | [], t, n => ⟨t,[],n⟩
  | false::s, t, n => ⟨t,s,n+3⟩
  | true::s, t, n => marks s (true::true::t) (n+7)

def sealMarks (s t : List Bool) (n : ℕ) := marks s (true::false::t) (n+4)

theorem seal_eq (i : ℕ) (s t : List Bool) (n : ℕ) :
    sealMarks (tag i s) t n = ⟨cells (tag i []) t,s,n+7*i+7⟩ := by
  have step (j a k : ℕ) :
      marks (tag j s) (cells (tag a []) t) k =
        ⟨cells (tag (a+j) []) t,s,k+7*j+3⟩ := by
    induction j generalizing a k with
    | zero => rfl
    | succ j ih =>
      rw [show a+(j+1) = a+1+j by omega]
      change marks (tag j s) (cells (tag (a+1) []) t) (k+7) = _
      rw [ih]
      congr 1 <;> omega
  change marks (tag i s) (cells (tag 0 []) t) (n+4) = _
  rw [step,zero_add]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.cells_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.put_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.turn_marked
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.turn_plain
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.prependField_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.seal_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.duplicate_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.copyKey_eq
