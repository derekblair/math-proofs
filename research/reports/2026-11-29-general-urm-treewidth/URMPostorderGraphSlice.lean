import URMPostorderGraphAddresses

/-!
Separate the left file from a pair of trimmed subtrees. A unary
counter counts roots still owed. Only a fork or the terminator of
an address affects it. The right file need never be read.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Slice
open URMSeparator Trim
variable {α : Type} {m n : Nat}

/-- Bounded execution for use in the list interpreter. Fuel is an
upper bound, and reaching a stopped state early leaves it unchanged. -/
def eval (f : α → Option α) : Nat → α → α
  | 0,s => s
  | k+1,s => match f s with
    | some u => eval f k u
    | none => s

theorem eval_run {f : α → Option α} {s z : α} (h : Run f s m z)
    (stop : f z = none) (le : m ≤ n) : eval f n s = z := by
  induction h generalizing n with
  | nil => cases n <;> simp [eval,stop]
  | next e _ ih =>
    cases n with
    | zero => omega
    | succ k => rw [eval,e]; exact ih (by omega)

inductive State where
  | read (k : Nat) (input back : File)
  | turn (back left right : File)
  | done (left right : File)
  deriving DecidableEq, Repr

def step : State → Option State
  | .read 0 xs ys => some (.turn ys [] xs)
  | .read (k+1) (none::xs) ys => some (.read (k+2) xs (none::ys))
  | .read (k+1) (some true::xs) ys => some (.read (k+1) xs (some true::ys))
  | .read (k+1) (some false::xs) ys => some (.read k xs (some false::ys))
  | .turn (a::ys) l r => some (.turn ys (a::l) r)
  | .turn [] l r => some (.done l r)
  | _ => none

def cells : State → Nat
  | .read k xs ys => k+xs.length+ys.length+2
  | .turn ys l r => ys.length+l.length+r.length+2
  | .done l r => l.length+r.length+2

theorem growth (s z : State) (e : step s = some z) : cells z ≤ cells s+1 := by
  unfold step at e
  split at e <;> first | contradiction | (cases e; simp only [cells,List.length_cons,
    List.length_nil]; omega)

private theorem read (a : Shape Nat) (trim : a.Trim) (live : a ≠ .nil)
    (k : Nat) (xs ys : File) :
    Run step (.read (k+1) (code a ++ xs) ys) (code a).length
      (.read k xs ((code a).reverse ++ ys)) := by
  induction a generalizing k xs ys with
  | nil => exact False.elim (live rfl)
  | edge i =>
    clear live trim
    induction i generalizing ys with
    | zero => exact .one rfl
    | succ i ih =>
      rw [show code (.edge (i+1)) = some true :: code (.edge i) from rfl,
        List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      exact .next rfl (ih _)
  | fork a b ia ib =>
    obtain ⟨ha,hb,ta,tb⟩ := trim
    simp only [code,List.length_cons,List.length_append,List.reverse_cons,List.reverse_append,
      List.append_assoc,List.singleton_append,List.cons_append]
    exact .next rfl ((ia ta ha (k+1) _ _).append (ib tb hb k _ _))

private theorem turn (x l r : File) :
    Run step (.turn x l r) (x.length+1) (.done (x.reverse ++ l) r) := by
  induction x generalizing l with
  | nil => exact .one rfl
  | cons a x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

def start (xs : File) := State.read 1 xs []
def time (l : File) := 2*l.length+2

theorem pass (a : Shape Nat) (trim : a.Trim) (live : a ≠ .nil) (r : File) :
    let l := code a
    Span step cells (l.length+r.length+3+time l)
      (start (l ++ r)) (time l) (.done l r) := by
  intro l
  have h := read a trim live 0 r []
  have z := turn (code a).reverse [] r
  rw [List.append_nil] at h
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at z
  have eq : time l = (code a).length + ((code a).length+1+1) := by
    unfold time l; omega
  rw [eq]
  exact (h.append (.next rfl z)).span growth (by
    simp only [start,cells,List.length_append,List.length_nil,l]; omega)

def divide (xs : File) : File × File :=
  match eval step (time xs) (start xs) with
  | .done l r => (l,r)
  | _ => ([],[])

theorem divide_code (a : Shape Nat) (trim : a.Trim) (live : a ≠ .nil) (r : File) :
    divide (code a ++ r) = (code a,r) := by
  rw [divide,eval_run (n := time (code a ++ r)) (pass a trim live r).run rfl (by
    simp only [time,List.length_append]; omega)]

/-- Read just the positional leaves. Forks never occupy an address. -/
def indices : File → Nat → List Nat
  | [],_ => []
  | none::xs,k => indices xs k
  | some true::xs,k => indices xs (k+1)
  | some false::xs,k => k::indices xs 0

private theorem ticks (i k : Nat) (xs : File) :
    indices (code (.edge i) ++ xs) k = (k+i)::indices xs 0 := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    rw [show code (.edge (i+1)) = some true :: code (.edge i) from rfl,
      List.cons_append,indices,ih,show k+1+i = k+(i+1) by omega]

theorem leaves (q : Shape Nat) (xs : File) :
    indices (code q ++ xs) 0 = q.rows ++ indices xs 0 := by
  induction q generalizing xs with
  | nil => rfl
  | edge i => rw [ticks,Nat.zero_add]; rfl
  | fork a b l r =>
    rw [code,List.cons_append,indices,List.append_assoc,l,r,Shape.rows,List.append_assoc]

end URMBitRun.Graph.Slice

#print axioms URMBitRun.Graph.Slice.eval_run
#print axioms URMBitRun.Graph.Slice.step
#print axioms URMBitRun.Graph.Slice.growth
#print axioms URMBitRun.Graph.Slice.pass
#print axioms URMBitRun.Graph.Slice.divide_code
#print axioms URMBitRun.Graph.Slice.leaves
