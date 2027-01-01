import URMPostorderGraphCoverage

/-!
Assign by occurrence, in preorder. Trade the unary row count for a
stack of live bits. A hit spends its bit permanently. Only the updated
live bits are rewound. At the end trade them back for the row count.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Claim
open URMSeparator
open Trial (Word)
open Mask (Tape Symbol)
variable {p w : Nat}

inductive State where
  | seed (n : Nat) (live : Word) (input : Tape)
  | head (live : Word) (input out : Tape)
  | row (live back : Word) (input out : Tape)
  | rewind (live back : Word) (input out : Tape)
  | clear (live : Word) (n : Nat) (out : Tape)
  | done (n : Nat) (out : Tape)

def step : State → Option State
  | .seed (n+1) u t => some (.seed n (true::u) t)
  | .seed 0 u t => some (.head u t [])
  | .head u (.head b::t) o => some (.row u [] t (.head b::o))
  | .head u [] o => some (.clear u 0 o)
  | .row (x::u) v (.row b::t) o =>
    some (.row u ((x && !b)::v) t (.row (x && b)::o))
  | .row [] v t o => some (.rewind [] v t o)
  | .rewind u (x::v) t o => some (.rewind (x::u) v t o)
  | .rewind u [] t o => some (.head u t o)
  | .clear (_::u) n o => some (.clear u (n+1) o)
  | .clear [] n o => some (.done n o)
  | _ => none

def cells : State → Nat
  | .seed n u t => n+u.length+t.length+1
  | .head u t o => u.length+t.length+o.length+1
  | .row u v t o | .rewind u v t o => u.length+v.length+t.length+o.length+1
  | .clear u n o => u.length+n+o.length+1
  | .done n o => n+o.length+1

theorem conserve (s t : State) (e : step s = some t) : cells t = cells s := by
  unfold step at e
  split at e <;> cases e <;> simp [cells] <;> omega

private theorem seed (n : Nat) (u : Word) (t : Tape) :
    Run step (.seed n u t) (n+1) (.head (List.replicate n true++u) t []) := by
  induction n generalizing u with
  | zero => exact .one rfl
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc]
    exact .next rfl (ih _)

private theorem clear (u : Word) (n : Nat) (o : Tape) :
    Run step (.clear u n o) (u.length+1) (.done (n+u.length) o) := by
  induction u generalizing n with
  | nil => exact .one rfl
  | cons x u ih =>
    rw [List.length_cons,show n+(u.length+1) = n+1+u.length by omega]
    exact .next rfl (ih _)

private theorem rewind (u v : Word) (t o : Tape) :
    Run step (.rewind u v t o) (v.length+1) (.head (v.reverse++u) t o) := by
  induction v generalizing u with
  | nil => exact .one rfl
  | cons x v ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact .next rfl (ih _)

abbrev Pred (p w : Nat) := Row p w → Bool
def keep (f g : Pred p w) : Pred p w := fun e => f e && !g e
def take (f g : Pred p w) : Pred p w := fun e => f e && g e
def line (es : List (Row p w)) (f : Pred p w) : Tape := es.map fun e => Symbol.row (f e)

private theorem rows (es : List (Row p w)) (f g : Pred p w) (v : Word) (t o : Tape) :
    Run step (.row (es.map f) v (line es g++t) o) (es.length+1)
      (.rewind [] ((es.map (keep f g)).reverse++v) t ((line es (take f g)).reverse++o)) := by
  induction es generalizing v o with
  | nil => exact .one rfl
  | cons x es ih =>
    simp only [line,List.map_cons,List.reverse_cons,List.append_assoc,List.length_cons]
    exact .next rfl (ih _ _)

def block (es : List (Row p w)) (b : Bool) (f : Pred p w) : Tape := .head b :: line es f

theorem one (es : List (Row p w)) (s : List Nat) (b : Bool) (f : Pred p w) (t o : Tape) :
    let g : Pred p w := Shape.here names s
    Run step (.head (es.map f) (Coverage.frame b s es t) o) (2*es.length+3)
      (.head (es.map (keep f g)) t ((block es b (take f g)).reverse++o)) := by
  intro g
  let a := (line es (take f g)).reverse++Symbol.head b::o
  have u := rows es f g [] t (.head b::o)
  rw [List.append_nil] at u
  have v := rewind [] (es.map (keep f g)).reverse t a
  rw [List.length_reverse,List.length_map,List.reverse_reverse,List.append_nil] at v
  rw [block,List.reverse_cons,List.append_assoc,
    show 2*es.length+3 = es.length+1+(es.length+1)+1 by omega]
  exact .next rfl (u.append v)

def after (f : Pred p w) (d : Bags) := keep f (Shape.covered names d)

def file (es : List (Row p w)) : Bags → Pred p w → Tape
  | .empty,_ => []
  | .bag s _ l r,f =>
    let g : Pred p w := Shape.here names s
    let u := keep f g
    block es (Coverage.fork l) (take f g) ++ (file es l u ++ file es r (after u l))

def count : Bags → Nat
  | .empty => 0
  | .bag _ _ l r => 1+(count l+count r)

theorem remaining (f : Pred p w) (s : List Nat) (j : Nat) (l r : Bags) :
    after f (.bag s j l r) = after (after (keep f (Shape.here names s)) l) r := by
  funext e
  simp only [after,keep,Shape.covered]
  cases f e <;> cases Shape.here names s e <;> cases Shape.covered names l e <;>
    cases Shape.covered names r e <;> rfl

theorem visit (es : List (Row p w)) (d : Bags) (f : Pred p w) (t o : Tape) :
    Run step (.head (es.map f) (Coverage.file es d t) o) (count d*(2*es.length+3))
      (.head (es.map (after f d)) t ((file es d f).reverse++o)) := by
  induction d generalizing f t o with
  | empty =>
    have eq : after f .empty = f := by funext e; simp [after,keep,Shape.covered]
    rw [eq,count,Nat.zero_mul]
    exact .nil _
  | bag s j l r il ir =>
    let g : Pred p w := Shape.here names s
    let u := keep f g
    let y := Coverage.file es r t
    let a := (block es (Coverage.fork l) (take f g)).reverse++o
    have x := one es s (Coverage.fork l) f (Coverage.file es l y) o
    have v := il u y a
    have z := ir (after u l) t ((file es l u).reverse++a)
    rw [remaining,count,Nat.add_mul,Nat.one_mul,Nat.add_mul,file]
    simp only [List.reverse_append,List.append_assoc]
    exact x.append (v.append z)

def time (m k : Nat) := m+1+(k*(2*m+3)+(m+1+1))

theorem pass (es : List (Row p w)) (d : Bags) :
    let f : Pred p w := fun _ => true
    Run step (.seed es.length [] (Coverage.file es d [])) (time es.length (count d))
      (.done es.length (file es d f).reverse) := by
  intro f
  have a := seed es.length [] (Coverage.file es d [])
  rw [List.append_nil,← List.map_const' (l := es)] at a
  have b := visit es d f [] []
  rw [List.append_nil] at b
  have c := clear (es.map (after f d)) 0 (file es d f).reverse
  rw [List.length_map,Nat.zero_add] at c
  exact a.append (b.append (.next rfl c))

end URMBitRun.Graph.Claim

#print axioms URMBitRun.Graph.Claim.step
#print axioms URMBitRun.Graph.Claim.conserve
#print axioms URMBitRun.Graph.Claim.one
#print axioms URMBitRun.Graph.Claim.remaining
#print axioms URMBitRun.Graph.Claim.visit
#print axioms URMBitRun.Graph.Claim.pass
