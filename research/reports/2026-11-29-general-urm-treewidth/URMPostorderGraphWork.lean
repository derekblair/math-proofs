/- Reuse the equation lemmas compiled by the earlier typed instantiation. -/
import URMPostorderGraphTariff
import URMPostorderGraphFeasible

/-!
Count local work in one postorder evaluation of the typed algebra.
Charge one list request per operand tuple (including the nullary
request), one product per scaling of a row, and first-hit insertion
according to Tariff. Each child result is evaluated once.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Work
open Typed
open Script (Code Unary)
open URMSeparator.Slots (Tree)
variable {K V : Type} {p w t : Nat}

structure Counts where
  requests : Nat
  offers : Nat
  products : Nat
  tests : Nat
  hits : Nat
  saved : Nat

def zero : Counts := ⟨0,0,0,0,0,0⟩

def add (x y : Counts) : Counts :=
  ⟨x.requests+y.requests,x.offers+y.offers,x.products+y.products,
    x.tests+y.tests,x.hits+y.hits,x.saved+y.saved⟩

structure Result (K V : Type) where
  rows : Rows K V
  cost : Counts

/-- At most two alternatives per operand tuple. -/
structure Binary (a : Algebra K V t) : Prop where
  start : a.start.length ≤ 2
  unary : ∀ u k, (a.unary u k).length ≤ 2
  join : ∀ k l, (a.join k l).length ≤ 2

structure Bound (S n : Nat) (c : Counts) : Prop where
  requests : c.requests ≤ n * (S*S)
  offers : c.offers ≤ c.requests * 2
  products : c.products ≤ c.offers * 2
  tests : c.tests ≤ c.offers * S
  accounted : c.hits + c.saved = c.offers

private theorem combine {S n m : Nat} {x y : Counts}
    (l : Bound S n x) (r : Bound S m y) : Bound S (n+m) (add x y) := by
  obtain ⟨a,b,c,d,e⟩ := l
  obtain ⟨f,g,h,i,j⟩ := r
  constructor <;> simp only [add,Nat.add_mul] <;> omega

private theorem flat {α β : Type} (xs : List α) (f : α → List β) (b : Nat)
    (le : ∀ x, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (le x)

variable [DecidableEq K] (a : Algebra K V t)

def finish (prev : Counts) (requests scales : Nat) (xs : Rows K V) : Result K V :=
  let b := Tariff.tally a xs
  ⟨b.rows, add prev ⟨requests,xs.length,xs.length*scales,b.tests,b.hits,b.rows.length⟩⟩

def one (u : Unary t) (x : Result K V) :=
  finish a x.cost x.rows.length 1 (x.rows.flatMap (single a u))

def both (x y : Result K V) :=
  finish a (add x.cost y.cost) (x.rows.length*y.rows.length) 2
    (x.rows.flatMap fun z => y.rows.flatMap (pair a z))

def run : Code p w t → Result K V
  | .leaf => finish a zero 1 0 a.start
  | .add _ i d => one a (.add i) (run d)
  | .drop _ i d => one a (.drop i) (run d)
  | .edge e i j d => one a (.edge i j e.2.1 e.2.2.1 e.2.2.2.toInt) (run d)
  | .join l r => both a (run l) (run r)

theorem correct (d : Code p w t) : (run a d).rows = solve a d := by
  have erase (prev : Counts) (k m : Nat) (xs : Rows K V) :
      (finish a prev k m xs).rows = collect a xs := (Tariff.bounds a xs).1
  induction d <;> simp only [run,solve,one,both, *]

variable {S n : Nat}

private theorem finalStep {prev : Counts} {q r : Nat} {xs : Rows K V}
    (old : Bound S n prev) (req : q ≤ S*S) (scales : r ≤ 2)
    (small : xs.length ≤ q*2) (out : (finish a prev q r xs).rows.length ≤ S) :
    Bound S (n+1) (finish a prev q r xs).cost := by
  let b := Tariff.tally a xs
  have id' : b.hits + b.rows.length = xs.length := (Tariff.bounds a xs).2.1
  have tests : b.tests ≤ xs.length*S :=
    Nat.le_trans (Tariff.bounds a xs).2.2.2.2 (Nat.mul_le_mul_left _ out)
  have localCost : Bound S 1 ⟨q,xs.length,xs.length*r,b.tests,b.hits,b.rows.length⟩ :=
    ⟨by simpa only [Nat.one_mul] using req,small,Nat.mul_le_mul_left _ scales,tests,id'⟩
  exact combine old localCost

private theorem unaryStep (two : Binary a) (pos : 1 ≤ S) (u : Unary t) (x : Result K V)
    (cost : Bound S n x.cost) (lim : x.rows.length ≤ S) (out : (one a u x).rows.length ≤ S) :
    Bound S (n+1) (one a u x).cost := by
  have q : x.rows.length ≤ S*S := by simpa only [Nat.mul_one] using Nat.mul_le_mul lim pos
  refine finalStep a cost q (by decide : 1 ≤ 2) (flat _ (single a u) 2 ?_) out
  intro z
  simpa only [single,scale,List.length_map] using two.unary u z.1

private theorem joinStep {m : Nat} (two : Binary a) (x y : Result K V)
    (l : Bound S n x.cost) (r : Bound S m y.cost)
    (lx : x.rows.length ≤ S) (ly : y.rows.length ≤ S) (out : (both a x y).rows.length ≤ S) :
    Bound S (n+m+1) (both a x y).cost := by
  refine finalStep a (combine l r) (Nat.mul_le_mul lx ly) (Nat.le_refl 2) ?_ out
  rw [Nat.mul_assoc]
  apply flat
  intro z
  apply flat
  intro v
  simpa only [pair,scale,List.length_map] using two.join z.1 v.1

/-- Freshness of unordered keys descends to every subtree. A single
uniform table bound under this hypothesis suffices. -/
theorem tree (two : Binary a) (pos : 1 ≤ S)
    (limit : ∀ d : Code p w t, ((Simple.records d).map Simple.key).Nodup →
      (solve a d).length ≤ S)
    (d : Code p w t) (fresh : ((Simple.records d).map Simple.key).Nodup) :
    Bound S d.nodes (run a d).cost := by
  have size (u : Code p w t) (h : ((Simple.records u).map Simple.key).Nodup) :
      (run a u).rows.length ≤ S := by rw [correct]; exact limit u h
  induction d with
  | leaf =>
    have base : Bound S 0 zero := by constructor <;> simp [zero]
    have q : 1 ≤ S*S := Nat.mul_le_mul pos pos
    exact finalStep a base q (by decide : 0 ≤ 2) two.start (size _ fresh)
  | add x i d ih => exact unaryStep a two pos (.add i) _ (ih fresh) (size d fresh) (size _ fresh)
  | drop x i d ih => exact unaryStep a two pos (.drop i) _ (ih fresh) (size d fresh) (size _ fresh)
  | edge e i j d ih =>
    have sub := fresh
    rw [Simple.records,List.map_append,List.nodup_append] at sub
    exact unaryStep a two pos (.edge i j e.2.1 e.2.2.1 e.2.2.2.toInt) _
      (ih sub.1) (size d sub.1) (size _ fresh)
  | join l r il ir =>
    have sub := fresh
    rw [Simple.records,List.map_append,List.nodup_append] at sub
    exact joinStep a two _ _ (il sub.1) (ir sub.2.1) (size l sub.1) (size r sub.2.1) (size _ fresh)

end URMBitRun.Graph.Work

#print axioms URMBitRun.Graph.Work.run
#print axioms URMBitRun.Graph.Work.correct
#print axioms URMBitRun.Graph.Work.tree
