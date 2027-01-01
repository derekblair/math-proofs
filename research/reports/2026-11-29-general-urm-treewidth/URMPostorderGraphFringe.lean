import URMPostorderGraphDirectory

/-!
Work directly from a trimmed preorder. Inspect each pair with Slice
and collect the endpoint names on each side in leaf order. Only the
parent junction needs to be retained as the child's exterior test.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Fringe
open URMSeparator
open Directory (Agrees)
open Trim (File code fetch)
variable {p w : Nat}

abbrev Endpoints := Nat → Nat × Nat

def labels (r : Endpoints) (o : File) :=
  (Slice.indices o 0).flatMap fun i => [(r i).1,(r i).2]

def ends (es : List (Row p w)) : Endpoints := names ∘ Trim.row es

theorem vertices (es : List (Row p w)) (a : Shape Nat) :
    labels (ends es) (code a) = (fetch es a).verts names := by
  have e := Slice.leaves a []
  simp only [List.append_nil,Slice.indices] at e
  rw [labels,e]
  clear e
  induction a with
  | nil | edge => rfl
  | fork a b l r => rw [Shape.rows,List.flatMap_append,l,r,fetch,Shape.fork_verts]

inductive Piece where
  | empty
  | leaf (x y : Nat)
  | pair (l r : File) (a b : List Nat)
  deriving Repr, DecidableEq

def inspect (r : Endpoints) : File → Piece
  | [] => .empty
  | none::o =>
    let (l,u) := Slice.divide o
    .pair l u (labels r l) (labels r u)
  | some k::xs =>
    let e := r ((Slice.indices (some k::xs) 0).headD 0)
    .leaf e.1 e.2

theorem leaf (r : Endpoints) (i : Nat) :
    inspect r (code (.edge i)) = .leaf (r i).1 (r i).2 := by
  have e := Slice.leaves (.edge i) []
  simp only [List.append_nil,Slice.indices,Shape.rows] at e
  cases i with
  | zero => rfl
  | succ i =>
    rw [show code (.edge (i+1)) = some true :: code (.edge i) from rfl] at e ⊢
    rw [inspect,e]; rfl

theorem pair (es : List (Row p w)) (a b : Shape Nat) (h : (Shape.fork a b).Trim) :
    inspect (ends es) (code (.fork a b)) = .pair (code a) (code b)
      ((fetch es a).verts names) ((fetch es b).verts names) := by
  rw [code,inspect,Slice.divide_code a h.2.2.1 h.1]
  simp only [vertices]

/-- Equality is in assignment order, including the last-occurrence
choice made by distinct. A mere set equality would not suffice. -/
theorem localize {a b parent out : List Nat} (h : Agrees (a++b) parent out) :
    Shape.junction parent a b = Shape.junction out a b := by
  unfold Shape.junction
  apply congrArg Shape.distinct
  apply List.filter_congr
  intro x hx
  simp only [h x hx]

theorem internal {a b parent out : List Nat} (h : Agrees (a++b) parent out) :
    Agrees (Shape.junction out a b) parent out :=
  fun x hx => h x (List.mem_append.mpr (Shape.junction_mem.mp hx).1)

theorem children (a b out : List Nat) :
    Agrees a (Shape.junction out a b) (out ++ b) ∧
    Agrees b (Shape.junction out a b) (out ++ a) := by
  constructor <;> intro x hx <;> simp [Shape.junction_mem,hx]

def measure (r : Endpoints) : Nat → List Nat → File → Nat
  | 0,_,_ => 0
  | fuel+1,parent,o =>
    match inspect r o with
    | .empty => 0
    | .leaf x y => (Shape.distinct [x,y]).length
    | .pair l u a b =>
      let j := Shape.junction parent a b
      max j.length (max (measure r fuel j l) (measure r fuel j u))

theorem capacity (es : List (Row p w)) (q : Shape Nat) (trim : q.Trim)
    (k : Nat) (fuel : (code q).length ≤ k) (parent out : List Nat)
    (h : Agrees ((fetch es q).verts names) parent out) :
    measure (ends es) (k+1) parent (code q) = Shape.capacity names out (fetch es q) := by
  induction q generalizing k parent out with
  | nil => rfl
  | edge i => rw [measure,leaf]; rfl
  | fork a b l r =>
    cases k with
    | zero => simp [code] at fuel
    | succ k =>
      rw [code,List.length_cons,List.length_append] at fuel
      rw [fetch,Shape.fork_verts] at h
      have c := children ((fetch es a).verts names) ((fetch es b).verts names) out
      rw [measure,pair _ _ _ trim]
      simp only [localize h, l trim.2.2.1 k (by omega) _ _ c.1,
        r trim.2.2.2 k (by omega) _ _ c.2]
      rfl

def width (r : Endpoints) (o : File) := measure r (o.length+1) [] o - 1

theorem measured (es : List (Row p w)) (q : Shape Nat) (h : q.Trim) :
    width (ends es) (code q) = (fetch es q).width names := by
  rw [width,capacity es q h _ (Nat.le_refl _) [] [] (fun _ _ => Iff.rfl)]; rfl

end URMBitRun.Graph.Fringe

#print axioms URMBitRun.Graph.Fringe.vertices
#print axioms URMBitRun.Graph.Fringe.leaf
#print axioms URMBitRun.Graph.Fringe.pair
#print axioms URMBitRun.Graph.Fringe.localize
#print axioms URMBitRun.Graph.Fringe.internal
#print axioms URMBitRun.Graph.Fringe.children
#print axioms URMBitRun.Graph.Fringe.capacity
#print axioms URMBitRun.Graph.Fringe.measured
