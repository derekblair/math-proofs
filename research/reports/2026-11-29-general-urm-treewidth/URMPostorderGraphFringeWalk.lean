import URMPostorderGraphFringe

/-!
Emit both descriptor stacks from endpoints and a raw trimmed file.
The recursion retains one directory per pending fork. No recursive
call receives the set of exterior vertices or a numbered tree.
This is a list interpreter, with elementary subroutines for splitting,
slot assignment and edits.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Fringe
open URMSeparator
open Directory (Book Agrees file allocate edits arc)
open Trim (File code fetch)
open Write (Fields)
variable {p w t : Nat}

def single (t x y : Nat) (d : Book) (f : Fields) : Fields :=
  let s := allocate t d (Shape.distinct [x,y])
  let g := edits t true s d.keys f
  Edits.pair false (edits t false s [] (arc x y s g))

theorem single_eq (x y : Nat) (r : Slots.Map t) (parent out : List Nat) (f : Fields)
    (h : Agrees [x,y] parent out) (le : (Shape.distinct [x,y]).length ≤ t+1) :
    let j := Shape.distinct [x,y]
    let s := Slots.assign j out r
    let g := Edits.write true s (j.filter fun z => decide (z ∉ out)) f
    single t x y (file parent r) f =
      Edits.pair false (Edits.write false s j (Edits.arc (s x) (s y) g)) := by
  intro j s g
  have a : Agrees j parent out := fun z hz => h z (Shape.distinct_mem.mp hz)
  have all : (j.filter fun z => decide (z ∉ ([] : List Nat))) = j :=
    List.filter_eq_self.mpr (by simp)
  have hx : x ∈ j := Shape.distinct_mem.mpr (by simp)
  have hy : y ∈ j := Shape.distinct_mem.mpr (by simp)
  rw [single,Directory.assigned j parent out r a (Shape.distinct_nodup _) le]
  change Edits.pair false (edits t false (file j s) []
    (arc x y (file j s) (edits t true (file j s) parent f))) = _
  rw [Directory.selected _ _ _ _ _ _ a,Directory.endpoints _ _ _ _ _ hx hy,
      Directory.selected _ j [] [] _ _ (fun _ _ => Iff.rfl),all]

def walk (r : Endpoints) (t : Nat) : Nat → Book → File → Fields → Fields
  | 0,_,_,f => f
  | k+1,d,o,f =>
    match inspect r o with
    | .empty => Edits.pair false f
    | .leaf x y => single t x y d f
    | .pair l u a b =>
      let s := allocate t d (Shape.junction d.keys a b)
      let g := Edits.pair true (edits t true s d.keys f)
      let h := walk r t k s l (edits t false s a g)
      walk r t k s u (edits t false s b h)

theorem walk_eq (es : List (Row p w)) (q : Shape Nat) (trim : q.Trim)
    (k : Nat) (fuel : (code q).length ≤ k) (parent out : List Nat)
    (r : Slots.Map t) (f : Fields) (h : Agrees ((fetch es q).verts names) parent out)
    (le : Shape.capacity names out (fetch es q) ≤ t+1) :
    walk (ends es) t (k+1) (file parent r) (code q) f =
      Edits.route out r (fetch es q) f := by
  induction q generalizing k parent out r f with
  | nil => rfl
  | edge i =>
    rw [walk,leaf]
    exact single_eq (ends es i).1 (ends es i).2 r parent out f h le
  | fork a b l u =>
    cases k with
    | zero => simp [code] at fuel
    | succ k =>
      rw [code,List.length_cons,List.length_append] at fuel
      rw [fetch,Shape.fork_verts] at h
      rw [fetch,Shape.capacity] at le
      obtain ⟨size,rest⟩ := Nat.max_le.mp le
      obtain ⟨ls,us⟩ := Nat.max_le.mp rest
      let x := (fetch es a).verts names
      let y := (fetch es b).verts names
      let j := Shape.junction out x y
      let s := Slots.assign j out r
      have c := children x y out
      have act := Directory.assigned j parent out r (internal h) (Shape.distinct_nodup _) size
      have drop := Directory.selected true j parent out s f (internal h)
      have add (z : List Nat) (g : Fields) := Directory.selected false j z z s g
        (fun _ _ => Iff.rfl)
      have left := l trim.2.2.1 k (by omega) j (out++y) s
      have right := u trim.2.2.2 k (by omega) j (out++x) s
      have il (g : Fields) := left g c.1 ls
      have ir (g : Fields) := right g c.2 us
      dsimp only [s,j,x,y] at act drop add il ir
      rw [walk,pair _ _ _ trim]
      simp only [show (file parent r).keys = parent from rfl,localize h,act,drop,
        add,il,ir]
      rfl

def produce (r : Endpoints) (o : File) : Fields × Nat :=
  let t := width r o
  (walk r t (o.length+1) ⟨[],[]⟩ o {}, t+1)

theorem correct (es : List (Row p w)) (q : Shape Nat) (trim : q.Trim) :
    let a := fetch es q
    let t := a.width names
    produce (ends es) (code q) =
      (Edits.route [] (fun _ => (0 : Fin (t+1))) a {}, t+1) := by
  intro a t
  have le : Shape.capacity names [] a ≤ t+1 := by unfold t Shape.width; omega
  have e := walk_eq es q trim _ (Nat.le_refl _) [] [] (fun _ => (0 : Fin (t+1)))
    {} (fun _ _ => Iff.rfl) le
  rw [produce,measured es q trim]
  exact congrArg (fun f => (f,t+1)) e

end URMBitRun.Graph.Fringe

#print axioms URMBitRun.Graph.Fringe.single_eq
#print axioms URMBitRun.Graph.Fringe.walk
#print axioms URMBitRun.Graph.Fringe.walk_eq
#print axioms URMBitRun.Graph.Fringe.correct
