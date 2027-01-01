/- Reuse the equation lemmas compiled by the earlier typed instantiation. -/
import URMPostorderGraphWitnesses
import URMPostorderGraphWinners
import URMPostorderGraphFeasible

/-!
A signed algebra for Typed.solve. The candidate contributes one
branch at a drop or join, and at most two at an edge. The rivals
are local data inside each branch and never read either mask.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Profiles
open Degree Typed
open Script (Code Unary)
variable {p w t : Nat}

def initial (t : Nat) : Key t := (zero t,normal [(zero t,true)])

def forgetKey (i : Fin (t+1)) (x : Key t) : Key t :=
  (clear i x.1,normal (trim i x.1 x.2))

def plusLoad (x y : Load t) : Load t := fun k => x k + y k

def introduce (i j : Fin (t+1)) (b : Bool) (x : Key t) : Key t :=
  (plusLoad x.1 (hits b i j),normal (alternatives i j b x.2))

def combine (x y : Key t) : Key t := (plusLoad x.1 y.1,normal (product x.2 y.2))

def takeOk (i j : Fin (t+1)) (req allow b : Bool) (x : Key t) :=
  mask b req allow && bounded (hits b i j) && bounded (plusLoad x.1 (hits b i j))

def unary : Unary t → Key t → Rows (Key t) Int
  | .add _,x => [(x,0)]
  | .drop i,x => [(forgetKey i x,0)]
  | .edge i j req allow z,x =>
    ([false,true].filter fun b => takeOk i j req allow b x).map
      fun b => (introduce i j b x,weight b z)

def join (x y : Key t) : Rows (Key t) Int :=
  if bounded (plusLoad x.1 y.1) then [(combine x y,0)] else []

def alg (t : Nat) : Algebra (Key t) Int t :=
  ⟨max,(· + ·),[(initial t,0)],unary,join⟩

theorem oneEdge (i j : Fin (t+1)) (req allow : Bool) (z : Int) (x : Key t) (v : Int)
    (a : Key t × Int) :
    a ∈ single (alg t) (.edge i j req allow z) (x,v) ↔
    ∃ b, takeOk i j req allow b x = true ∧ (introduce i j b x,v+weight b z) = a := by
  change a ∈ List.map (fun y : Key t × Int => (y.1,v+y.2))
    (unary (.edge i j req allow z) x) ↔ _
  have all (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  simp only [unary,List.map_map,List.mem_map,List.mem_filter,all,true_and,Function.comp_def]

theorem both (x y : Key t) (v w : Int) (a : Key t × Int) :
    a ∈ pair (alg t) (x,v) (y,w) ↔
    bounded (plusLoad x.1 y.1) = true ∧ (combine x y,v+w) = a := by
  cases e : bounded (plusLoad x.1 y.1) <;> simp [pair,scale,alg,join,e,eq_comm]

def value (f : Choice p w) (d : Code p w t) := (run f d).total
def Live (f : Choice p w) (d : Code p w t) := (run f d).ok = true
def result (f : Choice p w) (d : Code p w t) := (key f d,value f d)

theorem live_edge (f : Choice p w) (d : Code p w t) (e : Row p w) (i j : Fin (t+1)) :
    Live f (.edge e i j d) ↔ Live f d ∧
      takeOk i j e.2.1 e.2.2.1 (f e) (key f d) = true := by
  simp only [Live,run,merge,edge,takeOk,key,Bool.and_eq_true,and_assoc]
  rfl

theorem live_join (f : Choice p w) (l r : Code p w t) :
    Live f (.join l r) ↔ Live f l ∧ Live f r ∧
      bounded (plusLoad (key f l).1 (key f r).1) = true := by
  simp only [Live,run,merge,key,Bool.and_eq_true,and_assoc]
  rfl

theorem transport {d : Code p w t} {f g : Choice p w}
    (eq : ∀ e ∈ Simple.records d, f e = g e) :
    (Live f d ↔ Live g d) ∧ key f d = key g d ∧ value f d = value g d := by
  obtain ⟨a,b,_⟩ := local_eq f eq
  simp [Live,key,value,a,b]

theorem distinct (d : Code p w t) :
    ((solve (alg t) d).map Prod.fst).Nodup := by
  cases d <;> rw [solve] <;> exact Winners.distinct _ _

theorem realized (d : Code p w t) (nd : Fresh d) (a : Key t × Int)
    (m : a ∈ solve (alg t) d) : ∃ f, Live f d ∧ result f d = a := by
  induction d generalizing a with
  | leaf =>
    rw [solve] at m
    have eq := Winners.subset (alg t) (fun _ _ => rfl) _ m
    exact ⟨required,rfl,(List.mem_singleton.mp eq).symm⟩
  | add x i d ih =>
    rw [solve] at m
    obtain ⟨y,my,m⟩ := List.mem_flatMap.mp (Winners.subset (alg t) (fun _ _ => rfl) _ m)
    obtain ⟨f,ok,rfl⟩ := ih nd y my
    change a ∈ [(key f d,value f d + 0)] at m
    rw [List.mem_singleton,Int.add_zero] at m
    exact ⟨f,ok,m.symm⟩
  | drop x i d ih =>
    rw [solve] at m
    obtain ⟨y,my,m⟩ := List.mem_flatMap.mp (Winners.subset (alg t) (fun _ _ => rfl) _ m)
    obtain ⟨f,ok,rfl⟩ := ih nd y my
    change a ∈ [(forgetKey i (key f d),value f d + 0)] at m
    rw [List.mem_singleton,Int.add_zero] at m
    exact ⟨f,ok,m.symm⟩
  | edge e i j d ih =>
    rw [solve] at m
    obtain ⟨y,my,m⟩ := List.mem_flatMap.mp (Winners.subset (alg t) (fun _ _ => rfl) _ m)
    rw [Fresh,Simple.records] at nd
    have sub := nd
    rw [List.map_append,List.nodup_append] at sub
    obtain ⟨f,ok,rfl⟩ := ih sub.1 y my
    obtain ⟨b,test,eq⟩ := (oneEdge _ _ _ _ _ _ _ _).mp m
    obtain ⟨g,l,r⟩ := glue nd f (fun _ => b)
    obtain ⟨yes,k,v⟩ := transport l
    have bit : g e = b := r e List.mem_cons_self
    refine ⟨g,(live_edge ..).mpr ⟨yes.mpr ok,by rwa [bit,k]⟩,?_⟩
    change (introduce i j (g e) (key g d),value g d+weight (g e) e.2.2.2.toInt) = a
    rwa [bit,k,v]
  | join l r il ir =>
    rw [solve] at m
    obtain ⟨x,mx,m⟩ := List.mem_flatMap.mp (Winners.subset (alg t) (fun _ _ => rfl) _ m)
    obtain ⟨y,my,m⟩ := List.mem_flatMap.mp m
    rw [Fresh,Simple.records] at nd
    have sub := nd
    rw [List.map_append,List.nodup_append] at sub
    obtain ⟨f,ok,rfl⟩ := il sub.1 x mx
    obtain ⟨g,ok',rfl⟩ := ir sub.2.1 y my
    obtain ⟨test,eq⟩ := (both _ _ _ _ _).mp m
    obtain ⟨h,u,v⟩ := glue nd f g
    obtain ⟨a1,k1,v1⟩ := transport u
    obtain ⟨a2,k2,v2⟩ := transport v
    refine ⟨h,(live_join ..).mpr ⟨a1.mpr ok,a2.mpr ok',by rwa [k1,k2]⟩,?_⟩
    change (combine (key h l) (key h r),value h l+value h r) = a
    rwa [k1,k2,v1,v2]

end URMBitRun.Graph.Profiles

#print axioms URMBitRun.Graph.Profiles.oneEdge
#print axioms URMBitRun.Graph.Profiles.both
#print axioms URMBitRun.Graph.Profiles.live_edge
#print axioms URMBitRun.Graph.Profiles.live_join
#print axioms URMBitRun.Graph.Profiles.transport
#print axioms URMBitRun.Graph.Profiles.distinct
#print axioms URMBitRun.Graph.Profiles.realized
