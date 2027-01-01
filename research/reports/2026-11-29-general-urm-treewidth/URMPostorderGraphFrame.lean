import URMPostorderGraphChildren

/-!
Frame a counted dictionary on a single stack. The same transfer parks
a right child and records a bag in a reversed preorder stream. Markers
distinguish a leaf from a fork. One mark survives per name even for
an empty data column.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Frame
open Links (Tape)

structure Item where
  n : Nat
  data : Tape
  deriving DecidableEq

def item {p : Nat} (U : List (BitVec p)) : Item := ⟨U.length,Dict.file U⟩
def take (x : Scatter.File) : Item := ⟨x.count,x.dict⟩
def empty : Item := ⟨0,[]⟩
def Item.size (x : Item) := x.n+x.data.length

inductive Symbol where
  | stop (fork : Bool)
  | mark
  | bit (a : Bool × Bool)
  deriving DecidableEq

abbrev Stack := List Symbol

def save (b : Bool) (x : Item) (t : Stack) : Stack :=
  List.replicate x.n .mark ++ (x.data.map Symbol.bit).reverse ++ .stop b :: t

theorem length (b : Bool) (x : Item) (t : Stack) :
    (save b x t).length = t.length+x.size+1 := by simp [save,Item.size]; omega

abbrev State := Item × Stack

def push : State → Option State
  | (⟨n,a::v⟩,s) => some (⟨n,v⟩,.bit a::s)
  | (⟨n+1,[]⟩,s) => some (⟨n,[]⟩,.mark::s)
  | (⟨0,[]⟩,_) => none

def pop : State → Option State
  | (⟨n,v⟩,.bit a::s) => some (⟨n,a::v⟩,s)
  | (⟨n,v⟩,.mark::s) => some (⟨n+1,v⟩,s)
  | _ => none

def size (s : State) := s.1.size+s.2.length

theorem dual (s t : State) (e : push s = some t) : pop t = some s ∧ size t = size s := by
  fun_cases push s <;> cases e <;> simp [pop,size,Item.size] <;> omega

private theorem bits (n : Nat) (v : Tape) (s : Stack) :
    Run push (⟨n,v⟩,s) v.length (⟨n,[]⟩,(v.map Symbol.bit).reverse ++ s) := by
  induction v generalizing s with
  | nil => exact .nil _
  | cons a v ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

private theorem marks (n : Nat) (s : Stack) :
    Run push (⟨n,[]⟩,s) n (empty,List.replicate n .mark ++ s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem both {s t : State} {n b : Nat} (r : Run push s n t) (le : size s ≤ b) :
    Span push size b s n t ∧ Span pop size b t n s := by
  induction r with
  | nil => exact ⟨.stop le,.stop le⟩
  | @next x y z n e _ ih =>
    obtain ⟨back,eq⟩ := dual _ _ e
    have cap : size y ≤ b := eq ▸ le
    obtain ⟨u,v⟩ := ih cap
    exact ⟨.next le e u,v.append (.next cap back (.stop le))⟩

theorem pass (b : Bool) (x : Item) (s : Stack) :
    let K := s.length+x.size+1
    Span push size K (x,.stop b::s) x.size (empty,save b x s) ∧
      Span pop size K (empty,save b x s) x.size (x,.stop b::s) := by
  have r := (bits x.n x.data (.stop b::s)).append
    (marks x.n ((x.data.map Symbol.bit).reverse ++ .stop b::s))
  rw [Nat.add_comm x.data.length] at r
  unfold save
  rw [List.append_assoc]
  exact both r (by simp only [size,List.length_cons]; omega)

end URMBitRun.Graph.Frame

#print axioms URMBitRun.Graph.Frame.push
#print axioms URMBitRun.Graph.Frame.pop
#print axioms URMBitRun.Graph.Frame.dual
#print axioms URMBitRun.Graph.Frame.pass
