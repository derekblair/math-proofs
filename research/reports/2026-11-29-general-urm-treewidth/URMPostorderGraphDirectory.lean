import URMPostorderGraphSlice
import URMPostorderGraphEdits

/-!
A directory consists of the parent's junction names and the reversed
slot file actually returned by Occupy. Only names present in the
directory can request inheritance. The list interpreter calls the
bounded slot and edit passes, without keeping a total map of vertices.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Directory
open URMSeparator.Slots
open Trial (Word)
open Write (Fields)
variable {t : Nat}

structure Book where
  keys : List Nat
  rev : Word
  deriving DecidableEq, Repr

def file (j : List Nat) (s : Map t) : Book := ⟨j,(Allot.words s j).reverse⟩

def find (x : Nat) : List Nat → Word → Word
  | [],_ => [false]
  | y::ys,u =>
    let (i,v) := Tape.split u
    if x = y then Packet.unary i else find x ys v

def get (x : Nat) (d : Book) := find x d.keys d.rev.reverse

private theorem split (i : Nat) (u : Word) :
    Tape.split (Packet.unary i ++ u) = (i,u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change Tape.split (true::(Packet.unary i ++ u)) = _
    rw [Tape.split,ih]

theorem lookup (x : Nat) (j : List Nat) (s : Map t) (h : x ∈ j) :
    get x (file j s) = Tape.slot (s x) := by
  rw [get,file,List.reverse_reverse]
  induction j with
  | nil => contradiction
  | cons y ys ih =>
    rw [show Allot.words s (y::ys) = Packet.unary (s y).val ++ Allot.words s ys from rfl,
      find,split]
    by_cases eq : x = y
    · subst y; simp [Tape.slot]
    · exact (ite_eq_right eq).trans (ih ((List.mem_cons.mp h).resolve_left eq))

def requests (d : Book) : List Nat → Word
  | [] => []
  | x::xs => if x ∈ d.keys then true::(get x d ++ requests d xs)
    else false::requests d xs

def Agrees (inside parent out : List Nat) : Prop :=
  ∀ x ∈ inside, x ∈ parent ↔ x ∈ out

theorem inheritSlots (j parent out : List Nat) (r : Map t) (h : Agrees j parent out) :
    requests (file parent r) j = Allot.requests out r j := by
  induction j with
  | nil => rfl
  | cons x xs ih =>
    have e := h x List.mem_cons_self
    have a := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [requests,Allot.requests,a]
    by_cases m : x ∈ parent
    · rw [ite_eq_left (show x ∈ (file parent r).keys from m),ite_eq_left (e.mp m),lookup _ _ _ m]
    · rw [ite_eq_right (show x ∉ (file parent r).keys from m),ite_eq_right (mt e.mpr m)]

def allocate (t : Nat) (d : Book) (j : List Nat) : Book :=
  let input := Occupy.State.seed (requests d j) (t+1) []
  match Slice.eval Occupy.step (Occupy.time j.length t) input with
  | .run (.done u) => ⟨j,u⟩
  | _ => ⟨[],[]⟩

theorem assigned (j parent out : List Nat) (r : Map t) (h : Agrees j parent out)
    (nd : j.Nodup) (room : j.length ≤ t+1) :
    allocate t (file parent r) j = file j (assign j out r) := by
  obtain ⟨n,b,a⟩ := Occupy.pass j out r nd room
  unfold allocate
  rw [inheritSlots _ _ out r h]
  exact congrArg (fun z : Occupy.State => match z with
    | .run (.done u) => Book.mk j u
    | _ => Book.mk [] []) (Slice.eval_run a rfl b)

def edits (t : Nat) (drop : Bool) (d : Book) (missing : List Nat) (f : Fields) :=
  let flags := d.keys.map fun x => decide (x ∉ missing)
  let start := Edits.State.mk .turn drop d.rev [] flags f
  (Slice.eval Edits.step (d.keys.length*(2*t+3)+2) start).data

theorem selected (drop : Bool) (j parent out : List Nat) (s : Map t) (f : Fields)
    (h : Agrees j parent out) :
    edits t drop (file j s) parent f =
      Edits.write drop s (j.filter fun x => decide (x ∉ out)) f := by
  let keep := fun x => decide (x ∉ out)
  have eq : (j.map fun x => decide (x ∉ parent)) = j.map keep := by
    apply List.map_congr_left
    intro x hx
    simp only [keep,h x hx]
  have a := Edits.pass drop s j keep f
  have le := (Edits.budget drop s j keep f).1
  simp only [edits,file,eq]
  exact congrArg Edits.State.data (Slice.eval_run a rfl le)

def arc (x y : Nat) (d : Book) (f : Fields) : Fields :=
  {f with tags := .arc::f.tags, slots := get y d ++ (get x d ++ f.slots)}

theorem endpoints (x y : Nat) (j : List Nat) (s : Map t) (f : Fields)
    (hx : x ∈ j) (hy : y ∈ j) :
    arc x y (file j s) f = Edits.arc (s x) (s y) f := by
  rw [arc,lookup _ _ _ hx,lookup _ _ _ hy]; rfl

end URMBitRun.Graph.Directory

#print axioms URMBitRun.Graph.Directory.lookup
#print axioms URMBitRun.Graph.Directory.inheritSlots
#print axioms URMBitRun.Graph.Directory.assigned
#print axioms URMBitRun.Graph.Directory.selected
#print axioms URMBitRun.Graph.Directory.endpoints
