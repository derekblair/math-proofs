import URMPostorderGraphSupport
import URMPostorderGraphLaunch

/-!
Run the label pass on the reader's own stacks. The endpoint, name,
row and scratch stacks are reused in place. Masks and scores, the
suffix and the stride are parked. All of them count towards storage.
-/
namespace URMBitRun.Graph.Index
open URMSeparator Trial Setup Clocks
variable {p w : Nat} {α : Type}

structure Aux (α : Type) where
  pc : Labels.Mode := .row
  rx : Word := []
  ry : Word := []
  dict : Dict.State := (.done,Probe.start 0 [] [])
  user : α
  deriving DecidableEq, Repr

def init (z : α) : Aux α := {user := z}

def cost (size : α → Nat) (a : Aux α) :=
  3+a.rx.length+a.ry.length+Dict.credit a.dict+size a.user

def load (s : S (Aux α)) : Labels.State :=
  let z := s.2.2.2.2.payload
  let c := s.2.2.2.1
  ⟨z.pc,s.1.todo,s.1.m,s.1.p,s.1.spent,c.x,c.y,z.rx,z.ry,z.dict⟩

def save (s : S (Aux α)) (r : Labels.State) : S (Aux α) :=
  let z := s.2.2.2.2
  ({s.1 with todo := r.m, m := r.n, p := r.p, spent := r.q},s.2.1,s.2.2.1,
    {s.2.2.2.1 with x := r.x, y := r.y},
    {z with payload := ⟨r.pc,r.rx,r.ry,r.dict,z.payload.user⟩})

def route (search : Planner (Aux α)) (s : S (Aux α)) : Option (S (Aux α)) :=
  let r := load s
  if r.pc = .done then search s else (Labels.step r).map (save s)

def embed (es : List (Row p w)) (tail : Word) (z : α) :=
  save (ready es tail (blank (init z)))

def indexed (es : List (Row p w)) (tail : Word) (z : α) :=
  embed es tail z (Labels.finish es)

def read (p : Nat) : Nat → Probe.Tape → List Nat
  | 0, _ => []
  | n+1, xs =>
    let x := ((xs.take p).map Prod.fst).reverse
    (top p x).toNat :: read p n (xs.drop p)

def vertices (s : S (Aux α)) :=
  let q := s.2.2.2.2.payload.dict.2
  read s.1.p q.todo q.input

theorem read_file (ds : List (BitVec p)) :
    read p ds.length (Dict.file ds) = ds.map BitVec.toNat := by
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    have one : top p ((Dict.entry x).map Prod.fst).reverse = x := by
      simpa [Dict.entry,Dict.copy,Function.comp_def] using top_word x []
    change read p (ds.length+1) (Dict.entry x ++ Dict.file ds) = _
    rw [read,List.take_left' (Dict.length_entry x),List.drop_left' (Dict.length_entry x),
      one,ih,List.map_cons]

theorem recover (es : List (Row p w)) (tail : Word) (z : α) :
    vertices (indexed es tail z) = Build.labels names es := by
  rw [← Labels.eq_labels]
  exact read_file _

/-- Substitution preserves both the successful guess and the entire
search tree, with the incident list now read from the counted tape. -/
theorem search_eq (es : List (Row p w)) (tail : Word) (z : α) :
    let s := indexed es tail z
    Build.search (Probe.adj p s.1.todo s.2.2.2.1) (vertices s) =
      Build.search (Build.graph names es) (Build.labels names es) := by
  intro s
  rw [recover]
  exact congrArg (fun f => Build.search f (Build.labels names es)) (Probe.adj_eq es)

def limit (N s Z : Nat) := 6*N+s+27+Z
def work (N : Nat) := 6*N*N+N

variable (search : Planner (Aux α)) (u : α → Nat) (z : α)
  (es : List (Row p w)) (tail : Word)

theorem populate :
    let N := (packet es).length
    ∃ n, n ≤ work N ∧
      Span (prep (Clocks.step (route search))) (Process.used (size (bits (cost u))))
        (limit N tail.length (u z)) (ready es tail (blank (init z))) n (indexed es tail z) := by
  intro N
  obtain ⟨n,le,r⟩ := Labels.budget es
  refine ⟨n,le,?_⟩
  apply r.lift (embed es tail z)
  · intro a h
    have parked : (columns es).required.length + (columns es).allowed.length +
        (columns es).score.length ≤ (payload es).length := by
      have e := column_length es
      unfold Columns.bits at e
      omega
    simp only [Process.used,Trial.live,Trial.cells,Trial.start,ones,Packet.cells,
      embed,save,ready,lift,Reader.finish,blank,init,size,bits,cost,Columns.bits,
      limit,N,packet,Packet.file,Packet.unary,Packet.stride,List.length_append,
      List.length_replicate,List.length_cons,List.length_nil,Labels.credit] at h ⊢
    omega
  · intro a b e
    have ne : a.pc ≠ .done := by intro eq; simp [Labels.step,eq] at e
    change (if a.pc = .done then _ else (Labels.step a).map _) = _
    rw [ite_eq_right ne,e]
    rfl

/-- Unconditional packet-to-dictionary prefix. No script or search
hypothesis is needed. The subsequent planner is never called. -/
theorem front (call : Handler (Client (Data (Aux α)))) :
    let N := (packet es).length
    ∃ n, n ≤ 7*N+3+work N ∧
      Span (run (blank (init z)) (Clocks.step (route search)) call)
        (Process.space (size (bits (cost u)))) (limit N tail.length (u z)+2)
        (input es tail) n (.setup (indexed es tail z)) := by
  intro N
  let M := limit N tail.length (u z)+2
  let f := run (blank (init z)) (Clocks.step (route search)) call
  let live := Process.space (size (bits (cost u)))
  obtain ⟨a,r⟩ := Setup.front (bits (cost u)) (blank (init z)) (Clocks.step (route search)) call es tail
  have first := r.lift (g := f) (space := live) (limit := M) id (by
    intro s h
    simp only [bits,blank,init,cost,Dict.credit,Probe.start,Probe.cells,List.length_nil] at h
    change Process.space _ s ≤ _
    unfold M limit N; omega) (fun _ _ e => e)
  obtain ⟨n,b,v⟩ := populate search u z es tail
  have second := v.lift (g := f) (space := live) (limit := M) Process.Phase.setup
    (fun _ h => Nat.add_le_add_right h 2) (by
      intro a b e; simp [f,run,Process.step,e])
  exact ⟨_,Nat.add_le_add a b,first.append second⟩

end URMBitRun.Graph.Index

#print axioms URMBitRun.Graph.Index.route
#print axioms URMBitRun.Graph.Index.read_file
#print axioms URMBitRun.Graph.Index.recover
#print axioms URMBitRun.Graph.Index.search_eq
#print axioms URMBitRun.Graph.Index.populate
#print axioms URMBitRun.Graph.Index.front
