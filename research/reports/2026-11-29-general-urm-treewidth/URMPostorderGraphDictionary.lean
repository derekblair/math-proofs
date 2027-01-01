import URMPostorderGraphAdjacency

/-!
Membership and first insertion on a counted tape of equal-width names.
Use two parallel copies per bit to reuse the pair probe unchanged.
The dictionary and query both have their LOW bit on top.
-/
namespace URMBitRun.Graph.Dict
open Trial

abbrev Name (p : Nat) := BitVec p
def copy (b : Bool) := (b,b)
variable {p : Nat}
def entry (x : Name p) := (word x).map copy
def file (xs : List (Name p)) := xs.flatMap entry

def insert (x : Name p) (xs : List (Name p)) := if x ∈ xs then xs else x::xs

theorem length_entry (x : Name p) : (entry x).length = p := by simp [entry,length_word]

theorem length_file (xs : List (Name p)) : (file xs).length = xs.length*p := by
  induction xs with
  | nil => simp [file]
  | cons x xs ih =>
    change (entry x ++ file xs).length = _
    rw [List.length_append,length_entry,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem entry_eq (x y : Name p) : entry x = entry y ↔ x = y := by
  constructor
  · intro e
    have inv (z : Name p) : top p ((entry z).map Prod.fst).reverse = z := by
      simpa [entry,copy,Function.comp_def] using top_word z []
    rw [← inv x,e,inv]
  · exact congrArg _

inductive Mode where
  | probe | turn | store | done
  deriving DecidableEq, Repr

abbrev State := Mode × Probe.State

def step : State → Option State
  | (.probe,s) =>
    match Probe.step s with
    | some t => some (.probe,t)
    | none => some (.turn,s)
  | (.turn,s) => match s.query with
    | b::bs => some (.turn,{s with query := bs, tmp := b::s.tmp})
    | [] => some (.store,{s with todo := if s.seen then s.todo else s.todo+1})
  | (.store,s) => match s.tmp with
    | b::bs => some (.store,{s with tmp := bs, input := if s.seen then s.input else b::s.input})
    | [] => some (.done,{s with pc := .row, seen := false})
  | (.done,_) => none

/-- Reserve one count mark until the end of the reverse pass. -/
def credit (s : State) := Probe.cells s.2 + 2 + match s.1 with
  | .probe | .turn => 1
  | _ => 0

theorem conserve (s t : State) (e : step s = some t) : credit t ≤ credit s := by
  obtain ⟨pc,s⟩ := s
  cases pc with
  | probe =>
    simp only [step] at e
    split at e
    · rename_i u h
      cases e
      rw [credit,credit,Probe.conserve _ _ h]
      exact Nat.le_refl _
    · cases e; exact Nat.le_refl _
  | done => contradiction
  | turn | store =>
    simp only [step] at e
    split at e <;> cases e <;> simp only [credit,Probe.cells, *,List.length_cons,List.length_nil]
    all_goals first | omega | (split <;> try simp only [List.length_cons]) <;> omega

private theorem turn (n : Nat) (q tmp xs : Probe.Tape) (b : Bool) :
    Run step (.turn,⟨.done,n,0,q,tmp,xs,[],true,b⟩) (q.length+1)
      (.store,⟨.done,if b then n else n+1,0,[],q.reverse ++ tmp,xs,[],true,b⟩) := by
  induction q generalizing tmp with
  | nil => exact .one rfl
  | cons a q ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

private theorem store (n : Nat) (tmp xs : Probe.Tape) (b : Bool) :
    Run step (.store,⟨.done,n,0,[],tmp,xs,[],true,b⟩) (tmp.length+1)
      (.done,Probe.start n [] (if b then xs else tmp.reverse ++ xs)) := by
  induction tmp generalizing xs with
  | nil => cases b <;> exact .one rfl
  | cons a tmp ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    cases b <;> exact .next rfl (ih _)

def time (d p : Nat) := Probe.time d p + 2*p + 3
def idle (xs : List (Name p)) := Probe.start xs.length [] (file xs)

theorem update (x : Name p) (xs : List (Name p)) :
    Run step (.probe,Probe.start xs.length (entry x) (file xs)) (time xs.length p)
      (.done,idle (insert x xs)) := by
  let b := decide (x ∈ xs)
  have r := Probe.probe (xs.map entry) (entry x) (by
    intro q h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    rw [length_entry,length_entry])
  have eq : (xs.map entry).any (fun y => decide (y = entry x)) = b := by
    apply Bool.eq_iff_iff.mpr
    simp [b,List.any_eq_true,entry_eq]
  rw [eq,List.length_map,length_entry,← List.flatMap_def] at r
  have test := r.lift (g := step) (space := fun _ => 0) (limit := 0)
    (fun s => (Mode.probe,s)) (fun _ _ => Nat.le_refl _) (by
      intro s t e; simp [step,e])
  have a := turn xs.length (entry x) [] (file xs) b
  rw [length_entry,List.append_nil] at a
  have c := store (if b then xs.length else xs.length+1) (entry x).reverse (file xs) b
  rw [List.reverse_reverse,List.length_reverse,length_entry] at c
  rw [show time xs.length p = Probe.time xs.length p + (p+1+(p+1)+1) by unfold time; omega]
  have final := test.run.append (.next (by simp [step,Probe.finish,Probe.step,file]) (a.append c))
  by_cases h : x ∈ xs
  · simpa only [insert,h,b,decide_true,ite_true,idle,file] using final
  · simpa only [insert,h,b,decide_false,Bool.false_eq_true,ite_false,idle,file,List.length_cons,List.flatMap_cons]
      using final

end URMBitRun.Graph.Dict

#print axioms URMBitRun.Graph.Dict.length_file
#print axioms URMBitRun.Graph.Dict.entry_eq
#print axioms URMBitRun.Graph.Dict.step
#print axioms URMBitRun.Graph.Dict.conserve
#print axioms URMBitRun.Graph.Dict.update
