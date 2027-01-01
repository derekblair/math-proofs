import URMPostorderGraphDictionary
import URMPostorderTrialLookup

/-!
Stream a framed query tape against one counted dictionary of names.
A delimiter pays for each answer, including queries of width zero.
Discard each restored query, retain the dictionary and finally turn
the output so answers appear in the original query order.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.BatchProbe
open Trial (Word)
open Trial.Lookup (Tape)
variable {p : Nat}

inductive State where
  | load (xs : Tape) (s : Probe.State) (a : Word)
  | probe (xs : Tape) (s : Probe.State) (a : Word)
  | erase (xs : Tape) (s : Probe.State) (a : Word)
  | turn (s : Probe.State) (a b : Word)
  | done (s : Probe.State) (b : Word)
  deriving DecidableEq, Repr

def mark (neg seen : Bool) := if neg then !seen else seen

def step (neg : Bool) : State → Option State
  | .load (some b::xs) s a => some (.load xs {s with query := Dict.copy b::s.query} a)
  | .load (none::xs) s a => some (.probe xs s a)
  | .load [] s a => some (.turn s a [])
  | .probe xs s a => match Probe.step s with
    | some z => some (.probe xs z a)
    | none => some (.erase xs s (mark neg s.seen::a))
  | .erase xs s a => match s.query with
    | _::bs => some (.erase xs {s with query := bs} a)
    | [] => some (.load xs {s with pc := .row, seen := false} a)
  | .turn s (x::xs) a => some (.turn s xs (x::a))
  | .turn s [] a => some (.done s a)
  | .done .. => none

def cells : State → Nat
  | .load xs s a | .erase xs s a => 4+2*xs.length+Probe.cells s+a.length
  | .probe xs s a => 4+2*xs.length+Probe.cells s+a.length+1
  | .turn s a b => 4+Probe.cells s+a.length+b.length
  | .done s b => 4+Probe.cells s+b.length

theorem conserve (neg : Bool) (x y : State) (e : step neg x = some y) : cells y ≤ cells x := by
  cases x with
  | probe xs s a =>
    cases h : Probe.step s with
    | none =>
      simp only [step,h,Option.some.injEq] at e
      subst y
      exact Nat.le_refl _
    | some z =>
      simp only [step,h,Option.some.injEq] at e
      subst y
      rw [cells,cells,Probe.conserve _ _ h]
      exact Nat.le_refl _
  | load xs s a =>
    cases xs with
    | nil => cases e; simp [cells]
    | cons b bs =>
      cases b <;> cases e <;> simp only [cells,Probe.cells,List.length_cons] <;> omega
  | erase xs s a =>
    simp only [step] at e
    split at e <;> cases e <;>
      simp only [cells,Probe.cells, *,List.length_cons,List.length_nil] <;> omega
  | turn s a b =>
    cases a <;> cases e <;> simp only [cells,List.length_cons,List.length_nil] <;> omega
  | done => contradiction

def queries (xs : List (BitVec p)) := Trial.Lookup.encode (xs.map word)

theorem length (xs : List (BitVec p)) : (queries xs).length = xs.length*(p+1) := by
  induction xs with
  | nil => simp [queries,Trial.Lookup.encode]
  | cons x xs ih =>
    change (Trial.Lookup.frame (word x) ++ queries xs).length = _
    rw [List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp [Trial.Lookup.frame,length_word,Nat.add_comm]

def start (xs ys : List (BitVec p)) := State.load (queries xs) (Dict.idle ys) []
def answers (neg : Bool) (xs ys : List (BitVec p)) :=
  xs.map fun x => mark neg (decide (x ∈ ys))

def time (n m p : Nat) := n*(Probe.time m p+2*p+4)+2
def space (n m p : Nat) := 4+2*(n*(p+1))+(m+2*(m*p)+5)

variable (neg : Bool)

private theorem load (bs : Word) (xs : Tape) (a : Word) (k : Nat) (q f : Probe.Tape) :
    Run (step neg) (.load (bs.map some ++ none::xs) (Probe.start k q f) a) (bs.length+1)
      (.probe xs (Probe.start k (bs.reverse.map Dict.copy ++ q) f) a) := by
  induction bs generalizing q with
  | nil => exact .one rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
    exact .next rfl (ih _)

private theorem erase (xs : Tape) (a : Word) (k : Nat) (q f : Probe.Tape) (b : Bool) :
    Run (step neg) (.erase xs (Probe.finish k q f b) a) (q.length+1)
      (.load xs (Probe.start k [] f) a) := by
  induction q with
  | nil => exact .one rfl
  | cons _ _ ih => exact .next rfl ih

private theorem one (x : BitVec p) (ys : List (BitVec p)) (xs : Tape) (a : Word) :
    let y := mark neg (decide (x ∈ ys))
    Run (step neg) (.load (Trial.Lookup.frame (word x) ++ xs) (Dict.idle ys) a)
      (Probe.time ys.length p+2*p+3) (.load xs (Dict.idle ys) (y::a)) := by
  intro y
  have l := load neg (word x).reverse xs a ys.length [] (Dict.file ys)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,length_word] at l
  have r := Probe.probe (ys.map Dict.entry) (Dict.entry x) (by
    intro q h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rw [Dict.length_entry,Dict.length_entry])
  have eq : (ys.map Dict.entry).any (fun u => decide (u = Dict.entry x)) =
      decide (x ∈ ys) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,Dict.entry_eq]
  rw [eq,List.length_map,Dict.length_entry,← List.flatMap_def] at r
  have b := r.lift (g := step neg) (space := fun _ => 0) (limit := 0)
    (fun s => State.probe xs s a) (fun _ _ => Nat.le_refl _) (by
      intro s z h; simp only [step,h])
  have e := erase neg xs (y::a) ys.length (Dict.entry x) (Dict.file ys) (decide (x ∈ ys))
  rw [Dict.length_entry] at e
  rw [Trial.Lookup.frame,List.append_assoc,List.singleton_append,
    show Probe.time ys.length p+2*p+3 = p+1+Probe.time ys.length p+(p+1+1) by omega]
  exact (l.append b.run).append (.next rfl e)

private theorem sweep (xs ys : List (BitVec p)) (a : Word) :
    Run (step neg) (.load (queries xs) (Dict.idle ys) a)
      (xs.length*(Probe.time ys.length p+2*p+3))
      (.load [] (Dict.idle ys) ((answers neg xs ys).reverse ++ a)) := by
  induction xs generalizing a with
  | nil => simp only [List.length_nil,Nat.zero_mul]; exact .nil _
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length * _)]
    have r := one neg x ys (queries xs) a
    simp only [answers,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact r.append (ih _)

private theorem turn (s : Probe.State) (a b : Word) :
    Run (step neg) (.turn s a b) (a.length+1) (.done s (a.reverse ++ b)) := by
  induction a generalizing b with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

theorem pass (xs ys : List (BitVec p)) :
    Span (step neg) cells (space xs.length ys.length p) (start xs ys)
      (time xs.length ys.length p) (.done (Dict.idle ys) (answers neg xs ys)) := by
  have a := sweep neg xs ys []
  rw [List.append_nil] at a
  have b := turn neg (Dict.idle ys) (answers neg xs ys).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,
    show (answers neg xs ys).length = xs.length from List.length_map _] at b
  have r := a.append (.next rfl b)
  have fee : time xs.length ys.length p =
      xs.length*(Probe.time ys.length p+2*p+3)+(xs.length+1+1) := by
    unfold time
    rw [show Probe.time ys.length p+2*p+4 = (Probe.time ys.length p+2*p+3)+1 from rfl,
      Nat.mul_succ]
    omega
  rw [fee]
  have bounded {s z : State} {n B : Nat} (h : Run (step neg) s n z) (le : cells s ≤ B) :
      Span (step neg) cells B s n z := by
    induction h with
    | nil => exact .stop le
    | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve neg _ _ e) le))
  exact bounded r (by simp [start,cells,Dict.idle,Probe.start,Probe.cells,space,
    length,Dict.length_file])

end URMBitRun.Graph.BatchProbe

#print axioms URMBitRun.Graph.BatchProbe.step
#print axioms URMBitRun.Graph.BatchProbe.conserve
#print axioms URMBitRun.Graph.BatchProbe.length
#print axioms URMBitRun.Graph.BatchProbe.pass
