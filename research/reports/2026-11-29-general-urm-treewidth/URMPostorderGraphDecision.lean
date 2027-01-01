import URMPostorderGraphResponse
import URMPostorderGraphFeasible

/-!
A single ordinary matching feasibility program. The root table has
at most one row, and payloads are empty. A saved row starts with a
row delimiter, distinct from the end of an empty table. Inspect that
one symbol in place, with no externally supplied width or padding.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Decision
open URMSeparator Trial Script Width Feasible
variable {p w : Nat}

def family : Uniform.Family := fun t => Ordinal.branch (format t 0) (algebra t)

def best : Keyed.Best := fun _ _ => []

def step := Response.core best (Uniform.compile family)

abbrev State := Respond.Phase Response.Front Uniform.State

def flag : State → Bool
  | .solve (_,c) => match (Handoff.expose c).data with
    | some (.ready s) => match s.saved with
      | some none::_ => true
      | _ => false
    | _ => false
  | _ => false

theorem indicator (w t : Nat) (tail : Word) (x : Table) :
    flag (.solve (Trial.start 0 (total (t+1)),
      Respond.desk Response.Front Uniform.State tail w t x)) = !x.isEmpty := by
  have form (a : Word) (xs : Table) :
      (Lookup.encode (a::xs)).reverse.head? = some none := by
    induction xs generalizing a with
    | nil => simp [Lookup.encode,Lookup.frame]
    | cons b xs ih =>
      have eq : Lookup.encode (a::b::xs) = Lookup.frame a ++ Lookup.encode (b::xs) := rfl
      rw [eq,List.reverse_append,List.head?_append,ih]
      rfl
  cases x with
  | nil => rfl
  | cons a xs =>
    change (match ((Lookup.encode (a::xs)).reverse.map some ++ [none]) ++ [] with
      | some none::_ => true
      | _ => false) = true
    have q := form a xs
    cases h : (Lookup.encode (a::xs)).reverse with
    | nil => rw [h] at q; contradiction
    | cons x ys =>
      rw [h] at q
      cases Option.some.inj q
      rfl

theorem run (es : List (Row p w)) (tail : Word) :
    ∃ n z, n ≤ Response.time es tail 0 ∧ Run step (Setup.input es tail) n z ∧
      step z = none ∧ (flag z = true ↔ ∃ pick, Degree.Matching pick es) ∧
      ∀ i s, Run step (Setup.input es tail) i s →
        i ≤ n ∧ Process.space Response.charge s ≤ Response.peak es tail 0 := by
  let t := width es
  have lim : Ledger.Limited best (family t) 0 := Ordinal.limited (format t 0) (algebra t)
  have ok := Uniform.compiled family t
  obtain ⟨n,le,r,fit⟩ := Session.execute Routed.writer es tail (Routed.produces es tail) lim
    (Uniform.computes lim ok w (tree es).nodes (Tape.file (tree es)).length)
  refine ⟨n,_,le,r,rfl,?_,fit⟩
  let root := table (Keyed.rules best (family t)) (proposal (t+1)) (tree es)
  have eq : root = (project (Degree.run Degree.required (tree es))).map (Typed.row (codec t 0)) := by
    have a : Typed.solve (algebra t) (tree es) = project (Degree.run Degree.required (tree es)) :=
      tables (Slots.number_ok names (Build.group names es).2.2)
    rw [← a]
    exact Typed.tables (Ordinal.laws (format t 0) (algebra t) (fits t _)) (tree es)
  change flag (.solve (Trial.start 0 (total (t+1)),
    Respond.desk Response.Front Uniform.State tail.reverse w t root)) = true ↔ _
  rw [indicator,eq,← Degree.feasible es]
  unfold project
  split <;> simp_all only [List.map_cons,List.map_nil,List.isEmpty_cons,List.isEmpty_nil,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,iff_self]

end URMBitRun.Graph.Decision

#print axioms URMBitRun.Graph.Decision.step
#print axioms URMBitRun.Graph.Decision.indicator
#print axioms URMBitRun.Graph.Decision.run
