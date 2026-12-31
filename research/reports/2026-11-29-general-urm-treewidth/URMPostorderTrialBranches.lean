import URMPostorderTrialAction
import URMPostorderGraphCollect

/-!
The two alternatives of an edge instruction, in the order used by
right insertion. The caller supplies the finished result of passing
an inactive edge and the optional results of both forest scans.
The guards, operand holes and proposal padding are handled here.
-/
namespace URMBitRun.Trial.Branches
open Graph.Script

variable {α : Type} {j h t : Nat}

def resolve (pass : α) (scan : Bool → Option α) : Edge.Action → Option α
  | .vacant => none
  | .pass => some pass
  | .unselected => scan false
  | .selected => scan true

/-- Ordinary list recurrence. A forbidden edge can still require the
first scan. A failed first scan does not block a successful second one. -/
def alternatives (c : Action.Layout) (d : Row.Fields) (pass : α)
    (scan : Bool → Option α) : List α :=
  (if c.required then none else if d.active && d.other then scan false else some pass).toList ++
  (if c.allowed ∧ (d.active && d.other) ∧ (!d.covered && !d.taken) ∧ d.rank = d.second
    then scan true else none).toList

def proposal (c : Action.Layout) (d : Row.Fields) (pass : α)
    (scan : Bool → Option α) (i : Nat) :=
  resolve pass scan (Edge.classify (Action.facts c d) i 0)

private theorem pair (f : Nat → Option α) (n : Nat) (le : 2 ≤ n)
    (empty : ∀ i, 2 ≤ i → f i = none) :
    (List.range n).filterMap f = (f 0).toList ++ (f 1).toList := by
  have pad : ((List.range (n-2)).map (2 + ·)).filterMap f = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact empty _ (by omega)
  rw [← Nat.add_sub_of_le le, List.range_add, List.filterMap_append, pad, List.append_nil]
  rw [show List.range 2 = [0,1] by rfl]
  cases h0 : f 0 <;> cases h1 : f 1 <;> simp [h0,h1]

/-- Equality of lists preserves multiplicity even when the two
successful proposals give identical rows. -/
theorem ordered (pos : 0 < h) (c : Action.Layout) (d : Row.Fields) (pass : α)
    (scan : Bool → Option α) :
    (List.range (2^h)).filterMap (proposal c d pass scan) = alternatives c d pass scan := by
  have le : 2 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ h from pos)
  have empty (i : Nat) (hi : 2 ≤ i) : proposal c d pass scan i = none := by
    simp [proposal,Edge.classify,Action.facts,show i ≠ 0 by omega,show i ≠ 1 by omega,resolve]
  rw [pair _ _ le empty,alternatives]
  congr 1
  · cases hr : c.required <;> cases ha : (d.active && d.other) <;>
      simp [proposal,Edge.classify,Action.facts,hr,ha,resolve]
  · simp only [proposal,Edge.classify,Action.facts,decide_eq_true_eq]
    simp
    split <;> rfl

variable (c : Action.Layout) (describe : Word → Row.Fields)
  (pass : Word → α) (scan : Word → Bool → Option α)

def offer (x _y : Word) := proposal c (describe x) (pass x) (scan x)

def rows (xs : Table) :=
  xs.flatMap fun x => alternatives c (describe x) (pass x) (scan x)

/-- The action recorded by the reusable worker selects exactly the
grid proposal. The singleton right table accounts for all dummy misses. -/
theorem request (xs : Table) (w : Word) (len : w.length = j+(j+h)) :
    let q := Reuse.ask xs dummy (Fields.read j h w)
    (q.left.bind fun x => resolve (pass x) (scan x) (Action.result c describe q)) =
      grid j h xs dummy (offer c describe pass scan) (value w) := by
  rw [← Fields.lookup j h xs dummy _ w len]
  dsimp only [Reuse.ask,Action.result]
  cases xs[value (Fields.read j h w).left]? <;>
    cases dummy[value (Fields.read j h w).right]? <;> rfl

theorem raw_eq (pos : 0 < h) (xs : Table) :
    raw h xs dummy (offer c describe pass scan) = rows c describe pass scan xs := by
  simp only [raw,dummy,List.flatMap_cons,List.flatMap_nil,List.append_nil,offer,ordered pos,rows]

theorem bound (pos : 0 < h) (xs : Table) :
    (raw h xs dummy (offer c describe pass scan)).length ≤ 2*xs.length := by
  rw [raw_eq c describe pass scan pos]
  unfold rows
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have small : (alternatives c (describe x) (pass x) (scan x)).length ≤ 2 := by
      rw [alternatives,List.length_append]
      exact Nat.add_le_add Option.length_toList_le Option.length_toList_le
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- At a unary edge command, first-hit collection uses the ordinary
branch order. The rule on other commands is unrestricted. -/
theorem combine_eq (pos : 0 < h) (xs : Table) (i k : Fin (t+1)) (weight : Int)
    (keep : Word → Keyed.Entry j) (finish : Word → Bool → Option (Keyed.Entry j))
    (best : Keyed.Best) (branch : Keyed.Branch t j)
    (rule : branch (.one (.edge i k c.required c.allowed weight)) =
      offer c describe keep finish) :
    combine (Keyed.rules best branch) h (.one (.edge i k c.required c.allowed weight)) xs dummy =
      ((rows c describe keep finish xs).foldr (Keyed.put best) []).map Keyed.pack := by
  rw [combine,Keyed.packed,rule,raw_eq c describe keep finish pos]
  exact Keyed.collect_eq best _

end URMBitRun.Trial.Branches

#print axioms URMBitRun.Trial.Branches.ordered
#print axioms URMBitRun.Trial.Branches.request
#print axioms URMBitRun.Trial.Branches.raw_eq
#print axioms URMBitRun.Trial.Branches.bound
#print axioms URMBitRun.Trial.Branches.combine_eq
