import URMPostorderGraphReadout
import URMPostorderGraphLedger

/-!
Relate a root probe to the uncollected proposals of that command.
Competition is ordered, need not be associative and may return the
empty word. Only the fixed-width corollary assumes any length law.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Readout
open Trial Script
open Script.Keyed (Entry pack Best Branch put)
variable {σ β : Type} {j p w t v : Nat}

def vote (best : Best) (q : BitVec j) (x : Entry j) (a : Option Word) : Option Word :=
  if x.1 = q then some (a.elim x.2 (best x.2)) else a

def contest (best : Best) (q : BitVec j) (xs : List (Entry j)) :=
  xs.foldr (vote best q) none

theorem find_put (best : Best) (q : BitVec j) (x : Entry j) (ys : List (Entry j)) :
    find q (put best x ys) = vote best q x (find q ys) := by
  induction ys with
  | nil => simp [put,find,vote]
  | cons y ys ih =>
    rw [put]
    by_cases eq : x.1 = y.1
    · rw [ite_eq_left eq]
      by_cases hit : y.1 = q <;> simp [find,vote,eq,hit]
    · rw [ite_eq_right eq,find,ih,find]
      by_cases hit : y.1 = q
      · have ne : x.1 ≠ q := fun h => eq (h.trans hit.symm)
        simp [vote,ne,hit]
      · rw [ite_eq_right hit,ite_eq_right hit]

theorem find_collect (best : Best) (q : BitVec j) (xs : List (Entry j)) :
    find q (xs.foldr (put best) []) = contest best q xs := by
  unfold contest
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,find_put,ih,List.foldr_cons]

theorem absent (best : Best) (q : BitVec j) (xs : List (Entry j)) :
    contest best q xs = none ↔ ∀ x ∈ xs, x.1 ≠ q := by
  unfold contest
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons,vote]
    by_cases e : x.1 = q <;> simp [e,ih]

variable (best : Best) (branch : Branch t j) (h : Nat)

/-- Only the root's raw proposals. Each child has already been
collected according to its own script. -/
def offers (d : Code p w t) : List (Entry j) :=
  let a := Keyed.rules best branch
  match d with
  | .leaf => raw h dummy dummy (branch .leaf)
  | .add _ i u => raw h (table a h u) dummy (branch (.one (.add i)))
  | .drop _ i u => raw h (table a h u) dummy (branch (.one (.drop i)))
  | .edge e i k u => raw h (table a h u) dummy (branch (edge i k e))
  | .join l r => raw h (table a h l) (table a h r) (branch .join)

theorem root_table (d : Code p w t) :
    table (Keyed.rules best branch) h d =
      ((offers best branch h d).foldr (put best) []).map pack := by
  cases d <;> rw [table,combine,Keyed.packed,offers] <;> exact Keyed.collect_eq best _

def answer (q : BitVec j) (v : Nat) (d : Code p w t) :=
  reply v (contest best q (offers best branch h d))

/-- Access only the saved stack inside the final client. The supplied
query and width are the physical key word and a unary padding clock. -/
def prepare (c : Handoff.ClientOf σ (Commit.Store β)) (q : Word) (v : Nat) : Option State :=
  match (Handoff.expose c).data with
  | some (.ready u) => some (start u.saved q v)
  | _ => none

theorem root (q : BitVec j) (v : Nat) (d : Code p w t) (saved : Word) :
    let x := table (Keyed.rules best branch) h d
    let c := Handoff.pack (σ := σ) saved (Commit.result (σ := β) w (([] : List (Cmd t)),[x]) [])
    let z := finish [] (answer best branch h q v d)
    ∃ n y, prepare c (word q) v = some y ∧
      n ≤ time v j (Switch.size x) x.length ∧
      Span step cells (space v j (Switch.size x) 0) y n z ∧ step z = none := by
  intro x c z
  have eq : prepare c (word q) v = some (start (Switch.stash x ++ []) (word q) v) := rfl
  obtain ⟨n,le,r,e⟩ := pass q v ((offers best branch h d).foldr (put best) []) []
  refine ⟨n,_,eq,?_⟩
  dsimp only [x,z,answer]
  rw [root_table,List.length_map,← find_collect]
  exact ⟨le,r,e⟩

private def Fixed (v : Nat) (xs : List (Entry j)) := ∀ x ∈ xs, x.2.length = v

private theorem emitted (ok : Ledger.Limited best branch v) (d : Code p w t) :
    Fixed v (offers best branch h d) := by
  have each (c : Cmd t) (l r : Table) : Fixed v (raw h l r (branch c)) := by
    intro z m
    simp only [raw,List.mem_flatMap,List.mem_filterMap] at m
    obtain ⟨x,_,y,_,i,_,e⟩ := m
    exact ok.offer c x y i z e
  cases d <;> exact each _ _ _

private theorem collected (ok : Ledger.Limited best branch v) (xs : List (Entry j)) (hw : Fixed v xs) :
    Fixed v (xs.foldr (put best) []) := by
  have packed : Ledger.Packed j v ((xs.foldr (put best) []).map pack) := by
    induction xs with
    | nil => exact Ledger.vacant
    | cons x xs ih =>
      rw [List.foldr_cons,← Keyed.insert_eq]
      exact Ledger.insert ok (ih fun _ m => hw _ (List.mem_cons_of_mem _ m))
        x (hw _ List.mem_cons_self)
  have decode (ys : List (Entry j)) : (ys.map pack).map (Keyed.read j) = ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,List.map_cons,Keyed.roundtrip,ih]
  obtain ⟨ys,e,_,fit⟩ := packed
  have eq := congrArg (List.map (Keyed.read j)) e
  rw [decode,decode] at eq
  rw [eq]
  exact fit

private theorem sizes (q : BitVec j) (xs : List (Entry j)) (hw : Fixed v xs) :
    Switch.size (xs.map pack) = xs.length*(j+v+1) ∧
    (reply v (find q xs)).length = v+1 := by
  induction xs with
  | nil => simp [Switch.size,Lookup.encode,reply,payload,find]
  | cons x xs ih =>
    obtain ⟨cost,out⟩ := ih (fun _ m => hw _ (List.mem_cons_of_mem _ m))
    have a := hw x List.mem_cons_self
    constructor
    · simp only [Switch.size,Lookup.encode,List.map_cons,List.flatMap_cons,Lookup.frame,
        List.length_append,List.length_map,List.length_reverse,List.length_cons,List.length_nil,
        pack,length_word,Nat.succ_mul,a] at cost ⊢
      omega
    · rw [find]
      split
      · simp [reply,payload,a]
      · exact out

theorem formatted (q : BitVec j) (d : Code p w t) (ok : Ledger.Limited best branch v) :
    let x := table (Keyed.rules best branch) h d
    x.length ≤ 2^j ∧ Switch.size x = x.length*(j+v+1) ∧
      (answer best branch h q v d).length = v+1 := by
  intro x
  refine ⟨Fits.bound _ _ _ (Keyed.fits best branch h d),?_⟩
  dsimp only [x,answer]
  rw [root_table,List.length_map,← find_collect]
  exact sizes q _ (collected best branch ok _ (emitted best branch h ok d))

end URMBitRun.Graph.Readout

#print axioms URMBitRun.Graph.Readout.find_put
#print axioms URMBitRun.Graph.Readout.find_collect
#print axioms URMBitRun.Graph.Readout.absent
#print axioms URMBitRun.Graph.Readout.root_table
#print axioms URMBitRun.Graph.Readout.prepare
#print axioms URMBitRun.Graph.Readout.root
#print axioms URMBitRun.Graph.Readout.formatted
