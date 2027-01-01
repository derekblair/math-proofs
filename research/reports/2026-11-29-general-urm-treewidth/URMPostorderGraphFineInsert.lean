import URMPostorderGraphMeasure
import URMPostorderGraphSplice

/-!
A collision transfers both payload stacks to the measuring comparator.
Only the dormant stacks remain in the insertion state. A first hit
cannot be followed by another collision in the same insertion.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.FineInsert
open Trial Script
variable {j R t n B : Nat} {x : Table} {branch : Keyed.Branch t j}

inductive State where
  | scan (s : Splice.State)
  | duel (s : Splice.State) (d : Measure.State)
  deriving DecidableEq, Repr

def parked (s : Splice.State) := {s with pc := .erase, payload := [], row := []}

def step : State → Option State
  | .scan s =>
    if s.pc = .compete then some (.duel (parked s) (Measure.start s.payload s.row))
    else (Splice.step (fun _ _ => []) s).map .scan
  | .duel s d => match Measure.step d with
    | some y => some (.duel s y)
    | none => match d with
      | .play (.done z) => some (.scan {s with payload := z})
      | _ => none

def cells : State → Nat
  | .scan s => 1+Splice.cells s
  | .duel s d => 1+Splice.cells s+Measure.cells d

def time (j R : Nat) := Splice.time j R + (Measure.time R+1)
def space (j R : Nat) := 1+Splice.space j R+Measure.space R

def credit (R : Nat) : Splice.Mode → Nat
  | .erase | .send | .data | .rewind | .done => 0
  | _ => Measure.time R+1

private theorem ordinary (s u : Splice.State) (ne : s.pc ≠ .compete)
    (e : Splice.step (Bitmap.compete R R) s = some u) :
    step (.scan s) = some (.scan u) ∧ credit R u.pc ≤ credit R s.pc := by
  have eq : Splice.step (fun _ _ => []) s = Splice.step (Bitmap.compete R R) s := by
    cases s with
    | mk pc => cases pc <;> first | rfl | exact absurd rfl ne
  refine ⟨by rw [step,ite_eq_right ne,eq,e]; rfl,?_⟩
  unfold Splice.step at e
  split at e <;> repeat' split at e
  all_goals cases e <;> simp only [credit, *,Nat.zero_le,Nat.le_refl]

private theorem expand {s u : Splice.State} (pos : 0 < R)
    (r : Run (Splice.checked (Bitmap.compete R R) R) s n u)
    (room : Splice.cells s + 2*n ≤ B) :
    ∃ m, m ≤ n+credit R s.pc ∧
      Span step cells (1+B+Measure.space R) (.scan s) m (.scan u) := by
  induction r with
  | nil => exact ⟨0,Nat.zero_le _,.stop (by rw [cells]; omega)⟩
  | @next s v u n e _ ih =>
    obtain ⟨a,b⟩ := Splice.growth _ _ _ _ e
    obtain ⟨m,le,q⟩ := ih (by omega)
    have small : cells (.scan s) ≤ 1+B+Measure.space R := by rw [cells]; omega
    by_cases hit : s.pc = .compete
    · simp only [Splice.checked,hit] at e
      split at e
      · rename_i fit
        have h := Measure.pass s.payload s.row pos fit.2.1 fit.2.2
        have z := h.lift (g := step) (space := cells) (limit := 1+B+Measure.space R)
          (State.duel (parked s))
          (by
            intro x hx
            simp only [cells,parked,Splice.cells,List.length_nil] at room ⊢
            omega)
          (by intro x y eq; simp only [step,eq])
        simp only [Splice.step,hit,Option.some.injEq] at a
        subst v
        simp only [credit] at le
        refine ⟨_,?_,.next small (by rw [step,ite_eq_left hit]) (z.append
          (.next (z.bound z.run (Nat.le_refl _)) rfl q))⟩
        simp only [hit,credit]
        omega
      · contradiction
    · obtain ⟨e',decr⟩ := ordinary s v hit a
      exact ⟨_,by omega,.next small e' q⟩

theorem pass (pos : 0 < R) (lim : Ledger.Limited (Bitmap.compete R R) branch R)
    (ok : Ledger.Packed j R x) (z : Keyed.Entry j) (len : z.2.length = R) :
    ∃ n, n ≤ time j R ∧ Span step cells (space j R)
      (.scan (Splice.start (Lookup.encode x) (word z.1) z.2)) n
      (.scan (Splice.finish (Lookup.encode (Keyed.insert j (Bitmap.compete R R)
        (Keyed.pack z) x)))) := by
  obtain ⟨n,le,room,h⟩ := Splice.trace lim ok z len
  obtain ⟨m,k,q⟩ := expand pos h room
  exact ⟨m,Nat.le_trans k (Nat.add_le_add_right le _),q⟩

end URMBitRun.Graph.FineInsert

#print axioms URMBitRun.Graph.FineInsert.step
#print axioms URMBitRun.Graph.FineInsert.pass
