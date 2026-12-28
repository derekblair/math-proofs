import URMRelayBlock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing
open Memory.Frame (marks)

/-- Observe only the elementary selectors, following the same
successive decks as the arithmetic sweep. The empty suffix still
reads both files once for the terminal pin. -/
def count : List Bool → Deck → ℕ
  | [], x => terminalActions x
  | _::bs, x => blockActions x+count bs (Decision.Sieve.stepBoth x).1

theorem count_paid (bs f : List Bool) (x : Deck) (p : ℕ) :
    x.files.work+count bs x ≤
      (terminal (Decision.Sieve.sweep bs f x p).1.2).result.files.work := by
  induction bs generalizing f x p with
  | nil => exact terminal_paid x
  | cons b bs ih =>
    let y := Decision.Sieve.stepBoth x
    rw [count,← Nat.add_assoc]
    exact (Nat.add_le_add_right (step_paid x) _).trans (ih (b::f) y.1 (p+y.2))

/-- From j existing registers and r further blocks the bank is
scanned 3r+1 times. The two register scans per block, followed by
one final scan, visit (2r+1)j+r² registers in all. -/
def maxActions (n m j r : ℕ) :=
  let v := (2*r+1)*j+r*r
  32*((3*r+1)*bankSize n m+v*cellBits n m)+9*((3*r+1)*m+v)+15*r+6

theorem count_le {n m j : ℕ} {x : Deck} {s : HeadTape.Stage}
    (ok : Fits x n m j s) (bs : List Bool) :
    count bs x ≤ maxActions n m j bs.length := by
  induction bs generalizing j x s with
  | nil => simpa [count,maxActions] using terminal_bound ok
  | cons b bs ih =>
    have tail := ih (j:=j+1) (x:=stepDeck x) (s:=HeadTape.cycle n m j s) (stepDeck_spec ok).1
    simp only [count,Decision.Sieve.stepBoth_eq,List.length_cons]
    exact (Nat.add_le_add (block_bound ok) tail).trans (le_of_eq (by unfold maxActions; ring))

def onSolve (u : Kit) (t b : List Bool) := count u.steps (startDeck u t b)

theorem solve_paid (u : Kit) (t b : List Bool) :
    onSolve u t b ≤ (Decision.Sieve.play u t b).1.2.storage := by
  have h := count_paid u.steps [] (startDeck u t b) 0
  simp only [onSolve,Decision.Sieve.play,report,Exit.work]
  omega

theorem max_le (n m r : ℕ) : maxActions n m 0 r ≤ reserve n m r := by
  have h := (offers_le n m r).2
  simp only [maxActions,mul_zero,zero_add,reserve,readCost,HeadTape.offers] at h ⊢
  omega

/-- Both bounds concern the elementary actions of the very same
pin calls. Their work is already in the storage ledger. -/
def Accounted (n m r : ℕ) (u : Kit) (t b : List Bool) :=
  onSolve u t b ≤ (Decision.Sieve.play u t b).1.2.storage ∧
    onSolve u t b ≤ maxActions n m 0 r ∧ maxActions n m 0 r ≤ reserve n m r

theorem accounted (n m r : ℕ) (t b : List Bool) :
    Accounted n m r (kit n m r) t b := by
  refine ⟨solve_paid _ _ _,?_,max_le n m r⟩
  have h := count_le (startDeck_spec n m t b).1 (marks r)
  rw [Extent.marks_length] at h
  exact h

/-- Any banks at the screened call count fit the session bill.
The bound needs no restriction on the selected rows or hits. -/
theorem batch_bound {m : ℕ} (B n g : ℕ) (s : Dense.Streams m) (banks : List (List Bool))
    (calls : banks.length = if (HeadTape.screen g s.input false).1 then 0 else m+1) :
    (banks.map (onSolve (kit n m s.steps) s.tape)).sum ≤ Ribbon.price B n g s := by
  have h (xs : List (List Bool)) :
      (xs.map (onSolve (kit n m s.steps) s.tape)).sum ≤ xs.length*maxActions n m 0 s.steps := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (accounted n m s.steps s.tape b).2.1
  refine (h banks).trans ?_
  rw [calls]
  have first := max_le n m s.steps
  have later : maxActions n m 0 s.steps ≤ probeReserve n m s.steps :=
    first.trans (Nat.le_add_right _ _)
  have probes := Nat.mul_le_mul_left m later
  cases bad : (HeadTape.screen g s.input false).1 with
  | true => simp [bad]
  | false =>
    simp only [Ribbon.price,bad,Bool.false_eq_true,if_false,Nat.succ_mul]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.count_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.count_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.solve_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.max_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.accounted
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.batch_bound
