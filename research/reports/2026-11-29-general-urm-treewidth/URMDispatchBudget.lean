import URMDispatchTraffic
import URMForestFramePrepare

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open Linker Linker.Producer URMTreewidth
variable {b k : ℕ}

def visits (m : ℕ) (t : Tree b) := total (localVisits (base m : Word m)) t

theorem counts_le (m : ℕ) (t : Tree b) :
    emitted m t ≤ visits m t ∧ scanned m t + (keys m t).length ≤ 2*visits m t :=
  ⟨Child.total_le _ _ (Raw.emissions_visits m) t,Child.scans_visits m t⟩

/-- Keep the empty-right case. A left table need not be paid
for by visits at the join itself. -/
theorem tests_le (n m : ℕ) (o : Outline b k) :
    tests n m o ≤ visits m (openTree o) * (12*depth b) := by
  obtain ⟨e,s⟩ := counts_le m (openTree o)
  have count : emitted m (openTree o) + scanned m (openTree o) ≤
      visits m (openTree o) * 3 := by omega
  rw [tests_eq]
  exact (Nat.mul_le_mul_right _ count).trans (le_of_eq (by ring))

theorem ports_le (m : ℕ) (t : Tree b) :
    portWork m t ≤ visits m t * (10*CodeGen.rowLimit b) := by
  obtain ⟨e,s⟩ := counts_le m t
  have count : emitted m t + 2*scanned m t ≤ visits m t * 5 := by omega
  exact (portWork_le m t).trans ((Nat.mul_le_mul_right _ count).trans (le_of_eq (by ring)))

def perVisit (b : ℕ) := 36*depth b + 10*CodeGen.rowLimit b

/-- One test plus a read and head advance at each selected bit.
Reserve one site per decision or entry in each of the two trees. -/
def work (n m : ℕ) (o : Outline b k) :=
  2*footprint (depth b) + (3*tests n m o + portWork m (openTree o))

def limit (b N : ℕ) :=
  2*(side b * (side b * 2)) + N*perVisit b * 2^attemptBits b

theorem work_le (n m : ℕ) (o : Outline b k) :
    work n m o ≤ limit b (total (fun _ => 1) (openTree o)) := by
  have v : visits m (openTree o) ≤ total (fun _ => 1) (openTree o) * 2^attemptBits b :=
    (visits_bound (base m : Word m) (openTree o)).trans
      (Nat.mul_le_mul_left _ (attempts_power b))
  apply Nat.add_le_add (Nat.mul_le_mul_left 2 (footprint_limit b))
  calc
    _ ≤ 3*(visits m (openTree o) * (12*depth b)) +
        visits m (openTree o) * (10*CodeGen.rowLimit b) :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 (tests_le n m o)) (ports_le m (openTree o))
    _ = visits m (openTree o) * perVisit b := by unfold perVisit; ring
    _ ≤ _ := (Nat.mul_le_mul_right _ v).trans (le_of_eq (by ring))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def price (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let x := Allocation.namedInput B td a Q D
  let q := Fintype.card V
  let N := td.nodeCount
  let m := td.introEdges.card
  let o := (readOutline t (Nat.log 2 q) N (slotInput t N q x).1).value
  work (Nat.log 2 m + 1 + B) m o

theorem price_le (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    price t B td a Q D ≤ limit (t+1) td.nodeCount := by
  rw [← decoded_nodes valid B a Q D]
  exact work_le _ _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.counts_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.tests_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.ports_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.work_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.price_le
