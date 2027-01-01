import URMDispatchHeader
import URMDispatchMarked
import URMStreamTagReserve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open Linker Linker.Producer KeyBits.Canon
variable {b k : ℕ}

def rawTests (m : ℕ) (t : Tree b) :=
  marked b false (pile (rawStates m t) [false]).1

def bothTests (us : List (State b)) :=
  marked b true (TableTape.pack us ++ []) + marked b true (TableTape.pack us.reverse ++ [])

theorem rawTests_eq (m : ℕ) (t : Tree b) :
    rawTests m t = (rawStates m t).length*(2*depth b) := by
  rw [rawTests,raw_pile _ (Raw.labels_good m t),marked,add_zero]

theorem bothTests_eq (m : ℕ) (t : Tree b) :
    bothTests (keys m t) = (keys m t).length*(4*depth b) :=
  child_scan (keys m t) (rows_good m t) []

theorem scans_eq (m : ℕ) (t : Tree b) :
    Child.scans m bothTests t = Child.scans m List.length t * (4*depth b) := by
  cases t <;> simp only [Child.scans,bothTests_eq,zero_mul,add_mul,mul_assoc]

/-- A list's contribution includes every payload, even when its
key is equal to a previous one. The caller can supply dirty scratch. -/
theorem header_charge (us : List (Payload b)) (l r tail : List Bool) :
    header b l r ((Template.series (Template.payloadField b)).write us ++ tail) =
      (us.map (fun _ => 2*depth b)).sum := by
  rw [header_eq]
  simp

theorem script_eq (n m : ℕ) (o : Outline b k) :
    Tags.scriptCharge (fun _ => 2*depth b) (description n m o) =
      total (rawTests m) (openTree o) := by
  apply Tags.description_charge
  intro t
  rw [← raw_payloads,rawTests_eq]
  simp

def emitted (m : ℕ) (t : Tree b) := total (fun c => (rawStates m c).length) t
def scanned (m : ℕ) (t : Tree b) := total (Child.scans m List.length) t

def tests (n m : ℕ) (o : Outline b k) :=
  let t := openTree o
  total (rawTests m) t + total (Child.scans m bothTests) t +
    Tags.scriptCharge (fun _ => 2*depth b) (description n m o)

theorem tests_eq (n m : ℕ) (o : Outline b k) :
    tests n m o = (emitted m (openTree o) + scanned m (openTree o)) * (4*depth b) := by
  have raw : (rawTests m : Tree b → ℕ) =
      fun c => (rawStates m c).length*(2*depth b) := funext (rawTests_eq m)
  have child : (Child.scans m bothTests : Tree b → ℕ) =
      fun c => Child.scans m List.length c * (4*depth b) := funext (scans_eq m)
  simp only [tests,script_eq,raw,child,Child.total_mul,emitted,scanned]
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.rawTests_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.bothTests_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.scans_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.header_charge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.script_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.tests_eq
