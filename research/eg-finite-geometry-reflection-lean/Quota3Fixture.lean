
import ReplayCertificate
namespace TriangleLift.Reflection.Quota3Fixture

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev V := Fin 26
def adjRows : V → List V := ![[1,2,3],
  [0,9,10],
  [0,15,16],
  [0,4,17],
  [3,5],
  [4,6],
  [5,7],
  [6,8],
  [7,9,25],
  [1,8,18],
  [1,11,22],
  [10,12],
  [11,13],
  [12,14],
  [13,15],
  [2,14],
  [2,17],
  [3,16],
  [9,19,23],
  [18,20],
  [19,21],
  [20,22],
  [10,21],
  [18,24],
  [23,25],
  [8,24]]
def exactAdj (x y : V) : Prop := y ∈ adjRows x
instance : DecidableRel exactAdj := fun x y => inferInstanceAs (Decidable (y ∈ adjRows x))

theorem adjSym : ∀ x y : V, exactAdj x y → exactAdj y x := by decide
theorem adjNoLoops : ∀ x : V, ¬ exactAdj x x := by decide

def core : SimpleGraph V where
  Adj := exactAdj
  symm := ⟨fun {x y} => adjSym x y⟩
  loopless := ⟨adjNoLoops⟩

instance : DecidableRel core.Adj := fun x y => inferInstanceAs (Decidable (exactAdj x y))

def mark (v : V) : Bool := ([10,18,23,24,25] : List V).contains v

def portRows : V → List (V × Fin 3) := ![[(1,0),(2,0),(3,0)],
  [(0,0),(9,0),(10,0)],
  [(0,0),(15,0),(16,0)],
  [(0,0),(4,0),(17,0)],
  [(3,0),(5,0)],
  [(4,0),(6,0)],
  [(5,0),(7,0)],
  [(6,0),(8,0)],
  [(7,0),(9,0),(25,0)],
  [(1,0),(8,0),(18,0)],
  [(1,0),(11,1),(22,2)],
  [(10,0),(12,0)],
  [(11,0),(13,0)],
  [(12,0),(14,0)],
  [(13,0),(15,0)],
  [(2,0),(14,0)],
  [(2,0),(17,0)],
  [(3,0),(16,0)],
  [(9,0),(19,1),(23,2)],
  [(18,0),(20,0)],
  [(19,0),(21,0)],
  [(20,0),(22,0)],
  [(10,0),(21,0)],
  [(18,0),(24,1)],
  [(23,0),(25,1)],
  [(8,0),(24,1)]]
def port (v w : V) : Fin 3 := ((portRows v).lookup w).getD 0

-- This follows the actual pre-H4 patch history, including two length-two seams.
def certificate : Certificate 26 where
  base := [0,1,9,8,7,6,5,4,3]
  steps := [
    ⟨[0,1,10,11,12,13,14,15,2],0,1,[]⟩,
    ⟨[0,2,16,17,3],2,3,[0]⟩,
    ⟨[1,9,18,19,20,21,22,10],9,10,[1]⟩,
    ⟨[8,9,18,23,24,25],8,18,[9]⟩ ]
  exponent := 5

theorem accepted : accept core mark port certificate = true := by decide

theorem verified_cycle :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph core mark port).Adj W ∧ W.length=32 :=
  (accept_sound core mark port certificate accepted).2


theorem replay_summary :
    (replay core mark (seed mark certificate.base) certificate.steps).map
      (fun s => (s.length,s.marks)) = some (23,5) := by decide

theorem wrong_exponent_rejected :
    accept core mark port { certificate with exponent := 4 } = false := by decide

theorem wrong_overlap_rejected :
    accept core mark port { certificate with steps := certificate.steps.take 3 ++
      [⟨[8,9,18,23,24,25],8,18,[]⟩] } = false := by decide

def explicitCycle : List (V × Fin 3) := [(2,0),(15,0),(14,0),(13,0),(12,0),(11,0),(10,1),(10,0),(10,2),(22,0),(21,0),(20,0),(19,0),(18,1),(18,0),(18,2),(23,0),(23,2),(23,1),(24,0),(24,2),(24,1),(25,1),(25,0),(8,0),(7,0),(6,0),(5,0),(4,0),(3,0),(17,0),(16,0)]

instance : DecidableRel (truncatedGraph core mark port).Adj := fun x y =>
  inferInstanceAs (Decidable
    ((x.1 = y.1 ∧ mark x.1 = true ∧ x.2 ≠ y.2) ∨
      (core.Adj x.1 y.1 ∧ x.2 = port x.1 y.1 ∧ y.2 = port y.1 x.1)))

theorem explicit_cycle :
    CycleWord (truncatedGraph core mark port).Adj explicitCycle ∧ explicitCycle.length=32 := by
  exact ⟨cycleOK_sound _ _ (by decide),by decide⟩

#print axioms accepted
#print axioms explicit_cycle
#print axioms verified_cycle
end TriangleLift.Reflection.Quota3Fixture

