import URMDecisionPair
import URMStorageUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {m : ℕ}

/-- Copies for the probe and for both subsequent switches are
disjoint. One pass sets positions, one clears them. -/
def stage (a q d : List Bool) : Pending × ℕ :=
  let i := portCopy a
  let j := portCopy q
  let k := portCopy d
  let h := portCopy j.kept
  let u := Shuttle.word .raiseBit i.kept j.made false
  let v := Shuttle.word .lowerBit i.made k.made false
  let w := portCopy v.bits
  (⟨h.made,w.made,u.bits,w.kept,h.kept,k.kept⟩,
    i.extra+j.extra+k.extra+h.extra+u.work+v.work+w.extra)

theorem stage_eq (a q d : Bus m) :
    stage (List.ofFn a) (List.ofFn q) (List.ofFn d) =
      (stageMasks (List.ofFn a) (List.ofFn q) (List.ofFn d),121*m+19) := by
  simp only [stage,stageMasks_eq,portCopy_eq,duplicate_eq,Shuttle.word_eq,pair_eq,expected,List.length_ofFn,
    forkFee,pairFee,gates]
  congr 1 <;> omega

def commit (v : Pending) (take : Bool) : (List Bool × List Bool) × ℕ :=
  let q := Shuttle.word (.switch take) v.yes v.oldQ false
  let d := Shuttle.word (.switch take) v.oldD v.no false
  ((q.bits,d.bits),q.work+d.work)

theorem commit_eq (a q d : Bus m) (take : Bool) :
    let v := stageMasks (List.ofFn a) (List.ofFn q) (List.ofFn d)
    commit v take = (commitMasks v take,34*m+4) := by
  dsimp only
  rw [commitMasks_eq,stageMasks_eq]
  simp only [commit,Shuttle.word_eq,pair_eq,expected,Pulse.update,pairFee,gates]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.stage_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.commit_eq
