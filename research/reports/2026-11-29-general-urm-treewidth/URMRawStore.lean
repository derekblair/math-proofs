import URMRawLatch
import URMSpindlePick

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

open Forest.Stream.Returns (Head)
open Spindle (Pack size linked pickCycle pickCycle_spec)

structure Held where
  data : Pack
  lock : Bool

def stash : Option (List Bool) → List Bool
  | none => []
  | some xs => xs.reverse

def matchesHit (v : Held) (d : ℕ) (h : Cursor) (old : Option (List Bool)) :=
  linked v.data d h (stash old) ∧ v.lock = old.isSome

def nextRow (b : Bool) (v : Held) : Held :=
  ⟨pickCycle (b && !v.lock) v.data,v.lock || b⟩

theorem stash_next (b : Bool) (old : Option (List Bool)) (xs : List Bool) :
    stash (keep b old xs) =
      (if b && !old.isSome then xs.reverse ++ stash old else stash old) ∧
    (old.isSome || b) = (keep b old xs).isSome := by
  cases b <;> cases old <;> simp [stash,keep]

theorem nextRow_spec (b : Bool) {v : Held} {d : ℕ} {h : Cursor}
    {old : Option (List Bool)} (ok : matchesHit v d h old) :
    let x := draw d h
    matchesHit (nextRow b v) d x.2 (keep b old (List.ofFn x.1)) ∧
    (nextRow b v).data.work ≤ v.data.work+(22*d+9) ∧
    size (nextRow b v).data ≤ size v.data+5*d := by
  obtain ⟨active,fee,space⟩ := pickCycle_spec (b && !v.lock) ok.1
  obtain ⟨eq,bit⟩ := stash_next b old (List.ofFn (draw d h).1)
  rw [← ok.2] at eq bit
  rw [← eq] at active
  exact ⟨⟨active,bit⟩,fee,space⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.stash_next
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.nextRow_spec
