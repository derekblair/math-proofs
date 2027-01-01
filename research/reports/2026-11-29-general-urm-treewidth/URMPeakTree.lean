import URMPeakNest

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident
open Stream.Returns (Head)
open Sequential.Serial.Memory.Frame (marks)
open Sequential.Serial.Ribbon.Spindle (cells)
open KeyBits Linker.Producer Emit.Feed.Peak

variable {b : ℕ} (m : ℕ) (a : Head) (i j : ℕ) (tape tail : Tree b → List Bool) (r : ℕ)

/-- Park one extra slot tape on a unary pass. Keep the initial
tag and both tapes on nodes which do not use either reader. -/
def localCut : Tree b → ℕ
  | .add _ c => b + unaryCut a i (marks b) (tape c)
  | .join l h => nestedCut a i j (marks b) (marks b) (tape l) (tape h)
  | _ => cells a+2*b

def treeCut : Tree b → ℕ
  | .empty => localCut a i j tape .empty
  | .add x c => max (treeCut c) (localCut a i j tape (.add x c))
  | .drop x c => max (treeCut c) (localCut a i j tape (.drop x c))
  | .edge x y k u w c => max (treeCut c) (localCut a i j tape (.edge x y k u w c))
  | .join l h => max (max (treeCut l) (treeCut h)) (localCut a i j tape (.join l h))

def activeLimit (b r : ℕ) := 2*b+2*(r+tableLimit b+loadLimit b)+1
def residentLimit (b r : ℕ) := 1+states b*(keyWidth b+1)+r
def resident (t : Tree b) := total (fun u => (tape u).length) t

variable (packed : ∀ u, tape u = TableTape.pack (keys m u) ++ tail u)
    (short : ∀ u, (tail u).length ≤ r) (ha : a.live.length = b)

include packed short in
theorem resident_le (t : Tree b) :
    resident tape t ≤ total (fun _ => 1) t * residentLimit b r := by
  unfold resident
  apply total_bound
  intro u
  have bound := (TableTape.lengths (keys m u) (rows_good m u)).1
  have len := Nat.mul_le_mul_right (keyWidth b+1) (rows_length m u)
  have rest := short u
  rw [packed u,List.length_append,residentLimit]
  omega

include packed short ha in
theorem local_le (t : Tree b) :
    localCut a i j tape t ≤ cells a+activeLimit b r := by
  unfold activeLimit
  cases t with
  | add x c =>
    rw [localCut,packed c]
    have cost := (children a ha m i j c c (tail c) (tail c)).1
    have small := short c
    omega
  | join l h =>
    rw [localCut,packed l,packed h]
    have cost := (children a ha m i j l h (tail l) (tail h)).2
    have left := short l
    have right := short h
    omega
  | empty | drop | edge => rw [localCut]; omega

include packed short ha in
theorem tree_le (t : Tree b) :
    treeCut a i j tape t ≤ cells a+activeLimit b r := by
  have bound := local_le m a i j tape tail r packed short ha
  induction t with
  | empty => exact bound _
  | add _ c ih | drop _ c ih | edge _ _ _ _ _ c ih =>
    rw [treeCut]
    exact max_le ih (bound _)
  | join l h il ir =>
    rw [treeCut]
    exact max_le (max_le il ir) (bound _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.resident_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.local_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.tree_le
