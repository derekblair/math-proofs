import URMDirectPark
import URMPeakTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker.Producer CodeGen.Roster.Resident
variable {b : ℕ}

/-- Number of simultaneously parked left tables, counting only
right descents through joins along a path. -/
def rightDepth : Tree b → ℕ
  | .empty => 0
  | .add _ t | .drop _ t | .edge _ _ _ _ _ t => rightDepth t
  | .join l r => max (rightDepth l) (rightDepth r+1)

def delay (m : ℕ) : Tree b → ℕ
  | .empty => 0
  | .add _ t | .drop _ t | .edge _ _ _ _ _ t => delay m t
  | .join l r => delay m l + delay m r + 2*oneWay (keys m l)

/-- Record the maximum live length at calls and returns. This
counts only the waiting bits, excluding transfer scratch. -/
structure Trail (b : ℕ) (s : List Bool) (p d : ℕ) where
  tape : List Bool
  work : ℕ
  high : ℕ
  restored : tape = s
  paid : work = p
  fits : high ≤ s.length + d*residentLimit b 0

def startTrail (b : ℕ) (s : List Bool) : Trail b s 0 0 :=
  ⟨s,0,s.length,rfl,rfl,by simp⟩

theorem saved_length (m : ℕ) (l : Tree b) {s : List Bool} (x : Saved (keys m l) s) :
    x.tape.length ≤ s.length + residentLimit b 0 := by
  have h := (TableTape.lengths (keys m l).reverse
    (fun u hu => rows_good m l u (List.mem_reverse.mp hu))).1
  rw [List.length_reverse] at h
  have len := Nat.mul_le_mul_right (KeyBits.keyWidth b+1) (rows_length m l)
  rw [x.stored,List.length_append,residentLimit]
  omega

def finishTrail (m : ℕ) (l r : Tree b) {s : List Bool}
    (p : Trail b s (delay m l) (rightDepth l))
    (x : Saved (keys m l) p.tape)
    (q : Trail b x.tape (delay m r) (rightDepth r))
    (y : Recovered (keys m l) p.tape) :
    Trail b s (delay m (.join l r)) (rightDepth (.join l r)) :=
  ⟨y.rest,p.work+q.work+x.work+y.work,max p.high q.high,y.restored.trans p.restored,
    by rw [p.paid,q.paid,x.paid,y.paid,delay]; omega,by
      have left := Nat.mul_le_mul_right (residentLimit b 0)
        (le_max_left (rightDepth l) (rightDepth r+1))
      have right := Nat.mul_le_mul_right (residentLimit b 0)
        (le_max_right (rightDepth l) (rightDepth r+1))
      rw [Nat.add_mul,one_mul] at right
      have h := saved_length m l x
      have len := congrArg List.length p.restored
      have hp := p.fits
      have hq := q.fits
      rw [rightDepth]
      omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.saved_length
