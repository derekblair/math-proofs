import URMDirectMoves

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

/-- Keep the maximum waiting length at calls and returns separate
from the maximum across the two transfer interfaces at each join. -/
structure Trail (b : ℕ) (s : List Bool) (p d : ℕ) where
  tape : List Bool
  work : ℕ
  high : ℕ
  moves : ℕ
  restored : tape = s
  paid : work = p
  base : s.length ≤ high
  fits : high ≤ s.length + d*residentLimit b 0
  movesFit : moves ≤ high + activeLimit b 0

def startTrail (b : ℕ) (s : List Bool) : Trail b s 0 0 :=
  ⟨s,0,s.length,0,rfl,rfl,le_rfl,by simp,Nat.zero_le _⟩

theorem saved_length (m : ℕ) (l : Tree b) {s : List Bool} (x : Saved (keys m l) s) :
    x.tape.length ≤ s.length + residentLimit b 0 := by
  have h := (TableTape.lengths (keys m l).reverse
    (fun u hu => rows_good m l u (List.mem_reverse.mp hu))).1
  rw [List.length_reverse] at h
  have len := Nat.mul_le_mul_right (KeyBits.keyWidth b+1) (rows_length m l)
  rw [x.stored,List.length_append,residentLimit]
  omega

/-- The recovered rows reproduce the original left source, so
the two observations need no saved copy of that source. -/
theorem join_moves (m : ℕ) (l r : Tree b) {s : List Bool}
    (p : Trail b s (delay m l) (rightDepth l))
    (x : Saved (keys m l) p.tape)
    (q : Trail b x.tape (delay m r) (rightDepth r))
    (y : Recovered (keys m l) p.tape) (rs : Source (keys m r)) :
    max (max p.moves q.moves) (moveCut b y.rows.val.val rs.val.val q.tape p.tape) ≤
      max p.high q.high + activeLimit b 0 := by
  have h := moveCut_le m l r y.rows rs q.tape p.tape (q.restored.trans x.stored)
  have len := congrArg List.length p.restored
  have base := p.base
  have left := p.movesFit
  have right := q.movesFit
  omega

def finishTrail (m : ℕ) (l r : Tree b) {s : List Bool}
    (p : Trail b s (delay m l) (rightDepth l))
    (x : Saved (keys m l) p.tape)
    (q : Trail b x.tape (delay m r) (rightDepth r))
    (y : Recovered (keys m l) p.tape) (rs : Source (keys m r)) :
    Trail b s (delay m (.join l r)) (rightDepth (.join l r)) :=
  ⟨y.rest,p.work+q.work+x.work+y.work,max p.high q.high,
    max (max p.moves q.moves) (moveCut b y.rows.val.val rs.val.val q.tape p.tape),
    y.restored.trans p.restored,by rw [p.paid,q.paid,x.paid,y.paid,delay]; omega,
    p.base.trans (le_max_left _ _),by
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
      omega,join_moves m l r p x q y rs⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.saved_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.join_moves
