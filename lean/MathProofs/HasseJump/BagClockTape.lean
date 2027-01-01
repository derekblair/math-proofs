import MathProofs.HasseJump.TraversalCost

/-! # A finite transition table on one binary tape

The head reads the first bit of the right stack. The nearest cell
to the left is first on the left stack. Missing cells are blank.
The two entries of a row correspond to false and true, respectively.
States zero and one are absorbing. State two is the initial state.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Clock
open HasseTreedepth Param Transfer.Traversal

/-- Next state, bit written, move right (true) or left (false). -/
abbrev Action := ℕ × Bool × Bool
abbrev Program := List (Action × Action)
abbrev Config := ℕ × List Bool × List Bool

def reject : Action := (0,false,false)

def read (p : Program) (s : Config) : Action :=
  let row := p.getD s.1 (reject,reject)
  bif s.2.2.getD 0 false then row.2 else row.1

def move (a : Action) (s : Config) : Config :=
  let l := s.2.1
  let r := s.2.2.tail
  bif a.2.2 then (a.1,a.2.1 :: l,r)
  else (a.1,l.tail,l.getD 0 false :: a.2.1 :: r)

def step (p : Program) (s : Config) : Config :=
  if s.1 ≤ 1 then s else move (read p s) s

theorem halted (p : Program) (s : Config) (stop : s.1 ≤ 1) :
    step p s = s := if_pos stop

variable {M : CostModel}

theorem pts_read (p : Program) : PTS M (read p) := by
  have row : PTS M fun s : Config => p.getD s.1 (reject,reject) :=
    PTS.getD' (PTS.const p) PTS.fst (reject,reject)
  exact PTS.cond' (PTS.getD' PTS.snd.snd' (PTS.const 0) false) row.snd' row.fst'

theorem pts_step (p : Program) : PTS M (step p) := by
  have a := pts_read (M := M) p
  have l : PTS M fun s : Config => s.2.1 := PTS.snd.fst'
  have r : PTS M fun s : Config => s.2.2.tail := pts_tail PTS.snd.snd' false
  have right := a.fst'.pair ((PTS.cons' a.snd'.fst' l).pair r)
  have left := a.fst'.pair ((pts_tail l false).pair
    (PTS.cons' (PTS.getD' l (PTS.const 0) false) (PTS.cons' a.snd'.fst' r)))
  exact PTS.ite (PTS.le' PTS.fst (PTS.const 1)).1 PTS.ident
    (PTS.cond' a.snd'.snd' right left)

private theorem tail_size (l : List Bool) : csize l.tail ≤ csize l := by
  cases l with
  | nil => exact le_rfl
  | cons x xs =>
    rw [List.tail_cons,csize_cons]
    omega

theorem read_size (p : Program) (s : Config) :
    csize (read p s) ≤ csize p + csize (reject,reject) := by
  let row := p.getD s.1 (reject,reject)
  have h : csize row ≤ csize p + csize (reject,reject) := csize_getD_le _ _ _
  unfold read
  cases s.2.2.getD 0 false
  · exact (csize_fst_le row).trans h
  · exact (csize_snd_le row).trans h

theorem move_size (a : Action) (s : Config) :
    csize (move a s) ≤ csize s + (csize a + 6) := by
  have l := tail_size s.2.1
  have r := tail_size s.2.2
  have b := csize_bool_le (s.2.1.getD 0 false)
  have c := csize_bool_le a.2.1
  change csize (move a s) ≤ csize (s.1,s.2.1,s.2.2) + (csize (a.1,a.2.1,a.2.2) + 6)
  unfold move
  cases a.2.2 <;> simp only [Bool.cond_true,Bool.cond_false,csize_prod,csize_cons] <;> omega

def growth (p : Program) := csize p + csize (reject,reject) + 6

theorem step_size (p : Program) (s : Config) :
    csize (step p s) ≤ csize s + growth p := by
  unfold step
  split
  · exact Nat.le_add_right _ _
  · exact (move_size _ _).trans (Nat.add_le_add_left (Nat.add_le_add_right
      (read_size p s) 6) _)

end HasseJump.Frontier.Exact.Incidence.Coded.Clock
