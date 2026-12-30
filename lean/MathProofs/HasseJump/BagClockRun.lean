import MathProofs.HasseJump.BagClockTape

/-! # Charging the simulation for all ticks of a numerical clock

No transition bound is a hypothesis. The maximum increase per tick
depends only on the finite program, even on an arbitrary configuration.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Clock
open HasseTreedepth Param Transfer.Traversal

def start (bits : List Bool) : Config := (2,[],bits)

def run (p : Program) (ticks : ℕ) (bits : List Bool) : Config :=
  (step p)^[ticks] (start bits)

def accepts (p : Program) (ticks : ℕ) (bits : List Bool) : Bool :=
  decide ((run p ticks bits).1 = 1)

theorem run_size (p : Program) (ticks : ℕ) (bits : List Bool) :
    csize (run p ticks bits) ≤ csize (start bits) + ticks * growth p := by
  induction ticks with
  | zero => simp [run]
  | succ j ih =>
    have eq : run p (j+1) bits = step p (run p j bits) :=
      Function.iterate_succ_apply' _ _ _
    rw [eq,Nat.succ_mul,← Nat.add_assoc]
    exact (step_size _ _).trans (Nat.add_le_add_right ih _)

theorem stable (p : Program) (j : ℕ) (bits : List Bool)
    (stop : (run p j bits).1 ≤ 1) (extra : ℕ) :
    run p (j + extra) bits = run p j bits := by
  induction extra with
  | zero => rfl
  | succ i ih =>
    rw [Nat.add_succ]
    change (step p)^[j+i+1] (start bits) = _
    rw [Function.iterate_succ_apply']
    change step p (run p (j+i) bits) = _
    rw [ih,halted _ _ stop]

variable {M : CostModel}

theorem pts_run (p : Program) :
    PTS M fun q : ℕ × List Bool => run p q.1 q.2 := by
  have init : PTS M fun q : ℕ × List Bool => start q.2 :=
    (PTS.const (2 : ℕ)).pair ((PTS.const ([] : List Bool)).pair PTS.snd)
  have tick : PTS M fun z : Unit × Config × ℕ => step p z.2.1 :=
    PTS.snd.fst'.comp (pts_step p)
  have ticks : PolyIn (fun q : ℕ × List Bool => q.1) csize :=
    PolyIn.self.mono fun q => (Nat.le_succ _).trans (csize_fst_le q)
  have loop : PTS M fun q : ℕ × List Bool =>
      (List.range q.1).foldl (fun a _ => step p a) (start q.2) := by
    refine pts_foldl_gen tick (PTS.const ()) init (PTS.range' PTS.fst)
      (init.2.add (ticks.mul (PolyIn.const (growth p)))) ?_
    intro q j _
    rw [fold_ticks,List.length_take,List.length_range]
    exact (run_size p _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _)
  exact loop.of_eq fun q => by rw [fold_ticks,List.length_range,run]

theorem pts_accepts (p : Program) :
    PTS M fun q : ℕ × List Bool => accepts p q.1 q.2 :=
  PTS.eq' (pts_run p).fst' (PTS.const 1)

end HasseJump.Frontier.Exact.Incidence.Coded.Clock
