import MathProofs.HasseJump.ExpressionExteriorMinimum
import MathProofs.HasseJump.ExpressionExteriorTrial

/-! # Uniform cost of choosing the palette, including the final tape -/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (nextGuess)

private abbrev Tick := Input × ℕ × ℕ

variable (d : Bool) (M : CostModel)

private theorem tick_time :
    Within M (fun q : Tick => volume q.2.1 + csize q)
      (fun q => nextGuess (stop d q.1) q.2.1) := by
  have k : PTS M fun q : Tick => q.2.1 := PTS.snd.fst'
  have p : PTS M fun q : Tick => q.1.1 := PTS.fst.fst'
  have tr := trial_time d p PTS.fst.snd' k
  have top := PTS.le' (((p.comp pts_posetCode).comp pts_N).add (PTS.const 1)) k
  have choose : PTS M fun z : (ℕ × Bool) × List Tape =>
      nextGuess (fun _ => decide (0 < z.2.length) || z.1.2) z.1.1 := by
    have hit : PTS M fun z : (ℕ × Bool) × List Tape => decide (0 < z.2.length) || z.1.2 :=
      (PTS.lt' (PTS.const 0) (PTS.length' PTS.snd)).or' PTS.fst.snd'
    refine (PTS.cond' hit PTS.fst.fst' (PTS.fst.fst'.add (PTS.const 1))).of_eq fun z => ?_
    unfold nextGuess
    cases (decide (0 < z.2.length) || z.1.2) <;> rfl
  have arg : Within M (fun q : Tick => volume q.2.1 + csize q)
      (fun q => (q.2.1,decide (q.1.1.code.N+1 ≤ q.2.1))) :=
    Within.of_pts (k.pair top) (fun _ => Nat.le_add_left _ _)
  exact (arg.pair tr).post choose

private theorem last_time :
    Within M (fun q : Input × ℕ => volume q.2 + csize q)
      (fun q => (q.2,q.1.1.code.N,(trial d q.1.1 q.1.2 q.2).getD 0 [])) := by
  have p : PTS M fun q : Input × ℕ => q.1.1 := PTS.fst.fst'
  have k : PTS M fun q : Input × ℕ => q.2 := PTS.snd
  have tr := trial_time d p PTS.fst.snd' k
  have head := k.pair ((p.comp pts_posetCode).comp pts_N)
  have output : PTS M fun u : (ℕ × ℕ) × List Tape => (u.1.1,u.1.2,u.2.getD 0 []) :=
    PTS.fst.fst'.pair (PTS.fst.snd'.pair (PTS.getD' PTS.snd (PTS.const 0) []))
  have arg : Within M (fun q : Input × ℕ => volume q.2 + csize q)
      (fun q => (q.2,q.1.1.code.N)) := Within.of_pts head (fun _ => Nat.le_add_left _ _)
  exact (arg.pair tr).post output

def effort (q : Input) := volume (winner d q) + csize q

theorem time : Within M (effort d) (solve d) := by
  have start : Within M (effort d) (fun q => q) :=
    Within.of_pts PTS.ident (fun _ => Nat.le_add_left _ _)
  have n : PTS M fun q : Input => q.1.code.N+1 :=
    ((PTS.fst.comp pts_posetCode).comp pts_N).add (PTS.const 1)
  have k : PolyIn (winner d) (effort d) :=
    (start.post n).2.mono fun q => (stopped d q).1.trans (by simp)
  have power : PolyIn (fun q => volume (winner d q)) (effort d) :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  obtain ⟨t,scan,pt⟩ := Coded.seek_cost (ok := stop d) (stop := winner d)
    (budget := fun _ => volume) n (fun q => (stopped d q).2) (fun _ => volume_mono)
    (tick_time d M).1
  have hit : Within M (effort d) (winner d) := by
    refine ⟨⟨t,scan,PolyIn.comp (f := id) pt ((power.add k).add start.2)⟩,?_⟩
    exact (k.add (PolyIn.const 1)).mono fun q => by rw [csize_nat]
  have input := start.pair hit
  exact input.comp (last_time d M) (power.add input.2)

def problem : Parameterized where
  I := Input
  size := csize
  param := winner d

theorem fpt : ∃ t, M.Runs (solve d) t ∧
    FPTBound (problem d) (fun q => t q + csize (solve d q)) := by
  obtain ⟨⟨t,run,a⟩,b⟩ := time d M
  obtain ⟨C,e,le⟩ := a.add b
  refine ⟨t,run,fun k => C * (volume k+1)^e,e,?_⟩
  change ∀ q : Input, t q + csize (solve d q) ≤ C * (volume (winner d q)+1)^e * (csize q+1)^e
  intro q
  rw [Nat.mul_assoc,← mul_pow]
  refine (le q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  rw [effort,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

end HasseJump.Clique.Search.Exterior
