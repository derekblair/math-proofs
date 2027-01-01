import MathProofs.HasseJump.ExpressionPower

/-! # Numerical synthesis at the least successful palette

The fallback palette is an actual upper bound. The scan may therefore
leave its last test to the pass that writes the answer.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (seek nextGuess)

def wins (d : Bool) (P : Poset) (k : ℕ) := decide (0 < (probe d P.code k).length)

def winner (d : Bool) (P : Poset) := seek (wins d P) (P.code.N+1) 0

def synthesize (d : Bool) (P : Poset) : Source :=
  let k := winner d P
  (k,P.code.N,(probe d P.code k).getD 0 [])

variable {P : Poset} {d : Bool} {G : Fin P.code.N → Fin P.code.N → Prop} [DecidableRel G]

theorem wins_eq (g : Reflects d P.code G) (k : ℕ) :
    wins d P k = (search d G k).isSome := by
  rw [wins,probe_eq g]
  cases search d G k <;> rfl

theorem winner_eq (g : Reflects d P.code G) : winner d P = least d G := by
  have eq (fuel lo : ℕ) : seek (wins d P) fuel lo = first d G lo fuel := by
    induction fuel generalizing lo with
    | zero => rfl
    | succ fuel ih => rw [seek,first,wins_eq g,ih]
  exact eq _ _

theorem synthesize_eq (g : Reflects d P.code G) : synthesize d P = minimum d G := by
  simp only [synthesize,winner_eq g,probe_eq g,minimum]
  cases search d G (least d G) <;> rfl

theorem directed_eq (p : Poset) :
    winner true p = directedWidth p ∧ synthesize true p = directedTape p :=
  ⟨winner_eq (P := p) (reflects_true p.code),synthesize_eq (P := p) (reflects_true p.code)⟩

theorem cover_eq (p : Poset) :
    winner false p = coverWidth p ∧ synthesize false p = coverTape p := by
  letI : DecidableRel (und (Covers p.code.rel)) := undDecidable _
  exact ⟨winner_eq (P := p) (reflects_false p.code),synthesize_eq (P := p) (reflects_false p.code)⟩

private theorem success (g : Reflects d P.code G) (h : Admits d G (winner d P)) :
    wins d P (winner d P) = true := by
  rw [wins_eq g]
  cases e : search d G (winner d P) with
  | none => exact ((search_none.mp e) h).elim
  | some t => rfl

theorem winner_spec (mode : Bool) (p : Poset) :
    winner mode p ≤ p.code.N+1 ∧ wins mode p (winner mode p) = true := by
  cases mode with
  | true =>
    have eq := (directed_eq p).1
    exact ⟨eq.le.trans (directed_spec p).1,
      success (P := p) (reflects_true p.code) (((directed_spec p).2.1 _).mpr eq.ge)⟩
  | false =>
    letI : DecidableRel (und (Covers p.code.rel)) := undDecidable _
    have eq := (cover_eq p).1
    exact ⟨eq.le.trans (cover_spec p).1,
      success (P := p) (reflects_false p.code) (((cover_spec p).2.1 _).mpr eq.ge)⟩

abbrev Tick := Poset × ℕ × ℕ

theorem tick_time (M : CostModel) (mode : Bool) :
    Within M (fun q : Tick => capacity q.1.code.N q.2.1 + csize q)
      (fun q => nextGuess (wins mode q.1) q.2.1) := by
  have k : PTS M fun q : Tick => q.2.1 := PTS.snd.fst'
  have p : PTS M fun q : Tick => q.1.code := PTS.fst.comp pts_posetCode
  have trial := probe_time mode p k
  have choose : PTS M fun z : ℕ × List Tape =>
      nextGuess (fun _ => decide (0 < z.2.length)) z.1 := by
    refine (PTS.cond' (PTS.lt' (PTS.const 0) (PTS.length' PTS.snd)) PTS.fst
      (PTS.fst.add (PTS.const 1))).of_eq fun z => ?_
    unfold nextGuess
    cases decide (0 < z.2.length) <;> rfl
  have arg : Within M (fun q : Tick => capacity q.1.code.N q.2.1 + csize q) (fun q => q.2.1) :=
    Within.of_pts k (fun _ => Nat.le_add_left _ _)
  exact (arg.pair trial).post choose

theorem winner_time (M : CostModel) (mode : Bool) :
    ∃ t, M.Runs (winner mode) t ∧
      PolyIn t (fun p => capacity p.code.N (winner mode p) + winner mode p + csize p) :=
  seek_cost (ok := wins mode) (stop := winner mode) (budget := fun p => capacity p.code.N)
    ((pts_posetCode.comp pts_N).add (PTS.const 1)) (fun p => (winner_spec mode p).2)
    (fun _ _ _ h => capacity_mono h) (tick_time M mode).1

end HasseJump.Clique.Search.Coded
