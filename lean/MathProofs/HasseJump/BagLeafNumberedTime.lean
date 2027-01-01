import MathProofs.HasseJump.BagLeafNumbered
import MathProofs.HasseJump.TraversalCost

/-! # Polynomial machine time for the whole numbered closure

The input contains the alternatives, the numerical identifiers and
the round budget. Every intermediate list is projected from this
input, including on malformed rule tables and cyclic dependencies.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
open HasseTreedepth Param
open Transfer (pts_member)
open Transfer.Traversal (fold_ticks)

variable {M : CostModel}

theorem step_size (T : Table) (prev : List ℕ) : csize (step T prev) ≤ csize T := by
  induction T with
  | nil => exact le_rfl
  | cons q T ih =>
    unfold step at ih ⊢
    rw [List.filter_cons,csize_cons]
    split
    · rw [List.map_cons,csize_cons]
      have := csize_fst_le q
      omega
    omega

theorem evaluate_size (T : Table) (d : ℕ) : csize (evaluate T d) ≤ csize T := by
  cases d with
  | zero => cases T <;> simp [evaluate]
  | succ d =>
    rw [evaluate,Function.iterate_succ_apply']
    exact step_size _ _

theorem pts_accepts : PTS M fun q : List ℕ × Line => accepts q.1 q.2 := by
  have ok : PTS M fun q : (List ℕ × Line) × List ℕ =>
      q.2.all fun j => decide (j ∈ q.1.1) :=
    pts_allB PTS.snd (pts_member PTS.fst.fst'.fst' PTS.snd)
  exact (pts_member PTS.fst PTS.snd.fst').or' (pts_anyB PTS.snd.snd' ok)

theorem pts_step : PTS M fun q : Table × List ℕ => step q.1 q.2 := by
  have test : PTS M fun q : (Table × List ℕ) × Line => accepts q.1.2 q.2 :=
    (PTS.fst.snd'.pair PTS.snd).comp pts_accepts
  exact PTS.map₂ (F := fun _ (q : Line) => q.1)
    (PTS.filter₂ (P := fun q : Table × List ℕ => accepts q.2) PTS.fst test) PTS.snd.fst'

theorem pts_evaluate : PTS M fun q : Table × ℕ => evaluate q.1 q.2 := by
  have tick : PTS M fun q : Table × List ℕ × ℕ => step q.1 q.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp pts_step
  have loop : PTS M fun q : Table × ℕ =>
      (List.range q.2).foldl (fun s _ => step q.1 s) ([] : List ℕ) := by
    have size : PolyIn (fun q : Table × ℕ => csize q.1) csize :=
      PolyIn.self.mono fun q => csize_fst_le q
    refine pts_foldl_gen tick PTS.fst (PTS.const []) (PTS.range' PTS.snd) size ?_
    intro q j _
    change csize (((List.range q.2).take j).foldl (fun acc _ => step q.1 acc) []) ≤ csize q.1
    rw [fold_ticks]
    exact evaluate_size _ _
  exact loop.of_eq fun q => by rw [fold_ticks,List.length_range,evaluate]

theorem closure_time (M : CostModel) :
    ∃ τ, M.Runs (fun q : Table × ℕ => evaluate q.1 q.2) τ ∧ PolyIn τ csize :=
  (pts_evaluate (M := M)).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
