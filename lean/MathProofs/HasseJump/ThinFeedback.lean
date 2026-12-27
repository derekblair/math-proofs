import MathProofs.HasseJump.ThinTime

/-! # One hardness premise for both width reductions

The coded thin-set graph already has small pathwidth. Testing a feedback
number by addition also handles an impossible quota on zero rows.
-/

namespace HasseJump.Thin
open HasseTreedepth Param SixCycle URMTreewidth

variable {M : CostModel}

theorem exclude_call {A Y : Type} [Code A] [Code Y] (make : Grid → A)
    {measure param : A → ℕ} {solve : A → Y}
    (hard : ¬ BinaryTime M Grid.answer Grid.size Grid.q)
    (sz : PolyIn (fun x => measure (make x) + 1) Grid.size)
    (small : ∀ x, param (make x) ≤ 8*x.q+7)
    (reduce : ∀ {t}, M.Runs solve t →
      ∃ p, PolyIn p Grid.size ∧ M.Runs Grid.answer (fun x => p x + t (make x))) :
    ¬ BinaryTime M solve measure param :=
  fun fast => hard ((fast_iff_binary M _ _ _).mp
    (fast_of_call make sz small reduce ((fast_iff_binary M _ _ _).mpr fast)))

namespace Grid

variable (x : Grid)

theorem source_path_bound : PathwidthLE x.build.graph.underlying.Adj (4*x.q) :=
  x.intervals.path x.supports (card_names x.q).le

theorem source_width : x.build.sourceWidth ≤ 4*x.q := by
  obtain ⟨D,_⟩ := x.source_path_bound
  exact Nat.sInf_le (s := {k | TreewidthLE x.build.graph.underlying.Adj k}) ⟨D⟩

theorem target_width : treewidth (HasseAdj x.build.target.rel) ≤ 8*x.q+1 :=
  x.build.target_width.trans (by have := x.source_width; omega)

def testFeedback (d : ℕ) := decide (d + quota x.q x.m = x.build.n)

theorem testFeedback_eq : x.testFeedback (feedback x.build) = x.answer := by
  apply Bool.eq_iff_iff.mpr
  rw [testFeedback,decide_eq_true_eq,answer_true,hits_iff_max,← maximum_eq,
    feedback,dfvs,Fintype.card_fin]
  have := x.cap
  omega

theorem pts_testFeedback : PTS M fun y : Grid × ℕ => y.1.testFeedback y.2 := by
  have g : PTS M fun y : Grid × ℕ => y.1.raw := pts_up Grid.pts_raw
  have n : PTS M fun y : Grid × ℕ => y.1.build.n :=
    pts_up (pts_build.comp SixCycle.pts_raw).fst'
  have h := (((PTS.const 2).mul g.fst').add (PTS.const 1)).add ((PTS.const 2).mul g.snd'.fst')
  exact PTS.eq' (PTS.snd.add h) n

theorem runs_dfvs {t : Instance → ℕ} (run : M.Runs feedback t) :
    ∃ p, PolyIn p size ∧ M.Runs answer (fun y => p y + t y.build) := by
  have bound (y : Grid) : csize (feedback y.build) ≤ (y.build.target.N+1)^2 := by
    rw [csize_nat,feedback,dfvs,Fintype.card_fin]
    have eq : y.build.target.N = 2*y.build.n + 4*y.build.edges.length := y.build.target_size
    have le : y.build.target.N+1 ≤ (y.build.target.N+1)^2 := by nlinarith
    omega
  obtain ⟨p,hp,run'⟩ := runs_call pts_build run pts_testFeedback bound
  exact ⟨p,hp,M.of_eq run' fun y => y.testFeedback_eq.symm⟩

theorem source_size : PolyIn (fun y : Grid => y.build.n + 1) size := by
  refine ⟨7,4,fun y => ?_⟩
  have eq : y.build.target.N = 2*y.build.n + 4*y.build.edges.length := y.build.target_size
  exact le_trans (by omega : y.build.n+1 ≤ y.build.target.N+1) y.vertices_le

end Grid

noncomputable def graphPath (x : Instance) := pathwidth x.graph.underlying.Adj

theorem feedback_lower (hard : ¬ BinaryTime M Grid.answer Grid.size Grid.q) :
    (¬ BinaryTime M feedback Instance.n Instance.sourceWidth) ∧
      ¬ BinaryTime M feedback Instance.n graphPath := by
  constructor
  · exact exclude_call Grid.build hard Grid.source_size
      (fun x => x.source_width.trans (by omega)) Grid.runs_dfvs
  · refine exclude_call Grid.build hard Grid.source_size ?_ Grid.runs_dfvs
    intro x
    exact (Nat.sInf_le (s := {k | PathwidthLE x.build.graph.underlying.Adj k})
      x.source_path_bound).trans (by omega)

end HasseJump.Thin
