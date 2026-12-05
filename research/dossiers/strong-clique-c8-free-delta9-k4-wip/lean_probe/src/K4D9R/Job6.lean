module

public import K4D9R.Job

/-!
K4D9R.Job6 — `JobsDone` from a per-vector refutation of `Hyp` (for classes with an R6-certified vector; native, Neon
review pending). Each box vector is refuted either by `not_hyp_of_closed` (CertX) or by an R6 `not_hyp`.
-/

@[expose] public section
namespace K4D9R
open K4D9C3 K4D9U3 K4D9Q

universe u

theorem jobs_of6 {q : Nat} {cq : List (Nat × Nat)} {E : Nat}
    (h : ∀ r < 4, ∀ m ∈ bx r E, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G C : SimpleGraph V) [DecidableRel G.Adj]
      [DecidableRel C.Adj] (uu e : Nat → V), ¬ Hyp G C uu e q cq (REPS3.getD r []) m) : JobsDone.{u} q cq E := by
  intro r hr V _ _ G C _ _ uu e H
  have hc : classOK (REPS3.getD r []) (40 + r - E) (bx r E) = true := by
    unfold classOK bx
    exact List.all_eq_true.2 fun m hm => List.contains_iff_mem.2 hm
  exact job_core H (uu 0) hc fun m hm => h r hr m hm V G C uu e

end K4D9R
end
