import MathProofs.HasseJump.BagDetourStable
import MathProofs.HasseJump.BagDetourMaximal
import MathProofs.HasseJump.BagDetourRebuild

/-! # Width decisions and simultaneous recovery without input bags

The finite minimization is confined to the coverage proof. The trial
and first passing budget use only the generated list and the order.
The wide allowance gives an unconditional specification, at the
expense of a directory bound with base growing with the input.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param

variable {P : Poset} {k h : ℕ}

theorem supported (le : treewidth (HasseAdj P.code.rel) ≤ k) :
    ∃ T : Decomposition (HasseAdj P.code.rel) k, Supported T := by
  obtain ⟨T⟩ := treewidth_attained (HasseAdj P.code.rel)
  let U : Decomposition (HasseAdj P.code.rel) k :=
    ⟨T.Node,T.finite,T.height,T.forest,T.bag,fun i => (T.small i).trans (Nat.succ_le_succ le),
      T.home,T.occurs,T.above,T.connected,T.edge⟩
  obtain ⟨H,e,st⟩ := Detour.stable_exists (G := graph P)
    (fun x y => (graph_iff P x y).mp) U
  obtain ⟨D,bags⟩ := rebuild e
  exact ⟨D,fun i => e.extend (graph_sym P) st (bags i)⟩

theorem exact_trial (ready : Detour.Geometry (graph P) k h ∨ P.code.N ≤ 2*h-1) :
    trial P k h = true ↔ treewidth (HasseAdj P.code.rel) ≤ k :=
  trial_iff ready supported

theorem wide_trial (P : Poset) (k : ℕ) :
    trial P k (P.code.N+1) = true ↔ treewidth (HasseAdj P.code.rel) ≤ k :=
  exact_trial (.inr (by omega))

theorem measured_width (ready :
    Detour.Geometry (graph P) (treewidth (HasseAdj P.code.rel)) h ∨ P.code.N ≤ 2*h-1) :
    firstWidth P h = treewidth (HasseAdj P.code.rel) := by
  obtain ⟨T,rows⟩ := supported (P := P) le_rfl
  exact firstWidth_eq ready rows rfl

theorem wide_width (P : Poset) :
    firstWidth P (P.code.N+1) = treewidth (HasseAdj P.code.rel) :=
  measured_width (.inr (by omega))

theorem exact_joint (ready :
    Detour.Geometry (graph P) (treewidth (HasseAdj P.code.rel)) h ∨ P.code.N ≤ 2*h-1)
    {d : Incidence.Coded.Question → Bool} (ok : Incidence.Coded.Correct d) :
    Incidence.Coded.Review.check d (P,joint P h) = ((true,true),true) ∧
      (joint P h).2.2.2.length = 2*P.code.N+1 := by
  obtain ⟨T,rows⟩ := supported (P := P) le_rfl
  exact joint_checked ready rows rfl ok

theorem wide_joint (P : Poset) :
    Incidence.Coded.Review.check Incidence.Coded.Review.exhaustive
      (P,joint P (P.code.N+1)) = ((true,true),true) ∧
      (joint P (P.code.N+1)).2.2.2.length = 2*P.code.N+1 :=
  exact_joint (.inr (by omega)) Incidence.Coded.Review.exhaustive_ok

end HasseJump.Frontier.Exact.Corridor
