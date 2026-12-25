import MathProofs.Erdos151.RamseyDualCuts

/-! The remaining 20-vertex floor can be tested by extending tight cuts
on fourteen or fifteen vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

theorem Thin.cuts20_at43 (h : Thin G S 6) (n : S.card = 20) (m : mass G S = 86) :
    4 ≤ (cutsAt G S 5 [14,15]).card :=
  h.count_cuts n m 8 52 (by decide)
    (fun v u => by simpa [cutFloor] using (edge_bounds 5 (by decide) (h.away u)).2)
    (by decide) (by decide +kernel)

/-- Reconstructing only these rooted cases suffices to prove the open floor. -/
theorem sixFloor20_iff :
    SixFloor 20 44 ↔
    ∀ {W : Type} [Fintype W] {A : SimpleGraph W} {T : Finset W},
      Thin A T 6 → T.card = 20 → mass A T = 86 →
      (∀ x ∈ T, 3 ≤ (neighborsIn A T x).card) →
      4 ≤ (cutsAt A T 5 [14,15]).card → False := by
  constructor
  · intro f W inst A T h n m _ _
    have := f h n
    omega
  · intro test W inst A T h n
    by_contra! small
    have lb := h.fortythree_edges n
    obtain ⟨_,ev⟩ := mass_even A T
    have m : mass A T = 86 := by omega
    exact test h n m (fun _ u => h.min20_at43 n m.le u) (h.cuts20_at43 n m)

end Erdos151
