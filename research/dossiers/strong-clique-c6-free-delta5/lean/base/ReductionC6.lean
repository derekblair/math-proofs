/-
  `ReductionC6.lean`: `C6Free` hereditary reduction extending `Reduction6`,
  plus equivalence adapters unifying `STRC6` / `HkBridge` and `Erdos149` definitions.
-/

import Reduction6
import HkDisproof
import HkBridge

namespace Erdos149

open SimpleGraph

/-- Subgraph `C_6`-freeness, identical to `STRC6.CycleFree G 6` (`¬ STRC6.HasCycle G 6`). -/
def C6Free {V : Type*} (G : SimpleGraph V) : Prop :=
  STRC6.CycleFree G 6

/-- Fidelity with Mathlib's `Walk.IsCycle`: `C6Free G` iff `G` has no closed `Walk.IsCycle` of length 6. -/
theorem c6Free_iff_no_walk_isCycle {V : Type*} (G : SimpleGraph V) :
    C6Free G ↔ ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6 := by
  unfold C6Free STRC6.CycleFree
  rw [STRC6.hasCycle_iff_exists_walk_isCycle]

theorem C6Free.induce {V : Type*} {G : SimpleGraph V} (S : Set V) (h : C6Free G) :
    C6Free (G.induce S) := by
  intro ⟨hL, f, hf_inj, hf_adj⟩
  exact h ⟨hL, fun i => (f i).1, Subtype.val_injective.comp hf_inj, fun i => hf_adj i⟩

theorem C6Free.comap_equiv {V W : Type*} {G : SimpleGraph V} (e : W ≃ V) (h : C6Free G) :
    C6Free (G.comap e) := by
  intro ⟨hL, f, hf_inj, hf_adj⟩
  exact h ⟨hL, fun i => e (f i), e.injective.comp hf_inj, fun i => hf_adj i⟩

/-- `ReducedWitness6` carrying subgraph `C6Free` on the canonical reduced graph `G'`. -/
structure ReducedWitnessC6 (Δ T : ℕ) extends ReducedWitness6 Δ T where
  hC6Free : C6Free G'

/-- Any `C_6`-free graph on `Fin N` with `MaxDegreeLe G Δ` and a strong clique `C` (`|C| ≥ T`, `T ≥ 1`)
    reduces to a `ReducedWitnessC6 Δ T`. -/
theorem strong_clique_reduction6_c6 {N Δ T : ℕ} (hT : 1 ≤ T)
    (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G Δ)
    (C : Finset (Sym2 (Fin N))) (hC : Erdos149.IsStrongClique G C T)
    (hC6 : C6Free G) :
    Nonempty (ReducedWitnessC6 Δ T) := by
  obtain ⟨w, hw⟩ := strong_clique_reduction6_inv
    (fun {W} H => C6Free H)
    (fun S h => C6Free.induce (S : Set _) h)
    (fun e h => C6Free.comap_equiv e.symm h)
    hT G hΔ C hC hC6
  exact ⟨{ toReducedWitness6 := w, hC6Free := hw }⟩

/-- Adapter from `STRC6.MaxDegreeLe` (`finDeg ≤ Δ`) to `Erdos149.MaxDegreeLe` (`G.degree ≤ Δ`). -/
theorem maxDegreeLe_strc6_to_erdos {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : STRC6.MaxDegreeLe G Δ) : Erdos149.MaxDegreeLe G Δ := by
  intro v
  convert (STRC6.maxDegreeLe_iff_forall_degree_le G Δ).mp h v

/-- Adapter from Mathlib's `G.maxDegree ≤ Δ` to `Erdos149.MaxDegreeLe`. -/
theorem maxDegree_le_to_erdos {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.maxDegree ≤ Δ) : Erdos149.MaxDegreeLe G Δ := by
  intro v
  have hdeg : @SimpleGraph.degree (Fin n) G v
      (@Subtype.fintype (Fin n) _ (fun a => @SimpleGraph.neighborSet.memDecidable (Fin n) G v
        (fun a b => Classical.propDecidable (G.Adj a b)) a) (Fin.fintype n)) =
      G.degree v :=
    congrArg (@SimpleGraph.degree (Fin n) G v) (Subsingleton.elim _ _)
  exact hdeg ▸ (G.degree_le_maxDegree v).trans h

/-- Adapter from `STRC6.IsStrongClique` (`C.val` formulation) to `Erdos149.IsStrongClique`. -/
theorem isStrongClique_strc6_to_erdos {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ)
    (h : STRC6.IsStrongClique G C T) : Erdos149.IsStrongClique G C T := by
  refine ⟨h.card_ge, ?_, ?_⟩
  · intro e he
    rcases h.subset_edges e he with ⟨a, b, rfl, hab⟩
    exact G.mem_edgeSet.mpr hab
  · intro e₁ h₁ e₂ h₂
    exact h.pairwise_strong e₁ h₁ e₂ h₂

/-- Adapter from Mathlib line-graph `IsStrongCliqueMathlib` to `Erdos149.IsStrongClique`. -/
theorem isStrongCliqueMathlib_to_erdos {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ)
    (h : STRC6.IsStrongCliqueMathlib G C T) : Erdos149.IsStrongClique G C T :=
  isStrongClique_strc6_to_erdos G C T ((STRC6.isStrongClique_iff_mathlib G C T).mpr h)

end Erdos149
