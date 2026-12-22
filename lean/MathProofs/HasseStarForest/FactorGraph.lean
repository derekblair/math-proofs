import MathProofs.HasseStarForest.FactorResidues
import MathProofs.HasseStarForest.PartiteClique

namespace IntervalFactorClique
open HasseStarForest.PartiteClique
open scoped Classical
noncomputable section
variable {V F : Type} [Fintype F] (A : V → Type) [∀ v, Fintype (A v)]
  (scope : F → Finset V) (w : (i : F) → Local A scope i → ℕ)

abbrev Pick (i : F) := Σ l : Local A scope i, Fin (w i l)

local instance (i : F) : Fintype (Local A scope i) := by unfold Local; infer_instance

def agree (i j : F) (a : Pick A scope w i) (b : Pick A scope w j) :=
  ∀ v (hi : v ∈ scope i) (hj : v ∈ scope j), a.1 ⟨v,hi⟩ = b.1 ⟨v,hj⟩

variable {k : ℕ} (e : F ≃ Fin k)

def graph : PartiteGraph k where
  V i := Pick A scope w (e.symm i)
  Vfin _ := inferInstance
  Vdec _ := inferInstance
  code i a := (Fintype.equivFin (Pick A scope w (e.symm i)) a).val + 1
  code_pos _ _ := Nat.succ_pos _
  code_inj _ := fun _ _ h => (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj h))
  N := ∑ i, Fintype.card (Pick A scope w i)
  code_le i a := le_trans (Fintype.equivFin (Pick A scope w (e.symm i)) a).isLt
    (Finset.single_le_sum (f := fun j => Fintype.card (Pick A scope w j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e.symm i)))
  edgeSet i j := Finset.univ.filter fun ab => agree A scope w (e.symm i) (e.symm j) ab.1 ab.2

theorem graph_count :
    Nat.card (ColoredClique A scope w) = mcliqueCount (graph A scope w e) := by
  unfold mcliqueCount
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.piCongrLeft' (Pick A scope w) e) ?_)
  intro a
  change Compatible A scope (fun i => (a i).1) ↔
    ∀ i j : Fin k, i < j → (a (e.symm i), a (e.symm j)) ∈
      Finset.univ.filter (fun ab => agree A scope w (e.symm i) (e.symm j) ab.1 ab.2)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h i j _ => h _ _
  · intro h i j
    obtain ⟨u, rfl⟩ := e.symm.surjective i
    obtain ⟨v, rfl⟩ := e.symm.surjective j
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact h u v huv
    · exact fun _ _ _ => rfl
    · exact fun z hi hj => (h v u hvu z hj hi).symm

end
end IntervalFactorClique
