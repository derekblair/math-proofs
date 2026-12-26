import URMBatchCount
import MathProofs.URMTreewidth.SignedOptimizer

namespace URMTreewidth.Batches
open Finset URMUnrank

variable {V : Type} [LinearOrder V]

/-- Unit weights on exactly the proposed mask. No adjacency oracle is needed. -/
def accepts (td : NiceTD V) (M : Finset (Sym2 V)) : Bool :=
  decide (signedOptimizer (fun _ => 1) td M = (M.card : ℤ))

/-- Exponential reference implementation. Keep the same predicate in every
recursive unranking query, even when the selectable mask shrinks. -/
def probeCount (td : NiceTD V) (keep : Finset (Sym2 V) → Bool)
    (R A : Finset (Sym2 V)) : ℕ :=
  (A.powerset.filter fun M => R ⊆ M ∧ accepts td M = true ∧ keep M = true).card

variable [Fintype V] {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}

theorem accepts_iff (h : NiceTD.RootValid G t td) (M : Finset (Sym2 V)) :
    accepts td M = true ↔ IsUniquelyRestricted G M := by
  rw [accepts, decide_eq_true_eq]
  obtain ⟨N,sub,valid,value⟩ := signedOptimizer_attained h (fun _ => 1) M
  have unit (S : Finset (Sym2 V)) : signedWeight (fun _ => 1) S = (S.card : ℤ) := by
    simp [signedWeight]
  rw [unit] at value
  constructor
  · intro eq
    have same : N = M := eq_of_subset_of_card_le sub (by omega)
    exact same ▸ valid
  · intro ok
    have lower := signedWeight_le_optimizer h (fun _ => 1) ok (Subset.refl M)
    rw [unit] at lower
    have upper := card_le_card sub
    omega

theorem probe_card (h : NiceTD.RootValid G t td) (keep : Finset (Sym2 V) → Bool)
    (R A : Finset (Sym2 V)) :
    probeCount td keep R A = (fiber (target G (fun M => keep M = true)) R A).card := by
  unfold probeCount
  apply congrArg Finset.card
  ext M
  simp only [fiber, target, mem_filter, mem_univ, mem_powerset, accepts_iff h]
  tauto

theorem probe_reference (h : NiceTD.RootValid G t td) (keep : Finset (Sym2 V) → Bool) :
    probeCount td keep = count G (fun M => keep M = true) := by
  funext R A
  exact (probe_card h keep R A).trans (count_eq G _ R A).symm

theorem probe_bijective (h : NiceTD.RootValid G t td) (keep : Finset (Sym2 V) → Bool)
    (es : List (Sym2 V)) (R A : Finset (Sym2 V)) (ha : A ⊆ R ∪ es.toFinset) :
    Set.BijOn (unrank (probeCount td keep) es R A)
      ↑(range (probeCount td keep R A)) ↑(fiber (target G (fun M => keep M = true)) R A) :=
  bijection (probe_card h keep) es R A ha

end URMTreewidth.Batches
#print axioms URMTreewidth.Batches.accepts_iff
#print axioms URMTreewidth.Batches.probe_card
#print axioms URMTreewidth.Batches.probe_reference
#print axioms URMTreewidth.Batches.probe_bijective
