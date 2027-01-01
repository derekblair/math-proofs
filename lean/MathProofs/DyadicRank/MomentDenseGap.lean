import MathProofs.DyadicRank.MomentDenseCost

/-! For every supplied even order, a loopless symmetric host of
degree n-2 defeats the filtered writer at full support. The rank
parameter here is the valid upper bound n/2. -/
noncomputable section
namespace DyadicRank.MomentDense
open MomentObstruction (Paired matching half_bounds root_length)
open MomentLocal (filtered filtered_eq reduced quota)
open MomentWire (Cells)
open Sieve Sieve.Pinned
variable {r p : ℕ}

set_option maxHeartbeats 1400000 in
theorem filtered_gap (o : Order (Fin (2*r))) (hp : 3 ≤ p) (hu : p ≤ 2*r-2) :
    ∃ f : Fin (2*r) → Fin (2*r),
      Paired f (left o.vertices).toFinset (right o.vertices).toFinset ∧
      (∀ x, x ∉ host f x) ∧ Arena.entries (host f) = 2*r*(2*r-2) ∧
      bounded (Sparse.host (host f)) r (depth o) o.vertices ∧
      (2*r+1)^(2+p) ≤ (MomentKey.program o (host f) p).expr.size ∧
      ∀ (M : ℕ) (w : Rows (2*r) p), (∀ j, small M (w j)) → (∀ j x, w j x ≠ 0) →
        reduced (host f) M w = host f ∧ ∀ s t : Cells,
          r*quota (2*r) (Arena.entries (host f)) r p < (filtered o (host f) M w s t).2 := by
  have hr : 1 ≤ r := by omega
  obtain ⟨f,hf,_⟩ := matching o hr
  obtain ⟨hl,ht,hd⟩ := shores o.nodup
  have h₁ : (left o.vertices).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup hl,left,List.length_take,Arena.length_eq]
    omega
  have h₂ : (right o.vertices).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup ht,right,List.length_drop,Arena.length_eq]
    omega
  have hb := palette hd (by omega) (by omega) hf
  have h := root_length o (host f) p (by omega)
  rw [hb,h₁,h₂,← two_mul] at h
  refine ⟨f,hf,loopless f,entries hf.apart,half_bounds _ _ _ (Arena.length_eq o).le,h,?_⟩
  intro M w hw hz
  have hg := unchanged hf.turn hf.apart (by omega : 1 ≤ p) hu hw hz
  refine ⟨hg,fun s t => ?_⟩
  rw [filtered_eq o (host f) M w hw s t,hg,entries hf.apart]
  exact (gap hr hp).trans_le (h.trans ((size_run o (host f) M w s t).trans (Nat.le_add_left _ _)))

end DyadicRank.MomentDense
