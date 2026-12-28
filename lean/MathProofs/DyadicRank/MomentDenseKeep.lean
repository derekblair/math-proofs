import MathProofs.DyadicRank.MomentDensePairs

/-! On full support, high source degree and positive incoming
degree suffice for all vertices to pass as sources and middles. -/
noncomputable section
namespace DyadicRank.MomentDense
open Finset
open Cache.Slots.Deferred.Direct (pinDegrees probeWeight probeWeight_eq)
open MomentPrune (selected keep keep_iff)
open Sieve Sieve.Pinned
variable {n p M : ℕ} {f : Fin n → Fin n} {w : Rows n p}

theorem kept (hf : Function.Involutive f) (ha : ∀ x, f x ≠ x)
    (hp : 1 ≤ p) (hu : p ≤ n-2) (hw : ∀ j, small M (w j)) (hz : ∀ j x, w j x ≠ 0)
    (x y : Fin n) : keep (selected (host f) M w) x y = true := by
  have hd (z : Fin n) : (pinDegrees (host f)).outCount z = n-2 := by
    change ((host f z).toFinset).card = n-2
    simp only [host,toList_toFinset,degree ha]
  have he : (pinDegrees (host f)).inCount y = n-2 := by
    change (sources (host f) y).card = _
    rw [incoming hf,degree ha]
  have hv (j : Role p) (z : Fin n) : (probeWeight M (w j z)).1 = true := by
    rw [probeWeight_eq (hw j z)]
    exact decide_eq_true (hz _ _)
  refine (keep_iff _ x y).mpr (Or.inl ⟨?_,?_⟩)
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu.trans_eq (hd x).symm⟩,hv (.inl false) x⟩
  · let i : Fin p := ⟨0,hp⟩
    exact mem_filter.mpr ⟨mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(hp.trans hu).trans_eq (hd y).symm⟩,
        mem_filter.mpr ⟨mem_univ _,(hp.trans hu).trans_eq he.symm⟩⟩,i,hv (.inr i) y⟩

theorem unchanged (hf : Function.Involutive f) (ha : ∀ x, f x ≠ x)
    (hp : 1 ≤ p) (hu : p ≤ n-2) (hw : ∀ j, small M (w j)) (hz : ∀ j x, w j x ≠ 0) :
    MomentLocal.reduced (host f) M w = host f := by
  funext x
  exact List.filter_eq_self.mpr fun y _ => kept hf ha hp hu hw hz x y

end DyadicRank.MomentDense
