import MathProofs.DyadicRank.MomentPinDegree

/-! Every contributing assignment passes both endpoint tests and
each of its middle images occurs as both a source and a target. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned
variable {n p : ℕ}

def PinDegrees.mid (d : PinDegrees n) := aboveCount d.outCount 1 ∩ aboveCount d.inCount 1

def PinDegrees.sites (d : PinDegrees n) : Role p → Finset (Fin n)
  | .inl false => aboveCount d.outCount p
  | .inl true => aboveCount d.inCount p
  | .inr _ => d.mid

theorem degree_sites (N : Input n) (w : Rows n p) {x y : Fin n} {f : Fin p → Fin n}
    (h : summand N w x y f ≠ 0) :
    p ≤ (pinDegrees N).mid.card ∧
    ∀ j : Role p, imageOf x y f j ∈ (pinDegrees N).sites j ∧ w j (imageOf x y f j) ≠ 0 := by
  unfold summand at h
  split at h
  · split at h
    · rename_i hf
      have hm (i : Fin p) : f i ∈ (pinDegrees N).mid := by
        have ha : 0 < (N (f i)).toFinset.card :=
          card_pos.mpr ⟨y,List.mem_toFinset.mpr (hf.2 i).2.2.2⟩
        have hb : 0 < (sources N (f i)).card :=
          card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(hf.2 i).2.2.1⟩⟩
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
      refine ⟨enough_images hf.1 hm,fun j => ⟨?_,fun hz => h (monomial_zero w j x y f hz)⟩⟩
      cases j with
      | inl side =>
        cases side
        · exact mem_filter.mpr ⟨mem_univ _,enough_images hf.1 fun i =>
            List.mem_toFinset.mpr (hf.2 i).2.2.1⟩
        · exact mem_filter.mpr ⟨mem_univ _,enough_images hf.1 fun i =>
            mem_filter.mpr ⟨mem_univ _,(hf.2 i).2.2.2⟩⟩
      | inr i => exact hm i
    · exact (h rfl).elim
  · exact (h rfl).elim

end DyadicRank.Cache.Slots.Deferred.Direct
