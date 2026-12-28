import MathProofs.DyadicRank.SlabRun

/-! Whole regions return in stack order, while their pages return
in any order. The caller holds the current frontier. Rewinding
it leaves the bits dirty and makes the interval available again. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
variable {n m k z : ℕ} {orig a : Bank} {r : PageStore n m} {s : Pages n m}

def reclaim (n m k z : ℕ) (a : Bank) : Option ℕ :=
  if z = stop n m k then
    if top n m k a = 0 then some k else none
  else none

theorem Mirror.reclaim_iff (h : Mirror k orig a r) (hr : Backed r s) :
    reclaim n m k z a = some k ↔ z = stop n m k ∧ occupiedPages r = ∅ := by
  have eq := h.top_eq.trans hr.occupancy.symm
  rw [reclaim,eq,← Finset.card_eq_zero]
  by_cases hz : z = stop n m k
  · rw [ite_eq_left hz]
    by_cases hc : (occupiedPages r).card = 0
    · rw [ite_eq_left hc]
      exact iff_of_true rfl ⟨hz,hc⟩
    · rw [ite_eq_right hc]
      exact iff_of_false (by simp) (fun hp => hc hp.2)
  · rw [ite_eq_right hz]
    exact iff_of_false (by simp) (fun hp => hz hp.1)

theorem Mirror.reuse (h : Mirror k orig a r) (hr : Backed r s)
    (he : reclaim n m k z a = some k) {u v : ℕ} (hf : stop u v k ≤ z) :
    ∃ (q : PageStore u v) (t : Pages u v), (reserve u v k a).1 = some (stop u v k) ∧
      Mirror k a (reserve u v k a).2 q ∧ Backed q t ∧ occupiedPages q = ∅ := by
  have hz := ((h.reclaim_iff hr).mp he).1
  obtain ⟨q,t,_,hx,hq,hs,hm⟩ := reserve_spec ((hf.trans_eq hz).trans h.fits)
  refine ⟨q,t,hs,hm,hq,?_⟩
  have ht := hx.stack.endAt
  rw [← hq.stack,List.length_finRange] at ht
  change q.cursor.val + v = v at ht
  rw [← Finset.card_eq_zero,hq.occupancy]
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
