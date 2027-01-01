import MathProofs.DyadicRank.MomentLocalEmpty

/-! Filtering removes the crossing matching obstruction. The
post-filter charge can use parameter one even when the original
root has arbitrarily large rank. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Finset
open Cache.Slots.Deferred.Direct (pinDegrees)
open MomentObstruction (links)
open MomentWire (Cells need port)
open Sieve Sieve.Pinned
variable {n p : ℕ}

theorem matching_low {f : Fin n → Fin n} (hf : Function.Involutive f) (hp : 2 ≤ p) :
    Low (links f) p := by
  intro x
  have he : sources (links f) x = {f x} := by
    ext y
    simp only [sources,mem_filter,mem_univ,true_and,links,List.mem_singleton,mem_singleton]
    constructor
    · intro h
      exact (hf y).symm.trans (congrArg f h.symm)
    · intro h
      rw [h,hf x]
  have ho : ((links f x).toFinset).card = 1 := by simp [links]
  change ((links f x).toFinset).card < p ∧ (sources (links f) x).card < p
  rw [ho,he,card_singleton]
  exact ⟨hp,hp⟩

theorem filtered_low (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hp : 3 ≤ p) (h : Low N p) {s t : Cells}
    (hs : need o (reduced N M w) M p ≤ s.length) (ht : port n M p ≤ t.length) :
    Delivered o N M w s t 1 :=
  filtered_fast o N hn M w hm hw le_rfl hp
    ((low_root o h M w).le.trans (Nat.le_add_right _ _)) hs ht

theorem filtered_matching (o : Order (Fin n)) (f : Fin n → Fin n)
    (hf : Function.Involutive f) (ha : ∀ x, f x ≠ x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hp : 3 ≤ p) {s t : Cells}
    (hs : need o (reduced (links f) M w) M p ≤ s.length) (ht : port n M p ≤ t.length) :
    Delivered o (links f) M w s t 1 :=
  filtered_low o (links f) (fun x => by simp [links,(ha x).symm])
    M w hm hw hp (matching_low hf (by omega)) hs ht

end DyadicRank.MomentLocal
