import MathProofs.DyadicRank.FlatSupplyBlock

/-! Compare the desired end with the capacity, growing on a miss.
The last comparison is counted even when no growth is needed. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
open Cache.Slots.Deferred (before before_spec)
variable {A : ℕ} {b : Memory A}

def reach (e : Word A) : ℕ → Memory A → Memory A × ℕ
  | 0, b => (b,0)
  | fuel+1, b =>
    let t := before b.cap e
    if t.1 then
      let u := reach e fuel (expand b)
      (u.1,t.2+1+u.2)
    else (b,t.2+1)

structure Reached (b : Memory A) (z : ℕ) (u : Memory A) (tests : ℕ) : Prop where
  ready : Ready u
  ext : Extension b u
  fits : z ≤ u.cap.val
  bound : u.cap.val ≤ max b.cap.val (2*z)
  requests : b.meter.requests ≤ u.meter.requests
  control : tests + b.meter.requests*(A+1) = (u.meter.requests+1)*(A+1)

theorem Ready.reach_spec (h : Ready b) (e : Word A) (fuel : ℕ)
    (hf : A < b.meter.requests+fuel) :
    Reached b e.val (reach e fuel b).1 (reach e fuel b).2 := by
  induction fuel generalizing b with
  | zero =>
    have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) (show A < b.meter.requests by omega)
    rw [← h.stats.power] at hp
    have := b.cap.isLt
    omega
  | succ fuel ih =>
    simp only [reach,before_spec,decide_eq_true_eq]
    by_cases hc : b.cap.val < e.val
    · rw [if_pos hc]
      obtain ⟨hv,g,hd,hj⟩ := h.expand_spec ((Nat.succ_le_of_lt hc).trans_lt e.isLt)
      have r := ih hv (by rw [hj]; omega)
      refine ⟨r.ready,g.trans r.ext,r.fits,r.bound.trans ?_,?_,?_⟩
      · rw [hd]
        omega
      · exact (Nat.le_of_lt (show b.meter.requests < (expand b).meter.requests by
          rw [hj]; omega)).trans r.requests
      · have ht := r.control
        rw [hj,Nat.succ_mul b.meter.requests] at ht
        change A+1+(reach e fuel (expand b)).2+b.meter.requests*(A+1) = _
        omega
    · rw [if_neg hc]
      exact ⟨h,Extension.refl b,le_of_not_gt hc,le_max_left _ _,le_rfl,
        by simp only [Nat.succ_mul,Nat.add_comm]⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
