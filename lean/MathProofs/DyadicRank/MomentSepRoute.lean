import MathProofs.DyadicRank.MomentSepStair
import MathProofs.DyadicRank.MomentJointLimit
import MathProofs.DyadicRank.MomentPackedAddrRun

/-! Keep the full dyadic search on a miss and the previous
split for a singleton. With two universal rows the previous
bid equals the whole input, so the new test cannot raise it. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentJoint (Two findHub)
open MomentTrial (base)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ} {N : Input n} {o : Order (Fin n)} {f : Flag n}

theorem two_iff (hn : ∀ x, x ∉ N x) : 1 < (hubs N).card ↔ Two N := by
  constructor
  · intro h
    by_contra ht
    apply (not_le.mpr h)
    exact Finset.card_le_one.mpr fun x hx y hy => by
      by_contra he
      exact ht ⟨x,y,he,(mem_hubs hn x).mp hx,(mem_hubs hn y).mp hy⟩
  · rintro ⟨x,y,he,hx,hy⟩
    exact lt_of_not_ge fun h => he
      (Finset.card_le_one.mp h x ((mem_hubs hn x).mpr hx) y ((mem_hubs hn y).mpr hy))

structure RoutePlan (n M p : ℕ) where
  run : Cells → MomentChoice.Reply n M p
  demand : ℕ
  reach : ℕ
  units : ℕ

def plan (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) : RoutePlan n M p :=
  if 1 < (hubs N).card then
    let v := winner o N (hubs N) M w
    ⟨execute o N (hubs N) M w,v.need,v.reach,coefficient o N (hubs N) M w⟩
  else
    match findHub N with
    | none => ⟨MomentPacked.Cursor.execute o N M w,MomentDensity.request o N M w,
        MomentDensity.boundary o N M w,MomentDensity.units o N M w⟩
    | some u => ⟨MomentJoint.run o N u M w,MomentJoint.request o N u M w,
        MomentJoint.boundary o N u M w,MomentJoint.coefficient o N u M w⟩

theorem inherited (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p) :
    (plan o N M w).units ≤ MomentJoint.selected o N M w := by
  unfold plan
  split
  next h =>
    rw [(MomentJoint.unchanged hn ((two_iff hn).mp h) o M w).1]
    exact no_loss o N (hubs N) M w
  · unfold MomentJoint.selected
    cases findHub N <;> exact le_rfl

theorem plan_stair (hu : MomentTwin.Undirected N) (hn : ∀ x, x ∉ N x)
    (ht : Two N) (h : Stair o N f r) (M : ℕ) (w : Rows n 3) :
    (plan o N M w).units ≤ 8*Arena.entries N := by
  rw [plan,ite_eq_left ((two_iff hn).mpr ht)]
  obtain ⟨he,hz⟩ := staircase hu hn h M w
  have hr := h.large
  have hv := h.nonempty
  have hh := (Nat.le_mul_of_pos_right n
    (Nat.mul_pos (by decide : 0 < 7) (pow_pos (by omega : 0 < r) 3))).trans h.entries
  exact offered he (by unfold base; omega) hz

end DyadicRank.MomentSep
