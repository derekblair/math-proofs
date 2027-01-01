import MathProofs.DyadicRank.StoredNetMoment
import MathProofs.DyadicRank.StoredFastRect
import MathProofs.DyadicRank.StoredBuildLimits

/-! Compare actual gate counts to the earlier formula budgets.
Twenty copies suffice uniformly for both ways to contract. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredFast (sides gridCost rate paired_bound grid_upper)
open MomentGrid (rankScale)
variable {p R S : ℕ}

theorem long_price (b : ℕ) (hr : 1 ≤ R) (hp : 3 ≤ p) (hs : R^(p/2) ≤ S) :
    Moment.price b p (R^(p/2)) (R^(p-p/2)) S ≤ 20*((S+1)*rankScale R p*rate p b) := by
  obtain ⟨hd,he⟩ := sides hr hp
  refine le_trans ?_ (Nat.mul_le_mul_left 20 (paired_bound (p := p)
    (MomentGrid.scale_pos hr hp) hs ((Nat.le_mul_of_pos_right _ hr).trans hd) he
    (grid_upper b hr hp hs)))
  unfold Moment.price
  ring_nf
  omega

theorem short_price (b x y : ℕ) (hr : 1 ≤ R) (hp : 3 ≤ p) (hs : x+y < R^(p/2)) :
    1+x*(1+y*(2+2+1+(1+p*(1+R*(2+2+1+1)+1))+1+1)+1) ≤
      20*((x+y+1)*rankScale R p*rate p b) := by
  have h := (Nat.mul_le_mul_right R hs).trans (sides hr hp).1
  refine (Nat.le_add_right _ 2).trans ((StoredBuild.direct_limit x y (j := p) (p := p) le_rfl hr).trans ?_)
  exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
    (Nat.le_add_right _ _))

theorem scale_mono (p : ℕ) {D : ℕ} (hd : R ≤ D) : rankScale R p ≤ rankScale D p := by
  exact Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg R)
    (Nat.cast_le.mpr hd) (MomentGrid.exponent_nonneg p))

end DyadicRank.StoredNet
