import MathProofs.DyadicRank.StoredPadReduction
import MathProofs.DyadicRank.StoredPadQuota

/-! The multiplier is independent of the rank, vertex count and
field. Only the input program's coefficient may depend on depth
and bit width. -/
noncomputable section
namespace DyadicRank.StoredPad
open StoredJet (Program)
open StoredCut (grow multiplier)
open MomentLocal (quota quota_base)
variable {n p q r L Q H : ℕ} {N : Route.Input n}

def coefficient (p H : ℕ) :=
  let h := grow p 2
  ((2*(2+p)+4*H)*(h+2)+4*H+(h+3))*multiplier p

theorem budget_le (hn : n+1 ≤ Q) (hl : L ≤ Q*(4*H)) :
    budget n p L ≤ Q*coefficient p H := by
  let h := grow p 2
  have hn' : n+n ≤ Q+Q := by omega
  have hu : h+3 ≤ Q*(h+3) := Nat.le_mul_of_pos_left _ (by omega)
  unfold budget coefficient
  dsimp only
  rw [← Nat.mul_assoc Q _ (multiplier p)]
  apply Nat.mul_le_mul_right
  calc
    _ = ((2+p)*(n+n)+L)*(h+2)+L+(h+3) := by unfold charge h; omega
    _ ≤ ((2+p)*(Q+Q)+Q*(4*H))*(h+2)+Q*(4*H)+Q*(h+3) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.mul_le_mul_left _ hn') hl)) hl) hu
    _ = _ := by unfold h; ring

theorem valid (a : Fin n) (hr : 1 ≤ r) (hp : 3 ≤ p) {P : Program (n+n) p}
    (hf : StoredBuild.Independent (hostList N a)
      (quota (n+n) (Arena.entries (hostList N a)) r p * H) q P) :
    StoredPhysical.Valid N (quota n (Arena.entries N) r p * coefficient p H) q (reduce a P) := by
  have hl := (Nat.mul_le_mul_right H (quota_le N a hr hp)).trans_eq
    (show 4*quota n (Arena.entries N) r p*H = quota n (Arena.entries N) r p*(4*H) by ring)
  have hc := budget_le (p := p) (quota_base n (Arena.entries N) hr hp).1 hl
  obtain ⟨he,hs,hw,hk⟩ := reduce_valid a hf
  exact ⟨he,hs,hw.trans hc,hk.trans hc⟩

end DyadicRank.StoredPad
