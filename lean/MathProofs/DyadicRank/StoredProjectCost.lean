import MathProofs.DyadicRank.StoredProjectRows

/-! Convert the local probe budget into an additive bound in the
source length and volume. Only the selected width is rank bounded. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Batch (bits bits_mono lt_two_pow)

variable {r x m v u L : ℕ} {l : Frame}

theorem log_bound (hm : bits m ≤ L) : m.log2 ≤ L := by
  by_cases h : m = 0
  · subst m; exact Nat.zero_le _
  exact ((Nat.log2_lt h).mpr (lt_two_pow m)).le.trans hm

theorem row_le (ha : l.a ≤ r) (hm : bits m ≤ L) (hl : bits l.m ≤ L) :
    rowFee m l.a l ≤ l.w*(8+2*L)*r^2 := by
  have h₁ : l.a ≤ r^2 := ha.trans (Nat.le_self_pow (by decide) _)
  have h₂ : l.a*l.a ≤ r^2 := by rw [sq]; exact Nat.mul_le_mul ha ha
  calc
    _ = l.w * ((3+m.log2)*l.a + (5+l.m.log2)*(l.a*l.a)) := by
      unfold rowFee updateFee lookupFee
      ring
    _ ≤ l.w * ((3+L)*r^2 + (5+L)*r^2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul (Nat.add_le_add_left (log_bound hm) _) h₁)
        (Nat.mul_le_mul (Nat.add_le_add_left (log_bound hl) _) h₂))
    _ = _ := by ring

theorem sort_le (w : ℕ) (hm : m ≤ v) (hl : bits v ≤ L) :
    Sort.fee w x v m ≤ w*(x + 2*v + 6*v*L) := by
  have h := Nat.mul_le_mul ((bits_mono hm).trans hl) hm
  exact (Nat.add_le_add (Nat.mul_le_mul_left w (show x+v+m ≤ x+2*v by omega))
    (Nat.mul_le_mul_right (6*w) h)).trans_eq (by ring)

theorem scan_le (ha : l.a ≤ r) (hx : l.a ≤ x) (hv : l.m ≤ v) (hl : bits v ≤ L) :
    meter l.a l.m ≤ 18*(1+r*v+r^2*x+2*v*L)+5*v := by
  have hm : moves (bits l.m) 1 l.m ≤ 2*v*L :=
    (moves_clog _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hv) ((bits_mono hv).trans hl))
  have hc : l.a^3 ≤ r^2*x := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha _) hx
  exact (meter_le ..).trans (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul ha hv) _) hc) hm))
    (Nat.mul_le_mul_left _ hv))

def allowance (w r L x v : ℕ) := w*((49+2*L)*r^2*x + (9+48*L)*v + 18*r*v)

theorem budget_le (hr : 1 ≤ r) (ha : l.a ≤ r) (hx : l.a ≤ x) (hx' : 1 ≤ x)
    (hu : u ≤ v) (hm : m ≤ v) (hk : l.m ≤ u) (hl : bits v ≤ L) :
    budget x m v u l ≤ allowance l.w r L x v := by
  have h₁ := sort_le (x := x) l.w hm hl
  have h₂ := (sort_le (x := l.a) l.w hk ((bits_mono hu).trans hl)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hx (Nat.mul_le_mul_left 2 hu))
      (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 6 hu))))
  have h₃ := scan_le ha hx (hk.trans hu) hl
  have h₄ := row_le ha ((bits_mono hm).trans hl) ((bits_mono (hk.trans hu)).trans hl)
  have h₅ : x ≤ r^2*x := Nat.le_mul_of_pos_left x (by positivity)
  have h₆ : 18+5*x ≤ 23*(r^2*x) := by omega
  refine (Nat.add_le_add (Nat.add_le_add h₁ (Nat.add_le_add h₂
    (Nat.mul_le_mul_right (3*l.w) hx))) (Nat.add_le_add (Nat.mul_le_mul_left l.w h₃)
      (Nat.mul_le_mul_left x h₄))).trans ?_
  calc
    _ = l.w*((18+5*x) + (26+2*L)*r^2*x + (9+48*L)*v + 18*r*v) := by ring
    _ ≤ l.w*(23*(r^2*x) + (26+2*L)*r^2*x + (9+48*L)*v + 18*r*v) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold allowance; ring

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
