import MathProofs.DyadicRank.Projection
import MathProofs.DyadicRank.Tiles

/-! Batched projection prices. Dimension d is the actual size returned
by the Gram plan. The large rectangular product uses padded d-square
tiles over each reconstruction characteristic. -/
noncomputable section
namespace DyadicRank.Sparse
open Finset

theorem radius_le (J : Type) [Fintype J] (d : ℕ) :
    radius J d ≤ Gram.cap (d+1) (limit J) := by
  unfold radius Gram.cap
  rw [Nat.factorial_succ, pow_succ]
  calc
    _ ≤ (d+1) * (limit J * (d.factorial * limit J ^ d)) := by gcongr; omega
    _ = _ := by ring

def projectionPrice (J : Type) [Fintype J] (a d : ℕ) (w : ℝ) :=
  if d = 0 then (0 : ℝ) else
    (moduli 1 (radius J d)).length * tiled a d d w

theorem projection_le (J : Type) [Fintype J] (n a d r : ℕ) (w : ℝ) (hw : 2 ≤ w)
    (ha : d ≤ a) (hn : a ≤ n) (hr : d ≤ r) :
    projectionPrice J a d w ≤ 8 * a * logs (n+1) (limit J) * (r : ℝ)^w := by
  unfold projectionPrice
  split
  · positivity
  next h =>
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero h
    have h₁ : (moduli 1 (radius J d)).length ≤ rounds (d+1) (limit J) := by
      rw [rounds, (moduli_spec 1 _ Nat.one_pos).1, (moduli_spec 1 _ Nat.one_pos).1]
      exact Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (radius_le J d)) _)
    have h₂ := rounds_le (W := limit J) (Nat.succ_le_succ (ha.trans hn)) (Nat.succ_pos d)
    have h₃ : ((moduli 1 (radius J d)).length : ℝ) ≤ 2 * d * logs (n+1) (limit J) := by
      exact_mod_cast (h₁.trans h₂).trans (Nat.mul_le_mul_right _ (show d+1 ≤ 2*d by omega))
    have he : (d : ℝ)^w = (d:ℝ)^2 * (d:ℝ)^(w-2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hd]
      norm_num
    calc
      _ ≤ 2 * d * (logs (n+1) (limit J) : ℝ) *
          (4 * ((a : ℝ) * d * (d:ℝ)^(w-2))) :=
        mul_le_mul h₃ (tiled_le _ _ _ _ hd (by exact_mod_cast ha) le_rfl)
          (by unfold tiled; positivity) (by positivity)
      _ = 8 * a * (logs (n+1) (limit J) : ℝ) * (d:ℝ)^w := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by linarith)) (by positivity)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Count the projection overlaps, its tiled product and all Gram merges.
Adjugate construction is separate. -/
def factorPrice (R : I → Finset J) (o : Order I) (w : ℝ) :=
  let t := plan R o
  bill R w t + t.ids.card * (mass R univ : ℝ) +
    projectionPrice J (Fintype.card I) t.ids.card w

theorem factorPrice_le (R : I → Finset J) (o : Order I) (r n : ℕ) (w : ℝ) (hw : 2 ≤ w)
    (hr : (data R).rank ≤ r) (hr' : 1 ≤ r) (hn : Fintype.card I ≤ n) :
    factorPrice R o w ≤
      ((Nat.clog 2 n : ℝ)+1) * (2*r * (mass R univ : ℝ) +
        Fintype.card I * (logs n (limit J) : ℝ) * (2 * (r:ℝ))^w) +
      r * (mass R univ : ℝ) + 8 * (Fintype.card I : ℝ) * logs (n+1) (limit J) * (r:ℝ)^w := by
  have he : o.vertices.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup o.nodup, o.covers, card_univ]
  have ht := (factor R o).1
  have hb := plan_bound R o r w (by linarith) hr hr'
  unfold allowance depth at hb
  rw [he, card_univ] at hb
  have hm : logs (Fintype.card I) (limit J) ≤ logs n (limit J) := by
    unfold logs
    have := Nat.clog_mono_right 2 hn
    omega
  unfold factorPrice
  dsimp only
  refine add_le_add (add_le_add (hb.trans ?_) ?_)
    (projection_le _ _ _ _ _ _ hw (card_le_univ _) hn (ht.le.trans hr))
  · have := Nat.clog_mono_right 2 hn
    gcongr
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le.trans hr) (by positivity)

end DyadicRank.Sparse
