import MathProofs.DyadicRank.ProjectionMoves

/-! A rectangular projection with s winners among x source rows
takes at most ceil(x/s) copies of a common square allowance.
The empty inverse has a separate constant term. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open MomentGrid
open TileGrid (count block)

theorem budget_mono (B : ℕ) : Monotone (Rank48.budget B) := by
  apply monotone_nat_of_le_succ
  intro m
  conv_rhs => rw [Rank48.budget]
  omega

theorem oneLayer (B s : ℕ) :
    Rank48.budget B (Nat.clog 4 s) + s^2*(2*(B+1)) ≤ Rank48.layer B (Nat.clog 2 s) := by
  have hs := Nat.le_pow_clog (by decide : 1 < 2) s
  have hu := budget_mono B (Nat.clog_mono_right 4 hs)
  have hp : 2*(B+1) ≤ SevenWords.price B := by unfold SevenWords.price; omega
  unfold Rank48.layer
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hs 2).trans (by omega)) hp)

theorem gridLayer (B x s : ℕ) (hs : 0 < s) :
    MomentGrid.columns B s x s s ≤ count x s * Rank48.layer B (Nat.clog 2 s) := by
  have h := single hs (le_refl s)
  have ht : count x s * count s s * count s s ≤ count x s := by
    simpa only [mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (le_refl (count x s)) h) h
  exact Nat.mul_le_mul ht (oneLayer B s)

theorem tilesCover (x s : ℕ) (hs : 0 < s) (hx : s ≤ x) :
    1 ≤ count x s ∧ count x s * s ≤ 2*x := by
  have hp : 0 < x := hs.trans_le hx
  have h := Nat.div_mul_le_self (x+s-1) s
  exact ⟨Nat.zero_lt_of_lt (block hs (⟨0,hp⟩ : Fin x)).isLt,h.trans (by omega)⟩

def growth (r : ℕ) := 12^(Nat.clog 2 r / 2)

theorem scaleRows (s r : ℕ) (hs : 0 < s) (hr : s ≤ r) :
    (48:ℕ)^(Nat.clog 2 s / 2) ≤ 2*s*growth r := by
  have hu : (4:ℕ)^(Nat.clog 2 s / 2) ≤ 2*s := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*(Nat.clog 2 s / 2) ≤ Nat.clog 2 s by omega)).trans
      (Fermat.two_pow_clog_lt hs).le
  rw [show (48:ℕ) = 4*12 by decide,mul_pow]
  exact Nat.mul_le_mul hu
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.clog_mono_right 2 hr)))

theorem growth_le (r : ℕ) (hr : 0 < r) :
    (growth r : ℝ) ≤ (2*(r:ℝ))^(9/5:ℝ) := by
  have ht : (12:ℝ) ≤ 4^(9/5:ℝ) := by
    have he := Rank48.exponent.1
    rw [show (14/5:ℝ) = 9/5+1 by norm_num,Real.rpow_add (by norm_num : (0:ℝ) < 4),
      Real.rpow_one] at he
    linarith
  let j := Nat.clog 2 r / 2
  have hu : (4:ℝ)^j ≤ 2*r := by
    suffices (4:ℕ)^j ≤ 2*r by exact_mod_cast this
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*j ≤ Nat.clog 2 r by unfold j; omega)).trans (Fermat.two_pow_clog_lt hr).le
  simp only [growth,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ ((4:ℝ)^(9/5:ℝ))^j := pow_le_pow_left₀ (by norm_num) ht _
    _ = ((4:ℝ)^j)^(9/5:ℝ) := by
      rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (9/5:ℝ),
        Real.rpow_natCast_mul (by norm_num)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hu (by norm_num)

def rowWork (B r : ℕ) :=
  4*(8*B+148000)*growth r*SevenWords.price B

theorem arithmetic_rows (B x s r : ℕ) (hs : 0 < s) (hx : s ≤ x) (hr : s ≤ r) :
    arithmetic B x s ≤ x*rowWork B r := by
  obtain ⟨hc,ht⟩ := tilesCover x s hs hx
  let m := Nat.clog 2 s
  let c := count x s
  have hw : Quadrants.work B m ≤ c*Quadrants.work B m := Nat.le_mul_of_pos_left _ hc
  have hu : c * 48^(m/2) ≤ 4*x*growth r := by
    refine (Nat.mul_le_mul_left c (scaleRows s r hs hr)).trans ?_
    calc
      _ = 2*(c*s)*growth r := by ring
      _ ≤ 2*(2*x)*growth r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
      _ = _ := by ring
  calc
    arithmetic B x s ≤ c*(Quadrants.work B m + Rank48.layer B m) := by
      rw [mul_add c]
      exact Nat.add_le_add hw (gridLayer B x s hs)
    _ ≤ c*((8*B+148000)*48^(m/2)*SevenWords.price B) :=
      Nat.mul_le_mul_left c (Quadrants.total_work B m)
    _ = (8*B+148000)*(c*48^(m/2))*SevenWords.price B := by ring
    _ ≤ (8*B+148000)*(4*x*growth r)*SevenWords.price B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ = _ := by unfold rowWork; ring

def fixedWork (B α : ℕ) := Quadrants.work B 0 * factor B α

theorem calculation_rows (B α x s r : ℕ) (hb : 1 ≤ B) (hx : s ≤ x) (hr : s ≤ r) :
    calculation B α x s ≤ fixedWork B α + x*(rowWork B r * factor B α) := by
  refine (calculation_le B α x s hb).trans ?_
  by_cases h : s = 0
  · subst s
    simp [arithmetic,MomentGrid.columns,TileGrid.count,fixedWork]
  · rw [← mul_assoc x]
    exact (Nat.mul_le_mul_right _ (arithmetic_rows B x s r (Nat.pos_of_ne_zero h) hx hr)).trans
      (Nat.le_add_left _ _)

end DyadicRank.Cache.Slots.Deferred.Direct
