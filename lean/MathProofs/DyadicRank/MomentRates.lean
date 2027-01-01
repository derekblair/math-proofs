import MathProofs.DyadicRank.MomentBlocks

/-! Count the actual triples of blocks and compare the result with
the three charges of Section 6. The exponent is fixed throughout. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier

def w : ℝ := 14/5

def rate (B : ℕ) : ℝ := 73*4^w*SevenWords.price B + opColumns B

theorem op_le (B : ℕ) : (opColumns B : ℝ) ≤ rate B :=
  le_add_of_nonneg_left (by positivity)

theorem rate_nonneg (B : ℕ) : 0 ≤ rate B := (Nat.cast_nonneg _).trans (op_le B)

theorem grid_le (B a c d : ℕ) (hd : 0 < d) :
    (grid B a c d : ℝ) ≤ tiled a c d w * rate B := by
  refine (Rank48.grid_le (a := a) (c := c) (b := B) (w := w)
    (by norm_num [w]) Rank48.exponent.1 hd).trans ?_
  change tiled a c d w * _ ≤ _
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (by unfold tiled; positivity)

variable {V K : Type} {B x y R p S : ℕ}

private theorem strip_sum (a : Rect V K) (hs : x+y = S) (hr : 1 ≤ R) (hS : 0 < S)
    (ha : ∀ z ∈ a, z.length ≤ R) :
    (a.map fun z => columns B (min S R) x z.length y).sum ≤
      a.length * (if S < R then grid B S R S else grid B S S R) := by
  induction a with
  | nil => simp
  | cons z a ih =>
    have hz := ha z List.mem_cons_self
    have hi := ih fun i h => ha i (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (a.length * _)]
    refine Nat.add_le_add ?_ hi
    split
    next h =>
      rw [min_eq_left h.le]
      apply columns_le
      have ht := Nat.mul_le_mul (Nat.mul_le_mul (single hS (show x ≤ S by omega))
        (count_mono S hz)) (single hS (show y ≤ S by omega))
      have h1 : 1 ≤ TileGrid.count S S :=
        Nat.zero_lt_of_lt (TileGrid.block hS (⟨0,hS⟩ : Fin S)).isLt
      rw [mul_one] at ht
      exact ht.trans (Nat.mul_le_mul_right _ h1)
    next h =>
      rw [min_eq_right (le_of_not_gt h)]
      apply columns_le
      have ht := Nat.mul_le_mul (Nat.mul_le_mul (count_mono R (show x ≤ S by omega))
        (single hr hz)) (count_mono R (show y ≤ S by omega))
      simpa only [mul_one] using ht

private theorem pair_grid {d X Y : ℕ} (hd : 0 < d) (hx : X ≤ d) (hy : Y ≤ R) (hs : x ≤ S) :
    columns B d X x Y ≤ grid B S R d := by
  apply columns_le
  simpa only [one_mul] using Nat.mul_le_mul
    (Nat.mul_le_mul (single hd hx) (count_mono d hs)) (count_mono d hy)

private theorem short_price (hr : 1 ≤ R) (hs : 0 < S) (hc : S < R^(p/2)) :
    ((if S < R then grid B S R S else grid B S S R : ℕ) : ℝ) ≤
      2 * tileCharge S R p w * rate B := by
  simp only [tileCharge,← Nat.cast_pow,Nat.cast_lt,ite_eq_left hc]
  by_cases h : S < R
  · simp only [ite_eq_left h]
    exact (grid_le B S R S hs).trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (by unfold tiled; positivity) (rate_nonneg _))
        (by norm_num))
  · simp only [ite_eq_right h]
    exact (grid_le B S S R hr).trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (by unfold tiled; positivity) (rate_nonneg _))
        (by norm_num))

private theorem long_price (hr : 1 ≤ R) (hp : 2 ≤ p) (hc : R^(p/2) ≤ S) :
    (grid B S (R^(p-p/2)) (R^(p/2)) : ℝ) ≤ 2 * tileCharge S R p w * rate B := by
  have hu : R ≤ R^(p/2) := by simpa using Nat.pow_le_pow_right hr (show 1 ≤ p/2 by omega)
  have h₁ := not_lt.mpr (hu.trans hc)
  have h₂ := not_lt.mpr hc
  simp only [tileCharge,← Nat.cast_pow,Nat.cast_lt,ite_eq_right h₁,ite_eq_right h₂]
  refine (grid_le _ _ _ _ (hr.trans hu)).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (by unfold tiled; positivity) (rate_nonneg _))
    (by norm_num)

theorem stripFee_le (a : Rect V K) (hr : 1 ≤ R) (ha : ∀ z ∈ a, z.length ≤ R)
    (hs : 1 < x+y) (hc : x+y < R^(a.length/2)) :
    (stripFee B (min (x+y) R) x y a : ℝ) ≤ rectCost R (x+y) w a * rate B := by
  have ht := strip_sum (B := B) (x := x) (y := y) a rfl hr (by omega) ha
  have hg := short_price (B := B) hr (by omega) hc
  unfold stripFee
  rw [Nat.cast_add,Nat.cast_mul ((a.length+3)*(x+y)*(x+y))]
  have hu := (Nat.cast_le (α := ℝ)).mpr ht
  rw [Nat.cast_mul] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
  refine (add_le_add hv (mul_le_mul_of_nonneg_left (op_le B) (by positivity))).trans_eq ?_
  simp only [rectCost,ite_eq_right (not_le.mpr hs),ite_eq_left hc]
  push_cast
  ring

theorem pairFee_le (a : Rect V K) (hr : 1 ≤ R) (ha : ∀ z ∈ a, z.length ≤ R)
    (hp : 2 ≤ a.length) (hs : 1 < x+y) (hc : R^(a.length/2) ≤ x+y) :
    let k := a.length/2
    (pairFee B (R^k) x y (a.take k) (a.drop k) : ℝ) ≤ rectCost R (x+y) w a * rate B := by
  intro k
  obtain ⟨hu,hv⟩ := dimensions R a ha k (by unfold k; omega)
  have hd : 0 < R^k := pow_pos hr k
  have hg := long_price (B := B) hr hp hc
  have h₁ := ((Nat.cast_le (α := ℝ)).mpr (pair_grid (B := B) hd hu hv (Nat.le_add_right x y))).trans hg
  have h₂ := ((Nat.cast_le (α := ℝ)).mpr (pair_grid (B := B) hd hu hv (Nat.le_add_left y x))).trans hg
  have he : (a.take k).length + (a.drop k).length = a.length := by
    rw [← List.length_append,List.take_append_drop]
  dsimp only [pairFee]
  rw [he,Nat.cast_add,Nat.cast_add,Nat.cast_mul (_ + _)]
  refine (add_le_add (add_le_add h₁ h₂)
    (mul_le_mul_of_nonneg_left (op_le B) (by positivity))).trans_eq ?_
  simp only [rectCost,ite_eq_right (not_le.mpr hs),ite_eq_right (not_lt.mpr hc),k]
  push_cast
  ring

theorem exponent_nonneg (p : ℕ) : 0 ≤ exponent p w := by
  have h : ((p/2 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.div_le_self p 2
  unfold exponent w
  linarith [Nat.cast_nonneg (α := ℝ) p]

variable {q : ℕ}

private theorem many_le (n B : ℕ) (s t : Finset V) (u v : V → ZMod q) (a : Rect V (ZMod q))
    (hp : 2 ≤ a.length) :
    ((cross n B s t u v a).2 : ℝ) ≤ rectCost (span a) (s.card+t.card) w a * rate B := by
  obtain ⟨hr,ha⟩ := span_spec a
  simp only [cross,ite_eq_right (not_lt.mpr hp)]
  split
  next hs => simp [rectCost,hs]
  next hs =>
    split
    · next hc => exact stripFee_le a hr ha (by omega) hc
    · next hc => exact pairFee_le a hr ha hp (by omega) (le_of_not_gt hc)

theorem cross_le (n B : ℕ) (s t : Finset V) (u v : V → ZMod q) (a : Rect V (ZMod q))
    (hr : 1 ≤ R) (ha : ∀ z ∈ a, z.length ≤ R) (hs : s.card+t.card ≤ S) :
    ((cross n B s t u v a).2 : ℝ) ≤
      overhead a.length * (S * (R:ℝ)^exponent a.length w) * rate B := by
  by_cases hp : a.length < 2
  · have h := blockT_ops_at R 1 hr u v hr a s t ha
    have e : exponent a.length w = (a.length : ℝ) := by
      simp [exponent,show a.length/2 = 0 by omega]
    have ht := h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))
    have hcost : ((blockT 1 u v a s t).ops : ℝ) ≤
        overhead a.length * ((S : ℝ) * (R : ℝ)^a.length) := by
      refine ((Nat.cast_le (α := ℝ)).mpr ht).trans_eq ?_
      unfold overhead
      push_cast
      ring
    simp only [cross,ite_eq_left hp,Nat.cast_mul,e,Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (op_le B) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcost (rate_nonneg B))
  have hw : 2 ≤ w := by norm_num [w]
  obtain ⟨hu,hv⟩ := span_spec a
  have hb := rectCost_le (span a) (s.card+t.card) w a (le_of_not_gt hp) hu hw hv
  have hc := charge_le ((s.card+t.card : ℕ) : ℝ) (span a) a.length w (by positivity)
    (by exact_mod_cast hu) (le_of_not_gt hp) hw
  have he := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) (span a))
    (Nat.cast_le.mpr ((span_le a).mpr ⟨hr,ha⟩)) (exponent_nonneg a.length)
  have hz := hc.trans (mul_le_mul (Nat.cast_le.mpr hs) he (by positivity) (by positivity))
  exact (many_le n B s t u v a (le_of_not_gt hp)).trans
    (mul_le_mul_of_nonneg_right (hb.trans
      (mul_le_mul_of_nonneg_left hz (by unfold overhead; positivity))) (rate_nonneg B))

end DyadicRank.MomentGrid
