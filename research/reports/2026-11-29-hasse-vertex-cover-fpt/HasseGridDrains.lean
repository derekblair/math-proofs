import HasseGridSize

/-! The part of grid time that depends on the determinant bits. The
words are one bit wider than the width parameter. Increasing the
number of labels extends the old words and adds one new grid point. -/
namespace HasseCounting.Stack
namespace Minor
open Odometer
set_option maxHeartbeats 1500000

/-- One extra tick for each set bit. A zero word costs one push in
the individual check and one drain at the end of the grid round. -/
def inspection (W : ℕ) (x : ℤ) := (enc (W+1) x).count true + 2 * bad W x

theorem checkTicks_inspection (k W m : ℕ) (x : ℤ) :
    checkTicks k W m x + bad W x =
      m + (W+2) + 1 + 1 + (k*k*(W+1)+1) + (k+1) + inspection W x := by
  unfold checkTicks inspection
  omega

/-- The low bits stay in place, including for the most negative
representable integer. -/
theorem enc_widen {W : ℕ} {x : ℤ} (lo : -2^W ≤ x) (hi : x < 2^W) :
    enc (W+1+1) x = enc (W+1) x ++ [decide (x < 0)] := by
  symm
  apply enc_of_mod (by simp [enc_length])
  have s := sval_enc lo hi
  unfold sval at s
  rw [enc_length, sign_enc lo hi] at s
  rw [value_snoc, enc_length]
  push_cast
  apply Routines.emod_shift (bit (decide (x < 0)) : ℤ)
  rw [pow_succ (2 : ℤ) (W+1)]
  linear_combination s

def negative (x : ℤ) : ℕ := if x < 0 then 1 else 0

theorem inspection_widen {W : ℕ} {x : ℤ} (lo : -2^W ≤ x) (hi : x < 2^W) (d : ℕ) :
    inspection (W+d) x = inspection W x + d * negative x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have p : (2 : ℤ)^W ≤ 2^(W+d) := pow_le_pow_right₀ (by norm_num) (by omega)
    have l : -(2 : ℤ)^(W+d) ≤ x := by omega
    have h : x < (2 : ℤ)^(W+d) := by omega
    have e := enc_widen l h
    have keep : bad (W+d+1) x = bad (W+d) x := by
      by_cases hx : x = 0
      · unfold bad
        rw [e, List.count_append]
        simp [hx]
      · have p' : (2 : ℤ)^(W+d) ≤ 2^(W+d+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [(bad_eq_zero_iff (x := x) (W := W+d+1) (by omega) (by omega)).mpr hx,
          (bad_eq_zero_iff l h).mpr hx]
    have step : inspection (W+d+1) x = inspection (W+d) x + negative x := by
      unfold inspection
      rw [keep, e, List.count_append]
      by_cases hx : x < 0 <;> simp [negative, hx]
      omega
    change inspection (W+d+1) x = inspection W x + (d+1) * negative x
    rw [step, ih, Nat.succ_mul, Nat.add_assoc]

/-- Keep every visit in the mask, including the orientation of each
appended row. A zero-size raw minor is skipped. -/
def roundValues (P : ℕ → ℕ → ℤ) (c M : ℕ) (w : List ℕ) : List ℤ :=
  let ps := picks w 0 c
  let qs := picks w c M
  if ps.length = qs.length then
    (if ps = [] then [] else [(Matrix.of fun i j : Fin ps.length => sub P qs ps i j).det]) ++
      (skips w c M).map fun k =>
        (Matrix.of fun i j : Fin (ps.length+1) => augSub P qs ps k i j).det
  else []

def visitsSum (P : ℕ → ℕ → ℤ) (c M : ℕ) (f : ℤ → ℕ) :=
  ∑ j ∈ Finset.range (2^(c+M)),
    ((roundValues P c M (unrank 2 (c+M) (2^(c+M)-1-j))).map f).sum

theorem visitsSum_bad (W : ℕ) (P : ℕ → ℕ → ℤ) (c M : ℕ) :
    visitsSum P c M (bad W) = minorsBad W P c M := by
  unfold visitsSum minorsBad
  refine Finset.sum_congr rfl fun j _ => ?_
  let w := unrank 2 (c+M) (2^(c+M)-1-j)
  change ((roundValues P c M w).map (bad W)).sum = roundBad W P c M w
  by_cases hl : (picks w 0 c).length = (picks w c M).length
  · simp only [roundValues, roundBad, ite_eq_left hl, List.map_append, List.sum_append, List.map_map]
    refine congrArg₂ Nat.add ?_ rfl
    unfold rawBad
    split <;> simp
  · simp [roundValues, roundBad, hl]

/-- Bound the two orders independently. A missing row is required
before the sweep can perform the test with an appended row. -/
theorem roundValues_range_of_size {W E c M u : ℕ} {P : ℕ → ℕ → ℤ}
    (hP : ∀ q < M, ∀ p < c, |P q p| ≤ E) (hE : 1 ≤ E)
    (hW : (u+1).factorial * E^(u+1) < 2^W) (w : List ℕ)
    (size : (picks w 0 c).length = (picks w c M).length →
      (picks w 0 c).length ≤ u+1 ∧ ∀ k ∈ skips w c M, (picks w 0 c).length + 1 ≤ u+1) :
    ∀ x ∈ roundValues P c M w, -2^W ≤ x ∧ x < 2^W := by
  have hp : ∀ p ∈ picks w 0 c, p < c := fun _ h => lt_of_mem_picks h
  have hq : ∀ q ∈ picks w c M, q < M := fun _ h => lt_of_mem_picks h
  intro x hx
  simp only [roundValues] at hx
  split at hx
  · rename_i hl
    rcases List.mem_append.mp hx with raw | aug
    · split at raw
      · simp at raw
      rw [List.mem_singleton] at raw
      rw [raw]
      refine det_range (size hl).1 hE hW ?_
      intro i j
      exact hP _ (getD_lt hq (by rw [← hl]; exact i.isLt)) _ (getD_lt hp j.isLt)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp aug
      have hk' : k < M := lt_of_mem_skips hk
      refine det_range ((size hl).2 k hk) hE hW ?_
      intro i j
      simp only [Matrix.of_apply, augSub]
      split_ifs
      · rw [abs_one]
        exact_mod_cast hE
      · have hj : (j : ℕ) < (picks w 0 c).length := by omega
        refine hP _ (getD_lt (l := picks w c M ++ [k]) ?_ ?_) _ (getD_lt hp hj)
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hq a ha
          · rw [List.mem_singleton.mp ha]
            exact hk'
        · rw [List.length_append, List.length_singleton, ← hl]
          exact i.isLt
  · simp at hx

theorem roundValues_range {W E c M : ℕ} {P : ℕ → ℕ → ℤ}
    (hP : ∀ q < M, ∀ p < c, |P q p| ≤ E) (hE : 1 ≤ E)
    (hW : (c+1).factorial * E^(c+1) < 2^W) (w : List ℕ) :
    ∀ x ∈ roundValues P c M w, -2^W ≤ x ∧ x < 2^W := by
  have hc := length_picks_le w 0 c
  exact roundValues_range_of_size hP hE hW w fun _ =>
    ⟨Nat.le_succ_of_le hc, fun _ _ => Nat.succ_le_succ hc⟩

theorem visitsSum_widen_of_range {W c M : ℕ} {P : ℕ → ℕ → ℤ}
    (fit : ∀ w, ∀ x ∈ roundValues P c M w, -2^W ≤ x ∧ x < 2^W) (d : ℕ) :
    visitsSum P c M (inspection (W+d)) =
      visitsSum P c M (inspection W) + d * visitsSum P c M negative := by
  unfold visitsSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have range := fit (unrank 2 (c+M) (2^(c+M)-1-j))
  generalize roundValues P c M (unrank 2 (c+M) (2^(c+M)-1-j)) = xs at range ⊢
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lo, hi⟩ := range x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, inspection_widen lo hi d,
      ih (fun y hy => range y (List.mem_cons_of_mem _ hy)), Nat.mul_add]
    omega

theorem visitsSum_widen {W E c M : ℕ} {P : ℕ → ℕ → ℤ}
    (hP : ∀ q < M, ∀ p < c, |P q p| ≤ E) (hE : 1 ≤ E)
    (hW : (c+1).factorial * E^(c+1) < 2^W) (d : ℕ) :
    visitsSum P c M (inspection (W+d)) =
      visitsSum P c M (inspection W) + d * visitsSum P c M negative :=
  visitsSum_widen_of_range (roundValues_range hP hE hW) d

end Minor

namespace Layout
open Minor Grid

/-- The determinant-dependent part of the filter charge. -/
def gridVisits (h n : ℕ) (f : ℤ → ℕ) :=
  ∑ j ∈ Finset.range (points h n),
    visitsSum (pt (acceptZ h) powerZ (j+1)) (h*(h+3)) (2*h+2) f

def gridInspections (h n : ℕ) := gridVisits h n (inspection (width h n))

/-- Every old determinant fits the OLD width. One need only count
negative visits there. The new point is evaluated at the NEW width. -/
theorem gridInspections_succ (h n : ℕ) :
    gridInspections h (n+1) =
      gridInspections h n + types h * gridVisits h n negative +
        visitsSum (pt (acceptZ h) powerZ (points h n + 1)) (h*(h+3)) (2*h+2)
          (inspection (width h (n+1))) := by
  unfold gridInspections gridVisits
  rw [points_succ, Finset.sum_range_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg₂ Nat.add ?_ rfl
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [width_succ]
  let E := 1 + points h n * (2*h+2)^(h*(h+3))
  have hw : (h*(h+3)+1).factorial * E^(h*(h+3)+1) < 2^(width h n) := by
    have ht : h*(h+3)+1 = types h := by rw [← types_pred]; exact (types_succ h).symm
    unfold E
    rw [ht, ← types_pred]
    exact width_ok h n
  refine visitsSum_widen (E := E) ?_ (by unfold E; omega) hw _
  intro q hq p hp
  have ht : ((j+1 : ℕ) : ℤ) ≤ (points h n : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
  have mul := mul_le_mul ht (powerZ_abs hq hp) (abs_nonneg _) (by positivity)
  unfold pt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ ((j+1 : ℕ) : ℤ) by positivity)]
  unfold E
  push_cast at mul ⊢
  exact add_le_add (acceptZ_abs h q p) mul

end Layout
end HasseCounting.Stack
