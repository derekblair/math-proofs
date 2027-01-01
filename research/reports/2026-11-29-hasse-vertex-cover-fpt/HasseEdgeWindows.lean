import HasseEdgeReplay
import HasseEdgeDrainBounds

/-! Recover the four grid times together, without the visit or tail
tables. Only the residues in GridResidues are assumed. The common
negative count from point 21 onward is determined by the endpoint
difference. The count over the first twenty points stays unknown. -/
namespace HasseCounting.Stack
open Minor Odometer
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Minor.Fixed

private def rowWords (d : ℕ) (v : List ℕ) :=
  if d = (picks v 0 6).length then
    (if d = 0 then 0 else 1) + (skips v 0 6).length
  else 0

private def bySize := [6,36,75,80,45,12,1,0,0,0,0]

private theorem row_words (d : Fin 11) :
    (∑ q ∈ Finset.range 64, rowWords d.val (unrank 2 6 q)) = bySize.getD d.val 0 := by
  rewrite [← sum_range_list]
  fin_cases d <;> decide +kernel

private theorem mask_words (P : ℕ → ℕ → ℤ) {u : List ℕ} (hu : u.length = 10)
    (v : List ℕ) :
    ((roundValues P 10 6 (u ++ v)).map (fun _ => (1:ℕ))).sum =
      rowWords (picks u 0 10).length v := by
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one,
    roundValues, rowWords, col_mask hu, row_mask hu, free_mask hu, List.length_eq_zero_iff]
  split_ifs <;> simp only [List.length_append, List.length_map, List.length_singleton,
    List.length_nil]

set_option maxHeartbeats 16000000 in
/-- Split the masks at the row boundary. A size-zero selection has no
ordinary determinant, but still has all six appended-row visits. -/
theorem visits_per_point (t : ℕ) : edgeVisits t (fun _ => 1) = 26025 := by
  let P := Grid.pt (Grid.acceptZ 2) Grid.powerZ t
  let price := fun w => ((roundValues P 10 6 w).map (fun _ => (1:ℕ))).sum
  have mask (w : List ℕ) :
      ((roundValues (Grid.pt (Grid.acceptZ 2) Grid.powerZ t) 10 6 w).map
        (fun _ => (1:ℕ))).sum = price w := rfl
  obtain ⟨N, sizeN⟩ : ∃ N, (2:ℕ)^(10+6) = N := ⟨_, rfl⟩
  rw [edgeVisits, visitsSum, sizeN,
    Finset.sum_congr rfl (fun j _ => mask (unrank 2 (10+6) (N-1-j))),
    Finset.sum_range_reflect (fun j => price (unrank 2 (10+6) j)) N, ← sizeN, mask_sum price]
  have one (p : ℕ) : (∑ q ∈ Finset.range 64,
      price (unrank 2 10 p ++ unrank 2 6 q)) =
      bySize.getD (picks (unrank 2 10 p) 0 10).length 0 := by
    simp only [price, mask_words P (length_unrank 2 10 p)]
    exact row_words ⟨(picks (unrank 2 10 p) 0 10).length,
      Nat.lt_succ_of_le (length_picks_le _ _ _)⟩
  rewrite [Finset.sum_congr rfl (fun p _ => one p), ← sum_range_list]
  decide +kernel

end Minor.Fixed

private theorem negative_limit (t : ℕ) : edgeVisits t negative ≤ 26025 := by
  have bound (xs : List ℤ) : (xs.map negative).sum ≤ (xs.map (fun _ => (1:ℕ))).sum := by
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (by unfold negative; split <;> decide) ih
  obtain ⟨N, sizeN⟩ : ∃ N, (2:ℕ)^(10+6) = N := ⟨_, rfl⟩
  rw [← Fixed.visits_per_point t, edgeVisits, edgeVisits, visitsSum, visitsSum, sizeN]
  exact Finset.sum_le_sum fun _ _ => bound _

private def earlyNeg := ∑ j ∈ Finset.range 20, edgeVisits (j+1) negative
private def steadyNeg := edgeVisits 21 negative
private def shortSum (n : ℕ) := Layout.gridVisits 2 n (inspection 320)

private theorem early_limit : earlyNeg ≤ 520500 := by
  have h := Finset.sum_le_sum (s := Finset.range 20) (fun j _ => negative_limit (j+1))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  exact h

private theorem negative_count (n : ℕ) :
    Layout.gridVisits 2 n negative = earlyNeg + (Layout.points 2 n-20) * steadyNeg := by
  have point (t : ℕ) (ht : 21 ≤ t) : edgeVisits t negative = steadyNeg := by
    refine visitsSum_tail edge_sweep_signs ht negative ?_
    intro x y h
    have sign : y < 0 ↔ x < 0 := by
      rcases mul_pos_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩ <;> omega
    simp only [negative, sign]
  have total (f : ℕ → ℕ) (z : ℕ) (tail : ∀ t, 21 ≤ t → f t = z) (k : ℕ) :
      (∑ j ∈ Finset.range (20+k), f (j+1)) = (∑ j ∈ Finset.range 20, f (j+1)) + k*z := by
    induction k with
    | zero => simp only [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih, tail (20+k+1) (by omega),
        Nat.succ_mul, Nat.add_assoc]
  have bound : 20 ≤ Layout.points 2 n := by
    change 20 ≤ n+1+60555264
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le bound
  change (∑ j ∈ Finset.range (Layout.points 2 n), edgeVisits (j+1) negative) = _
  rewrite [hk, Nat.add_sub_cancel_left]
  unfold earlyNeg
  exact total (fun t => edgeVisits t negative) steadyNeg point k

private theorem coordinates (n : ℕ) (hn : n ≤ 6) :
    Layout.gridInspections 2 n = shortSum n +
      (Layout.width 2 n - 320) * (earlyNeg + (Layout.points 2 n-20) * steadyNeg) := by
  have width : 320 + (Layout.width 2 n - 320) = Layout.width 2 n := by
    change 320 + (11 * (6*11 + (Layout.points 2 n + 11)) - 320) =
      11 * (6*11 + (Layout.points 2 n + 11))
    omega
  rw [← negative_count]
  unfold Layout.gridInspections shortSum Layout.gridVisits
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have inside := Finset.mem_range.mp hj
  change j < n+1+60555264 at inside
  have h := visitsSum_widen_of_range (edge_word_range (t := j+1) (by omega))
    (Layout.width 2 n - 320)
  rw [width] at h
  exact h

private theorem short_bounds (t : ℕ) :
    26025 ≤ edgeVisits t (inspection 320) ∧ edgeVisits t (inspection 320) ≤ 8354025 := by
  have h := edge_short_point t
  rw [Fixed.visits_per_point] at h
  exact h

private theorem initial_bounds : 1575950849700 ≤ shortSum 3 ∧ shortSum 3 ≤ 505880222753700 := by
  have lo := Finset.sum_le_sum (s := Finset.range (Layout.points 2 3))
    (fun i _ => (short_bounds (i+1)).1)
  have hi := Finset.sum_le_sum (s := Finset.range (Layout.points 2 3))
    (fun i _ => (short_bounds (i+1)).2)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at lo hi
  exact ⟨lo, hi⟩

private theorem short_step (n : ℕ) :
    shortSum n + 26025 ≤ shortSum (n+1) ∧ shortSum (n+1) ≤ shortSum n + 8354025 := by
  have eq : shortSum (n+1) =
      shortSum n + edgeVisits (Layout.points 2 n+1) (inspection 320) := by
    unfold shortSum Layout.gridVisits
    rewrite [Layout.points_succ, Finset.sum_range_succ]; rfl
  rw [eq]
  have h := short_bounds (Layout.points 2 n+1)
  exact ⟨Nat.add_le_add_left h.1 _, Nat.add_le_add_left h.2 _⟩

-- Subtract the first inspection sum from the last. The unknown part
-- after 3996648708 times the steady count is at most 42238575.
-- The 40-bit residue leaves only 95 quotients to check.
private theorem unique_wrap (q : Fin 95) :
    (891126876100 + 1099511627776*q.val) % 3996648708 ≤ 42238575 → q.val = 28 := by
  fin_cases q <;> decide +kernel

private theorem endpoints {e s a d x t : ℕ}
    (he : e ≤ 520500) (hs : s ≤ 26025)
    (ha : 1575950849700 ≤ a ∧ a ≤ 505880222753700)
    (hd : a + 78075 ≤ d ∧ d ≤ a + 25062075)
    (fx : x = a + 666108475 * (e + 60555248*s))
    (ft : t = d + 666108508 * (e + 60555251*s))
    (rx : x % 562949953421312 = 282483455509612)
    (rt : t % 1099511627776 = 800094047280) :
    s = 7926 ∧ x = 319706316430859650156 ∧ t = 319706348108312103984 := by
  have mx := Nat.mod_add_div x 562949953421312
  have mt := Nat.mod_add_div t 1099511627776
  rw [rx] at mx
  rw [rt] at mt
  let q := t / 1099511627776 - (512*(x / 562949953421312) + 257)
  have eq : 891126876100 + 1099511627776*q = (33*e + (d-a)) + 3996648708*s := by
    dsimp only [q]
    omega
  have small : q < 95 := by omega
  have rem : (891126876100 + 1099511627776*q) % 3996648708 ≤ 42238575 := by
    have lt : 33*e + (d-a) < 3996648708 := by omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    omega
  have tag : q = 28 := unique_wrap ⟨q, small⟩ rem
  have steady : s = 7926 := by omega
  have xq : x / 562949953421312 = 567912 := by omega
  have first : x = 319706316430859650156 := by omega
  exact ⟨steady, first, by omega⟩

/-- Low bits of the data-dependent inspection sums in order of label
count. Each sum is also the corresponding clock minus its fixed part. -/
def GridResidues : Prop :=
  Layout.gridInspections 2 3 % 2^49 = 282483455509612 ∧
  Layout.gridInspections 2 4 % 2^22 = 3258275 ∧
  Layout.gridInspections 2 5 % 2^22 = 2130672 ∧
  Layout.gridInspections 2 6 % 2^40 = 800094047280

private theorem recover : GridResidues →
    Layout.gridInspections 2 3 = 319706316430859650156 ∧
    Layout.gridInspections 2 4 = 319706326990010300323 ∧
    Layout.gridInspections 2 5 = 319706337549161104112 ∧
    Layout.gridInspections 2 6 = 319706348108312103984 := by
  have middle {e a b c d x y z t : ℕ}
      (hb : a + 26025 ≤ b ∧ b ≤ a + 8354025)
      (hc : b + 26025 ≤ c ∧ c ≤ b + 8354025) (hd : c + 26025 ≤ d ∧ d ≤ c + 8354025)
      (fx : x = a + 666108475 * (e + 60555248*7926))
      (fy : y = b + 666108486 * (e + 60555249*7926))
      (fz : z = c + 666108497 * (e + 60555250*7926))
      (ft : t = d + 666108508 * (e + 60555251*7926))
      (hx : x = 319706316430859650156) (ht : t = 319706348108312103984)
      (hy : y % 4194304 = 3258275) (hz : z % 4194304 = 2130672) :
      y = 319706326990010300323 ∧ z = 319706337549161104112 := by
    have my := Nat.mod_add_div y 4194304
    have mz := Nat.mod_add_div z 4194304
    rw [hy] at my
    rw [hz] at mz
    -- The three successive increments shift by k, l-k and -l units
    -- of 2^22. Comparing any two cancels the unknown 11*e term.
    let k : ℤ := (↑(y / 4194304) : ℤ) - 76223928210737
    let l : ℤ := (↑(z / 4194304) : ℤ) - 76223930728235
    have left : -1 ≤ 2*k-l ∧ 2*k-l ≤ 1 := by dsimp only [k, l]; omega
    have right : -1 ≤ 2*l-k ∧ 2*l-k ≤ 1 := by dsimp only [k, l]; omega
    have outer : -1 ≤ k+l ∧ k+l ≤ 1 := by dsimp only [k, l]; omega
    have zero : k = 0 ∧ l = 0 := by omega
    dsimp only [k, l] at zero
    omega
  -- Keep the inspection sums opaque to arithmetic normalization.
  have three_steps {a b c d : ℕ}
      (ab : a + 26025 ≤ b ∧ b ≤ a + 8354025)
      (bc : b + 26025 ≤ c ∧ c ≤ b + 8354025)
      (cd : c + 26025 ≤ d ∧ d ≤ c + 8354025) :
      a + 78075 ≤ d ∧ d ≤ a + 25062075 := by omega
  rintro ⟨rx, ry, rz, rt⟩
  -- Normalize the moduli before comparing remainders of closed sums.
  rw [show (2:ℕ)^49 = 562949953421312 by decide] at rx
  rw [show (2:ℕ)^22 = 4194304 by decide] at ry rz
  rw [show (2:ℕ)^40 = 1099511627776 by decide] at rt
  have step {n k : ℕ} (eq : n+1 = k) :
      shortSum n + 26025 ≤ shortSum k ∧ shortSum k ≤ shortSum n + 8354025 := by
    subst k
    exact short_step n
  have ab := step (n := 3) (k := 4) rfl
  have bc := step (n := 4) (k := 5) rfl
  have cd := step (n := 5) (k := 6) rfl
  have steps := three_steps ab bc cd
  have fx := coordinates 3 (by decide)
  have fy := coordinates 4 (by decide)
  have fz := coordinates 5 (by decide)
  have ft := coordinates 6 (by decide)
  rw [show Layout.width 2 3 - 320 = 666108475 by decide,
    show Layout.points 2 3 - 20 = 60555248 by decide] at fx
  rw [show Layout.width 2 4 - 320 = 666108486 by decide,
    show Layout.points 2 4 - 20 = 60555249 by decide] at fy
  rw [show Layout.width 2 5 - 320 = 666108497 by decide,
    show Layout.points 2 5 - 20 = 60555250 by decide] at fz
  rw [show Layout.width 2 6 - 320 = 666108508 by decide,
    show Layout.points 2 6 - 20 = 60555251 by decide] at ft
  have hs : steadyNeg ≤ 26025 := by unfold steadyNeg; exact negative_limit 21
  obtain ⟨steady, x, t⟩ := endpoints (a := shortSum 3) (d := shortSum 6)
    (x := Layout.gridInspections 2 3) (t := Layout.gridInspections 2 6)
    early_limit hs initial_bounds steps fx ft rx rt
  rw [steady] at fx fy fz ft
  obtain ⟨y, z⟩ := middle (e := earlyNeg) (x := Layout.gridInspections 2 3)
    (y := Layout.gridInspections 2 4) (z := Layout.gridInspections 2 5)
    (t := Layout.gridInspections 2 6) ab bc cd fx fy fz ft x t ry rz
  exact ⟨x, y, z, t⟩

/-- Positions 50 through 57, then 59, 63, 66 and 68, numbered from zero.
The caller supplies the low 69 bits of its three-label clock. -/
def UpperSample (u : ℕ) : Prop :=
  u / 1125899906842624 % 256 = 128 ∧ (u / 288230376151711744) &&& 1314 = 1058

-- q counts blocks of 2^58 after reducing the fixed charge modulo 2^69.
-- j is the skipped bit 49. The controller surcharge cancels in the low word.
private def candidate (q j : ℕ) :=
  q*288230376151711744 + 128*1125899906842624 + j*562949953421312 +
    467048821110136 - 575682377083207414028

private abbrev feasible (x : ℕ) : Prop :=
  x ≤ 1049754723048843961200 ∧
  1575950849700 ≤ x % 40336363898526800 ∧ x % 40336363898526800 ≤ 852589683991200

private def checkUpper (q : ℕ) : Bool :=
  if (q % 2048) &&& 1314 = 1058 then
    (List.range 2).all fun j =>
      let x := candidate q j
      decide (feasible x → x = 319706316430859650156)
  else true

private theorem upperBlocks (i : Fin 24) :
    ((List.range 256).all fun j => checkUpper (256*i.val+j)) = true := by
  fin_cases i <;> decide +kernel

private theorem decode_first {x k e s a : ℕ} (hk : k ≤ 11) (he : e ≤ 520500)
    (hs : s ≤ 26025) (ha : 1575950849700 ≤ a ∧ a ≤ 505880222753700)
    (fx : x = a + 666108475 * (e + 60555248*s))
    (low : x % 562949953421312 = 282483455509612)
    (upper : UpperSample ((575682377083207414028+x+k) % 590295810358705651712)) :
    x = 319706316430859650156 ∧ s = 7926 ∧ e ≤ 442263 := by
  let u := 575682377083207414028+x+k
  let q := u / 288230376151711744
  let j := u / 562949953421312 % 2
  have small : q < 6144 := by unfold q u; omega
  have hj : j < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨middle, top⟩ := upper
  have same : (u % 590295810358705651712) / 288230376151711744 = q % 2048 := by
    exact Nat.mod_mul_right_div_self u 288230376151711744 2048
  change ((u % 590295810358705651712) / 288230376151711744) &&& 1314 = 1058 at top
  rw [same] at top
  have chk : checkUpper q = true := by
    have h := List.all_eq_true.mp (upperBlocks ⟨q/256, by omega⟩)
      (q%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change checkUpper (256*(q/256)+q%256) = true at h
    rwa [Nat.div_add_mod] at h
  rw [checkUpper, ite_eq_left top] at chk
  have test : feasible (candidate q j) → candidate q j = 319706316430859650156 :=
    of_decide_eq_true (List.all_eq_true.mp chk j (List.mem_range.mpr hj))
  have key : candidate q j = x := by
    have bot : u % 562949953421312 = 467048821110136+k := by unfold u; omega
    change (u % (1125899906842624 * 524288)) / 1125899906842624 % 256 = 128 at middle
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 524288)] at middle
    have high := Nat.mod_add_div (u / 1125899906842624) 256
    rw [middle, Nat.div_div_eq_div_mul] at high
    change 128 + 256*q = u / 1125899906842624 at high
    have bit := Nat.mod_add_div (u / 562949953421312) 2
    rw [Nat.div_div_eq_div_mul] at bit
    change j + 2*(u / 1125899906842624) = u / 562949953421312 at bit
    have allBits := Nat.mod_add_div u 562949953421312
    rw [bot, ← bit, ← high] at allBits
    unfold candidate
    omega
  rw [key] at test
  have fit : feasible x := by
    have rem : x % 40336363898526800 = a + 666108475*e := by
      rw [show x = a + 666108475*e + 40336363898526800*s by omega,
        Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (show a + 666108475*e < 40336363898526800 by omega)]
    unfold feasible
    rw [rem]
    omega
  have found := test fit
  omega

private theorem decode_last {e a b c d y z t : ℕ}
    (he : e ≤ 442263) (hab : a + 26025 ≤ b ∧ b ≤ a + 8354025)
    (hbc : b + 26025 ≤ c ∧ c ≤ b + 8354025) (hcd : c + 26025 ≤ d ∧ d ≤ c + 8354025)
    (fx : 319706316430859650156 = a + 666108475 * (e + 60555248*7926))
    (fy : y = b + 666108486 * (e + 60555249*7926))
    (fz : z = c + 666108497 * (e + 60555250*7926))
    (ft : t = d + 666108508 * (e + 60555251*7926))
    (ry : y % 4194304 = 3258275) (rz : z % 4194304 = 2130672)
    (rt : t % 16777216 = 5393456) : t = 319706348108312103984 := by
  have hy := Nat.mod_add_div y 4194304
  have hz := Nat.mod_add_div z 4194304
  have ht := Nat.mod_add_div t 16777216
  rw [ry] at hy
  rw [rz] at hz
  rw [rt] at ht
  -- Each increment can overshoot by less than two units of 2^22.
  have byOne : y / 4194304 ≤ 76223928210737 + 1 := by omega
  have byTwo : z / 4194304 ≤ 76223930728235 + 2 := by omega
  have eq : t / 16777216 = 19055983311433 := by omega
  rw [eq] at ht
  exact ht.symm

/-- Once the first clock is sampled at twelve additional positions, the
last inspection sum needs only 24 low bits. The middle tests stay fixed. -/
theorem edge_split_windows (k : ℕ) (hk : k ≤ 11) :
    GridResidues ↔
      UpperSample ((575682377083207414028 + Layout.gridInspections 2 3 + k) % 2^69) ∧
      Layout.gridInspections 2 3 % 2^49 = 282483455509612 ∧
      Layout.gridInspections 2 4 % 2^22 = 3258275 ∧
      Layout.gridInspections 2 5 % 2^22 = 2130672 ∧
      Layout.gridInspections 2 6 % 2^24 = 5393456 := by
  constructor
  · intro h
    obtain ⟨x, _, _, t⟩ := recover h
    refine ⟨?_, h.1, h.2.1, h.2.2.1, ?_⟩
    · rw [x]
      have rem : (575682377083207414028 + 319706316430859650156 + k) % 2^69 =
          305092883155361412472 + k := by
        rw [show (2:ℕ)^69 = 590295810358705651712 by decide]
        omega
      rw [rem]
      unfold UpperSample
      rw [show (305092883155361412472+k)/288230376151711744 = 1058 by omega]
      exact ⟨by omega, by decide⟩
    · rw [t]
      decide
  rintro ⟨top, rx, ry, rz, rt⟩
  refine ⟨rx, ry, rz, ?_⟩
  rw [show (2:ℕ)^69 = 590295810358705651712 by decide] at top
  rw [show (2:ℕ)^49 = 562949953421312 by decide] at rx
  rw [show (2:ℕ)^22 = 4194304 by decide] at ry rz
  rw [show (2:ℕ)^24 = 16777216 by decide] at rt
  have fx := coordinates 3 (by decide)
  have fy := coordinates 4 (by decide)
  have fz := coordinates 5 (by decide)
  have ft := coordinates 6 (by decide)
  rw [show Layout.width 2 3 - 320 = 666108475 by decide,
    show Layout.points 2 3 - 20 = 60555248 by decide] at fx
  rw [show Layout.width 2 4 - 320 = 666108486 by decide,
    show Layout.points 2 4 - 20 = 60555249 by decide] at fy
  rw [show Layout.width 2 5 - 320 = 666108497 by decide,
    show Layout.points 2 5 - 20 = 60555250 by decide] at fz
  rw [show Layout.width 2 6 - 320 = 666108508 by decide,
    show Layout.points 2 6 - 20 = 60555251 by decide] at ft
  have hs : steadyNeg ≤ 26025 := negative_limit 21
  obtain ⟨x, s, e⟩ := decode_first (x := Layout.gridInspections 2 3)
    (a := shortSum 3) (e := earlyNeg) (s := steadyNeg) hk early_limit hs initial_bounds fx rx top
  rw [s, x] at fx
  rw [s] at fy fz ft
  have ab := short_step 3
  have bc := short_step 4
  have cd := short_step 5
  rw [show (3:ℕ)+1 = 4 by decide] at ab
  rw [show (4:ℕ)+1 = 5 by decide] at bc
  rw [show (5:ℕ)+1 = 6 by decide] at cd
  have last := decode_last (e := earlyNeg) (a := shortSum 3) (b := shortSum 4) (c := shortSum 5)
    (d := shortSum 6) (y := Layout.gridInspections 2 4) (z := Layout.gridInspections 2 5)
    (t := Layout.gridInspections 2 6) e ab bc cd
    fx fy fz ft ry rz rt
  rw [last]
  decide

namespace SampleSweep.Segment

theorem edge_grid_windows : GridResidues ↔
    gridTicks 2 3 = 710165170465262000532056530098754 ∧
    gridTicks 2 4 = 710165205647893852300841982062874 ∧
    gridTicks 2 5 = 710165240830526866069319012620044 ∧
    gridTicks 2 6 = 710165276013161041837506810872637 := by
  rw [gridTicks_formula, gridTicks_formula, gridTicks_formula, gridTicks_formula,
    edge_fixed_3, edge_fixed_4, edge_fixed_5, edge_fixed_6]
  constructor
  · intro h
    obtain ⟨a, b, c, d⟩ := recover h
    rw [a, b, c, d]
    decide
  · rintro ⟨ha, hb, hc, hd⟩
    have a : Layout.gridInspections 2 3 = 319706316430859650156 := Nat.add_left_cancel ha
    have b : Layout.gridInspections 2 4 = 319706326990010300323 := Nat.add_left_cancel hb
    have c : Layout.gridInspections 2 5 = 319706337549161104112 := Nat.add_left_cancel hc
    have d : Layout.gridInspections 2 6 = 319706348108312103984 := Nat.add_left_cancel hd
    rw [GridResidues, a, b, c, d]
    decide

/-- The two controllers at each size differ by eleven ticks, as in
EdgeBudgets. No bit-count table or clock prediction is imported. -/
theorem edge_budgets_of_windows (h : GridResidues) :
    EdgeBudgets 0 (edgeTime 0 4810 710165170465262000532056530098754 (replayBase 0)) ∧
    EdgeBudgets 1 (edgeTime 1 9323 710165205647893852300841982062874 (replayBase 1)) ∧
    EdgeBudgets 2 (edgeTime 2 18074 710165240830526866069319012620044 (replayBase 2)) ∧
    EdgeBudgets 3 (edgeTime 3 34024 710165276013161041837506810872637 (replayBase 3)) := by
  have one {m o g : ℕ} (outside : outsideTicks (oneEdge m) = o)
      (grid : gridTicks 2 (m+3) = g)
      (unit : unitRoot 2 (m+3) [1,1,1,0,0,0,0,0,0,0,0] = edgeUnitPrice (Reader.pairWidth 2 (m+3))) :
      EdgeBudgets m (edgeTime m o g (replayBase m)) := by
    have base : edgeUnsigned m = replayBase m := by
      simp only [edgeUnsigned, unit, edge_work_total, edge_first, replayBase]
    exact edge_budgets outside (edge_prices (m := m) ((gridTicks_compact 2 (m+3)).symm.trans grid) base)
  obtain ⟨a, b, c, d⟩ := edge_grid_windows.mp h
  exact ⟨one edge_outside_prices.1 a edge_unit_price,
    one edge_outside_prices.2.1 b edge_unit_price_4,
    one edge_outside_prices.2.2.1 c edge_unit_price_5,
    one edge_outside_prices.2.2.2 d edge_unit_price_6⟩

end SampleSweep.Segment
end HasseCounting.Stack
