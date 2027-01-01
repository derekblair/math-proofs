import HasseEdgeTailBounds

/-! A lower bound on both the ones and the zeros in the positive
terms, independent of all sixteen slice entries. Within a progression
modulo eight, the valuation of the derivative determines the bottom
fixed bits. Each subsequent bit flips between the two halves of a
suitable block. We only need seven full blocks of length 2^20. -/
namespace HasseCounting.Stack
set_option exponentiation.threshold 1024

namespace Minor.Tails.Balance
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private def low (w : ℕ) (z : ℤ) := ones (z % (2:ℤ)^w).toNat

private theorem periodic (w : ℕ) (x k : ℤ) :
    low w (x + 2^w*k) = low w x := by
  rw [low, Int.add_mul_emod_self_left]; rfl

private theorem flip (w : ℕ) (x k : ℤ) :
    low (w+1) x + low (w+1) (x + 2^w*(2*k+1)) = 2*low w x + 1 := by
  let r := x % (2:ℤ)^w
  let q := x / (2:ℤ)^w
  have pos : 0 < (2:ℤ)^w := by positivity
  have lo : 0 ≤ r := Int.emod_nonneg _ pos.ne'
  have hi : r < (2:ℤ)^w := Int.emod_lt_of_pos _ pos
  have repr : x = r + 2^w*q := (Int.emod_add_mul_ediv _ _).symm
  have small : r.toNat < 2^w := by
    have h : (r.toNat : ℤ) < 2^w := by rwa [Int.toNat_of_nonneg lo]
    exact_mod_cast h
  have larger : r < 2^(w+1) := by rw [pow_succ]; omega
  have high : r + 2^w < 2^(w+1) := by rw [pow_succ]; omega
  have off (j : ℤ) : low (w+1) (r + 2^(w+1)*j) = low w x := by
    rw [periodic, low, Int.emod_eq_of_lt lo larger]; rfl
  have onBit (j : ℤ) : low (w+1) (r + 2^w + 2^(w+1)*j) = low w x + 1 := by
    rw [periodic, low, Int.emod_eq_of_lt (add_nonneg lo pos.le) high]
    have eq : (r + (2:ℤ)^w).toNat = r.toNat + 2^w*1 := by
      rw [Int.toNat_add lo pos.le, Int.toNat_pow_of_nonneg (by decide : (0:ℤ) ≤ 2), Nat.mul_one]; rfl
    rw [eq, ones_join small, one_bit]; rfl
  rcases (show q = 2*(q/2) ∨ q = 2*(q/2)+1 by omega) with h | h
  · have a : x = r + 2^(w+1)*(q/2) := by rw [repr, pow_succ]; nth_rw 1 [h]; ring
    have b : x + 2^w*(2*k+1) = r + 2^w + 2^(w+1)*(q/2+k) := by rw [a, pow_succ]; ring
    rw [b, show low (w+1) x = low w x from (congrArg (low (w+1)) a).trans (off _), onBit]
    omega
  · have a : x = r + 2^w + 2^(w+1)*(q/2) := by rw [repr, pow_succ]; nth_rw 1 [h]; ring
    have b : x + 2^w*(2*k+1) = r + 2^(w+1)*(q/2+k+1) := by rw [a, pow_succ]; ring
    rw [b, show low (w+1) x = low w x + 1 from (congrArg (low (w+1)) a).trans (onBit _), off]
    omega

private def slope (a : ℤ) : List ℤ → ℤ
  | [] => 0
  | _ :: p => Pivot.value a p + a * slope a p

-- A difference quotient at any two points in the class agrees with
-- the derivative modulo eight. There is no division in this identity.
private theorem difference (a i u : ℤ) (p : List ℤ) :
    ∃ m n : ℤ, Pivot.value (a+8*i) p = Pivot.value a p + 8*m ∧
      Pivot.value (a+8*(i+u)) p =
        Pivot.value (a+8*i) p + 8*u*(slope a p + 8*n) := by
  induction p with
  | nil => exact ⟨0, 0, by simp [Pivot.value, slope]⟩
  | cons c p ih =>
    obtain ⟨m,n,hm,hn⟩ := ih
    refine ⟨i * Pivot.value a p + (a+8*i)*m,
      m + (i+u)*slope a p + (a+8*(i+u))*n, ?_, ?_⟩
    · rw [Pivot.value, Pivot.value, hm]; ring
    · rw [Pivot.value, Pivot.value, hn, hm, slope]; ring

private def depth (v : ℤ) : ℕ :=
  if v%2 ≠ 0 then 0 else if v%4 ≠ 0 then 1 else if v%8 ≠ 0 then 2 else 3

private theorem factor (v n : ℤ) (h : depth v ≠ 3) :
    ∃ k : ℤ, 8*(v+8*n) = 2^(3+depth v)*(2*k+1) := by
  refine ⟨(v+8*n)/2^(depth v+1), ?_⟩
  unfold depth at *
  split_ifs at * <;> norm_num <;> omega

private theorem block (f : ℕ → ℤ) (s : ℕ)
    (shift : ∀ i u : ℕ, ∃ k : ℤ, f (i+u) = f i + (2:ℤ)^s*(u:ℤ)*(2*k+1))
    (q m : ℕ) :
    2 * (∑ i ∈ Finset.range (2^m), low (s+m) (f (i+q))) =
      2^m * (2*low s (f 0) + m) := by
  induction m with
  | zero =>
    obtain ⟨k, eq⟩ := shift 0 q
    rw [Nat.zero_add, mul_assoc] at eq
    rw [pow_zero, Finset.sum_range_one, Nat.zero_add, Nat.add_zero, eq, periodic]
    simp
  | succ m ih =>
    have one (i : ℕ) :
        low (s+m.succ) (f (i+q)) + low (s+m.succ) (f (2^m+i+q)) =
          2*low (s+m) (f (i+q)) + 1 := by
      obtain ⟨k, eq⟩ := shift (i+q) (2^m)
      rw [show 2^m+i+q = i+q+2^m by omega, eq, Nat.add_succ]
      push_cast
      rw [← pow_add]
      exact flip _ _ _
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun i _ => one i), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, ih]
    ring

private def period := 7 * 2^20

private def width (d : ℕ) := 3+d + if d = 3 then 0 else 20
private def credit (d : ℕ) (z : ℤ) := low (3+d) z + if d = 3 then 0 else 10

private theorem progression (a : ℤ) (p : List ℤ) :
    let d := depth (slope a p)
    (∑ i ∈ Finset.range period, low (width d) (Pivot.value (a+8*(i:ℤ)) p)) =
      period * credit d (Pivot.value a p) := by
  let d := depth (slope a p)
  let f := fun i : ℕ => Pivot.value (a+8*(i:ℤ)) p
  change (∑ i ∈ Finset.range period, low (width d) (f i)) = period * credit d _
  have step (i u : ℕ) :
      ∃ n : ℤ, f (i+u) = f i + 8*(u:ℤ)*(slope a p + 8*n) := by
    obtain ⟨_,n,_,eq⟩ := difference a i u p
    exact ⟨n, by simpa only [f, Nat.cast_add] using eq⟩
  have start : f 0 = Pivot.value a p := by simp [f]
  by_cases hd : d = 3
  · have flat : slope a p % 8 = 0 := by
      unfold d depth at hd
      split_ifs at hd <;> omega
    have same (i : ℕ) : low (width d) (f i) = credit d (Pivot.value a p) := by
      obtain ⟨n,eq⟩ := step 0 i
      rw [Nat.zero_add, start] at eq
      have shift : f i = Pivot.value a p + 2^(3+3)*((i:ℤ)*(slope a p / 8+n)) := by
        calc
          f i = Pivot.value a p + 8*(i:ℤ)*(8*(slope a p / 8) + 8*n) := by
            rw [show 8*(slope a p / 8) = slope a p by omega]; exact eq
          _ = _ := by ring
      rw [hd, width, credit, if_pos rfl, if_pos rfl, Nat.add_zero, Nat.add_zero, shift, periodic]
    rw [Finset.sum_congr rfl (fun i _ => same i), Finset.sum_const, Finset.card_range, smul_eq_mul]
  · have move (i u : ℕ) : ∃ k : ℤ, f (i+u) = f i + (2:ℤ)^(3+d)*(u:ℤ)*(2*k+1) := by
      obtain ⟨n,eq⟩ := step i u
      obtain ⟨k,hk⟩ := factor (slope a p) n hd
      refine ⟨k, ?_⟩
      change 8*(slope a p+8*n) = 2^(3+d)*(2*k+1) at hk
      rw [eq, mul_right_comm (8:ℤ), hk]
      ring
    have one (j : ℕ) :
        (∑ i ∈ Finset.range (2^20), low (width d) (f (i+2^20*j))) =
          2^20 * credit d (Pivot.value a p) := by
      have h := block f (3+d) move (2^20*j) 20
      rw [start] at h
      rw [width, credit, if_neg hd, if_neg hd]
      omega
    rw [period, Det.sum_blocks, Finset.sum_congr rfl (fun j _ => one j),
      Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_assoc]

private theorem truncate {z : ℤ} {k w : ℕ} (hz : 0 < z) (fit : z < 2^w) (hk : k ≤ w) :
    ones z.toNat = low k z + ones (z.toNat / 2^k) ∧
      ones z.toNat + k ≤ w + low k z := by
  have size : z.toNat < 2^w := by
    have h : (z.toNat : ℤ) < 2^w := by rwa [Int.toNat_of_nonneg hz.le]
    exact_mod_cast h
  have top : z.toNat / 2^k < 2^(w-k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]
    exact size
  have bits : low k z = ones (z.toNat % 2^k) := by
    have lift : ((z.toNat % 2^k : ℕ) : ℤ) = z % (2:ℤ)^k := by
      rw [Int.natCast_emod, Int.natCast_pow, Int.toNat_of_nonneg hz.le]; rfl
    rw [low, ← lift, Int.toNat_natCast]
  have h := split_bits z.toNat k
  have le := Affine.ones_upper top
  rw [bits]
  omega

private def give (j : Job) (r : ℕ) :=
  let a := ((j.first+r : ℕ) : ℤ)
  let d := depth (slope a j.coeffs)
  let n := credit d (Pivot.value a j.coeffs)
  (n, width d - n)

private theorem bit_bound {x : ℤ} {j : Job} (ok : fits x j = true) {i : ℕ}
    (hi : i < j.size) : j.bits i ≤ j.width := by
  unfold Job.size at hi
  have h := price_at ok (Nat.le_add_right j.first i) (by omega)
  let z := Pivot.value ((j.first+i : ℕ) : ℤ) j.coeffs
  have fit : (z.toNat : ℤ) < 2^j.width := by
    rw [Int.toNat_of_nonneg (show 0 ≤ z from h.1.le)]
    exact h.2.1
  exact Affine.ones_upper (x := z.toNat) (w := j.width) (by exact_mod_cast fit)

private def upperPart (j : Job) (r : ℕ) :=
  let a := ((j.first+r : ℕ) : ℤ)
  let k := width (depth (slope a j.coeffs))
  ∑ i ∈ Finset.range period, ones ((Pivot.value (a+8*(i:ℤ)) j.coeffs).toNat / 2^k)

/-- Only the high parts on the complete blocks and the full values in
the shorter suffix. No subtraction of an assumed subtotal. -/
def residual (j : Job) :=
  (∑ r ∈ Finset.range 8, upperPart j r) +
    ∑ i ∈ Finset.range (j.size - period*8), j.bits (period*8+i)

private theorem class_bounds {x : ℤ} {j : Job} (ok : fits x j = true)
    (long : period*8 ≤ j.size) (wide : 25 ≤ j.width) {r : ℕ} (hr : r < 8) :
    let n := ∑ i ∈ Finset.range period, j.bits (r+8*i)
    n = period * (give j r).1 + upperPart j r ∧ n + period * (give j r).2 ≤ period*j.width := by
  let a := ((j.first+r : ℕ) : ℤ)
  let d := depth (slope a j.coeffs)
  let g := fun i : ℕ => low (width d) (Pivot.value (a+8*(i:ℤ)) j.coeffs)
  let top := fun i : ℕ => ones ((Pivot.value (a+8*(i:ℤ)) j.coeffs).toNat / 2^(width d))
  have small : width d ≤ j.width := by
    unfold width d depth
    split_ifs <;> omega
  have one (i : ℕ) (hi : i ∈ Finset.range period) :
      j.bits (r+8*i) = g i + top i ∧ j.bits (r+8*i) + width d ≤ j.width + g i := by
    have le := Finset.mem_range.mp hi
    unfold Job.size at long
    have h := price_at ok (Nat.le_add_right j.first (r+8*i)) (by omega)
    have eq : a + 8*(i:ℤ) = ((j.first+(r+8*i) : ℕ) : ℤ) := by
      unfold a
      push_cast
      ring
    unfold g top Job.bits
    rw [eq]
    exact truncate h.1 h.2.1 small
  have parts := Finset.sum_congr (rfl : Finset.range period = _) (fun i hi => (one i hi).1)
  have upper := Finset.sum_le_sum (s := Finset.range period) (fun i hi => (one i hi).2)
  have known : (∑ i ∈ Finset.range period, g i) = period * credit d (Pivot.value a j.coeffs) :=
    progression a j.coeffs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, smul_eq_mul, smul_eq_mul, known] at upper
  rw [Finset.sum_add_distrib, known] at parts
  have cap := Finset.sum_le_sum (s := Finset.range period) (fun i hi =>
    bit_bound ok (i := r+8*i) (by have h := Finset.mem_range.mp hi; omega))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at cap
  change _ = period * credit d (Pivot.value a j.coeffs) + upperPart j r ∧
    _ + period * (width d - credit d (Pivot.value a j.coeffs)) ≤ _
  rw [Nat.mul_sub]
  exact ⟨parts, by omega⟩

private def gained (j : Job) := ((List.range 8).map fun r => (give j r).1).sum
private def saved (j : Job) := ((List.range 8).map fun r => (give j r).2).sum

private theorem job_bounds {x : ℤ} {j : Job} (ok : fits x j = true)
    (long : period*8 ≤ j.size) (wide : 25 ≤ j.width) :
    j.count = period * gained j + residual j ∧ j.count + period * saved j ≤ j.size * j.width := by
  have parts := Finset.sum_congr (rfl : Finset.range 8 = _) fun r hr =>
    (class_bounds ok long wide (r := r) (Finset.mem_range.mp hr)).1
  have upper := Finset.sum_le_sum (s := Finset.range 8) fun r hr =>
    (class_bounds ok long wide (r := r) (Finset.mem_range.mp hr)).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at parts
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_const, Finset.card_range, smul_eq_mul] at upper
  have head : (∑ i ∈ Finset.range (period*8), j.bits i) =
      ∑ q ∈ Finset.range period, ∑ r ∈ Finset.range 8, j.bits (r+8*q) := Det.sum_blocks _ _ _
  rw [← head] at parts upper
  obtain ⟨m, size⟩ := Nat.exists_eq_add_of_le long
  have tail := Finset.sum_le_sum (s := Finset.range m) fun i hi =>
    bit_bound ok (i := period*8+i) (by have lt := Finset.mem_range.mp hi; omega)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at tail
  have rest : j.size - period*8 = m := by omega
  rw [residual, rest, Job.count, size, Finset.sum_range_add, gained, saved, sum_range_list, sum_range_list,
    Nat.add_mul, show period*8*j.width = 8*(period*j.width) by ring]
  omega

-- Values count bits per complete period divided by the length of
-- the period. There is one pair of totals per column-mask batch.
private def data : List (ℕ × ℕ) :=
  [
    (2890,3038), (7862,8102), (7847,8111), (7949,8303), (7479,7829), (7935,8205), (7678,8188), (5490,5842),
    (7828,8134), (7912,8344), (7957,8193), (5567,5837), (8004,8240), (5159,5587), (5542,5836), (2696,2826),
    (7441,7829), (8004,8190), (7774,8202), (5549,5855), (7695,8061), (5718,5860), (5159,5623), (2636,2814),
    (7745,8167), (5524,5838), (5556,5848), (2547,2789), (5493,5695), (2701,2855), (2594,2856), (573,637),
    (7031,7575), (7399,7905), (7582,7988), (5116,5540), (7314,7926), (5143,5619), (5148,5698), (2694,2828),
    (7543,8101), (5129,5603), (5511,5813), (2614,2908), (5146,5616), (2046,2494), (2693,2829), (549,605),
    (7364,7990), (5250,5642), (5189,5657), (2613,2905), (5142,5598), (2647,2909), (2374,2732), (565,645),
    (5090,5628), (2695,2861), (2649,2873), (573,637), (2695,2861), (473,575), (565,645), (71,83),
    (7515,7793), (7943,8261), (7945,8293), (5239,5701), (7782,8046), (5730,5848), (5510,5822), (2637,2805),
    (7641,8199), (5488,5844), (5524,5812), (2593,2815), (5524,5808), (2625,2859), (2573,2763), (573,645),
    (7710,8110), (5684,5894), (5486,5702), (2606,2844), (5681,5897), (2538,2720), (2646,2838), (595,657),
    (5123,5659), (2632,2886), (2628,2928), (573,637), (2634,2926), (580,672), (560,658), (71,83),
    (7254,8066), (5161,5601), (5150,5604), (2378,2684), (5214,5584), (2623,2861), (2627,2899), (577,637),
    (5061,5657), (2646,2838), (2674,2848), (559,655), (2644,2840), (605,647), (574,644), (71,83),
    (5062,5648), (2695,2861), (2700,2856), (569,645), (2660,2832), (593,659), (565,645), (71,83),
    (2381,2763), (590,662), (590,662), (71,83), (590,662), (71,83), (71,83), (0,0),
    (7014,7558), (7437,7965), (7600,8008), (5189,5619), (7300,7944), (5158,5646), (5169,5703), (2650,2830),
    (7578,8090), (5170,5634), (5528,5818), (2620,2826), (5281,5697), (2340,2722), (2639,2807), (557,619),
    (7324,7996), (5227,5649), (5174,5698), (2586,2822), (5168,5644), (2592,2816), (2424,2720), (617,635),
    (5159,5679), (2626,2832), (2593,2853), (573,637), (2602,2814), (569,645), (617,635), (71,83),
    (6595,7549), (4531,5327), (4874,5558), (2345,2705), (4434,5208), (2349,2705), (2198,2636), (557,661),
    (4804,5538), (2370,2710), (2473,2715), (594,624), (2315,2663), (551,651), (551,667), (71,83),
    (4531,5293), (2389,2725), (2298,2612), (596,622), (2370,2650), (597,621), (520,618), (71,83),
    (2340,2756), (553,665), (550,668), (71,83), (555,663), (71,83), (71,83), (0,0),
    (7306,8018), (5146,5658), (5190,5716), (2130,2580), (5083,5665), (2651,2829), (2653,2827), (572,680),
    (5192,5646), (2612,2834), (2615,2831), (499,579), (2649,2847), (541,635), (573,645), (71,83),
    (5143,5639), (2584,2824), (2585,2823), (493,589), (2622,2858), (578,674), (564,688), (71,83),
    (2327,2685), (565,645), (565,645), (71,83), (565,645), (71,83), (71,83), (0,0),
    (4562,5308), (2378,2752), (2321,2703), (541,661), (2354,2742), (597,621), (597,621), (71,83),
    (2341,2755), (555,663), (553,665), (71,83), (550,668), (71,83), (71,83), (0,0),
    (2367,2729), (550,668), (555,663), (71,83), (551,667), (71,83), (71,83), (0,0),
    (471,565), (71,83), (71,83), (0,0), (71,83), (0,0), (0,0), (0,0)
  ]

private def sample (b : ℕ) := data.getD b (0,0)
private def enough (j : Job) := decide (period*8 ≤ j.size ∧ 25 ≤ j.width)
private def valid (b : ℕ) :=
  let xs := Residue.singleCodes b
  (xs.all fun x => enough (job x)) &&
    decide (((xs.map fun x => gained (job x)).sum,
      (xs.map fun x => saved (job x)).sum) = sample b)

set_option maxHeartbeats 32000000
private theorem group0 (i : Fin 16) : valid (16*0+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group1 (i : Fin 16) : valid (16*1+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group2 (i : Fin 16) : valid (16*2+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group3 (i : Fin 16) : valid (16*3+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group4 (i : Fin 16) : valid (16*4+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group5 (i : Fin 16) : valid (16*5+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group6 (i : Fin 16) : valid (16*6+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group7 (i : Fin 16) : valid (16*7+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group8 (i : Fin 16) : valid (16*8+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group9 (i : Fin 16) : valid (16*9+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group10 (i : Fin 16) : valid (16*10+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group11 (i : Fin 16) : valid (16*11+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group12 (i : Fin 16) : valid (16*12+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group13 (i : Fin 16) : valid (16*13+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group14 (i : Fin 16) : valid (16*14+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group15 (i : Fin 16) : valid (16*15+i.val) = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3000000

private theorem checked (g i : Fin 16) : valid (16*g.val+i.val) = true := by
  fin_cases g
  · exact group0 i
  · exact group1 i
  · exact group2 i
  · exact group3 i
  · exact group4 i
  · exact group5 i
  · exact group6 i
  · exact group7 i
  · exact group8 i
  · exact group9 i
  · exact group10 i
  · exact group11 i
  · exact group12 i
  · exact group13 i
  · exact group14 i
  · exact group15 i

private theorem row (b : ℕ) (hb : b ∈ Finset.range 256) : valid b = true := by
  have small := Finset.mem_range.mp hb
  have h : valid (16*(b/16)+b%16) = true :=
    checked ⟨b/16, by omega⟩ ⟨b%16, by omega⟩
  rwa [show 16*(b/16)+b%16 = b by omega] at h

private theorem bounds (xs : List ℤ) (ok : xs.all (fun x => fits x (job x)) = true)
    (size : xs.all (fun x => enough (job x)) = true) :
    (xs.map fun x => (job x).count).sum = period * (xs.map fun x => gained (job x)).sum +
      (xs.map fun x => residual (job x)).sum ∧
    (xs.map fun x => (job x).count).sum + period * (xs.map fun x => saved (job x)).sum ≤
      (xs.map fun x => (job x).size * (job x).width).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok size
    have big := of_decide_eq_true (show decide (period*8 ≤ (job x).size ∧ 25 ≤ (job x).width)
      = true from size.1)
    have one := job_bounds ok.1 big.1 big.2
    have rest := ih ok.2 size.2
    simp only [List.map_cons, List.sum_cons, Nat.mul_add period]
    omega

private theorem batch_bounds (b : ℕ) (hb : b ∈ Finset.range 256) :
    let n := ((Residue.singleCodes b).map fun x => (job x).count).sum
    n = period * (sample b).1 + ((Residue.singleCodes b).map fun x => residual (job x)).sum ∧
      n + period * (sample b).2 ≤ metric b 5 := by
  have h := row b hb
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  have prices := bounds (Residue.singleCodes b) (Bool.and_eq_true_iff.mp (codes_valid b hb)).2 h.1
  rw [← h.2]
  exact prices

private theorem credits :
    ((∑ b ∈ Finset.range 256, (sample b).1), (∑ b ∈ Finset.range 256, (sample b).2)) =
      (780061, 844093) := by
  rw [← sum_range_list, ← sum_range_list]
  decide +kernel

/-- The selected low bits contribute this exact amount before checking any slice. -/
theorem count_split : totalJobs Job.count = 5725672701952 + totalJobs residual := by
  have parts := Finset.sum_congr (rfl : Finset.range 256 = _) fun b hb => (batch_bounds b hb).1
  have a : (∑ b ∈ Finset.range 256, (sample b).1) = 780061 := congrArg Prod.fst credits
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, a, period] at parts
  exact parts

/-- Both bounds are independent of the proposed positive bit counts. -/
theorem count_interval :
    5725672701952 ≤ totalJobs Job.count ∧ totalJobs Job.count ≤ 71767056368414 := by
  have lo := count_split
  have hi := Finset.sum_le_sum (s := Finset.range 256) fun b hb => (batch_bounds b hb).2
  have c : (∑ b ∈ Finset.range 256, (sample b).2) = 844093 := congrArg Prod.snd credits
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, c, period, width_total] at hi
  unfold totalJobs at lo ⊢
  omega

end Minor.Tails.Balance

theorem edge_tail_balanced : 158310634457883 ≤ edgeTail ∧ edgeTail ≤ 224352018124345 := by
  rw [edge_tail_split, Minor.Tails.split_remainder]
  have h := Minor.Tails.Balance.count_interval
  omega

namespace SampleSweep.Segment
set_option maxHeartbeats 2000000

/-- Equivalently, test the low 45 bits of the sum on the positive
polynomial tails. Its only possible lift in the interval adds 2^45. -/
theorem edge_positive_residue :
    Minor.Tails.totalJobs Minor.Tails.Job.count % 2^45 = 2094217472013 ↔ GridResidues := by
  rw [edge_windows_iff, edge_remainder_iff]
  constructor
  · intro h
    have bounds := Minor.Tails.Balance.count_interval
    have lift := Nat.mod_add_div (Minor.Tails.totalJobs Minor.Tails.Job.count) (2^45)
    rw [h] at lift
    omega
  · intro h
    rw [h]
    decide

/-- An alternative target that does not count the selected bits again. -/
theorem edge_residual_iff :
    Minor.Tails.totalJobs Minor.Tails.Balance.residual = 31552916858893 ↔ GridResidues := by
  rw [edge_windows_iff, edge_remainder_iff, Minor.Tails.Balance.count_split]
  omega

/-- The balanced digits also fix one more leading digit for each
four-label clock. -/
theorem edge_leading_4 : Leading 1 edgePaired4 14 :=
  leading_of_bounds edge_tail_balanced edge_prediction_4 (by decide) (by decide) (by decide)

/-- A match on any one of the eight low words would now suffice. -/
theorem edge_residues_45 :
    EdgeResidues 0 edgePaired3 (2^45) ∧ EdgeResidues 1 edgePaired4 (2^45) ∧
    EdgeResidues 2 edgePaired5 (2^45) ∧ EdgeResidues 3 edgePaired6 (2^45) :=
  edge_residues_of_bounds edge_tail_balanced (by decide) (by decide)

end SampleSweep.Segment
end HasseCounting.Stack
