import HasseGridFormula

/-! Inspect the magnitude of a determinant without allocating a padded
word. Opposite signs together need just the position of the first set
bit. For the remaining positive values, packing disjoint fields preserves
the sum of their bit counts. -/
namespace HasseCounting.Stack
namespace Minor
open HasseVertexCoverFPT Routines
set_option maxHeartbeats 1500000

def ones (x : ℕ) := (encodeCount x).count true

private theorem ones_value (xs : List Bool) : ones (value xs) = xs.count true := by
  obtain ⟨p, pad⟩ := pad_word xs
  have zero : (List.replicate p false).count true = 0 := List.count_eq_zero.mpr (by simp)
  calc
    ones (value xs) = (encodeCount (value xs) ++ List.replicate p false).count true := by
      simp only [ones,List.count_append,zero,Nat.add_zero]
    _ = xs.count true := congrArg (fun u : List Bool => u.count true) pad.symm

private theorem ones_join {w x : ℕ} (hx : x < 2^w) (y : ℕ) :
    ones (x + 2^w*y) = ones x + ones y := by
  have h := ones_value (bits w x ++ bits y y)
  rw [value_append,bits_length,List.count_append,← ones_value,← ones_value,
    value_bits,value_bits,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt y.lt_two_pow_self] at h
  exact h

/-- Removing a common power of two leaves the positive tail charge
unchanged, including at points where different scaled polynomials coincide. -/
theorem ones_scale (e x : ℕ) : ones (2^e*x) = ones x := by
  simpa [show ones 0 = 0 by simp [ones,encodeCount]] using
    ones_join (w := e) (x := 0) (by positivity) x

def pack (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2^w * pack w xs

/-- One popcount per block suffices when each value fits its field. -/
theorem ones_pack (w : ℕ) (xs : List ℕ) (fit : ∀ x ∈ xs, x < 2^w) :
    ones (pack w xs) = (xs.map ones).sum := by
  induction xs with
  | nil => simp [pack,ones,encodeCount]
  | cons x xs ih =>
    rw [pack,ones_join (fit x List.mem_cons_self),
      ih (fun y hy => fit y (List.mem_cons_of_mem _ hy)),List.map_cons,List.sum_cons]

private def lowZeros : List Bool → ℕ
  | [] => 0
  | false :: xs => lowZeros xs + 1
  | true :: _ => 0

/-- The two-adic valuation of a positive integer, with zero mapped to zero. -/
def valuation (x : ℕ) := lowZeros (encodeCount x)

private theorem encode_bit (b : Bool) {x : ℕ} (h : 0 < bit b + 2*x) :
    encodeCount (bit b + 2*x) = b :: encodeCount x := by
  have k : bit b < 2 := by cases b <;> decide
  have nz : bit b ≠ 0 ∨ x ≠ 0 := by omega
  have e : (bit b == 1) = b := by cases b <;> rfl
  simp only [encodeCount,Nat.digits_add 2 (by decide) _ _ k nz,List.map_cons,e]

theorem valuation_scale {x : ℕ} (hx : 0 < x) (e : ℕ) :
    valuation (2^e*x) = valuation x + e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have step : encodeCount (2*(2^e*x)) = false :: encodeCount (2^e*x) := by
      have pos : 0 < bit false + 2*(2^e*x) := by positivity
      simpa only [show bit false = 0 from rfl,zero_add] using encode_bit false pos
    rw [pow_succ',Nat.mul_assoc,valuation,step,lowZeros]
    exact congrArg Nat.succ ih

theorem valuation_factor (e x : ℕ) : valuation (2^e*(1+2*x)) = e := by
  have odd : valuation (1+2*x) = 0 := by
    have pos : 0 < bit true + 2*x := by change 0 < 1 + 2*x; omega
    change lowZeros (encodeCount (bit true + 2*x)) = 0
    rw [encode_bit true pos,lowZeros]
  rw [valuation_scale (x := 1+2*x) (by omega),odd,Nat.zero_add]

private theorem complement_count (xs : List Bool) :
    xs.count true + (runMap negStep false xs).2.count true = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have step : (runMap negStep false (b :: xs)).2 =
        (!b) :: (runMap negStep false xs).2 := by cases b <;> rfl
    rw [step]
    cases b <;> simp [List.count_cons] <;> omega

/-- The initial carry copies the low zeros and the first one. The
remaining bits are complementary, even when the tail is empty. -/
private theorem pair_count (xs : List Bool) (pos : 0 < value xs) :
    xs.count true + (runMap negStep true xs).2.count true + valuation (value xs) =
      xs.length + 1 := by
  induction xs with
  | nil => simp [value] at pos
  | cons b xs ih =>
    rw [value] at pos
    rw [value,valuation,encode_bit b pos]
    cases b
    · have prev := ih (by simp [bit] at pos; omega)
      have step : (runMap negStep true (false :: xs)).2 =
          false :: (runMap negStep true xs).2 := rfl
      rw [step,lowZeros]
      unfold valuation at prev
      simp [List.count_cons] <;> omega
    · have tail := complement_count xs
      have step : (runMap negStep true (true :: xs)).2 =
          true :: (runMap negStep false xs).2 := rfl
      rw [step,lowZeros]
      simp [List.count_cons] <;> omega

private theorem positive_word {W x : ℕ} (pos : 0 < x) (fit : x ≤ 2^W) :
    value (enc (W+1) x) = x ∧ bad W x = 0 := by
  have rd := value_enc_nat (W+1) x (by rw [pow_succ]; omega)
  have nz : (enc (W+1) x).count true ≠ 0 := by
    intro h
    have := (value_eq_zero_iff _).mpr (List.count_eq_zero.mp h)
    omega
  exact ⟨rd, ite_eq_right nz⟩

private theorem inspect_pos {W x : ℕ} (pos : 0 < x) (fit : x ≤ 2^W) :
    inspection W x = ones x := by
  obtain ⟨rd,ok⟩ := positive_word pos fit
  rw [inspection,ok,← ones_value,rd,Nat.mul_zero,Nat.add_zero]

/-- The unpadded magnitude may be exactly 2^W when the visit is the
most negative representable word. Both words still have a set bit. -/
theorem inspection_pair {W x : ℕ} (pos : 0 < x) (fit : x ≤ 2^W) :
    inspection W x + inspection W (-(x : ℤ)) + valuation x = W + 2 := by
  obtain ⟨rd,ok⟩ := positive_word pos fit
  have bound : (x : ℤ) ≤ 2^W := by exact_mod_cast fit
  have neg : bad W (-(x : ℤ)) = 0 :=
    (bad_eq_zero_iff (by omega) (by omega)).mpr (by omega)
  have counts := pair_count (enc (W+1) x) (by rw [rd]; exact pos)
  rw [neg_enc,rd,enc_length] at counts
  simpa only [inspection,ok,neg,Nat.mul_zero,Nat.add_zero] using counts

/-- Cost of a batch on a positive tail with uniform multiplicities.
Only the unpaired copies require the popcounts of the values. -/
theorem inspection_batch (W pairs singles : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (fit : ∀ i ∈ s, 0 < f i ∧ f i ≤ 2^W) :
    (∑ i ∈ s, ((pairs+singles)*inspection W (f i) + pairs*inspection W (-(f i : ℤ)))) =
      pairs * ((W+2)*s.card - ∑ i ∈ s, valuation (f i)) +
        singles * ∑ i ∈ s, ones (f i) := by
  let both := fun i => inspection W (f i) + inspection W (-(f i : ℤ))
  have eq : (∑ i ∈ s, both i) + (∑ i ∈ s, valuation (f i)) = (W+2)*s.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ s, (W+2) :=
        Finset.sum_congr rfl fun i hi => inspection_pair (fit i hi).1 (fit i hi).2
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have diff : (∑ i ∈ s, both i) = (W+2)*s.card - ∑ i ∈ s, valuation (f i) := by omega
  calc
    _ = ∑ i ∈ s, (pairs * both i + singles * ones (f i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold both
      rw [inspect_pos (fit i hi).1 (fit i hi).2]
      ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,diff]

theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton,Finset.sum_range_succ,ih]

/-- A block of n values with a common power of two removed. Charge the
common exponent n times in the paired term and count all unpaired bits
in one packed integer. The field width w only bounds normalized values. -/
theorem inspection_packed (W pairs singles e w n : ℕ) (f : ℕ → ℕ)
    (fit : ∀ i < n, 0 < f i ∧ 2^e * f i ≤ 2^W ∧ f i < 2^w) :
    (∑ i ∈ Finset.range n, ((pairs+singles)*inspection W (2^e * f i : ℕ) +
        pairs*inspection W (-((2^e * f i : ℕ) : ℤ)))) =
      pairs * ((W+2)*n - ((∑ i ∈ Finset.range n, valuation (f i)) + n*e)) +
        singles * ones (pack w ((List.range n).map f)) := by
  have scaled (i : ℕ) (hi : i ∈ Finset.range n) : 0 < 2^e * f i ∧ 2^e * f i ≤ 2^W := by
    obtain ⟨pos,le,_⟩ := fit i (Finset.mem_range.mp hi)
    exact ⟨by positivity,le⟩
  have vals : (∑ i ∈ Finset.range n, valuation (2^e * f i)) =
      (∑ i ∈ Finset.range n, valuation (f i)) + n*e := by
    calc
      _ = ∑ i ∈ Finset.range n, (valuation (f i) + e) :=
        Finset.sum_congr rfl fun i hi => valuation_scale (fit i (Finset.mem_range.mp hi)).1 e
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  have fields : ∀ x ∈ (List.range n).map f, x < 2^w := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (fit i (List.mem_range.mp hi)).2.2
  rw [inspection_batch W pairs singles (Finset.range n) (fun i => 2^e * f i) scaled,
    Finset.card_range,vals,ones_pack w _ fields,List.map_map,sum_range_list]
  simp only [Function.comp_def,ones_scale]

def compactInspection (W : ℕ) (z : ℤ) :=
  if z = 0 then 2 else if z < 0 then
    W + 2 - (ones z.natAbs + valuation z.natAbs)
  else ones z.natAbs

theorem inspection_compact {W : ℕ} {z : ℤ} (lo : -2^W ≤ z) (hi : z < 2^W) :
    inspection W z = compactInspection W z := by
  by_cases zero : z = 0
  · subst z
    have h : (enc (W+1) 0).count true = 0 := List.count_eq_zero.mpr (by simp [Arith.enc_zero])
    simp [inspection,bad,compactInspection,h]
  have abs := Int.natAbs_eq z
  have pos : 0 < z.natAbs := by omega
  have fit : z.natAbs ≤ 2^W := natAbs_lt lo hi
  have plus := inspect_pos pos fit
  rw [compactInspection,ite_eq_right zero]
  by_cases hs : z < 0
  · have pair := inspection_pair pos fit
    rw [plus,show -(z.natAbs : ℤ) = z by omega] at pair
    rw [ite_eq_left hs]
    omega
  · rw [ite_eq_right hs]
    rwa [show (z.natAbs : ℤ) = z by omega] at plus

theorem visitsSum_compact {W E c M : ℕ} {P : ℕ → ℕ → ℤ}
    (hP : ∀ q < M, ∀ p < c, |P q p| ≤ E) (hE : 1 ≤ E)
    (hW : (c+1).factorial * E^(c+1) < 2^W) :
    visitsSum P c M (inspection W) = visitsSum P c M (compactInspection W) := by
  unfold visitsSum
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (fun xs : List ℕ => xs.sum) ?_
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨lo,hi⟩ := roundValues_range hP hE hW _ x hx
  exact inspection_compact lo hi

end Minor

namespace SampleSweep.Segment
open Minor Grid Layout

/-- The original duration using only unpadded magnitudes in the
point-dependent term, with no assumption on which signs occur. -/
theorem gridTicks_compact (h n : ℕ) :
    gridTicks h n = gridFixed h n + gridVisits h n (compactInspection (Layout.width h n)) := by
  rw [gridTicks_formula]
  refine congrArg (Nat.add (gridFixed h n)) ?_
  unfold gridInspections gridVisits
  refine Finset.sum_congr rfl fun j hj => ?_
  let E := 1 + points h n * (2*h+2)^(h*(h+3))
  have hw : (h*(h+3)+1).factorial * E^(h*(h+3)+1) < 2^(Layout.width h n) := by
    have ht : h*(h+3)+1 = types h := by rw [← types_pred]; exact (types_succ h).symm
    unfold E
    rw [ht, ← types_pred]
    exact width_ok h n
  refine visitsSum_compact (E := E) ?_ (by unfold E; omega) hw
  intro q hq p hp
  have ht : ((j+1 : ℕ) : ℤ) ≤ (points h n : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
  have mul := mul_le_mul ht (powerZ_abs hq hp) (abs_nonneg _) (by positivity)
  unfold pt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show (0 : ℤ) ≤ ((j+1 : ℕ) : ℤ) by positivity)]
  unfold E
  push_cast at mul ⊢
  exact add_le_add (acceptZ_abs h q p) mul

end SampleSweep.Segment
end HasseCounting.Stack
