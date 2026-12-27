import HasseDetPositions

/-! The determinant's filter charges all tuples for a pair scan. Only
permutations reach the second scan, which also pays for negations. The
product time is constant there because the record reads are affine in
the row and column indices. -/
namespace HasseCounting.Stack.Det
open Odometer
set_option maxHeartbeats 1200000

private theorem by_position {m : ℕ} {w : List ℕ} (hl : w.length = m)
    (rel : ℕ → ℕ → Bool) (cq : ℕ → ℕ → ℕ) (k : ℕ) :
    pairsTicks rel cq w + violations rel [] w * k =
      2 + singles m digitFee w + doubles m (pairCharge rel cq k) w := by
  have digits : (w.map fun x => 7*x+14).sum = singles m digitFee w := by
    conv_lhs => rw [← ofFn_vector hl, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [pairsTicks_charges, digits, hl, doubles]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range i, pairCharge rel cq k (w.getD i 0) (w.getD j 0))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map] <;> rfl

/-- Every violation in the filter costs a push and a drain. -/
theorem ordered_charges {m : ℕ} {w : List ℕ} (hl : w.length = m) (cp : ℕ) :
    orderedTicks never (fun _ _ => 1) w cp =
      4 + singles m digitFee w + doubles m filterFee w +
        (if violations never [] w = 0 then cp else 0) := by
  have fee : pairCharge never (fun _ _ => 1) 1 = filterFee := by
    funext x y
    by_cases h : x = y <;> simp [pairCharge, filterFee, ind, never, h] <;> ring
  have scan := by_position hl never (fun _ _ => 1) 1
  rw [fee, Nat.mul_one] at scan
  simp only [orderedTicks]
  omega

private theorem sign_charges {m : ℕ} (W : ℕ) (σ : Equiv.Perm (Fin m)) :
    signTicks W (List.ofFn fun i => (σ i : ℕ)) =
      5 + singles m digitFee (List.ofFn fun i => (σ i : ℕ)) +
        doubles m (signFee W) (List.ofFn fun i => (σ i : ℕ)) := by
  let w := List.ofFn fun i => (σ i : ℕ)
  let cmp := fun x y : ℕ => 3*min x y+3
  have fee : doubles m (pairCharge below cmp (6*W+15)) w = doubles m (signFee W) w := by
    unfold doubles w
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have lt : j < i := Finset.mem_Iio.mp hj
    have ne : (σ i : ℕ) ≠ σ j := fun h => lt.ne (σ.injective (Fin.ext h)).symm
    simp only [getD_ofFn]
    by_cases inv : (σ i : ℕ) < σ j <;>
      simp [pairCharge, cmp, signFee, ind, below, ne, inv] <;> ring
  have scan := by_position (show w.length = m from List.length_ofFn) below cmp (6*W+15)
  rw [fee] at scan
  calc
    _ = pairsTicks below cmp w + violations below [] w * (6*W+15) + 3 := by
      simp only [signTicks, w, cmp]
      ring
    _ = _ := by rw [scan]; unfold w; ring

def productFixed (m W : ℕ) :=
  m*(24 + 8*(W+1) + Routines.mulCost (W+1) + 2*m) +
    ((3*(W+1)+5)*m + (3*(W+1)+9)) * m.choose 2 + m*m + 3

/-- The column indices sum to `m.choose 2` and so do their permuted rows. -/
theorem product_charges {m : ℕ} (W : ℕ) (σ : Equiv.Perm (Fin m)) :
    productTicks m W (List.ofFn fun i => (σ i : ℕ)) = productFixed m W := by
  have ids : (∑ i : Fin m, i.val) = m.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_indices]
  have perm : (∑ i : Fin m, (σ i).val) = m.choose 2 :=
    (Equiv.sum_comp σ Fin.val).trans ids
  have factor (i d : ℕ) :
      factorTicks m W i d + 1 =
        (20 + 8*(W+1) + Routines.mulCost (W+1) + 2*m) +
          ((3*(W+1)+5)*m)*i + (3*(W+1)+7)*d := by
    unfold factorTicks Records.readCost
    ring
  let w := List.ofFn fun i => (σ i : ℕ)
  have reads : (∑ i ∈ Finset.range m, (factorTicks m W i (w.getD i 0) + 1)) =
      m*(20 + 8*(W+1) + Routines.mulCost (W+1) + 2*m) +
        ((3*(W+1)+5)*m)*m.choose 2 + (3*(W+1)+7)*m.choose 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => factorTicks m W i (w.getD i 0) + 1)]
    simp only [w, getD_ofFn, factor]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, ids, perm]
  have restore : (w.reverse.map fun d => 2*d+4).sum = 2*m.choose 2 + m*4 := by
    rw [List.map_reverse, List.sum_reverse]
    unfold w
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, perm]
  change productTicks m W w = _
  rw [productTicks, reads, restore, productFixed]
  ring

def termFixed (m W : ℕ) := 3*W+7 + productFixed m W + (8*W+16) + 5

/-- The only position-dependent work of a surviving term is its sign scan. -/
theorem term_charges {m : ℕ} (W : ℕ) (σ : Equiv.Perm (Fin m)) :
    termTicks m W (List.ofFn fun i => (σ i : ℕ)) =
      termFixed m W + singles m digitFee (List.ofFn fun i => (σ i : ℕ)) +
        doubles m (signFee W) (List.ofFn fun i => (σ i : ℕ)) := by
  rw [termTicks, product_charges, sign_charges, termFixed]
  ring

end HasseCounting.Stack.Det
