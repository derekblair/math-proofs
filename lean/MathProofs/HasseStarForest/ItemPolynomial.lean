import MathProofs.HasseStarForest.OrderedIntegral
import MathProofs.HasseStarForest.IntervalStarOracleSize
import MathProofs.HasseStarForest.SignedFilter

/-! # The item polynomial and its ordered moment

Each item `e` of the network has a source anchor `src e`, an optional destination anchor
`dst e` (`none` is the virtual cap `1`), and a size `d e`.  With the anchors ordered
`0 < x 1 < ⋯ < x K < 1`, integrating the private labels of an item's star out of the order
polytope leaves the endpoint factor `x j ^ d e - x (src e) ^ d e`, the binomial factor of
`OrderedStarVolume.one_star`, and the private padding labels below anchor `t` leave `x t ^ D t`.
Their product `oraclePoly` is the integrand of `OrderedIntegral` over the ordered simplex.

`oraclePoly_expand` expands the item factors over all subsets `S`, the negative endpoint chosen
exactly on `S`; the exponent of anchor `t` in the `S`-term is `D t + termExp S t`.
`prefixSum_termExp` identifies the prefix exponent of `termExp` through anchor `t` with the
mass `beta t` of the items ending at or before `t` plus the cut load `L_t (S)` of
`MathProofs.HasseStarForest.Cut`, for forward items.  With the padding `pad` of
`IntervalStarConstruction` the prefix exponent is then `(t + 1) * p + (L_t (S) - T)`, the
denominator of `SignedFilter.signedSum`, so the ordered moment of `oraclePoly` is the signed
sum (`orderedMoment_oraclePoly`) and its `K! * p ^ K` multiple reduces to the signed number of
conserving subsets (`orderedMoment_reduces`). -/

namespace HasseStarForest.ItemPolynomial

open scoped BigOperators

open Cut IntervalStarConstruction IntervalPrimeFilter IntervalStarOracleSize SignedFilter OrderedIntegral

/-! ### The expansion, in any commutative ring -/

section Expansion

variable {K : ℕ} {E : Type*} [DecidableEq E]

/-- The endpoint an item leaves: the anchor it enters, or the virtual cap `1` when it ends at
the sink. -/
noncomputable def capPoly (R : Type*) [CommRing R] (dst : E → Option (Fin K)) (d : E → ℕ) (e : E) :
    MvPolynomial (Fin K) R :=
  match dst e with
  | none => 1
  | some j => MvPolynomial.X j ^ (d e)

/-- The end of item `e` under a valuation `x` of the anchors: its end anchor, or the cap `1`
for an item that ends at the sink. -/
def capOf {R : Type*} [One R] (dst : E → Option (Fin K)) (x : Fin K → R) (e : E) : R :=
  match dst e with
  | none => 1
  | some j => x j

omit [DecidableEq E] in
theorem capOf_of_none {dst : E → Option (Fin K)} {e : E} (h : dst e = none) {R : Type*} [One R]
    (x : Fin K → R) : capOf dst x e = 1 := by simp [capOf, h]

omit [DecidableEq E] in
theorem capOf_of_some {dst : E → Option (Fin K)} {e : E} {j : Fin K} (h : dst e = some j)
    {R : Type*} [One R] (x : Fin K → R) : capOf dst x e = x j := by simp [capOf, h]

/-- One item's endpoint factor `x j ^ d - x i ^ d`. -/
noncomputable def itemPoly (R : Type*) [CommRing R] (src : E → Fin K) (dst : E → Option (Fin K))
    (d : E → ℕ) (e : E) : MvPolynomial (Fin K) R :=
  capPoly R dst d e - MvPolynomial.X (src e) ^ (d e)

/-- Exponent that item `e` contributes to anchor `t` when the negative endpoint is chosen on
exactly the items of `S`: its size at its start anchor if selected, at its end anchor if not. -/
noncomputable def indExp (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E) (e : E)
    (t : Fin K) : ℕ :=
  if e ∈ S then (if src e = t then d e else 0) else (if dst e = some t then d e else 0)

/-- Exponent of anchor `t` in the term indexed by `S`. -/
noncomputable def termExp (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ)
    (S : Finset E) (t : Fin K) [Fintype E] : ℕ :=
  ∑ e, indExp src dst d S e t

/-- The padding monomial `∏ t, x t ^ D t`. -/
noncomputable def padPoly (R : Type*) [CommRing R] (D : Fin K → ℕ) : MvPolynomial (Fin K) R :=
  ∏ t, MvPolynomial.X t ^ (D t)

omit [DecidableEq E] in
theorem eval_capPoly {R : Type*} [CommRing R] (dst : E → Option (Fin K)) (d : E → ℕ)
    (x : Fin K → R) (e : E) :
    MvPolynomial.eval x (capPoly R dst d e) = capOf dst x e ^ (d e) := by
  unfold capPoly capOf
  cases hd : dst e with
  | none => simp
  | some j => simp

/-- The integrand of the oracle poset's order polytope over the ordered anchor simplex. -/
noncomputable def oraclePoly (R : Type*) [CommRing R] (src : E → Fin K) (dst : E → Option (Fin K))
    (d : E → ℕ) (D : Fin K → ℕ) [Fintype E] : MvPolynomial (Fin K) R :=
  padPoly R D * ∏ e, itemPoly R src dst d e

omit [DecidableEq E] in
/-- The value of the oracle polynomial at a point of the anchor space. -/
theorem eval_oraclePoly {R : Type*} [CommRing R] (src : E → Fin K) (dst : E → Option (Fin K))
    (d : E → ℕ) (D : Fin K → ℕ) [Fintype E] (x : Fin K → R) :
    MvPolynomial.eval x (oraclePoly R src dst d D)
      = (∏ t, x t ^ (D t)) * ∏ e, (capOf dst x e ^ (d e) - x (src e) ^ (d e)) := by
  rw [oraclePoly, padPoly, MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    simp [MvPolynomial.eval_pow]
  · apply Finset.prod_congr rfl
    intro e _
    rw [itemPoly, MvPolynomial.eval_sub, eval_capPoly, MvPolynomial.eval_pow, MvPolynomial.eval_X]

omit [DecidableEq E] in
/-- The oracle polynomial commutes with ring homomorphisms. -/
theorem oraclePoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (src : E → Fin K)
    (dst : E → Option (Fin K)) (d : E → ℕ) (D : Fin K → ℕ) [Fintype E] :
    MvPolynomial.map φ (oraclePoly R src dst d D) = oraclePoly S src dst d D := by
  rw [oraclePoly, oraclePoly, map_mul, map_prod, padPoly, padPoly, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    simp
  · apply Finset.prod_congr rfl
    intro e _
    unfold itemPoly capPoly
    cases dst e with
    | none => simp
    | some j => simp

/-- Expansion of a product of differences over all subsets. -/
theorem prod_sub_expand {R : Type*} [CommRing R] (s : Finset E) (A B : E → R) :
    ∏ e ∈ s, (A e - B e)
      = ∑ S ∈ s.powerset, (-1 : R) ^ (S.card : ℕ) * (∏ e ∈ S, B e) * (∏ e ∈ s \ S, A e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_powerset_insert ha, ih, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have h1 : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
    have h2 : insert a s \ S = insert a (s \ S) := Finset.insert_sdiff_of_notMem _ h1
    have h4 : a ∉ s \ S := fun h => ha (Finset.mem_sdiff.mp h).1
    have h3 : insert a s \ insert a S = s \ S := by
      rw [Finset.sdiff_insert, h2, Finset.erase_insert h4]
    rw [h2, h3, Finset.prod_insert h4, Finset.card_insert_of_notMem h1, Finset.prod_insert h1,
      pow_succ]
    ring

/-- The `S`-term of the expansion, before the padding: the selected items contribute their start
anchors and the others their end anchors, which is one monomial with exponent `termExp S`. -/
theorem prod_pieces {R : Type*} [CommRing R] (src : E → Fin K) (dst : E → Option (Fin K))
    (d : E → ℕ) (S : Finset E) [Fintype E] :
    (∏ e ∈ S, MvPolynomial.X (src e) ^ (d e)) * (∏ e ∈ Finset.univ \ S, capPoly R dst d e)
      = ∏ t, MvPolynomial.X t ^ (termExp src dst d S t) := by
  classical
  have hpiece : ∀ e : E, (if e ∈ S then MvPolynomial.X (src e) ^ (d e) else capPoly R dst d e)
      = ∏ t, MvPolynomial.X t ^ (indExp src dst d S e t) := by
    intro e
    simp only [indExp]
    by_cases hS : e ∈ S
    · rw [ite_eq_left hS, Finset.prod_eq_single (src e)]
      · rw [ite_eq_left hS, ite_eq_left rfl]
      · intro b _ hb
        rw [ite_eq_left hS, ite_eq_right (fun h' : src e = b => hb h'.symm), pow_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hS]
      cases hd : dst e with
      | none =>
        have hno : ∀ i : Fin K, ¬ ((none : Option (Fin K)) = some i) := by simp
        simp only [capPoly, hd]
        rw [Finset.prod_eq_one (fun t _ => by
          rw [ite_eq_right hS, ite_eq_right (hno t), pow_zero])]
      | some j =>
        simp only [capPoly, hd, Option.some.injEq]
        rw [Finset.prod_eq_single j]
        · rw [ite_eq_right hS, ite_eq_left rfl]
        · intro b _ hb
          rw [ite_eq_right hS, ite_eq_right (fun h' : j = b => hb h'.symm), pow_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
  have hL : (∏ e ∈ S, MvPolynomial.X (src e) ^ (d e))
      = ∏ e ∈ S, (if e ∈ S then MvPolynomial.X (src e) ^ (d e) else capPoly R dst d e) :=
    Finset.prod_congr rfl fun e he => (ite_eq_left he).symm
  have hR : (∏ e ∈ Finset.univ \ S, capPoly R dst d e)
      = ∏ e ∈ Finset.univ \ S,
          (if e ∈ S then MvPolynomial.X (src e) ^ (d e) else capPoly R dst d e) :=
    Finset.prod_congr rfl fun e he => (ite_eq_right (Finset.mem_sdiff.mp he).2).symm
  rw [mul_comm, hL, hR, Finset.prod_sdiff (Finset.subset_univ S),
    Finset.prod_congr rfl (fun e _ => hpiece e), Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro t _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- The full expansion: padding times the item factors, one monomial per subset, with the sign
of the subset as a constant coefficient. -/
theorem oraclePoly_expand {R : Type*} [CommRing R] (src : E → Fin K) (dst : E → Option (Fin K))
    (d : E → ℕ) (D : Fin K → ℕ) [Fintype E] :
    padPoly R D * ∏ e, itemPoly R src dst d e
      = ∑ S ∈ Finset.powerset Finset.univ,
          MvPolynomial.C ((-1 : R) ^ (S.card : ℕ)) *
            ∏ t, MvPolynomial.X t ^ (D t + termExp src dst d S t) := by
  classical
  have hn : ∀ n : ℕ, (-1 : MvPolynomial (Fin K) R) ^ n = MvPolynomial.C ((-1 : R) ^ n) := by
    intro n
    rw [show (-1 : MvPolynomial (Fin K) R) = MvPolynomial.C (-1 : R) from by simp, map_pow]
  rw [padPoly, show (∏ e, itemPoly R src dst d e)
      = ∏ e, (capPoly R dst d e - MvPolynomial.X (src e) ^ (d e)) by
      exact Finset.prod_congr rfl fun e _ => rfl,
    prod_sub_expand _ _ (fun e => MvPolynomial.X (src e) ^ (d e)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_assoc ((-1 : MvPolynomial (Fin K) R) ^ (S.card : ℕ))
      (∏ e ∈ S, MvPolynomial.X (src e) ^ d e) (∏ e ∈ Finset.univ \ S, capPoly R dst d e),
    prod_pieces src dst d S, hn,
    mul_left_comm (∏ t, MvPolynomial.X t ^ (D t)) (MvPolynomial.C ((-1 : R) ^ (S.card : ℕ)))
      (∏ t, MvPolynomial.X t ^ (termExp src dst d S t))]
  have hs : (∏ t, MvPolynomial.X (R := R) t ^ (D t)) * ∏ t, MvPolynomial.X t ^ (termExp src dst d S t)
      = ∏ t, MvPolynomial.X t ^ (D t + termExp src dst d S t) := by
    rw [← Finset.prod_mul_distrib (M := MvPolynomial (Fin K) R)]
    exact Finset.prod_congr rfl fun t _ => (pow_add _ _ _).symm
  rw [← hs]

end Expansion

/-! ### Prefix exponents and cut loads -/

section Prefix

variable {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]

/-- A sum over the anchors through `t` is a sum over `range (t + 1)` of the values at the
anchors. -/
theorem sum_Iic_eq_sum_range (f : ℕ → ℤ) {K : ℕ} (t : Fin K) (g : Fin K → ℤ)
    (h : ∀ i ∈ Finset.Iic t, g i = f i.val) :
    ∑ i ∈ Finset.Iic t, g i = ∑ j ∈ Finset.range (t.val + 1), f j := by
  classical
  rw [Finset.sum_congr rfl h]
  have hle : t.val + 1 ≤ K := by omega
  have himg : Finset.Iic t = (Finset.Iic (Fin.last t.val)).map (Fin.castLEEmb hle) := by
    rw [Fin.map_castLEEmb_Iic (n := t.val + 1) (m := K) hle (a := Fin.last t.val)]
    exact congrArg Finset.Iic (Fin.ext (by simp))
  rw [himg, Finset.sum_map]
  have hcast : (∑ x ∈ Finset.Iic (Fin.last t.val), f ((Fin.castLEEmb hle) x).val)
      = ∑ x ∈ Finset.Iic (Fin.last t.val), f x.val := Finset.sum_congr rfl (fun x _ => rfl)
  rw [hcast, ← Fin.top_eq_last, Finset.Iic_top, Fin.sum_univ_eq_sum_range f]

omit [Fintype E] in
/-- Through anchor `t`, a forward item contributes its size to the prefix exponent once, at its
end anchor, and once more at its start anchor if it is selected and crosses the cut behind `t`. -/
theorem sum_indExp (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E) (e : E)
    (t : Fin K) (hfwd : (src e).val < (dstNode dst e).val) :
    (∑ i ∈ Finset.Iic t, ((indExp src dst d S e i : ℕ) : ℤ))
      = (if (dstNode dst e).val ≤ t.val then (d e : ℤ) else 0)
        + (if e ∈ S ∧ (src e).val ≤ t.val ∧ t.val < (dstNode dst e).val then (d e : ℤ) else 0) := by
  classical
  have hcast : ∀ i : Fin K, ((if e ∈ S then (if src e = i then d e else 0)
      else (if dst e = some i then d e else 0) : ℕ) : ℤ)
      = (if e ∈ S then (if src e = i then (d e : ℤ) else 0)
      else (if dst e = some i then (d e : ℤ) else 0)) := by
    intro i
    by_cases hS : e ∈ S <;> simp only [hS, ↓reduceIte] <;> split_ifs <;> simp
  simp only [indExp]
  rw [Finset.sum_congr rfl (fun i _ => hcast i)]
  by_cases hS : e ∈ S
  · rw [Finset.sum_congr rfl (fun i _ => by rw [ite_eq_left hS]),
      Finset.sum_ite_eq (Finset.Iic t) (src e) (fun _ => (d e : ℤ))]
    simp only [Finset.mem_Iic, Fin.le_def, hS, true_and]
    split_ifs <;> omega
  · have hzero : ¬ (e ∈ S ∧ (src e).val ≤ t.val ∧ t.val < (dstNode dst e).val) :=
      fun h => hS h.1
    rw [ite_eq_right hzero, add_zero]
    cases hd : dst e with
    | none =>
      rw [Finset.sum_congr rfl (g := fun _ : Fin K => (0 : ℤ)) (fun i _ => by simp [hS]),
        Finset.sum_const_zero]
      simp only [Cut.dstNode, hd, Fin.val_last, ite_eq_right (not_le_of_gt t.isLt)]
    | some j =>
      rw [Finset.sum_congr rfl (g := fun i : Fin K => if j = i then (d e : ℤ) else 0)
        (fun i _ => by simp only [ite_eq_right hS, Option.some.injEq]),
        Finset.sum_ite_eq (Finset.Iic t) j (fun _ => (d e : ℤ))]
      simp only [Finset.mem_Iic, Fin.le_def, Cut.dstNode, hd, Fin.val_castSucc]

/-- For forward items, the prefix exponent of the `S`-term through anchor `t` is the mass of
the items ending at or before `t` plus the load of `S` across the cut behind `t`. -/
theorem prefixSum_termExp (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E)
    (t : Fin K) (hfwd : Cut.Forward src dst) :
    (∑ i ∈ Finset.Iic t, ((termExp src dst d S i : ℕ) : ℤ))
      = beta dst d t.val + cutLoad src dst d S (t.val + 1) := by
  classical
  have hterm : ∀ i, ((termExp src dst d S i : ℕ) : ℤ) = ∑ e, ((indExp src dst d S e i : ℕ) : ℤ) := by
    intro i
    rw [termExp, Nat.cast_sum]
  have hbeta : (∑ e, if (dstNode dst e).val ≤ t.val then (d e : ℤ) else 0) = beta dst d t.val := by
    unfold beta
    apply Finset.sum_congr rfl
    intro e _
    cases hd : dst e with
    | none =>
      have hlast : ¬ (K ≤ t.val) := fun h => Nat.not_le.mpr t.isLt h
      have hx : ¬ ∃ i : Fin K, (none : Option (Fin K)) = some i ∧ i.val ≤ t.val := by simp
      simp only [Cut.dstNode, hd, Fin.val_last, ite_eq_right hlast, ite_eq_right hx]
    | some j =>
      simp only [Cut.dstNode, hd, Fin.val_castSucc]
      by_cases hle : j.val ≤ t.val
      · rw [ite_eq_left hle, ite_eq_left ⟨j, rfl, hle⟩]
      · rw [ite_eq_right hle]
        have hx : ¬ ∃ i : Fin K, (some j : Option (Fin K)) = some i ∧ i.val ≤ t.val := by
          rintro ⟨i, hi, hi'⟩
          rw [← Option.some.inj hi] at hi'
          exact hle hi'
        rw [ite_eq_right hx]
  have hcut : (∑ e, if e ∈ S ∧ (src e).val ≤ t.val ∧ t.val < (dstNode dst e).val then (d e : ℤ) else 0)
      = cutLoad src dst d S (t.val + 1) := by
    unfold cutLoad
    have hext : ∑ e ∈ S, (if (src e).val < t.val + 1 ∧ t.val + 1 ≤ (dstNode dst e).val then (d e : ℤ) else 0)
        = ∑ e ∈ (Finset.univ : Finset E),
            (if e ∈ S then (if (src e).val < t.val + 1 ∧ t.val + 1 ≤ (dstNode dst e).val then (d e : ℤ) else 0) else 0) := by
      rw [Finset.sum_congr rfl (fun x hx => (ite_eq_left hx).symm)]
      exact Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => ite_eq_right hx)
    rw [hext]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hS : e ∈ S
    · simp only [hS, ↓reduceIte, true_and, Nat.lt_succ_iff, Nat.succ_le_iff]
    · rw [ite_eq_right hS, ite_eq_right (fun h => hS h.1)]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_comm,
    Finset.sum_congr rfl (fun e _ => sum_indExp src dst d S e t (hfwd e)),
    Finset.sum_add_distrib, hbeta, hcut]

/-- With the padding, the prefix exponent of the `S`-term through anchor `t` is the denominator
`(t + 1) * p + (L_t (S) - T)` of the signed sum. -/
theorem cast_prefix_padded (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E)
    (T : ℤ) (p : ℕ) (D : Fin K → ℕ) (hD : ∀ i, (D i : ℤ) = pad (p : ℤ) T (beta dst d) i.val)
    (t : Fin K) (hfwd : Cut.Forward src dst) :
    (((t : ℕ) + 1 + prefixSum (fun i => D i + termExp src dst d S i) t : ℕ) : ℤ)
      = ((t : ℕ) + 1) * (p : ℤ) + (cutLoad src dst d S (t.val + 1) - T) := by
  classical
  have h1 : ((prefixSum (fun i => D i + termExp src dst d S i) t : ℕ) : ℤ)
      = (∑ i ∈ Finset.Iic t, ((D i : ℕ) : ℤ)) + (beta dst d t.val + cutLoad src dst d S (t.val + 1)) := by
    rw [prefixSum, Nat.cast_sum]
    simp only [Nat.cast_add]
    rw [Finset.sum_add_distrib, prefixSum_termExp src dst d S t hfwd]
  have h2 := IntervalStarConstruction.prefix_pad (p : ℤ) T (beta dst d) t.val
  rw [sum_Iic_eq_sum_range (fun j => (pad (p : ℤ) T (beta dst d) j : ℤ)) t (fun i => ((D i : ℕ) : ℤ))
    (fun i _ => hD i)] at h1
  push_cast at h1 h2 ⊢
  linarith

end Prefix

/-! ### The ordered moment of the oracle polynomial is the signed sum -/

section Moment

variable {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]

/-- The denominator of the `S`-term is, anchor by anchor, the denominator of the signed sum. -/
theorem monoDen_padded (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E)
    (T : ℤ) (p : ℕ) (D : Fin K → ℕ) (hD : ∀ i, (D i : ℤ) = pad (p : ℤ) T (beta dst d) i.val)
    (hfwd : Cut.Forward src dst) :
    (monoDen (fun i => D i + termExp src dst d S i) : ℚ)
      = ∏ t ∈ Finset.range K, (1 : ℚ) / ((denominator p (t + 1) (cutError src dst d S T t) : ℤ)) := by
  classical
  rw [← Fin.prod_univ_eq_prod_range
    (fun t : ℕ => (1 : ℚ) / ((denominator p (t + 1) (cutError src dst d S T t) : ℤ))) K, monoDen]
  apply Finset.prod_congr rfl
  intro t _
  have h := cast_prefix_padded src dst d S T p D hD t hfwd
  have hQ : (((t : ℕ) + 1 + prefixSum (fun i => D i + termExp src dst d S i) t : ℕ) : ℚ)
      = ((denominator p (t.val + 1) (cutError src dst d S T t.val) : ℤ) : ℚ) := by
    rw [denominator]
    exact_mod_cast h
  rw [hQ, one_div]

/-- The ordered moment of the oracle polynomial is the signed prime-normalized volume. -/
theorem orderedMoment_oraclePoly (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ)
    (T : ℤ) (p : ℕ) (D : Fin K → ℕ) (hD : ∀ i, (D i : ℤ) = pad (p : ℤ) T (beta dst d) i.val)
    (hfwd : Cut.Forward src dst) :
    orderedMoment (oraclePoly ℚ src dst d D) = signedSum src dst d T p := by
  classical
  rw [oraclePoly, oraclePoly_expand, orderedMoment_sum, signedSum]
  apply Finset.sum_congr rfl
  intro S _
  rw [orderedMoment_const_mul, orderedMoment_mono,
    monoDen_padded src dst d S T p D hD hfwd]
  have hs : ((-1 : ℚ) ^ (S.card : ℕ)) = (((-1 : ℤ) ^ (S.card : ℕ) : ℤ) : ℚ) := by
    push_cast
    simp
  rw [hs]

/-- `K! * p ^ K` times the ordered moment of the oracle polynomial reduces to the signed number
of subsets carrying exactly the supply `T` across every cut. -/
theorem orderedMoment_reduces (src : E → Fin K) (dst : E → Option (Fin K))
    (d : E → ℕ) (T : ℤ) (p : ℕ) [Fact p.Prime] (D : Fin K → ℕ)
    (hD : ∀ i, (D i : ℤ) = pad (p : ℤ) T (beta dst d) i.val) (hpT : 0 ≤ T) (hKp : K < p)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e) : ℤ) < (p : ℤ)) (hfwd : Cut.Forward src dst) :
    Reduces p ((K.factorial : ℚ) * (p : ℚ) ^ K * orderedMoment (oraclePoly ℚ src dst d D))
      (signedCount src dst d T) := by
  rw [orderedMoment_oraclePoly src dst d T p D hD hfwd]
  exact signedSum_reduces src dst d T hpT hKp hp

end Moment

end HasseStarForest.ItemPolynomial
