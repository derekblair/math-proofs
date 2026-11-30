namespace AgrawalIV1
namespace ExactPoly

open MeasureTheory intervalIntegral BigOperators

theorem continuous_eval (p : List ℤ) : Continuous (eval p) := by
  induction p with
  | nil => simpa [eval] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons c p ih =>
    change Continuous (fun x : ℝ => (c:ℝ)+x*eval p x)
    fun_prop

/-- Integrate ascending coefficients after multiplying by a monomial. -/
theorem integral_eval_weighted (p : List ℤ) (m : ℕ) :
    (∫ t in (0:ℝ)..1, t^m*eval p t) =
      ((p.zipIdx m).map (fun (c,j) => (c:ℝ)/((j:ℝ)+1))).sum := by
  induction p generalizing m with
  | nil => simp [eval]
  | cons c p ih =>
    have he : (fun t : ℝ => t^m*eval (c::p) t) =
        fun t => (c:ℝ)*t^m+t^(m+1)*eval p t := by
      funext t
      simp only [eval,pow_succ]
      ring
    rw [he,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,ih]
    · simp [List.zipIdx_cons,zero_pow (Nat.succ_ne_zero _),div_eq_mul_inv]
    · exact (show Continuous (fun t : ℝ => (c:ℝ)*t^m) by fun_prop).intervalIntegrable _ _
    · have h := continuous_eval p
      exact (show Continuous (fun t : ℝ => t^(m+1)*eval p t) by fun_prop).intervalIntegrable _ _

private theorem length_add (p q : List ℤ) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons c p ih =>
    cases q with
    | nil => simp [add]
    | cons d q => simp [add,ih,Nat.succ_max_succ,Nat.succ_eq_add_one]

private theorem angularCore_length (n : ℕ) : (quarticPowerCore n).length = 2*n+1 := by
  induction n with
  | zero => simp [quarticPowerCore]
  | succ n ih =>
    simp only [quarticPowerCore,mul,length_add,scale,List.length_cons,List.length_map,
      List.length_nil,ih]
    omega

private def lcmFold (L : List ℕ) (d : ℕ) : ℕ :=
  L.foldl (fun d j => Nat.lcm d (j+1)) d

private theorem seed_dvd_lcmFold (L : List ℕ) (d : ℕ) : d ∣ lcmFold L d := by
  induction L generalizing d with
  | nil => rfl
  | cons j L ih =>
    change d ∣ lcmFold L (Nat.lcm d (j+1))
    exact (Nat.dvd_lcm_left _ _).trans (ih _)

private theorem entry_dvd_lcmFold {L : List ℕ} {j : ℕ} (hj : j ∈ L) (d : ℕ) :
    j+1 ∣ lcmFold L d := by
  induction L generalizing d with
  | nil => simp at hj
  | cons a L ih =>
    change j+1 ∣ lcmFold L (Nat.lcm d (a+1))
    rcases List.mem_cons.1 hj with rfl | h
    · exact (Nat.dvd_lcm_right _ _).trans (seed_dvd_lcmFold _ _)
    · exact ih h _

private theorem lcmFold_pos (L : List ℕ) {d : ℕ} (hd : 0 < d) : 0 < lcmFold L d := by
  induction L generalizing d with
  | nil => exact hd
  | cons j L ih => exact ih (Nat.lcm_pos hd (Nat.succ_pos _))

theorem angularDen_pos (N : ℕ) : 0 < angularDen N := by
  exact Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.factorial_pos _))
    (lcmFold_pos _ (by norm_num))

theorem angularDen_dvd {N j i : ℕ} (hj : j ≤ N) (hi : i ≤ 2*j) :
    3^j*j.factorial*(2*j+i+1) ∣ angularDen N := by
  have hL : 2*j+i ∈ List.range (4*N+1) := List.mem_range.2 (by omega)
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 hj)
    (Nat.factorial_dvd_factorial hj)) (entry_dvd_lcmFold hL 1)

#print axioms integral_eval_weighted
#print axioms angularDen_dvd
end ExactPoly
end AgrawalIV1

namespace AgrawalIV1
namespace ExactPoly

open MeasureTheory intervalIntegral BigOperators

private theorem fold_add_map {α β : Type*} [AddCommMonoid β] (f : α → β) (l : List α) (a : β) :
    l.foldl (fun v x => v+f x) a = a+(l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => simp [ih,add_assoc]

private theorem cast_map_sum {α : Type*} (f : α → ℤ) (l : List α) :
    (((l.map f).sum:ℤ):ℝ) = (l.map (fun x => (f x:ℝ))).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem angularMomentNumer_correct {N j : ℕ} (hj : j ≤ N) :
    (angularMomentNumer (angularDen N) j:ℝ) =
      ((angularDen N:ℝ)/(3^j*(j.factorial:ℝ))) *
        ∫ t in (0:ℝ)..1, t^(2*j)*eval (quarticPowerCore j) t := by
  unfold angularMomentNumer
  rw [fold_add_map,zero_add,cast_map_sum,integral_eval_weighted]
  let L := quarticPowerCore j
  have hI : ((L.zipIdx (2*j)).map (fun (c,i) => (c:ℝ)/((i:ℝ)+1))).sum =
      ((L.zipIdx).map (fun (c,i) => (c:ℝ)/(2*j+(i:ℝ)+1))).sum := by
    have h (a m : ℕ) (p : List ℤ) :
        ((p.zipIdx (a+m)).map (fun (c,i) => (c:ℝ)/((i:ℝ)+1))).sum =
        ((p.zipIdx m).map (fun (c,i) => (c:ℝ)/((a:ℝ)+(i:ℝ)+1))).sum := by
      induction p generalizing m with
      | nil => simp
      | cons c p ih =>
        rw [List.zipIdx_cons,List.zipIdx_cons]
        simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_assoc]
        have hh := ih (m+1)
        simpa only [Nat.add_assoc,add_assoc] using
          congrArg (fun z => (c:ℝ)/((a:ℝ)+((m:ℝ)+1))+z) hh
    simpa using h (2*j) 0 L
  change _ = _ * ((L.zipIdx (2*j)).map _).sum
  rw [hI]
  have hscale (r : ℝ) (f : ℤ × ℕ → ℝ) (l : List (ℤ × ℕ)) :
      r*(l.map f).sum = (l.map (fun x => r*f x)).sum := by
    induction l with
    | nil => simp
    | cons c l ih => simp [mul_add,ih]
  rw [hscale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro xi hxi
  rcases xi with ⟨c,i⟩
  have hi : i ≤ 2*j := by
    have h := (List.mem_zipIdx hxi).2.1
    change i < 0+L.length at h
    dsimp [L] at h
    rw [angularCore_length] at h
    omega
  have hd : 3^j*j.factorial*(2*j+i+1) ∣ angularDen N := angularDen_dvd hj hi
  have hpos : 0 < 3^j*j.factorial*(2*j+i+1) := by positivity
  change ((c*((angularDen N/(3^j*j.factorial*(2*j+i+1)):ℕ):ℤ):ℤ):ℝ) =
    ((angularDen N:ℝ)/(3^j*(j.factorial:ℝ))) * ((c:ℝ)/(2*j+(i:ℝ)+1))
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_div hd (by exact_mod_cast hpos.ne')]
  push_cast
  field_simp
  <;> ring

theorem eval_append (p q : List ℤ) (s : ℝ) :
    eval (p++q) s = eval p s+s^p.length*eval q s := by
  induction p with
  | nil => simp [eval]
  | cons c p ih =>
    simp only [List.cons_append,eval,ih,List.length_cons,pow_succ]
    ring

theorem eval_map_range (f : ℕ → ℤ) (n : ℕ) (s : ℝ) :
    eval ((List.range n).map f) s = ∑ j ∈ Finset.range n, ((f j:ℝ)*s^j) := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [List.range_succ,List.map_append,eval_append,ih,Finset.sum_range_succ]
    simp [eval,mul_comm]

#print axioms angularMomentNumer_correct
end ExactPoly
end AgrawalIV1

namespace AgrawalIV1
namespace ExactPoly

open Real Set MeasureTheory intervalIntegral BigOperators

theorem angularTaylorNumer_correct (N : ℕ) (s : ℝ) :
    eval (angularTaylorNumer N) s = (angularDen N:ℝ)*
      ∫ t in (0:ℝ)..1, negExpTrunc N (s*angularQuartic t) := by
  have hTerm (j : ℕ) :
      (∫ t in (0:ℝ)..1, (-1:ℝ)^j*(s*angularQuartic t)^j/(j.factorial:ℝ)) =
        ((-1:ℝ)^j*s^j/(3^j*(j.factorial:ℝ))) *
          ∫ t in (0:ℝ)..1, t^(2*j)*eval (quarticPowerCore j) t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [quarticPowerCore_eval,
      show angularQuartic t = (t^2*(6-2*t-t^2))/3 by unfold angularQuartic; ring,
      mul_pow,div_pow,mul_pow,← pow_mul]
    ring
  unfold angularTaylorNumer negExpTrunc
  rw [eval_map_range,intervalIntegral.integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      angularMomentNumer_correct (Nat.le_of_lt_succ (Finset.mem_range.1 hj)),hTerm]
    ring
  · intro j _
    exact (show Continuous (fun t : ℝ => (-1:ℝ)^j*(s*angularQuartic t)^j/(j.factorial:ℝ))
      by unfold angularQuartic; fun_prop).intervalIntegrable _ _

theorem angularResidual_compact {s : ℝ} (hs : 0 ≤ s) (hs' : s < 25) :
    ∃ N : ℕ, Even N ∧ 0 ≤ eval (angularResidualNumer N) s := by
  by_cases h2 : s < 2
  · exact ⟨16,by decide,interval_nonneg_of_check (by simpa using hs)
      (by exact_mod_cast h2) angular_boxes_0_2⟩
  by_cases h4 : s < 4
  · exact ⟨16,by decide,interval_nonneg_of_check (by exact_mod_cast le_of_not_gt h2)
      (by exact_mod_cast h4) angular_boxes_2_4⟩
  by_cases h9 : s < 9
  · exact ⟨30,by decide,interval_nonneg_of_check (by exact_mod_cast le_of_not_gt h4)
      (by exact_mod_cast h9) angular_boxes_4_9⟩
  by_cases h16 : s < 16
  · exact ⟨48,by decide,interval_nonneg_of_check (by exact_mod_cast le_of_not_gt h9)
      (by exact_mod_cast h16) angular_boxes_9_16⟩
  exact ⟨72,by decide,interval_nonneg_of_check (by exact_mod_cast le_of_not_gt h16)
    (by exact_mod_cast hs') angular_boxes_16_25⟩

/-- The five rational comparisons bound the actual quartic kernel integral
on the complete compact range, without sampling values of the real parameter. -/
theorem angularQuarticIntegral_compact {u : ℝ} (hu : 0 ≤ u) (hu' : u < 5) :
    sqrt (2/π)*u*(∫ t in (0:ℝ)..1, exp (-(u^2*angularQuartic t))) ≤ 29/50 := by
  have hus : u^2 < 25 := by nlinarith [mul_pos (sub_pos.mpr hu') (show 0 < 5+u by linarith)]
  obtain ⟨N,hN,hB⟩ := angularResidual_compact (sq_nonneg u) hus
  let A : ℝ := ∫ t in (0:ℝ)..1, exp (-(u^2*angularQuartic t))
  let P : ℝ := ∫ t in (0:ℝ)..1, negExpTrunc N (u^2*angularQuartic t)
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => exp_nonneg _)
  have hAP : A ≤ P := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (show Continuous (fun t : ℝ => exp (-(u^2*angularQuartic t)))
        by unfold angularQuartic; fun_prop).intervalIntegrable _ _
    · exact (show Continuous (fun t : ℝ => negExpTrunc N (u^2*angularQuartic t))
        by unfold negExpTrunc angularQuartic; fun_prop).intervalIntegrable _ _
    · intro t ht
      exact exp_neg_le_even_trunc (mul_nonneg (sq_nonneg _) (angularQuartic_bounds ht.1 ht.2).1) hN
  have hP : 0 ≤ P := hA.trans hAP
  have hD : 0 < (angularDen N:ℝ) := by exact_mod_cast angularDen_pos N
  rw [angularResidualNumer_eval,angularTaylorNumer_correct] at hB
  change 0 ≤ 132037*(angularDen N:ℝ)^2-250000*u^2*((angularDen N:ℝ)*P)^2 at hB
  have hScaled : 0 ≤ 132037-250000*(u*P)^2 := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hD)
    linarith only [hB,show (132037-250000*(u*P)^2)*(angularDen N:ℝ)^2 =
      132037*(angularDen N:ℝ)^2-250000*u^2*((angularDen N:ℝ)*P)^2 by ring]
  have hπ : (157/50:ℝ) < π := by linarith [Real.pi_gt_d20]
  have hπpos := Real.pi_pos
  have hR : 0 ≤ sqrt (2/π)*u*P := by positivity
  have hsq : (sqrt (2/π)*u*P)^2 ≤ (29/50:ℝ)^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ 2/π)]
    apply le_of_mul_le_mul_right _ hπpos
    field_simp [Real.pi_ne_zero]
    nlinarith only [hScaled,hπ]
  have hfinal : sqrt (2/π)*u*P ≤ (29/50:ℝ) := by nlinarith only [hR,hsq]
  exact (mul_le_mul_of_nonneg_left hAP (by positivity)).trans hfinal

#print axioms angularTaylorNumer_correct
#print axioms angularQuarticIntegral_compact
end ExactPoly
end AgrawalIV1
