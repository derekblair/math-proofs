namespace AgrawalIV1
open Real
open scoped BigOperators

def poissonIntBlockDev (j l u : ℕ) : ℕ :=
  if 1024*(u-1)<(j-1)^2 then poissonIntCellDev j (u-1) else
  if min (j*j) poissonCap<1024*l then poissonIntCellDev j l else 0

def poissonIntBlockTerm (j r l u : ℕ) : ℕ :=
  (u-l)*poissonQuickMass l*expFast40 (quickExpIndex (devExpIndex (rateScaled r) (poissonIntBlockDev j l u)))

def poissonIntBlockedRow (j r : ℕ) : ℕ :=
  clippedBlockFold 1600 (poissonBlockWidth j) (poissonIntBlockTerm j r) 1600 0 + 65536

theorem poissonIntBlockTerm_sound (j r l u : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    ∑ k ∈ Finset.Ico l u, poissonMode k*exp (-rateLo r*poissonDev (k:ℝ) (poissonCellFit j k))
      ≤ (poissonIntBlockTerm j r l u:ℝ)/(2:ℝ)^80 := by
  let b := (poissonQuickMass l:ℝ)/(2:ℝ)^40
  let c := (expFast40 (quickExpIndex (devExpIndex (rateScaled r) (poissonIntBlockDev j l u))):ℝ)/(2:ℝ)^40
  calc
    _ ≤ ∑ k ∈ Finset.Ico l u, b*c := by
      apply Finset.sum_le_sum
      intro k hk
      have hl := (Finset.mem_Ico.1 hk).1
      have hu := (Finset.mem_Ico.1 hk).2
      have hd := poissonInt_block_lower (j:=j) (lo:=l) (hi:=u-1) (k:=k) hj hjcap hl (by omega)
      have hm := (poissonMode_antitone hl).trans (poissonQuickMass_sound l)
      rw [rateLo_eq_scaled]
      exact mul_le_mul hm (quickExpUpper_sound _ _ hd) (exp_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
      unfold poissonIntBlockTerm b c
      push_cast
      ring

theorem poissonBox_le_int_blocked_row (j r : ℕ) (hj : 0 < j) (hjcap : (j-1)^2 < poissonCap) :
    poissonBox j (rateLo r) ≤ (poissonIntBlockedRow j r:ℝ)/(2:ℝ)^80 := by
  have H := clippedBlockFold_sound (width:=poissonBlockWidth j) (M:=1600) (D:=(2:ℝ)^80)
    (by positivity) (fun l u _ _ => poissonIntBlockTerm_sound j r l u hj hjcap) 1600 0 (by decide)
  unfold poissonBox
  rw [Nat.Ico_zero_eq_range] at H
  exact H.trans (div_le_div_of_nonneg_right (by unfold poissonIntBlockedRow; exact_mod_cast Nat.le_add_right _ _)
    (by positivity))

def PoissonIntBlockedGuard : Prop := ∀ j : ℕ, 0 < j → j ≤ 906 → (j-1)^2 < poissonCap →
    (poissonIntBlockedRow j 10:ℤ) ≤ poissonTangentNum (39/64) 10 ∧
    (poissonIntBlockedRow j 32:ℤ) ≤ min (poissonTangentNum (39/64) 32) (poissonTangentNum (29/32) 32) ∧
    (poissonIntBlockedRow j 56:ℤ) ≤ poissonTangentNum (29/32) 56

theorem poissonSecantGuard_of_int_blocked (h : PoissonIntBlockedGuard) : PoissonSecantGuard := by
  intro j hj hj₁ hjcap
  obtain ⟨h0,h1,h2⟩ := h j hj hj₁ hjcap
  have step (r : ℕ) (q : ℚ) (hh : (poissonIntBlockedRow j r:ℤ) ≤ poissonTangentNum q r) :
      poissonBox j (rateLo r) ≤ (197/200:ℝ)*tangentLine (q:ℝ) (rateLo r) := by
    refine (poissonBox_le_int_blocked_row j r hj hjcap).trans ?_
    have hh' : (poissonIntBlockedRow j r:ℝ) ≤ (poissonTangentNum q r:ℝ) := by exact_mod_cast hh
    exact (div_le_div_of_nonneg_right hh' (by positivity)).trans (poissonTangentNum_sound q r)
  refine ⟨?_,?_,?_⟩
  · have h := step 10 (39/64) h0
    norm_num at h ⊢
    exact h
  · have hl := step 32 (39/64) (h1.trans (min_le_left _ _))
    have hr := step 32 (29/32) (h1.trans (min_le_right _ _))
    rcases le_total (tangentLine (39/64) (rateLo 32)) (tangentLine (29/32) (rateLo 32)) with he|he
    · rw [min_eq_left he]
      norm_num at hl ⊢
      exact hl
    · rw [min_eq_right he]
      norm_num at hr ⊢
      exact hr
  · have h := step 56 (29/32) h2
    norm_num at h ⊢
    exact h

theorem large_n_sparse_of_poisson_int_blocked
    {n : ℕ} {p a : ℝ} (hn : 55000 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (h : PoissonIntBlockedGuard) :
    ∑ k ∈ Finset.range (n+1), BinomialAngularKL.countMass n p k *
      exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a :=
  large_n_sparse_of_poissonHead hn hp hp₂ hvar ha ha₁
    (poissonHeadGuard_of_secants (poissonSecantGuard_of_int_blocked h))

#print axioms poissonBox_le_int_blocked_row
#print axioms large_n_sparse_of_poisson_int_blocked
end AgrawalIV1
