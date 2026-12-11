import MathProofs.FranklHeightSix.Band.Incomparable.BothAtomic

/-!
# Symmetry, projection quotas, and sharpened `TwoZero` bounds

Shared structural lemmas for discharging all three residual families of `BoundedCrossFree`:

* `TwoZero.swap_xy`: symmetry in `x` and `y`.
* `projQ`: five-level projection quota (`0, 1, 2, 3, 4`) with `projQ_le_of_le_mul_pow` and exact
  linear bounds per level.
* `TwoZero.wout_ge_max_sq_three`: combined `max((d - 1)², 3d)` + active-quota lower bound on
  `W_out`.
* `TwoZero.wout_ge_both_active`: sharper lower bound on `W_out(B)` incorporating both-active rows
  meeting `C \ B ⊆ E` in at least `c - 1 - h` points.
* `TwoZero.wout_incomparable_tight`: exact `(E \ E').card = c - h` form of the `W_out(B)` upper
  bound keeping `2 PB + 2 PC` on the left.
* `TwoZero.shared_y_bound`: `u_B * (v_B + v_C - R) ≤ 2 ^ |E ∩ E' \ {x, y}|` when `X` sides are
  disjoint and `Y` sides overlap.
* `TwoZero.exclusive_avoid_quota_le`: `(d_B - 1) * q_C ≤ 2R` when `⋃ D00(E)` meets `U \ E'`.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-- The staircase is symmetric in `x` and `y`. -/
theorem stair_comm (F : Finset (Finset α)) (x y : α) : stair F x y = stair F y x := by
  unfold stair
  rw [erase_right_comm]

/-- Five-level projection quota: least `g ≤ 4` with `u ≤ (r - u) * 2 ^ g`. -/
def projQ (r u : ℕ) : ℕ :=
  if 2 * u ≤ r then 0
  else if 3 * u ≤ 2 * r then 1
  else if 5 * u ≤ 4 * r then 2
  else if 9 * u ≤ 8 * r then 3
  else 4

theorem projQ_le_four (r u : ℕ) : projQ r u ≤ 4 := by
  unfold projQ; split_ifs <;> omega

theorem projQ_mono {r u₁ u₂ : ℕ} (h : u₁ ≤ u₂) : projQ r u₁ ≤ projQ r u₂ := by
  unfold projQ; split_ifs <;> omega

/-- If `u ≤ (r - u) * 2 ^ g`, then `projQ r u ≤ g`. -/
theorem projQ_le_of_le_mul_pow {r u g : ℕ} (h : u ≤ (r - u) * 2 ^ g) : projQ r u ≤ g := by
  by_cases hg : 4 ≤ g
  · exact (projQ_le_four r u).trans hg
  · have hcases : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
    unfold projQ
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num at h <;> split_ifs <;> omega

/-- Exact upper and lower linear bounds on `u` from `projQ r u`. -/
theorem projQ_bounds (r u : ℕ) :
    (projQ r u = 0 → 2 * u ≤ r) ∧
    (projQ r u = 1 → r < 2 * u ∧ 3 * u ≤ 2 * r) ∧
    (projQ r u = 2 → 2 * r < 3 * u ∧ 5 * u ≤ 4 * r) ∧
    (projQ r u = 3 → 4 * r < 5 * u ∧ 9 * u ≤ 8 * r) ∧
    (projQ r u = 4 → 8 * r < 9 * u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> unfold projQ at h <;> split_ifs at h <;> omega

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- `TwoZero` is symmetric in the two coordinates `x` and `y`. -/
theorem swap_xy (ht : TwoZero F x y E E' k) : TwoZero F y x E E' k where
  x_mem := ht.y_mem
  y_mem := ht.x_mem
  ne := ht.ne.symm
  x_undom := ht.y_undom
  y_undom := ht.x_undom
  card := ht.card
  both := by
    have h1 : F.filter (fun A => y ∈ A ∧ x ∈ A) = F₁₁ := by
      ext A; simp only [mem_filter, and_comm]
    rw [h1, ht.both, stair_comm]
  ne_extra := ht.ne_extra
  not_stair := by rw [← stair_comm]; exact ht.not_stair
  not_stair' := by rw [← stair_comm]; exact ht.not_stair'
  c10 := by
    have h1 : F.filter (fun A => y ∈ A ∧ x ∉ A) = F₀₁ := by
      ext A; simp only [mem_filter]; tauto
    rw [h1]; exact ht.c01
  c01 := by
    have h1 : F.filter (fun A => y ∉ A ∧ x ∈ A) = F₁₀ := by
      ext A; simp only [mem_filter]; tauto
    rw [h1]; exact ht.c10
  c00 := by
    have h1 : F.filter (fun A => y ∉ A ∧ x ∉ A) = F₀₀ := by
      ext A; simp only [mem_filter]; tauto
    rw [h1]; exact ht.c00
  cap_x := ht.cap_y
  cap_y := ht.cap_x

/-- Combined height-two and minimum-size lower bound on `D00(E)`, plus active-row quota on `E`. -/
theorem wout_ge_max_sq_three (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E)
    {c : ℕ} (hc : ∀ G ∈ F₀₀, ¬ G ⊆ E → c ≤ (E ∩ G).card) :
    max (((D₀₀).card - 1) ^ 2) (3 * (D₀₀).card) +
        c * ((F₀₀).filter (fun G => ¬ G ⊆ E)).card ≤
      ∑ z ∈ E, freq F₀₀ z := by
  rw [LargeCross.wout_split]
  have hsq := sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF)
    (ht.heightLE_D00_two hF hlarge hX₀ hX₀E)
  have h3 := card_nsmul_le_sum D₀₀ (fun G => G.card) 3 fun G hG =>
    hF.counterexample.three_le_card (mem_filter.1 (mem_filter.1 hG).1).1
  rw [smul_eq_mul, mul_comm] at h3
  have hact := card_nsmul_le_sum ((F₀₀).filter (fun G => ¬ G ⊆ E)) (fun G => (E ∩ G).card) c
    fun G hG => hc G (mem_filter.1 hG).1 (mem_filter.1 hG).2
  rw [smul_eq_mul, mul_comm] at hact
  have hmax : max (((D₀₀).card - 1) ^ 2) (3 * (D₀₀).card) ≤ ∑ G ∈ D₀₀, G.card :=
    max_le hsq h3
  omega

/-- Every `B`-active `F00` member in an incomparable pair satisfies
`projQ r u + projQ r v ≤ |E ∩ G|`. -/
theorem projQ_le_inter_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    {G : Finset α} (hG : G ∈ F₀₀) (hGE : ¬ G ⊆ E) :
    projQ ((ground F).card + k - 1) (R₁₀).card + projQ ((ground F).card + k - 1) (R₀₁).card ≤
      (E ∩ G).card := by
  obtain ⟨g₁, g₂, hg, hu, hv⟩ := ht.proj_incomparable hF hinc hlarge hG hGE
  have c1 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have c2 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have h1 : ((F₁₀).filter (fun A => ¬ A ⊆ E)).card = (ground F).card + k - 1 - (R₁₀).card := by
    have := ht.c10; omega
  have h2 : ((F₀₁).filter (fun A => ¬ A ⊆ E)).card = (ground F).card + k - 1 - (R₀₁).card := by
    have := ht.c01; omega
  rw [h1] at hu; rw [h2] at hv
  have hq1 := projQ_le_of_le_mul_pow hu
  have hq2 := projQ_le_of_le_mul_pow hv
  omega

/-- Complement relation `(E \ E').card + ((U \ E) \ E').card = (U \ E').card`. -/
theorem card_sdiff_extra_add (ht : TwoZero F x y E E' k) :
    (E \ E').card + ((ground F \ E) \ E').card = (ground F \ E').card := by
  have hdisj : Disjoint (E \ E') ((ground F \ E) \ E') := by
    rw [disjoint_left]
    intro z hz1 hz2
    exact (mem_sdiff.1 (mem_sdiff.1 hz2).1).2 (mem_sdiff.1 hz1).1
  have hunion : (E \ E') ∪ ((ground F \ E) \ E') = ground F \ E' := by
    ext z
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨hzE, hzE'⟩ | ⟨⟨hzU, -⟩, hzE'⟩)
      · exact ⟨ht.E_subset hzE, hzE'⟩
      · exact ⟨hzU, hzE'⟩
    · rintro ⟨hzU, hzE'⟩
      by_cases hzE : z ∈ E
      · exact Or.inl ⟨hzE, hzE'⟩
      · exact Or.inr ⟨⟨hzU, hzE⟩, hzE'⟩
  rw [← card_union_of_disjoint hdisj, hunion]

/-- Ground-size relation for `S = ((E ∩ E').erase x).erase y`. -/
theorem card_inter_erase_xy (ht : TwoZero F x y E E' k) :
    (((E ∩ E').erase x).erase y).card + (ground F \ E).card + (ground F \ E').card + 2 =
      (ground F).card + ((ground F \ E) \ E').card := by
  have hx : x ∈ E ∩ E' := mem_inter.2 ⟨ht.x_mem_E, ht.swap.x_mem_E⟩
  have hy : y ∈ E ∩ E' := mem_inter.2 ⟨ht.y_mem_E, ht.swap.y_mem_E⟩
  have h2 : 2 ≤ (E ∩ E').card := by
    have := card_le_card (show ({x, y} : Finset α) ⊆ E ∩ E' by
      intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [mem_singleton.1 hz]; exact hy)
    rwa [card_pair ht.ne] at this
  have he1 : (((E ∩ E').erase x).erase y).card + 2 = (E ∩ E').card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ht.ne.symm, hy⟩), card_erase_of_mem hx]; omega
  have hsplit : (E ∩ E').card + (E \ E').card = E.card := by
    rw [add_comm]; exact card_sdiff_add_card_inter E E'
  have hE := ht.card_E
  have hadd := ht.card_sdiff_extra_add
  omega

/-- Lower bound on `W_out(B)` separating both-active rows (which meet `E \ E' = C \ B` in at least
`c - 1 - h` points when `C = U \ E'` is atomic). -/
theorem wout_ge_both_active (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) (hat' : AtomicBlock F E')
    {qB : ℕ} (hqB : ∀ G ∈ F₀₀, ¬ G ⊆ E → qB ≤ (E ∩ G).card) :
    let dB := (D₀₀).card
    let dC := ((F₀₀).filter (fun A => A ⊆ E')).card
    let D := (F₀₀).card
    let both := D - dB - dC
    let c' := (ground F \ E').card - 1 - ((ground F \ E) \ E').card
    max ((dB - 1) ^ 2) (3 * dB) + (D - dB - both) * qB + both * max qB c' ≤
      ∑ z ∈ E, freq F₀₀ z := by
  intro dB dC D both c'
  rw [LargeCross.wout_split]
  have hsq := sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF)
    (ht.heightLE_D00_two hF hlarge hX₀ hX₀E)
  have h3 := card_nsmul_le_sum D₀₀ (fun G => G.card) 3 fun G hG =>
    hF.counterexample.three_le_card (mem_filter.1 (mem_filter.1 hG).1).1
  rw [smul_eq_mul, mul_comm] at h3
  have hmax : max ((dB - 1) ^ 2) (3 * dB) ≤ ∑ G ∈ D₀₀, G.card := max_le hsq h3
  set AB := (F₀₀).filter (fun G => ¬ G ⊆ E)
  set AB_C := AB.filter (fun G => G ⊆ E')
  set AB_both := AB.filter (fun G => ¬ G ⊆ E')
  have hsplit := sum_filter_add_sum_filter_not AB (fun G => G ⊆ E') (fun G => (E ∩ G).card)
  have h1 := card_nsmul_le_sum AB_C (fun G => (E ∩ G).card) qB fun G hG =>
    hqB G (mem_filter.1 (mem_filter.1 hG).1).1 (mem_filter.1 (mem_filter.1 hG).1).2
  have h2 := card_nsmul_le_sum AB_both (fun G => (E ∩ G).card) (max qB c') fun G hG => by
    obtain ⟨hGAB, hGE'⟩ := mem_filter.1 hG
    obtain ⟨hG00, hGE⟩ := mem_filter.1 hGAB
    refine max_le (hqB G hG00 hGE) ?_
    have htr := ht.swap.trace_of_not_subset hF hinc.1 hat' (mem_filter.1 hG00).1 hGE'
    have hsub1 : (E \ E') \ G ⊆ (ground F \ E') \ G :=
      sdiff_subset_sdiff (sdiff_subset_sdiff ht.E_subset (subset_refl E')) (subset_refl G)
    have hsub2 : (E \ E') ∩ G ⊆ E ∩ G := inter_subset_inter sdiff_subset (subset_refl G)
    have hs1 := card_sdiff_add_card_inter (E \ E') G
    have hle1 := (card_le_card hsub1).trans htr
    have hle2 := card_le_card hsub2
    have hadd := ht.card_sdiff_extra_add
    omega
  rw [smul_eq_mul] at h1 h2
  have hcard_AB : AB.card = D - dB := by
    have h1 := card_filter_add_card_filter_not (s := F₀₀) (fun G => G ⊆ E)
    change dB + AB.card = D at h1
    omega
  have hcard_split : AB_C.card + AB_both.card = AB.card :=
    card_filter_add_card_filter_not (s := AB) (fun G => G ⊆ E')
  have hAB_C_le : AB_C.card ≤ dC := card_le_card fun G hG =>
    mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hG).1).1, (mem_filter.1 hG).2⟩
  have hboth_le : both ≤ AB_both.card := by omega
  have hq_le : qB ≤ max qB c' := le_max_left _ _
  have hcomb : (D - dB - both) * qB + both * max qB c' ≤
      AB_C.card * qB + AB_both.card * max qB c' := by
    have hd : AB_both.card = both + (AB_both.card - both) := by omega
    have hc : D - dB - both = AB_C.card + (AB_both.card - both) := by omega
    rw [hd, hc, add_mul, add_mul]
    have hm := Nat.mul_le_mul_left (AB_both.card - both) hq_le
    omega
  have hsum_AB : AB_C.card * qB + AB_both.card * max qB c' ≤ ∑ G ∈ AB, (E ∩ G).card := by
    rw [← hsplit]; exact Nat.add_le_add h1 h2
  have hfin := Nat.add_le_add hmax (hcomb.trans hsum_AB)
  rw [← add_assoc] at hfin
  exact hfin

/-- Exact `W_out(B)` upper bound in an incomparable pair keeping `2 PB + 2 PC` on the left. -/
theorem wout_incomparable_tight (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card)
    {X₁ Y₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (_hY₁ : Y₁ ∈ F₀₁) (hrealE : X₁ ∪ Y₁ = E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (_hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    R * ∑ z ∈ E, freq F₀₀ z +
        2 * ((R₁₀).card * (R₀₁).card +
          ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
      (E \ E').card *
          (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
        R * R * 2 + R * (E \ E').card := by
  have havg := ht.avg_uncapped hF hR E
  have hpair := ht.pair_sum_le_incomparable_set hF hinc hlarge hlarge' (erase_subset _ _)
    (erase_subset _ _) (ht.card_P10 hF hR) (ht.card_P01 hF hR) ht.E_subset
  rw [LargeCross.filter_P10 (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P10 (ht.swap.not_cy_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.swap.not_cx_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left)),
    Finset.sdiff_self, card_empty, zero_mul, zero_add] at hpair
  have he : (∑ z ∈ E, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) = (E \ E').card := by
    have hcongr : ∑ z ∈ E, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) =
        ∑ z ∈ E, if z ∈ E' then 0 else 1 :=
      sum_congr rfl fun z hz => by rw [ite_eq_left hz, zero_add]
    rw [hcongr, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one,
      ← sdiff_eq_filter]
  rw [he] at havg
  nlinarith [havg, hpair]

/-- **Shared-`Y` exponential bound**: for incomparable `E, E'`,
`u_B * (v_B + v_C - R) ≤ 2 ^ |E ∩ E' \ {x, y}|`. -/
theorem shared_y_bound (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card)
    {X₁ Y₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (_hY₁ : Y₁ ∈ F₀₁) (hrealE : X₁ ∪ Y₁ = E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (_hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    (R₁₀).card * ((R₀₁).card + ((F₀₁).filter (fun A => A ⊆ E')).card - R) ≤
      2 ^ (((E ∩ E').erase x).erase y).card := by
  set Ysh := R₀₁ ∩ (F₀₁).filter (fun A => A ⊆ E')
  have hYsh_ge : (R₀₁).card + ((F₀₁).filter (fun A => A ⊆ E')).card - R ≤ Ysh.card := by
    have e1 := LargeCross.filter_P01 (y := y)
      (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
    have e2 := LargeCross.filter_P01 (y := y)
      (ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
    have hunion : R₀₁ ∪ (F₀₁).filter (fun A => A ⊆ E') ⊆ P₀₁ := by
      rw [← e1, ← e2]; exact union_subset (filter_subset _ _) (filter_subset _ _)
    have h1 := card_union_add_card_inter R₀₁ ((F₀₁).filter (fun A => A ⊆ E'))
    change (R₀₁ ∪ (F₀₁).filter (fun A => A ⊆ E')).card + Ysh.card =
      (R₀₁).card + ((F₀₁).filter (fun A => A ⊆ E')).card at h1
    have h2 := (card_le_card hunion).trans_eq (ht.card_P01 hF hR)
    omega
  rcases Ysh.eq_empty_or_nonempty with he | ⟨Y₀, hY₀⟩
  · rw [he, card_empty] at hYsh_ge
    have h0 : (R₀₁).card + ((F₀₁).filter (fun A => A ⊆ E')).card - R = 0 := by omega
    rw [h0, mul_zero]; exact Nat.zero_le _
  set S := ((E ∩ E').erase x).erase y
  set QX := S.filter (fun z => ∃ X ∈ R₁₀, z ∉ X)
  have hQX_sub : QX ⊆ S := filter_subset _ _
  have hY₀_mem : Y₀ ∈ F₀₁ ∧ Y₀ ⊆ E ∧ Y₀ ⊆ E' := by
    obtain ⟨h1, h2⟩ := mem_inter.1 hY₀
    exact ⟨(mem_filter.1 h1).1, (mem_filter.1 h1).2, (mem_filter.1 h2).2⟩
  -- Injection `R10(E) ↪ powerset QX`
  have huB : (R₁₀).card ≤ 2 ^ QX.card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun X => X ∩ QX)
      (fun X _ => mem_coe.2 (mem_powerset.2 inter_subset_right)) ?_
    intro X hX X' hX' heq
    have hX1 := mem_filter.1 (mem_coe.1 hX)
    have hX'1 := mem_filter.1 (mem_coe.1 hX')
    have hUX := ht.union_eq_incomparable hF hinc hlarge hX1.1 hY₀_mem.1 hX1.2 hY₀_mem.2.1
    have hUX' := ht.union_eq_incomparable hF hinc hlarge hX'1.1 hY₀_mem.1 hX'1.2 hY₀_mem.2.1
    ext z
    by_cases hzE : z ∈ E
    · by_cases hzE' : z ∈ E'
      · by_cases hzy : z = y
        · subst hzy
          exact ⟨fun h => ((mem_filter.1 hX1.1).2.2 h).elim,
            fun h => ((mem_filter.1 hX'1.1).2.2 h).elim⟩
        by_cases hzx : z = x
        · subst hzx
          exact ⟨fun _ => (mem_filter.1 hX'1.1).2.1, fun _ => (mem_filter.1 hX1.1).2.1⟩
        by_cases hzQX : z ∈ QX
        · have := Iff.of_eq (congrArg (z ∈ ·) heq)
          simpa [mem_inter, hzQX] using this
        · have hzS : z ∈ S := mem_erase.2 ⟨hzy, mem_erase.2 ⟨hzx, mem_inter.2 ⟨hzE, hzE'⟩⟩⟩
          have hall : ∀ W ∈ R₁₀, z ∈ W := fun W hW => by
            by_contra hzW; exact hzQX (mem_filter.2 ⟨hzS, W, hW, hzW⟩)
          exact ⟨fun _ => hall X' (mem_coe.1 hX'), fun _ => hall X (mem_coe.1 hX)⟩
      · have hzY₀ : z ∉ Y₀ := fun h => hzE' (hY₀_mem.2.2 h)
        have h1 : z ∈ X := by
          have : z ∈ X ∪ Y₀ := hUX.symm ▸ hzE
          exact (mem_union.1 this).resolve_right hzY₀
        have h2 : z ∈ X' := by
          have : z ∈ X' ∪ Y₀ := hUX'.symm ▸ hzE
          exact (mem_union.1 this).resolve_right hzY₀
        exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun h => (hzE (hX1.2 h)).elim, fun h => (hzE (hX'1.2 h)).elim⟩
  -- Injection `Ysh ↪ powerset (S \ QX)`
  have hYsh_le : Ysh.card ≤ 2 ^ (S \ QX).card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun Y => Y ∩ (S \ QX))
      (fun Y _ => mem_coe.2 (mem_powerset.2 inter_subset_right)) ?_
    intro Y hY Y' hY' heq
    obtain ⟨hY1, hY2⟩ := mem_inter.1 (mem_coe.1 hY)
    obtain ⟨hY'1, hY'2⟩ := mem_inter.1 (mem_coe.1 hY')
    have hY_sub : Y ⊆ E ∩ E' := subset_inter (mem_filter.1 hY1).2 (mem_filter.1 hY2).2
    have hY'_sub : Y' ⊆ E ∩ E' := subset_inter (mem_filter.1 hY'1).2 (mem_filter.1 hY'2).2
    have hQX_in : ∀ W ∈ Ysh, QX ⊆ W := fun W hW z hz => by
      obtain ⟨hzS, X, hX, hzX⟩ := mem_filter.1 hz
      obtain ⟨hW1, -⟩ := mem_inter.1 hW
      have hU := ht.union_eq_incomparable hF hinc hlarge (mem_filter.1 hX).1
        (mem_filter.1 hW1).1 (mem_filter.1 hX).2 (mem_filter.1 hW1).2
      have hzE : z ∈ E := (mem_inter.1 (mem_of_mem_erase (mem_of_mem_erase hzS))).1
      exact (mem_union.1 (hU.symm ▸ hzE)).resolve_left hzX
    ext z
    by_cases hzEE' : z ∈ E ∩ E'
    · by_cases hzy : z = y
      · subst hzy
        exact ⟨fun _ => (mem_filter.1 (mem_filter.1 hY'1).1).2.2,
          fun _ => (mem_filter.1 (mem_filter.1 hY1).1).2.2⟩
      by_cases hzx : z = x
      · subst hzx
        exact ⟨fun h => ((mem_filter.1 (mem_filter.1 hY1).1).2.1 h).elim,
          fun h => ((mem_filter.1 (mem_filter.1 hY'1).1).2.1 h).elim⟩
      have hzS : z ∈ S := mem_erase.2 ⟨hzy, mem_erase.2 ⟨hzx, hzEE'⟩⟩
      by_cases hzQX : z ∈ QX
      · exact ⟨fun _ => hQX_in Y' (mem_coe.1 hY') hzQX, fun _ => hQX_in Y (mem_coe.1 hY) hzQX⟩
      · have hzSQ : z ∈ S \ QX := mem_sdiff.2 ⟨hzS, hzQX⟩
        have := Iff.of_eq (congrArg (z ∈ ·) heq)
        simpa [mem_inter, hzSQ] using this
    · exact ⟨fun h => (hzEE' (hY_sub h)).elim, fun h => (hzEE' (hY'_sub h)).elim⟩
  have hmul := Nat.mul_le_mul huB (hYsh_ge.trans hYsh_le)
  have hexp : QX.card + (S \ QX).card = S.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hQX_sub
  rw [← pow_add, hexp] at hmul
  exact hmul

/-- Exclusive avoidance quota bound: when `⋃ D00(E)` meets `U \ E'`,
`(|D00(E)| - 1) * q_C ≤ 2 R`. -/
theorem exclusive_avoid_quota_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card)
    {X₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (hX₁E : X₁ ⊆ E)
    {R : ℕ} (hR : R + 2 = (ground F).card + k) (hRpos : 0 < R)
    (hmeet : ¬ ground D₀₀ ⊆ E') {qC : ℕ}
    (hqC : ∀ G ∈ F₀₀, ¬ G ⊆ E' → qC ≤ (E' ∩ G).card) :
    ((D₀₀).card - 1) * qC ≤ 2 * R := by
  set S := D₀₀ \ (F₀₀).filter (fun A => A ⊆ E')
  have hS_card : (D₀₀).card - 1 ≤ S.card := by
    have h1 := card_sdiff_add_card_inter D₀₀ ((F₀₀).filter (fun A => A ⊆ E'))
    change S.card + (D₀₀ ∩ (F₀₀).filter (fun A => A ⊆ E')).card = (D₀₀).card at h1
    have hov := ht.inter_D00_card_le_one hF hlarge hX₁ hX₁E hmeet
    omega
  have hsum : S.card * qC ≤ ∑ z ∈ E ∩ E', freq F₀₀ z := by
    rw [sum_freq_eq_sum_card_inter]
    have hsub : S ⊆ F₀₀ := sdiff_subset.trans (filter_subset _ _)
    refine (card_nsmul_le_sum S (fun G => ((E ∩ E') ∩ G).card) qC ?_).trans
      (sum_le_sum_of_subset hsub)
    intro G hG
    obtain ⟨hG1, hG2⟩ := mem_sdiff.1 hG
    obtain ⟨hG00, hGE⟩ := mem_filter.1 hG1
    have hGE' : ¬ G ⊆ E' := fun h => hG2 (mem_filter.2 ⟨hG00, h⟩)
    have hEq : (E ∩ E') ∩ G = E' ∩ G := by
      ext z; simp only [mem_inter]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨⟨hGE h3, h2⟩, h3⟩⟩
    rw [hEq]
    exact hqC G hG00 hGE'
  exact (Nat.mul_le_mul_right qC hS_card).trans
    (hsum.trans (ht.wout_bc_le hF hinc hlarge hlarge' hR hRpos))

end TwoZero

end FranklHeightSix
