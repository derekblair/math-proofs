import Mathproofs.Combinatorics.TernaryTokushige7Check
import Mathproofs.Combinatorics.TernaryTokushigeJointEnv

/-!
# Tokushige's problem for arbitrary `k`: 1D adjoint upper-envelope shape certificates

This module reuses the `k`-parametric SWAR envelope-chain machinery of
`TernaryTokushigeJointEnv` (`envChainOK`, `ip_convNest_le_of_envChain`) and the one-colour
banks `BankFacts` of `TernaryTokushige7Check` (in base `B = 2 ^ 36`) to certify one-colour
shape bounds for any `k ≥ 2` without Cartesian-product enumeration.

For a block shape `s₁, …, sₘ` summing to `n = 3k + 1` (with `1 ≤ sᵢ ≤ maxPart` and total mass
`∏ τ(sᵢ) < 2 ^ 35`), each later-band window `r < 2k - 3` has a 0/1 indicator kernel
`win1DKernel k r` of length `n + 1`. An adjoint upper-envelope chain `R₀, R₁, …, R_{m-1}`
ending at `RstarOf (2 ^ 36) (win1DKernel k r)` proves by `ip_convNest_le_of_envChain` that
every convolution of bank elements has `winVal (k + 1 - (r + 4)) (k + (r + 4) + 1) ≤ R₀`.
When `3 * ∑ R₀ < ∏ τ(sᵢ)`, `TokushigeProduct.exists_good_word` and
`TokushigeBlocks.exists_good_word_blocks` yield a good word for every centre sequence whose
profile (or valid coalescing) has that shape:

* `statement_of_env1DCerts`: proves `Statement k` for all profiles of certified shapes;
* `statement_of_env1DBlocks`: proves `Statement k` for all valid coalescings of certified shapes.
-/

namespace Tokushige1DEnv

open TernaryCover TernaryContingency TernaryNumericRows PackedConv BlockDist BlockProduct PackedWindows
open TokushigeProblem TokushigeProduct OneCenterBudget TokushigeBlocks Tokushige7
open TokushigeJoint TokushigeJointEnv
open HammingCover (sumTo sumTo_congr sumTo_zero sumTo_add)

/-- Bit width of the one-colour packing base (`2 ^ 36 = Tokushige7.B`). -/
def W1D : Nat := 36

theorem pow_W1D_eq_B : 2 ^ W1D = Tokushige7.B := rfl

/-! ## Bridging `winVal` and `ip` against 0/1 window kernels -/

/-- The 0/1 bad-window indicator vector of length `L + 1` for agreements outside `[a, b)`. -/
def win1DVec (L a b : Nat) : List Nat :=
  (List.range (L + 1)).map fun x => if x < a ∨ b ≤ x then 1 else 0

/-- The 0/1 bad-window indicator vector for centre `i = r + 4` at parameter `k`. -/
def win1DKernel (k r : Nat) : List Nat :=
  win1DVec (3 * k + 1) (k + 1 - (r + 4)) (k + (r + 4) + 1)

/-- The reversed packed base kernels for all `2k - 3` nontrivial later bands. -/
def win1DKernels (k : Nat) : List Nat :=
  (List.range (2 * k - 3)).map fun r => RstarOf (2 ^ W1D) (win1DKernel k r)

theorem win1DVec_length (L a b : Nat) : (win1DVec L a b).length = L + 1 := by
  simp [win1DVec]

theorem win1DVec_lt (L a b : Nat) : ∀ x ∈ win1DVec L a b, x < 2 ^ W1D := by
  intro x hx
  simp only [win1DVec, List.mem_map, List.mem_range] at hx
  obtain ⟨_, _, rfl⟩ := hx
  split <;> decide

theorem win1DVec_getD (L a b x : Nat) (hx : x < L + 1) :
    (win1DVec L a b).getD x 0 = if x < a ∨ b ≤ x then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [win1DVec_length]; exact hx)]
  simp [win1DVec]

private theorem sumTo_shift (f : Nat → Nat) : ∀ n : Nat,
    sumTo f (n + 1) = f 0 + sumTo (fun x => f (x + 1)) n
  | 0 => by simp [sumTo]
  | n + 1 => by
    rw [sumTo, sumTo_shift f n, sumTo]
    omega

private theorem sum_sub_drop_eq_sumTo : ∀ (D : List Nat) (a N : Nat), D.length ≤ N →
    D.sum - (D.drop a).sum = sumTo (fun x => if x < a then D.getD x 0 else 0) N
  | [], a, N, _ => by
    simp only [List.drop_nil, List.sum_nil, Nat.sub_self, List.getD_nil, ite_self]
    exact (sumTo_zero N).symm
  | d :: ds, a, 0, h => by simp at h
  | d :: ds, 0, N + 1, _ => by
    simp only [List.drop_zero, Nat.sub_self, Nat.not_lt_zero, ite_false]
    exact (sumTo_zero (N + 1)).symm
  | d :: ds, a + 1, N + 1, h => by
    have hds : ds.length ≤ N := by simp at h; omega
    have hle : (ds.drop a).sum ≤ ds.sum := sum_drop_le ds a
    rw [List.drop_succ_cons, List.sum_cons, sumTo_shift]
    have h0 : (if (0 : Nat) < a + 1 then (d :: ds).getD 0 0 else 0) = d := by simp
    rw [h0]
    have htail : sumTo (fun x => if x + 1 < a + 1 then (d :: ds).getD (x + 1) 0 else 0) N =
        sumTo (fun x => if x < a then ds.getD x 0 else 0) N := by
      apply sumTo_congr
      intro x _
      have heq : (x + 1 < a + 1) ↔ (x < a) := by omega
      simp [heq]
    rw [htail, ← sum_sub_drop_eq_sumTo ds a N hds]
    omega

private theorem drop_sum_eq_sumTo : ∀ (D : List Nat) (b N : Nat), D.length ≤ N →
    (D.drop b).sum = sumTo (fun x => if b ≤ x then D.getD x 0 else 0) N
  | [], b, N, _ => by
    simp only [List.drop_nil, List.sum_nil, List.getD_nil, ite_self]
    exact (sumTo_zero N).symm
  | d :: ds, b, 0, h => by simp at h
  | d :: ds, 0, N + 1, h => by
    have hds : ds.length ≤ N := by simp at h; omega
    rw [List.drop_zero, List.sum_cons, sumTo_shift]
    have h0 : (if (0 : Nat) ≤ 0 then (d :: ds).getD 0 0 else 0) = d := by simp
    rw [h0]
    have htail : sumTo (fun x => if 0 ≤ x + 1 then (d :: ds).getD (x + 1) 0 else 0) N =
        sumTo (fun x => if 0 ≤ x then ds.getD x 0 else 0) N := by
      apply sumTo_congr
      intro x _
      simp
    rw [htail, ← drop_sum_eq_sumTo ds 0 N hds, List.drop_zero]
  | d :: ds, b + 1, N + 1, h => by
    have hds : ds.length ≤ N := by simp at h; omega
    rw [List.drop_succ_cons, sumTo_shift]
    have h0 : (if b + 1 ≤ 0 then (d :: ds).getD 0 0 else 0) = 0 := by simp
    rw [h0, Nat.zero_add]
    have htail : sumTo (fun x => if b + 1 ≤ x + 1 then (d :: ds).getD (x + 1) 0 else 0) N =
        sumTo (fun x => if b ≤ x then ds.getD x 0 else 0) N := by
      apply sumTo_congr
      intro x _
      have heq : (b + 1 ≤ x + 1) ↔ (b ≤ x) := by omega
      simp [heq]
    rw [htail, ← drop_sum_eq_sumTo ds b N hds]

/-- `winVal a b D` equals the inner product of `D` with the 0/1 window indicator `win1DVec L a b`. -/
theorem winVal_eq_ip {D : List Nat} {L a b : Nat} (hD : D.length ≤ L + 1) (hab : a ≤ b) :
    winVal a b D = ip (L + 1) D (win1DVec L a b) := by
  unfold winVal tail ip
  rw [sum_sub_drop_eq_sumTo D a (L + 1) hD, drop_sum_eq_sumTo D b (L + 1) hD, ← sumTo_add]
  apply sumTo_congr
  intro x hx
  rw [win1DVec_getD L a b x hx]
  by_cases ha : x < a
  · have hnb : ¬ (b ≤ x) := by omega
    simp [ha, hnb]
  · by_cases hb : b ≤ x
    · simp [ha, hb]
    · simp [ha, hb]

/-! ## Envelope-chain certificates in 1D -/

/-- A 1D adjoint upper-envelope certificate for one block shape.
`envs[r]` holds `[R₀, R₁, …, R_{m-1}]` in base `2 ^ 36` for window `r < 2k - 3`, where `R₀` is the
scalar upper bound at prefix degree `0`. -/
structure Env1DCert where
  shape : List Nat
  envs : List (List Nat)

/-- Total mass of the product set for `c.shape`. -/
def Env1DCert.mass (c : Env1DCert) : Nat := (c.shape.map tauOf).prod

/-- The scalar upper bounds read from the head of each window's envelope list. -/
def Env1DCert.bounds (c : Env1DCert) : List Nat := c.envs.map (fun rs => rs.headD 0)

/-- Build the `EnvLevel` list for a 1D shape and one window's envelope list `rs`. -/
def mkEnv1DLevels (bankOf : Nat → List Nat) (Rfinal : Nat) :
    List Nat → List Nat → Nat → List EnvLevel
  | [], _, _ => []
  | s :: rest, rs, pref =>
    let Rnext := match rs with | _ :: r1 :: _ => r1 | _ => Rfinal
    let Mnext := (rest.map tauOf).prod
    { isNew := true, deg := s, tau := tauOf s, bank := bankOf s,
      Rnext := Rnext, prefNext := pref + s, Mnext := Mnext } ::
      mkEnv1DLevels bankOf Rfinal rest rs.tail (pref + s)

/-- Kernel check for one window's envelope chain. -/
def win1DOK (k : Nat) (bankOf : Nat → List Nat) (shape : List Nat) (mass : Nat)
    (Rfinal : Nat) (rs : List Nat) : Bool :=
  decide (rs.length = shape.length) &&
    envChainOK W1D (3 * k + 1) Rfinal (mkEnv1DLevels bankOf Rfinal shape rs 0)
      (rs.headD 0) 0 mass

/-- Kernel check for a complete 1D shape certificate. -/
def env1DCertOK (k : Nat) (bankOf : Nat → List Nat) (winKernels : List Nat)
    (c : Env1DCert) : Bool :=
  let M := c.mass
  c.shape.all (fun s => decide (1 ≤ s ∧ s ≤ Tokushige7.maxPart)) &&
    decide (c.shape.sum = 3 * k + 1) &&
    decide (c.envs.length = 2 * k - 3) &&
    decide (winKernels.length = 2 * k - 3) &&
    decide (M < 2 ^ (W1D - 1)) &&
    decide (3 * c.bounds.sum < M) &&
    (winKernels.zip c.envs).all (fun p => win1DOK k bankOf c.shape M p.1 p.2)

/-! ## Soundness of 1D envelope-chain certificates -/

private theorem mkEnv1DLevels_forall2 (bankOf : Nat → List Nat) (Rfinal : Nat) :
    ∀ (ss : List Nat) (rs : List Nat) (pref : Nat) (Ps : List (List Nat)),
      Forall2 (fun s P => enc (2 ^ W1D) P ∈ bankOf s ∧ P.length = s + 1 ∧ P.sum = tauOf s) ss Ps →
      Forall2 (fun l P => enc (2 ^ W1D) P ∈ l.bank ∧ P.length = l.deg + 1 ∧ P.sum = l.tau)
        (mkEnv1DLevels bankOf Rfinal ss rs pref) Ps
  | [], _, _, [], Forall2.nil => Forall2.nil
  | s :: rest, rs, pref, _ :: Ps, Forall2.cons hP hPs =>
    Forall2.cons hP (mkEnv1DLevels_forall2 bankOf Rfinal rest rs.tail (pref + s) Ps hPs)

private theorem convNest_ne_nil_and_length_le : ∀ (Ps : List (List Nat)) (ss : List Nat),
    Forall2 (fun s P => P.length = s + 1) ss Ps →
    convNest Ps ≠ [] ∧ (convNest Ps).length ≤ ss.sum + 1
  | [], [], Forall2.nil => by simp [convNest]
  | P :: Ps, s :: ss, Forall2.cons hP hPs => by
    obtain ⟨hne, ih⟩ := convNest_ne_nil_and_length_le Ps ss hPs
    have hP_nil : P ≠ [] := by intro h; rw [h] at hP; simp at hP
    have hlen := conv_length P (convNest Ps) hP_nil hne
    refine ⟨?_, ?_⟩
    · intro h
      rw [convNest] at h
      rw [h] at hlen
      simp only [List.length_nil] at hlen
      have hpos : 0 < (convNest Ps).length := by
        cases hc : convNest Ps with
        | nil => exact absurd hc hne
        | cons _ _ => simp
      omega
    · rw [convNest, hlen, hP, List.sum_cons]
      omega

private theorem ip_one_vecOfR_single {R0 M : Nat} (hv : envValid W1D 1 M R0 = true) :
    ip 1 [1] (vecOfR W1D 1 R0) = R0 := by
  have hfacts := envValid_facts (w := W1D) (by decide) hv
  have hlt : R0 < 2 ^ W1D := by
    have h1 := hfacts.2.1
    simpa [Nat.pow_one] using h1
  unfold ip
  simp only [sumTo, Nat.zero_add, List.getD_cons_zero, Nat.one_mul]
  rw [vecOfR_getD]
  simp only [Nat.lt_one_iff, ite_true, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt hlt

/-- **Window bounds of a checked 1D envelope certificate** for any nine block distributions
matching `c.shape`. -/
theorem env1DCert_windows {k : Nat} {bankOf : Nat → List Nat} {winKernels : List Nat}
    {c : Env1DCert}
    (hker : winKernels = win1DKernels k)
    (hc : env1DCertOK k bankOf winKernels c = true)
    (n : Fin 9 → Nat) (hshape : shapeOf n = c.shape) (f : Fin 9 → List Nat)
    (hzero : ∀ t, n t = 0 → f t = [1])
    (hbank : ∀ t, n t ≠ 0 → enc Tokushige7.B (f t) ∈ bankOf (n t))
    (hlen_f : ∀ t, n t ≠ 0 → (f t).length = n t + 1)
    (hmass : ∀ t, n t ≠ 0 → (f t).sum = tauOf (n t)) :
    (convNest ((List.finRange 9).map f)).sum = c.mass ∧
      ∀ r, r < 2 * k - 3 → winVal (k + 1 - (r + 4)) (k + (r + 4) + 1)
        (convNest ((List.finRange 9).map f)) ≤ c.bounds.getD r 0 := by
  simp only [env1DCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hsizes, hsum_shape⟩, hlen_envs⟩, hlen_ker⟩, _⟩, _⟩, hwin_all⟩ := hc
  let ord := typeOrder n
  have hord : c.shape = ord.map n := hshape.symm
  have hperm1 : ord.Perm ((List.finRange 9).filter fun t => n t != 0) := typeOrder_perm n
  have hne : ∀ t ∈ ord, n t ≠ 0 := by
    intro t ht
    have := (hperm1.mem_iff).mp ht
    simpa using this
  let zs := (List.finRange 9).filter fun t => !(n t != 0)
  have hzs : ∀ D ∈ zs.map f, D = [1] := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hD
    exact hzero t (by simpa [zs] using ht)
  have hperm : ((List.finRange 9).map f).Perm (ord.map f ++ zs.map f) := by
    rw [← List.map_append]
    apply List.Perm.map
    exact ((hperm1.append_right zs).trans (List.filter_append_perm _ _)).symm
  have htail : ∀ x, tail x (convNest ((List.finRange 9).map f)) = tail x (convNest (ord.map f)) := by
    intro x
    rw [tail_convNest_perm hperm, convNest_append_ones _ _ hzs]
  have hsum : (convNest (ord.map f)).sum = c.mass := by
    rw [sum_convNest, Env1DCert.mass, hord, List.map_map, List.map_map]
    congr 1
    exact map_congr_mem fun t ht => hmass t (hne t ht)
  have hPs_base : Forall2 (fun s P => enc (2 ^ W1D) P ∈ bankOf s ∧ P.length = s + 1 ∧ P.sum = tauOf s)
      c.shape (ord.map f) := by
    rw [hord]
    exact forall2_map ord fun t ht =>
      ⟨pow_W1D_eq_B.symm ▸ hbank t (hne t ht), hlen_f t (hne t ht), hmass t (hne t ht)⟩
  have hPs_len_only : Forall2 (fun s P => P.length = s + 1) c.shape (ord.map f) := by
    rw [hord]
    exact forall2_map ord fun t ht => hlen_f t (hne t ht)
  have hDlen : (convNest (ord.map f)).length ≤ 3 * k + 1 + 1 := by
    have := (convNest_ne_nil_and_length_le (ord.map f) c.shape hPs_len_only).2
    omega
  refine ⟨?_, fun r hr => ?_⟩
  · rw [← tail_zero, htail 0, tail_zero, hsum]
  · have hzip_len : r < (winKernels.zip c.envs).length := by
      simp [List.length_zip, hlen_ker, hlen_envs, hr]
    have hok_r := hwin_all _ (List.getElem_mem hzip_len)
    rw [List.getElem_zip] at hok_r
    simp only [win1DOK, Bool.and_eq_true, decide_eq_true_eq] at hok_r
    have hchain := hok_r.2
    have hker_r : winKernels[r]'(by omega) = RstarOf (2 ^ W1D) (win1DKernel k r) := by
      subst hker
      simp [win1DKernels]
    rw [hker_r] at hchain
    have hhead_valid := envChainOK_head_valid hchain
    have hPs_lvls := mkEnv1DLevels_forall2 bankOf (RstarOf (2 ^ W1D) (win1DKernel k r))
      c.shape (c.envs[r]'(by omega)) 0 (ord.map f) hPs_base
    have hip := ip_convNest_le_of_envChain (w := W1D) (L := 3 * k + 1) (by decide)
      _ _ 0 c.mass [1] (ord.map f) hchain (by simp) hPs_lvls
    have hvecW : vecOfR W1D (3 * k + 1 + 1) (RstarOf (2 ^ W1D) (win1DKernel k r)) =
        win1DKernel k r := by
      have hlenW : (win1DKernel k r).length = 3 * k + 1 + 1 := win1DVec_length _ _ _
      rw [← hlenW]
      exact vecOfR_RstarOf (by decide) (win1DKernel k r) (win1DVec_lt _ _ _)
    rw [hvecW, ip_one_vecOfR_single hhead_valid] at hip
    rw [ip_congr_left (D₂ := convNest (ord.map f)) (fun c _ => by
      simp only [convNest]; exact getD_conv_one_left (convNest (ord.map f)) c)] at hip
    rw [winVal_congr htail, winVal_eq_ip hDlen (by omega)]
    have hbd : c.bounds.getD r 0 = (c.envs[r]'(by omega)).headD 0 := by
      simp only [Env1DCert.bounds, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show r < (c.envs.map (fun rs => rs.headD 0)).length by
          simp [hlen_envs, hr]), List.getElem_map, Option.getD_some]
    rw [hbd]
    exact hip

/-- **What a 1D envelope certificate proves** for balanced block histograms `m` and centre
histograms `h` of a profile `n` matching `c.shape`. -/
theorem env1DCert_sound {k : Nat} {bankOf : Nat → List Nat} {winKernels : List Nat}
    {c : Env1DCert} (hker : winKernels = win1DKernels k)
    (hc : env1DCertOK k bankOf winKernels c = true)
    (hbanks : ∀ s, 1 ≤ s → s ≤ Tokushige7.maxPart → BankFacts bankOf s)
    (n : Fin 9 → Nat) (hshape : shapeOf n = c.shape) (m h : Fin 9 → ColorCounts)
    (hm : ∀ t, m t ∈ balancedOf (n t)) (hh : ∀ t, h t ∈ simplex (n t)) :
    (convNest ((List.finRange 9).map fun t => distL (m t) (h t))).sum = c.mass ∧
      ∀ r, r < 2 * k - 3 → winVal (k + 1 - (r + 4)) (k + (r + 4) + 1)
        (convNest ((List.finRange 9).map fun t => distL (m t) (h t))) ≤ c.bounds.getD r 0 := by
  have hsizes : ∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ Tokushige7.maxPart := by
    simp only [env1DCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    exact hc.1.1.1.1.1.1
  have hpart : ∀ t, n t ≠ 0 → BankFacts bankOf (n t) := by
    intro t ht
    have hmem : n t ∈ c.shape := by
      rw [← hshape, shapeOf]
      refine List.mem_map.mpr ⟨t, ?_, rfl⟩
      exact (typeOrder_perm n).mem_iff.mpr (by simpa using ht)
    exact hbanks _ (hsizes _ hmem).1 (hsizes _ hmem).2
  refine env1DCert_windows hker hc n hshape _ (fun t ht => ?_) (fun t ht => ?_)
    (fun t _ => ?_) (fun t ht => ?_)
  · have hmt := hm t
    have hht := hh t
    rw [ht, balancedOf_zero, List.mem_singleton] at hmt
    rcases hh' : h t with ⟨a, b, d⟩
    rw [hh', ht, mem_simplex] at hht
    rw [hmt, show a = 0 by omega, show b = 0 by omega, show d = 0 by omega]
    decide
  · rw [← distP_eq]
    exact (hpart t ht).mem (m t) (hm t) (h t) (hh t)
  · rcases hh' : h t with ⟨a, b, d⟩
    have hht := hh t
    rw [hh', mem_simplex] at hht
    rw [distL_length]
    simp only
    omega
  · rcases hh' : h t with ⟨a, b, d⟩
    have hht := hh t
    rw [hh', mem_simplex] at hht
    rw [distL_sum]
    simp only
    rw [hht]
    exact (hpart t ht).mass (m t) (hm t)

/-! ## Tokushige's statement for arbitrary `k` from checked 1D envelope certificates -/

/-- **`Statement k` for all centre sequences whose profile has a certified 1D shape.** -/
theorem statement_of_env1DCerts (k : Nat) (hk : 2 ≤ k)
    (bankOf : Nat → List Nat)
    (hbanks : ∀ s, 1 ≤ s → s ≤ Tokushige7.maxPart → BankFacts bankOf s)
    (winKernels : List Nat) (hker : winKernels = win1DKernels k)
    (certs : List Env1DCert) (hcerts : ∀ c ∈ certs, env1DCertOK k bankOf winKernels c = true)
    (u : Fin (3 * k + 1) → Word) (hu : ∀ j, (u j).length = 3 * k + 1)
    (hacc : shapeOf (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) ∈
      certs.map Env1DCert.shape) :
    ∃ w : Word, w.length = 3 * k + 1 ∧
      ∀ j : Fin (3 * k + 1), g3 (3 * k + 1) (u j) w < 3 * (j.val + 1) := by
  obtain ⟨c, hc, hcs⟩ := List.mem_map.mp hacc
  have hok := hcerts c hc
  have hok' := hok
  simp only [env1DCertOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  have hlen : c.envs.length = 2 * k - 3 := hok'.1.1.1.1.2
  have h3 : 3 * c.bounds.sum < c.mass := hok'.1.2
  let u0 := u ⟨0, by omega⟩
  have hl : ∀ j, (ctrOf u u0 j).length = 3 * k + 1 := ctrOf_length u u0 hu (hu _)
  have hv : ∀ j, (vOf (ctrOf u u0) j).length = 3 * k + 1 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]
    exact hl 0
  have hc0 : ctrOf u u0 0 = u ⟨0, by omega⟩ := by simp [ctrOf]
  have hc1 : ctrOf u u0 1 = u ⟨1, by omega⟩ := by
    simp only [ctrOf, show 1 < 3 * k + 1 by omega, ↓reduceDIte]
  have hc2 : ctrOf u u0 2 = u ⟨2, by omega⟩ := by
    simp only [ctrOf, show 2 < 3 * k + 1 by omega, ↓reduceDIte]
  let v2 := vOf (ctrOf u u0) 1
  let v3 := vOf (ctrOf u u0) 2
  have hn : profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) =
      fun t => (typesOf v2 v3).count t := by
    simp only [v2, v3, vOf, hc0, hc1, hc2]; rfl
  have hN : BalancedNine.N (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) =
      3 * k + 1 := by
    rw [profile_total _ _ _ (by rw [hu, hu]) (by rw [hu, hu]), hu]
  obtain ⟨hist, htot, hbal, hbands⟩ := TernaryPhaseBridge.balanced_prefix_all_k _ k hN
  have hm := histC_mem hist _ htot hbal
  rw [hn] at hm hcs
  have hsound : ∀ e : Word, e.length = 3 * k + 1 →
      (distOf v2 v3 (histC hist) e).sum = c.mass ∧
        ∀ r, r < 2 * k - 3 → winVal (k + 1 - (r + 4)) (k + (r + 4) + 1)
          (distOf v2 v3 (histC hist) e) ≤ c.bounds.getD r 0 := fun e he =>
    env1DCert_sound hker hok hbanks _ hcs.symm (histC hist) _ hm
      (wordCounts_esub_mem v2 v3 e (by rw [hv, hv]) (by rw [hv, he]))
  have hblen : c.bounds.length = 2 * k - 3 := by simp [Env1DCert.bounds, hlen]
  obtain ⟨w, hw, hg⟩ := exists_good_word k (ctrOf u u0) hl hist hbands c.bounds
    (by omega) (fun r hr d => (hsound _ (by rw [shiftWord, List.length_map, hv])).2 r (by omega))
    (by rw [(hsound v2 (hv 1)).1]; exact h3)
  exact ⟨w, hw, statement_witness k u hu w hw hg⟩

/-- **`Statement k` for a coalescing of the types into blocks of a certified 1D shape.** -/
theorem statement_of_env1DBlocks (k : Nat) (hk : 2 ≤ k)
    (bankOf : Nat → List Nat)
    (hbanks : ∀ s, 1 ≤ s → s ≤ Tokushige7.maxPart → BankFacts bankOf s)
    (winKernels : List Nat) (hker : winKernels = win1DKernels k)
    (certs : List Env1DCert) (hcerts : ∀ c ∈ certs, env1DCertOK k bankOf winKernels c = true)
    (u : Fin (3 * k + 1) → Word) (hu : ∀ j, (u j).length = 3 * k + 1)
    (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat)
    (hacc : shapeOf (blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β) ∈
      certs.map Env1DCert.shape)
    (hband : FirstBands k (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β
      (fun b => balVec
        (blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β b) (φ b))) :
    ∃ w : Word, w.length = 3 * k + 1 ∧
      ∀ j : Fin (3 * k + 1), g3 (3 * k + 1) (u j) w < 3 * (j.val + 1) := by
  obtain ⟨c, hc, hcs⟩ := List.mem_map.mp hacc
  have hok := hcerts c hc
  have hok' := hok
  simp only [env1DCertOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  have hlen : c.envs.length = 2 * k - 3 := hok'.1.1.1.1.2
  have h3 : 3 * c.bounds.sum < c.mass := hok'.1.2
  let u0 := u ⟨0, by omega⟩
  have hl : ∀ j, (ctrOf u u0 j).length = 3 * k + 1 := ctrOf_length u u0 hu (hu _)
  have hv : ∀ j, (vOf (ctrOf u u0) j).length = 3 * k + 1 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]
    exact hl 0
  have hc0 : ctrOf u u0 0 = u ⟨0, by omega⟩ := by simp [ctrOf]
  have hc1 : ctrOf u u0 1 = u ⟨1, by omega⟩ := by
    simp only [ctrOf, show 1 < 3 * k + 1 by omega, ↓reduceDIte]
  have hc2 : ctrOf u u0 2 = u ⟨2, by omega⟩ := by
    simp only [ctrOf, show 2 < 3 * k + 1 by omega, ↓reduceDIte]
  let v2 := vOf (ctrOf u u0) 1
  let v3 := vOf (ctrOf u u0) 2
  have h1 : v2.length = v3.length := by rw [hv, hv]
  have hn : profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) =
      fun t => (typesOf v2 v3).count t := by
    simp only [v2, v3, vOf, hc0, hc1, hc2]; rfl
  have hprof : profile (ctrOf u u0 0) (ctrOf u u0 1) (ctrOf u u0 2) =
      profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) := by
    rw [hc0, hc1, hc2]
  let m : Fin 9 → ColorCounts :=
    fun b => balVec
      (blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β b) (φ b)
  have hm : ∀ b, m b ∈ balancedOf
      (blockSize (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) β b) := fun b =>
    balVec_mem _ _
  have hband' : FirstBands k (profile (ctrOf u u0 0) (ctrOf u u0 1) (ctrOf u u0 2)) β m := by
    rw [hprof]; exact hband
  rw [hn] at hm hcs
  have hsound : ∀ e : Word, e.length = 3 * k + 1 →
      (distCols m (blockCols β (cols v2 v3 e))).sum = c.mass ∧
        ∀ r, r < 2 * k - 3 → winVal (k + 1 - (r + 4)) (k + (r + 4) + 1)
          (distCols m (blockCols β (cols v2 v3 e))) ≤ c.bounds.getD r 0 := fun e he =>
    env1DCert_sound hker hok hbanks _ hcs.symm m _ hm
      (wordCounts_esub_blocks_mem β v2 v3 e h1 (by rw [hv, he]))
  have hblen : c.bounds.length = 2 * k - 3 := by simp [Env1DCert.bounds, hlen]
  obtain ⟨w, hw, hg⟩ := exists_good_word_blocks k (ctrOf u u0) hl β m hband' c.bounds
    (by omega) (fun r hr d => (hsound _ (by rw [shiftWord_length, hv])).2 r (by omega))
    (by rw [(hsound v2 (hv 1)).1]; exact h3)
  exact ⟨w, hw, statement_witness k u hu w hw hg⟩

end Tokushige1DEnv

#print axioms Tokushige1DEnv.winVal_eq_ip
#print axioms Tokushige1DEnv.env1DCert_windows
#print axioms Tokushige1DEnv.env1DCert_sound
#print axioms Tokushige1DEnv.statement_of_env1DCerts
#print axioms Tokushige1DEnv.statement_of_env1DBlocks
