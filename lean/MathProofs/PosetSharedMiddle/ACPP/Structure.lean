import MathProofs.PosetSharedMiddle.MarkedPath
import MathProofs.PosetSharedMiddle.ACPP.CaseD
import MathProofs.PosetSharedMiddle.ACPP.Dual

/-!
# ACPP v2, Lemmas 3.1 and 3.2 (structure of BFT triples)

* `acppLemma31`: Lemma 3.1, from the marked-path bound of `MarkedPath.lean`
  (`marked_path_ge_acpp`, which is Lemma 3.1 for events depending on `S`).
* `bft_structure`: Lemma 3.2 with `η_D` and `q₃` replaced by parameters `η` and `q`: `q` bounds
  below the probability of every feasible order `a ≺ b ≺ c`, `c₀ + η < 67/242`, and
  `(5 + 3√5) η < q`. These are the only properties of `η_D` and `q₃` that ACPP's proof uses.
* `acppLemma32`: Lemma 3.2 as stated by ACPP, from the parametric form, Lemma 3.1 and (3.1).

The proof follows ACPP: (i) from Cases A and B (and their duals), Lemma 2.3 and Lemma 2.1;
(ii) by the expected gap `h(z) - h(x)`; (iii) from (2.5), (2.6) and the bound `q` via (3.8)–(3.10);
then (v) and (iv).
-/

namespace PosetSharedMiddle

open OrderDual SimpleGraph

/-! ### Lemma 3.1 -/

section Lemma31

universe u

variable {α : Type u} [PartialOrder α] [Fintype α]

theorem dependsOn_of_sDependent {S : Finset α} {E : LinExt α → Prop} (h : SDependent S E) :
    DependsOn S E := by
  obtain ⟨cs, hcs, hiff⟩ := h
  intro L L' hLL'
  rw [hiff L, hiff L']
  exact forall₂_congr fun c hc => hLL' c.1 (hcs c hc).1 c.2 (hcs c hc).2

theorem exists_of_prob_pos {E : LinExt α → Prop} (h : 0 < prob E) : ∃ L, E L := by
  by_contra hne
  rw [prob_eq_zero_of_forall_not fun L hL => hne ⟨L, hL⟩] at h
  exact lt_irrefl _ h

/-- The event `a ≺ b ≺ c` is `{a, b, c}`-dependent. -/
theorem sDependent_chain3 [DecidableEq α] (a b c : α) :
    SDependent {a, b, c} fun L : LinExt α => L.Before a b ∧ L.Before b c := by
  refine ⟨[(a, b), (b, c)], ?_, fun L => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  · simp

theorem qm_anti (D : ℕ) {m m' : ℕ} (h : m ≤ m') : qm D m' ≤ qm D m := by
  unfold qm
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
    (Nat.mul_le_mul_right _ h)

theorem qm_pos (D m : ℕ) : 0 < qm D m := by
  unfold qm
  positivity

end Lemma31

/-- **ACPP v2, Lemma 3.1.** -/
theorem acppLemma31 : ACPPLemma31 := by
  intro D _ α _ _ hthin S E hE hpos
  exact marked_path_ge_acpp hthin (dependsOn_of_sDependent hE) (exists_of_prob_pos hpos)

/-- Lemma 3.1 for the event `a ≺ b ≺ c`: probability at least `q₃`. -/
theorem q3_le_chain3 {D : ℕ} (hD : 2 ≤ D) {α : Type} [PartialOrder α] [Fintype α]
    (hthin : IsThin α D) (a b c : α) (hfeas : ∃ L : LinExt α, L.Before a b ∧ L.Before b c) :
    qm D 3 ≤ prob fun L : LinExt α => L.Before a b ∧ L.Before b c := by
  classical
  refine (qm_anti D (Finset.card_le_three (a := a) (b := b) (c := c))).trans ?_
  exact acppLemma31 D hD α hthin _ _ (sDependent_chain3 a b c) (prob_pos_of_exists hfeas)

/-! ### Numerical facts about `η_D` -/

theorem qm3_le (D : ℕ) (hD : 2 ≤ D) : qm D 3 ≤ 1 / 19683 := by
  unfold qm
  have h3 : (3 : ℝ) ≤ (D : ℝ) + 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have h1 : (3 : ℝ) ^ 9 ≤ (3 : ℝ) ^ (3 * (D + 1)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (3 : ℝ) ^ (3 * (D + 1)) ≤ ((D : ℝ) + 1) ^ (3 * (D + 1)) :=
    pow_le_pow_left₀ (by norm_num) h3 _
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  norm_num at h1 ⊢
  linarith

theorem etaD_pos (D : ℕ) : 0 < etaD D := by
  unfold etaD
  have := qm_pos D 3
  positivity

theorem c0_add_etaD_lt (D : ℕ) (hD : 2 ≤ D) : c0 + etaD D < 67 / 242 := by
  have h1 := qm3_le D hD
  have h2 := c0_lt
  unfold etaD
  linarith

theorem mul_etaD_lt_q3 (D : ℕ) : (5 + 3 * Real.sqrt 5) * etaD D < qm D 3 := by
  have h1 := qm_pos D 3
  have h2 := sqrt5_lt
  unfold etaD
  nlinarith

/-! ### Lemma 3.2 -/

section Lemma32

variable {α : Type} [PartialOrder α] [Fintype α]

/-- Comparable elements of a BFT triple are ordered by height. -/
theorem lt_of_not_incomp {x y : α} (hxy : x ≠ y) (hni : ¬ Incomp x y)
    (hh : height x ≤ height y) : x < y := by
  by_cases h : x ≤ y
  · exact lt_of_le_of_ne h hxy
  · have hyx : y ≤ x := by
      by_contra h'
      exact hni ⟨h, h'⟩
    exact absurd hh (not_le.mpr (height_lt_of_lt (lt_of_le_of_ne hyx hxy.symm)))

/-- Cases A and B: by Lemma 2.1, `P[f(v) < f(u)] ≥ 1/3` gives `δ(P; u, v) ≥ 1/3`. -/
theorem one_third_le_pairBalance (hKL : KahnLinial) {u v : α} (huv : u ≠ v)
    (hh : height u ≤ height v) (h : 1 / 3 ≤ prob fun L : LinExt α => L.Before v u) :
    1 / 3 ≤ pairBalance u v := by
  have h1 := exp_le_prob_before hKL huv hh
  have h2 := one_third_lt_exp
  exact le_min (by linarith) h

/-- If `g(z) - g(x) ≥ 2` in every linear extension and `≥ 3` in one, then `h(z) - h(x) > 2`. -/
theorem height_add_two_lt {x z : α} (hall : ∀ L : LinExt α, (L.1 x : ℕ) + 2 ≤ L.1 z)
    (hone : ∃ L : LinExt α, (L.1 x : ℕ) + 3 ≤ L.1 z) : height x + 2 < height z := by
  obtain ⟨L₀, h₀⟩ := hone
  have key : 2 < height z - height x := by
    rw [height_sub]
    have h := expect_lt_expect (g := fun _ : LinExt α => (2 : ℝ))
      (h := fun L : LinExt α => ((L.1 z : ℕ) : ℝ) - (L.1 x : ℕ)) (fun L => by
        have : ((L.1 x : ℕ) : ℝ) + 2 ≤ (L.1 z : ℕ) := by exact_mod_cast hall L
        show (2 : ℝ) ≤ _
        linarith) L₀ (by
        have : ((L₀.1 x : ℕ) : ℝ) + 3 ≤ (L₀.1 z : ℕ) := by exact_mod_cast h₀
        show (2 : ℝ) < _
        linarith)
    rwa [expect_const] at h
  linarith

variable (hKL : KahnLinial) (hAB : BFTCasesAB) (hBFT : BFTCaseDIneq) (h23 : ACPPLemma23)

include hKL hAB h23 in
/-- **Lemma 3.2 (i)**: a BFT triple is in Case D. -/
theorem caseD_of_bft {η : ℝ} (hη : c0 + η < 67 / 242) (hbal : balance α ≤ c0 + η)
    {x y z : α} (hT : IsBFTTriple x y z) : CaseD x y z := by
  obtain ⟨hxy, hxz, hyz, hnc, h1, h2, h3⟩ := hT
  have hxzh : height x ≤ height z := h1.trans h2
  have hlt : 1 / 3 ≤ balance α → False := fun h => by linarith
  have hdxy : 1 / 3 ≤ pairBalance x y → False := fun h =>
    hlt (h.trans (pairBalance_le_balance hxy))
  have hdyz : 1 / 3 ≤ pairBalance y z → False := fun h =>
    hlt (h.trans (pairBalance_le_balance hyz))
  have hT : IsBFTTriple x y z := ⟨hxy, hxz, hyz, hnc, h1, h2, h3⟩
  by_cases ixy : Incomp x y <;> by_cases ixz : Incomp x z <;> by_cases iyz : Incomp y z
  · -- Case C
    have := h23 α x y z hT ⟨ixy, ixz, iyz⟩
    have := max_le (pairBalance_le_balance hxy) (pairBalance_le_balance hyz)
    linarith
  · -- Case B
    have hyz' := lt_of_not_incomp hyz iyz h2
    exact absurd (one_third_le_pairBalance hKL hxy h1
      (hAB α x y z hT (Or.inr ⟨hyz', ixy, ixz⟩))) hdxy
  · exact ⟨lt_of_not_incomp hxz ixz hxzh, ixy, iyz⟩
  · -- Case A
    have hyz' := lt_of_not_incomp hyz iyz h2
    have hxz' := lt_of_not_incomp hxz ixz hxzh
    exact absurd (one_third_le_pairBalance hKL hxy h1
      (hAB α x y z hT (Or.inl ⟨hxz', hyz', ixy⟩))) hdxy
  · -- dual of Case B: `x ≺ y`, `x ∥ z`, `y ∥ z`
    have hxy' := lt_of_not_incomp hxy ixy h1
    have hB : CaseB (toDual z) (toDual y) (toDual x) :=
      ⟨toDual_lt_toDual.mpr hxy', incomp_toDual.2 iyz.symm, incomp_toDual.2 ixz.symm⟩
    have := hAB αᵒᵈ _ _ _ (isBFTTriple_toDual hT) (Or.inr hB)
    rw [prob_dual_before] at this
    exact absurd (one_third_le_pairBalance hKL hyz h2 this) hdyz
  · -- a chain would need `x ∥ z` to fail: `x ≺ y ≺ z`
    have hxy' := lt_of_not_incomp hxy ixy h1
    have hyz' := lt_of_not_incomp hyz iyz h2
    exact absurd (hxy'.trans hyz').le ixz.1
  · -- dual of Case A: `x ≺ y`, `x ≺ z`, `y ∥ z`
    have hxy' := lt_of_not_incomp hxy ixy h1
    have hxz' := lt_of_not_incomp hxz ixz hxzh
    have hA : CaseA (toDual z) (toDual y) (toDual x) :=
      ⟨toDual_lt_toDual.mpr hxz', toDual_lt_toDual.mpr hxy', incomp_toDual.2 iyz.symm⟩
    have := hAB αᵒᵈ _ _ _ (isBFTTriple_toDual hT) (Or.inl hA)
    rw [prob_dual_before] at this
    exact absurd (one_third_le_pairBalance hKL hyz h2 this) hdyz
  · exact absurd ⟨ixy, ixz, iyz⟩ hnc

omit hKL hAB hBFT h23 in
/-- **Lemma 3.2 (ii)**: `z` covers `x`. -/
theorem covBy_of_bft {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) : x ⋖ z := by
  refine ⟨hD.1, fun w hxw hwz => ?_⟩
  have hwy : w ≠ y := fun h => hD.2.1.1 (h ▸ hxw.le)
  obtain ⟨L₀, h₁, h₂⟩ := exists_before3 hD.2.1.2 hD.2.2.2
    (fun h => lt_irrefl _ (hD.1.trans_le h))
  have hlt := height_add_two_lt (x := x) (z := z) (fun L => by
      have a : (L.1 x : ℕ) < L.1 w := L.before_of_lt hxw
      have b : (L.1 w : ℕ) < L.1 z := L.before_of_lt hwz
      omega) ⟨L₀, by
      have a : (L₀.1 x : ℕ) < L₀.1 w := L₀.before_of_lt hxw
      have b : (L₀.1 w : ℕ) < L₀.1 z := L₀.before_of_lt hwz
      have c : (L₀.1 x : ℕ) < L₀.1 y := h₁
      have d : (L₀.1 y : ℕ) < L₀.1 z := h₂
      have e := pos_ne_of_ne L₀ hwy
      omega⟩
  linarith [hT.2.2.2.2.2.2]

include hKL hBFT in
/-- ACPP v2, (3.7) and the argument before (3.8): no element lies between `y` and `x`, or between
`z` and `y`, in any linear extension. -/
theorem no_between {q η : ℝ}
    (hq : ∀ a b c : α, (∃ L : LinExt α, L.Before a b ∧ L.Before b c) →
      q ≤ prob fun L : LinExt α => L.Before a b ∧ L.Before b c)
    (hηq : (5 + 3 * Real.sqrt 5) * η < q) (hbal : balance α ≤ c0 + η)
    {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    (∀ (w : α) (L : LinExt α), ¬ (L.Before y w ∧ L.Before w x)) ∧
      (∀ (w : α) (L : LinExt α), ¬ (L.Before z w ∧ L.Before w y)) := by
  obtain ⟨h25, h26⟩ := acppLemma24 hKL hBFT α x y z hT hD
  have hmax := max_le (pairBalance_le_balance hT.1) (pairBalance_le_balance hT.2.2.1)
  have hden : (0 : ℝ) < 5 + 3 * Real.sqrt 5 := by
    have := lt_sqrt5
    linarith
  have hR : bftR x y z < q := by
    have h1 : bftR x y z / (5 + 3 * Real.sqrt 5) ≤ η := by linarith
    rw [div_le_iff₀ hden] at h1
    linarith
  have hp1 := prob_nonneg fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ (L.1 x : ℕ)
  have hp2 := prob_nonneg fun L : LinExt α => (L.1 z : ℕ) + 2 ≤ (L.1 y : ℕ)
  constructor
  · rintro w L ⟨h1, h2⟩
    have hq' := hq y w x ⟨L, h1, h2⟩
    have hmono : (prob fun L : LinExt α => L.Before y w ∧ L.Before w x) ≤
        prob fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ (L.1 x : ℕ) :=
      prob_mono fun L' h => by
        have a : (L'.1 y : ℕ) < L'.1 w := h.1
        have b : (L'.1 w : ℕ) < L'.1 x := h.2
        omega
    linarith
  · rintro w L ⟨h1, h2⟩
    have hq' := hq z w y ⟨L, h1, h2⟩
    have hmono : (prob fun L : LinExt α => L.Before z w ∧ L.Before w y) ≤
        prob fun L : LinExt α => (L.1 z : ℕ) + 2 ≤ (L.1 y : ℕ) :=
      prob_mono fun L' h => by
        have a : (L'.1 z : ℕ) < L'.1 w := h.1
        have b : (L'.1 w : ℕ) < L'.1 y := h.2
        omega
    linarith

omit hKL hAB hBFT h23 in
/-- A set closed under adjacency containing `u` and not `v` separates `u` from `v`. -/
theorem not_reachable_of_closed {V : Type*} {G : SimpleGraph V} (A : Set V)
    (hA : ∀ a b, a ∈ A → G.Adj a b → b ∈ A) {u v : V} (hu : u ∈ A) (hv : v ∉ A) :
    ¬ G.Reachable u v := by
  rintro ⟨p⟩
  revert hu hv
  induction p with
  | nil => exact fun hu hv => hv hu
  | cons h p ih => exact fun hu hv => ih (hA _ _ hu h) hv

omit [Fintype α] hKL hAB hBFT h23 in
/-- ACPP v2, Lemma 3.2 (iii)–(v), from (ii), (3.9) and (3.10). -/
theorem structure_of_between {x y z : α} (hD : CaseD x y z) (hcov : x ⋖ z)
    (h39 : ∀ w, w ≠ x → w ≠ y → w < y ∨ x < w)
    (h310 : ∀ w, w ≠ y → w ≠ z → w < z ∨ y < w) :
    (∀ w, Incomp y w → w = x ∨ w = z) ∧
      ((incompGraph α).Adj x y ∧ (incompGraph α).IsBridge s(x, y)) ∧
      ((incompGraph α).Adj y z ∧ (incompGraph α).IsBridge s(y, z)) ∧
      (∀ w, w < y ∨ w = x ∨ w = y ∨ w = z ∨ y < w) ∧
      (∀ w w', (w < y ∨ w = x) → (y < w' ∨ w' = z) → w < w') := by
  obtain ⟨hxz, ixy, iyz⟩ := hD
  -- (iii)
  have h3 : ∀ w, Incomp y w → w = x ∨ w = z := by
    intro w hw
    by_contra hne
    replace hne := not_or.mp hne
    have hwy : w ≠ y := fun h => hw.ne h.symm
    rcases h39 w hne.1 hwy with h | hxw
    · exact hw.2 h.le
    rcases h310 w hwy hne.2 with hwz | h
    · exact hcov.2 hxw hwz
    · exact hw.1 h.le
  -- (3.5)
  have h35 : ∀ w, w < y ∨ w = x ∨ w = y ∨ w = z ∨ y < w := by
    intro w
    by_cases hx : w = x
    · exact Or.inr (Or.inl hx)
    by_cases hy : w = y
    · exact Or.inr (Or.inr (Or.inl hy))
    by_cases hz : w = z
    · exact Or.inr (Or.inr (Or.inr (Or.inl hz)))
    have hni : ¬ Incomp y w := fun h => (h3 w h).elim hx hz
    by_cases hyw : y ≤ w
    · exact Or.inr (Or.inr (Or.inr (Or.inr (lt_of_le_of_ne hyw (Ne.symm hy)))))
    · have hwy : w ≤ y := by
        by_contra h
        exact hni ⟨hyw, h⟩
      exact Or.inl (lt_of_le_of_ne hwy hy)
  -- (3.6)
  have h36 : ∀ w w', (w < y ∨ w = x) → (y < w' ∨ w' = z) → w < w' := by
    rintro w w' (hw | rfl) (hw' | rfl)
    · exact hw.trans hw'
    · have hwy : w ≠ y := hw.ne
      have hwz : w ≠ w' := fun h => iyz.2 (h ▸ hw.le)
      rcases h310 w hwy hwz with h | h
      · exact h
      · exact absurd (h.trans hw) (lt_irrefl _)
    · have hw'x : w' ≠ w := fun h => ixy.2 (h ▸ hw'.le)
      have hw'y : w' ≠ y := hw'.ne'
      rcases h39 w' hw'x hw'y with h | h
      · exact absurd (h.trans hw') (lt_irrefl _)
      · exact h
    · exact hxz
  refine ⟨h3, ⟨ixy, ?_⟩, ⟨iyz, ?_⟩, h35, h36⟩
  · -- the edge `xy` is a bridge
    rw [isBridge_iff]
    refine not_reachable_of_closed {w | w < y ∨ w = x} (fun a b ha hab => ?_) (Or.inr rfl)
      (fun h => h.elim (lt_irrefl y) (fun e => ixy.ne e.symm))
    rw [deleteEdges_adj] at hab
    obtain ⟨hI, hne⟩ := hab
    have hI : Incomp a b := hI
    by_contra hb
    simp only [Set.mem_ofPred_eq, not_or] at hb
    rcases h35 b with h | h | h | h | h
    · exact hb.1 h
    · exact hb.2 h
    · rcases ha with ha | rfl
      · exact hI.1 (h ▸ ha.le)
      · exact hne (by rw [h]; exact Set.mem_singleton _)
    · exact hI.1 (h36 a b ha (Or.inr h)).le
    · exact hI.1 (h36 a b ha (Or.inl h)).le
  · -- the edge `yz` is a bridge
    rw [isBridge_iff]
    refine not_reachable_of_closed {w | ¬ (y < w ∨ w = z)} (fun a b ha hab => ?_)
      (fun h => h.elim (lt_irrefl y) iyz.ne) (fun h => h (Or.inr rfl))
    rw [deleteEdges_adj] at hab
    obtain ⟨hI, hne⟩ := hab
    have hI : Incomp a b := hI
    intro hb
    simp only [Set.mem_ofPred_eq] at ha
    rcases h35 a with h | h | h | h | h
    · exact hI.1 (h36 a b (Or.inl h) hb).le
    · exact hI.1 (h36 a b (Or.inr h) hb).le
    · rcases hb with hb | rfl
      · exact hI.1 (h ▸ hb.le)
      · exact hne (by rw [h]; exact Set.mem_singleton _)
    · exact ha (Or.inr h)
    · exact ha (Or.inl h)

include hKL hAB hBFT h23 in
/-- **ACPP v2, Lemma 3.2** with `η_D` and `q₃` replaced by parameters `η`, `q` satisfying
`c₀ + η < 67/242` and `(5 + 3√5) η < q`, where `q` bounds below every feasible three-element
chain event. -/
theorem bft_structure {q η : ℝ}
    (hq : ∀ a b c : α, (∃ L : LinExt α, L.Before a b ∧ L.Before b c) →
      q ≤ prob fun L : LinExt α => L.Before a b ∧ L.Before b c)
    (hη : c0 + η < 67 / 242) (hηq : (5 + 3 * Real.sqrt 5) * η < q)
    (hbal : balance α ≤ c0 + η) {x y z : α} (hT : IsBFTTriple x y z) :
    CaseD x y z ∧ x ⋖ z ∧ (∀ w, Incomp y w → w = x ∨ w = z) ∧
      ((incompGraph α).Adj x y ∧ (incompGraph α).IsBridge s(x, y)) ∧
      ((incompGraph α).Adj y z ∧ (incompGraph α).IsBridge s(y, z)) ∧
      (∀ w, w < y ∨ w = x ∨ w = y ∨ w = z ∨ y < w) ∧
      (∀ w w', (w < y ∨ w = x) → (y < w' ∨ w' = z) → w < w') := by
  have hD := caseD_of_bft hKL hAB h23 hη hbal hT
  have hcov := covBy_of_bft hT hD
  obtain ⟨hyx, hzy⟩ := no_between hKL hBFT hq hηq hbal hT hD
  have h39 : ∀ w, w ≠ x → w ≠ y → w < y ∨ x < w := by
    intro w hwx hwy
    by_contra h
    replace h := not_or.mp h
    obtain ⟨L, h1, h2⟩ := exists_before3 (a := y) (b := w) (c := x)
      (fun hle => h.1 (lt_of_le_of_ne hle hwy)) (fun hle => h.2 (lt_of_le_of_ne hle hwx.symm))
      hD.2.1.1
    exact hyx w L ⟨h1, h2⟩
  have h310 : ∀ w, w ≠ y → w ≠ z → w < z ∨ y < w := by
    intro w hwy hwz
    by_contra h
    replace h := not_or.mp h
    obtain ⟨L, h1, h2⟩ := exists_before3 (a := z) (b := w) (c := y)
      (fun hle => h.1 (lt_of_le_of_ne hle hwz)) (fun hle => h.2 (lt_of_le_of_ne hle hwy.symm))
      hD.2.2.1
    exact hzy w L ⟨h1, h2⟩
  exact ⟨hD, hcov, structure_of_between hD hcov h39 h310⟩

end Lemma32

/-- **ACPP v2, Lemma 3.2**, as stated, from the cited inputs and Lemma 2.3. -/
theorem acppLemma32 (h : CitedInputs) (h23 : ACPPLemma23) : ACPPLemma32 := by
  obtain ⟨hKL, hAB, hBFT⟩ := h
  intro D hD α _ _ hthin hbal x y z hT
  exact bft_structure hKL hAB hBFT h23 (q3_le_chain3 hD hthin) (c0_add_etaD_lt D hD)
    (by unfold etaD; exact mul_etaD_lt_q3 D) hbal hT

end PosetSharedMiddle
