import TwoPairs.Symmetry

/-!
# The probabilistic cutoff

If a profile `(l, u)` satisfying the constraints `ProfileOK` has no balanced pair, then every
element of `Q` is incomparable with at most `8` chain elements: `u q ≤ l q + 8` (`cutoff`).

Let `t` be the first gap with `Pr[g_{b₁} ≤ t] > 2/3` (`threshold`).  With no balanced chain pair
`Pr[g_{b₁} < t] < 1/3`, so the atom `{g_{b₁} = t}` has probability `> 1/3`.

* Atom lemma (`atom_b1`): moving `b₁` from gap `t` to a gap `j ∈ [l_{b₁}, t)` is injective once the
  old `κ ∈ {0,1,2}` is recorded, so `(t - l_{b₁}) · #{g_{b₁} = t} ≤ 3 · #{g_{b₁} < t}`, whence
  `t ≤ l_{b₁} + 2`.  Symmetrically (`atom_b2`), the threshold `T` of `b₂` has `u_{b₂} ≤ T + 2`.
* Slot lemma (`slot_b1`): if `2t + 3 ≤ min(u_{b₁}, T) + l_{b₁}`, moving `b₁` from position
  `s = g_{b₁} + κ - l_{b₁}` among the chain and the `c`'s to gap `t + 1 + s` injects
  `{T ≤ g_{b₂}, g_{b₁} ≤ t}` (probability `> 1/3`) into `{T ≤ g_{b₂}, t < g_{b₁}}`
  (probability `< 1/3`), which is impossible.

Hence `min(u_{b₁}, T) ≤ l_{b₁} + 6` and `u_{b₁} ≤ u_{b₂} ≤ T + 2`, so `u_{b₁} ≤ l_{b₁} + 8`
(`cutoff0`).  Order duality gives `b₂` (`cutoff01`), and exchanging `B` and `C` gives `c₁`, `c₂`.
-/

namespace TwoPairs

open Finset

/-! ### Counting helpers -/

theorem num_eq_zero {l u : Fin 4 → ℕ} {p : Ext → Prop} [DecidablePred p]
    (h : ∀ x ∈ X l u, ¬ p x) : num l u p = 0 := by
  unfold num; rw [card_eq_zero, filter_eq_empty_iff]; exact h

theorem num_eq_ext {l u : Fin 4 → ℕ} {p : Ext → Prop} [DecidablePred p]
    (h : ∀ x ∈ X l u, p x) : num l u p = ext l u := by
  rw [num_congr l u (q := fun _ => True) fun x hx => iff_of_true (h x hx) trivial, num_true]

/-- Complementary counts add up to `ext`. -/
theorem num_add_num_compl (l u : Fin 4 → ℕ) {p q : Ext → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x, q x ↔ ¬ p x) : num l u p + num l u q = ext l u := by
  rw [num_congr l u (q := fun x => ¬ p x) fun x _ => h x]; exact num_add_num_not l u p

/-- `#{g_q < t} + #{g_q = t} = #{g_q ≤ t}`. -/
theorem num_gap_split (l u : Fin 4 → ℕ) (q : Fin 4) (t : ℕ) :
    num l u (fun x => x.2.2 q < t) + num l u (fun x => x.2.2 q = t) =
      num l u (fun x => x.2.2 q ≤ t) := by
  rw [← num_split l u (fun x => x.2.2 q ≤ t) (fun x => x.2.2 q < t)]
  congr 1 <;> exact num_congr l u fun x _ => by omega

/-! ### Thresholds -/

/-- No chain pair `{q, a_j}` (`l q ≤ j < u q`) is balanced. -/
def NoChainBal (l u : Fin 4 → ℕ) (q : Fin 4) : Prop :=
  ∀ j, l q ≤ j → j < u q → ¬ Bal (ext l u) (num l u fun x => x.2.2 q ≤ j)

theorem pos_of_not_hasBal {l u : Fin 4 → ℕ} (hb : ¬ HasBal l u) : 0 < ext l u := by
  rcases Nat.eq_zero_or_pos (ext l u) with h | h
  · refine absurd (Or.inl ?_) hb
    have := num_le_ext l u (fun x => x.1 = 0)
    unfold Bal; omega
  · exact h

theorem noChainBal_of_not_hasBal {l u : Fin 4 → ℕ} (hb : ¬ HasBal l u) (q : Fin 4) :
    NoChainBal l u q :=
  fun j h1 h2 h => hb (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, j, h1, h2, h⟩))))

/-- The threshold gap `t` of `q` (Lemma 3.1): `Pr[g_q < t] < 1/3` and `Pr[g_q ≤ t] > 2/3`. -/
theorem threshold {l u : Fin 4 → ℕ} {q : Fin 4} (he : 0 < ext l u)
    (hq : NoChainBal l u q) :
    ∃ t, l q ≤ t ∧ t ≤ u q ∧ 3 * num l u (fun x => x.2.2 q < t) < ext l u ∧
      2 * ext l u < 3 * num l u (fun x => x.2.2 q ≤ t) := by
  have hall : num l u (fun x => x.2.2 q ≤ u q) = ext l u :=
    num_eq_ext fun x hx => ((mem_X.1 hx).1 q).2
  have hex : ∃ t, 2 * ext l u < 3 * num l u (fun x => x.2.2 q ≤ t) := ⟨u q, by omega⟩
  obtain ⟨t, hspec, hmin⟩ : ∃ t, 2 * ext l u < 3 * num l u (fun x => x.2.2 q ≤ t) ∧
      ∀ m < t, ¬ 2 * ext l u < 3 * num l u (fun x => x.2.2 q ≤ m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have ht1 : l q ≤ t := by
    rcases Nat.lt_or_ge t (l q) with h | h
    · rw [num_eq_zero fun x hx => by have := ((mem_X.1 hx).1 q).1; omega] at hspec; omega
    · exact h
  have ht2 : t ≤ u q := by
    rcases Nat.lt_or_ge (u q) t with h | h
    · exact absurd (by omega) (hmin (u q) h)
    · exact h
  refine ⟨t, ht1, ht2, ?_, hspec⟩
  rcases Nat.eq_or_lt_of_le ht1 with h | h
  · rw [num_eq_zero fun x hx => by have := ((mem_X.1 hx).1 q).1; omega]; omega
  · have h1 := hmin (t - 1) (by omega)
    have h2 := hq (t - 1) (by omega) (by omega)
    rw [num_congr l u (q := fun x => x.2.2 q ≤ t - 1) fun x _ => by omega]
    unfold Bal at h2; omega

/-! ### Moving `b₁` or `b₂` to another gap -/

/-- Move `b₁` to gap `j`; the `c`'s at gap `j` stay after it. -/
def moveB1 (x : Ext) (j : ℕ) : Ext :=
  (below2 (x.2.2 2) (x.2.2 3) j, x.2.1, ![j, x.2.2 1, x.2.2 2, x.2.2 3])

/-- Move `b₂` to gap `j`; the `c`'s at gap `j` stay after it. -/
def moveB2 (x : Ext) (j : ℕ) : Ext :=
  (x.1, below2 (x.2.2 2) (x.2.2 3) j, ![x.2.2 0, j, x.2.2 2, x.2.2 3])

theorem moveB1_mem {l u : Fin 4 → ℕ} {κ K : ℕ} {g : Fin 4 → ℕ} (hx : (κ, K, g) ∈ X l u)
    {j : ℕ} (h1 : l 0 ≤ j) (h2 : j ≤ u 0) (h3 : j ≤ g 1) : moveB1 (κ, K, g) j ∈ X l u := by
  rw [mem_X'] at hx
  unfold Valid at hx
  have := below2_cases (g 2) (g 3) j (by omega)
  simp only [moveB1]
  rw [mem_X']
  unfold Valid
  simp only [v4_0, v4_1, v4_2, v4_3]
  omega

theorem moveB2_mem {l u : Fin 4 → ℕ} {κ K : ℕ} {g : Fin 4 → ℕ} (hx : (κ, K, g) ∈ X l u)
    {j : ℕ} (h1 : l 1 ≤ j) (h2 : j ≤ u 1) (h3 : g 0 < j) : moveB2 (κ, K, g) j ∈ X l u := by
  rw [mem_X'] at hx
  unfold Valid at hx
  have := below2_cases (g 2) (g 3) j (by omega)
  simp only [moveB2]
  rw [mem_X']
  unfold Valid
  simp only [v4_0, v4_1, v4_2, v4_3]
  omega

/-- Atom lemma for `b₁` (Lemma 3.2): `(t - l_{b₁}) · #{g_{b₁} = t} ≤ 3 · #{g_{b₁} < t}`. -/
theorem atom_b1 (l u : Fin 4 → ℕ) (t : ℕ) :
    (t - l 0) * num l u (fun x => x.2.2 0 = t) ≤ 3 * num l u (fun x => x.2.2 0 < t) := by
  have key := card_le_card_of_injOn
    (s := (X l u).filter (fun x => x.2.2 0 = t) ×ˢ Ico (l 0) t)
    (t := (X l u).filter (fun x => x.2.2 0 < t) ×ˢ range 3)
    (fun p => (moveB1 p.1 p.2, p.1.1)) ?_ ?_
  · rw [card_product, card_product, Nat.card_Ico, card_range] at key
    unfold num
    rw [Nat.mul_comm (t - l 0), Nat.mul_comm 3]; exact key
  · rintro ⟨⟨κ, K, g⟩, j⟩ hp
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, coe_Ico, Set.mem_Ico,
      coe_range, Set.mem_Iio] at hp ⊢
    obtain ⟨⟨hx, hg⟩, hj1, hj2⟩ := hp
    have hv := mem_X'.1 hx
    unfold Valid at hv
    refine ⟨⟨moveB1_mem hx hj1 (by omega) (by omega), ?_⟩, by omega⟩
    simp only [moveB1, v4_0]; omega
  · rintro ⟨⟨κ, K, g⟩, j⟩ hp ⟨⟨κ', K', g'⟩, j'⟩ hp' heq
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, coe_Ico, Set.mem_Ico]
      at hp hp'
    simp only [moveB1, Prod.mk.injEq] at heq
    obtain ⟨⟨-, hK, hg⟩, hκ⟩ := heq
    have e0 := congrFun hg 0; have e1 := congrFun hg 1
    have e2 := congrFun hg 2; have e3 := congrFun hg 3
    simp only [v4_0, v4_1, v4_2, v4_3] at e0 e1 e2 e3
    simp only [Prod.mk.injEq]
    exact ⟨⟨hκ, hK, fin4_funext (by omega) e1 e2 e3⟩, e0⟩

/-- Atom lemma for `b₂` (the dual of `atom_b1`): `(u_{b₂} - T) · #{g_{b₂} = T} ≤ 3 · #{T < g_{b₂}}`. -/
theorem atom_b2 (l u : Fin 4 → ℕ) (T : ℕ) :
    (u 1 - T) * num l u (fun x => x.2.2 1 = T) ≤ 3 * num l u (fun x => T < x.2.2 1) := by
  have key := card_le_card_of_injOn
    (s := (X l u).filter (fun x => x.2.2 1 = T) ×ˢ Ioc T (u 1))
    (t := (X l u).filter (fun x => T < x.2.2 1) ×ˢ range 3)
    (fun p => (moveB2 p.1 p.2, p.1.2.1)) ?_ ?_
  · rw [card_product, card_product, Nat.card_Ioc, card_range] at key
    unfold num
    rw [Nat.mul_comm (u 1 - T), Nat.mul_comm 3]; exact key
  · rintro ⟨⟨κ, K, g⟩, j⟩ hp
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, coe_Ioc, Set.mem_Ioc,
      coe_range, Set.mem_Iio] at hp ⊢
    obtain ⟨⟨hx, hg⟩, hj1, hj2⟩ := hp
    have hv := mem_X'.1 hx
    unfold Valid at hv
    refine ⟨⟨moveB2_mem hx (by omega) hj2 (by omega), ?_⟩, by omega⟩
    simp only [moveB2, v4_1]; omega
  · rintro ⟨⟨κ, K, g⟩, j⟩ hp ⟨⟨κ', K', g'⟩, j'⟩ hp' heq
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, coe_Ioc, Set.mem_Ioc]
      at hp hp'
    simp only [moveB2, Prod.mk.injEq] at heq
    obtain ⟨⟨hκ, -, hg⟩, hK⟩ := heq
    have e0 := congrFun hg 0; have e1 := congrFun hg 1
    have e2 := congrFun hg 2; have e3 := congrFun hg 3
    simp only [v4_0, v4_1, v4_2, v4_3] at e0 e1 e2 e3
    simp only [Prod.mk.injEq]
    exact ⟨⟨hκ, hK, fin4_funext e0 (by omega) e2 e3⟩, e1⟩

/-- The position `g_{b₁} + κ` of `b₁` among the chain and the `c`'s determines `(κ, g_{b₁})`. -/
theorem pos_b1_inj {κ K κ' K' : ℕ} {g g' : Fin 4 → ℕ} (hv : Valid κ K g) (hv' : Valid κ' K' g')
    (h2 : g 2 = g' 2) (h3 : g 3 = g' 3) (h : g 0 + κ = g' 0 + κ') : κ = κ' ∧ g 0 = g' 0 := by
  rw [valid_iff] at hv hv'
  omega

/-- Slot lemma (Lemma 3.2): if `2t + 3 ≤ min(u_{b₁}, T) + l_{b₁}` then
`#{T ≤ g_{b₂}, g_{b₁} ≤ t} ≤ #{T ≤ g_{b₂}, t < g_{b₁}}`. -/
theorem slot_b1 (l u : Fin 4 → ℕ) (t T : ℕ) (h1 : 2 * t + 3 ≤ u 0 + l 0)
    (h2 : 2 * t + 3 ≤ T + l 0) :
    num l u (fun x => T ≤ x.2.2 1 ∧ x.2.2 0 ≤ t) ≤
      num l u (fun x => T ≤ x.2.2 1 ∧ t < x.2.2 0) := by
  refine card_le_card_of_injOn (fun x => moveB1 x (t + 1 + x.2.2 0 + x.1 - l 0)) ?_ ?_
  · rintro ⟨κ, K, g⟩ hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨hx, hT, ht⟩ := hx
    have hv := mem_X'.1 hx
    unfold Valid at hv
    refine ⟨moveB1_mem hx (by omega) (by omega) (by omega), ?_, ?_⟩
    · simp only [moveB1, v4_1]; omega
    · simp only [moveB1, v4_0]; omega
  · rintro ⟨κ, K, g⟩ hx ⟨κ', K', g'⟩ hy heq
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    have hv := (mem_X'.1 hx.1).2.2.2.2
    have hv' := (mem_X'.1 hy.1).2.2.2.2
    have hb := (mem_X'.1 hx.1).1
    have hb' := (mem_X'.1 hy.1).1
    simp only [moveB1, Prod.mk.injEq] at heq
    obtain ⟨-, hK, hg⟩ := heq
    have e0 := congrFun hg 0; have e1 := congrFun hg 1
    have e2 := congrFun hg 2; have e3 := congrFun hg 3
    simp only [v4_0, v4_1, v4_2, v4_3] at e0 e1 e2 e3
    obtain ⟨hκ, h0⟩ := pos_b1_inj hv hv' e2 e3 (by omega)
    simp only [Prod.mk.injEq]
    exact ⟨hκ, hK, fin4_funext h0 e1 e2 e3⟩

/-! ### The cutoff -/

/-- The cutoff for `b₁` (Lemma 3.4): `u_{b₁} ≤ l_{b₁} + 8`. -/
theorem cutoff0 {l u : Fin 4 → ℕ} (hP : ProfileOK l u) (he : 0 < ext l u)
    (h0 : NoChainBal l u 0) (h1 : NoChainBal l u 1) : u 0 ≤ l 0 + 8 := by
  obtain ⟨t, -, -, ht3, ht4⟩ := threshold he h0
  obtain ⟨T, -, -, hT3, hT4⟩ := threshold he h1
  have hA := atom_b1 l u t
  have hAd := atom_b2 l u T
  have s0 := num_gap_split l u 0 t
  have s1 := num_gap_split l u 1 T
  have c0 := num_add_num_compl l u (p := fun x => x.2.2 0 ≤ t) (q := fun x => t < x.2.2 0)
    fun x => by omega
  have c1 := num_add_num_compl l u (p := fun x => x.2.2 1 ≤ T) (q := fun x => T < x.2.2 1)
    fun x => by omega
  have c1' := num_add_num_compl l u (p := fun x => x.2.2 1 < T) (q := fun x => T ≤ x.2.2 1)
    fun x => by omega
  -- the atom of `b₁` at `t` is heavy, so `t ≤ l_{b₁} + 2`
  have ht : t ≤ l 0 + 2 := by
    by_contra h
    have := Nat.mul_le_mul_right (num l u (fun x => x.2.2 0 = t)) (show 3 ≤ t - l 0 by omega)
    omega
  -- the atom of `b₂` at `T` is heavy, so `u_{b₂} ≤ T + 2`
  have hT : u 1 ≤ T + 2 := by
    by_contra h
    have := Nat.mul_le_mul_right (num l u (fun x => x.2.2 1 = T)) (show 3 ≤ u 1 - T by omega)
    omega
  by_contra h
  have hP2 := hP.2.2.1
  have hs := slot_b1 l u t T (by omega) (by omega)
  have hsplit := num_split l u (fun x => T ≤ x.2.2 1) (fun x => x.2.2 0 ≤ t)
  rw [num_congr l u (p := fun x => T ≤ x.2.2 1 ∧ ¬ x.2.2 0 ≤ t)
    (q := fun x => T ≤ x.2.2 1 ∧ t < x.2.2 0) fun x _ => by omega] at hsplit
  have hmono := num_mono l u (p := fun x => T ≤ x.2.2 1 ∧ t < x.2.2 0)
    (q := fun x => t < x.2.2 0) fun x _ h => h.2
  omega

/-! ### Transfer along the symmetries -/

theorem swapV_apply (v : Fin 4 → ℕ) (q : Fin 4) : swapV v q = v (![2, 3, 0, 1] q) := by
  fin_cases q <;> rfl

theorem dualV_apply (n : ℕ) (v : Fin 4 → ℕ) (q : Fin 4) :
    dualV n v q = n - v (![1, 0, 3, 2] q) := by
  fin_cases q <;> rfl

theorem profileOK_swap {l u : Fin 4 → ℕ} (hP : ProfileOK l u) :
    ProfileOK (swapV l) (swapV u) := by
  obtain ⟨hlu, h1, h2, h3, h4, h5, h6⟩ := hP
  refine ⟨fun i => ?_, h3, h4, h1, h2, h6, h5⟩
  rw [swapV_apply, swapV_apply]; exact hlu _

theorem profileOK_dual {n : ℕ} {l u : Fin 4 → ℕ} (hP : ProfileOK l u) (hu : ∀ i, u i ≤ n) :
    ProfileOK (dualV n u) (dualV n l) := by
  obtain ⟨hlu, h1, h2, h3, h4, h5, h6⟩ := hP
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  have := hlu 0; have := hlu 1; have := hlu 2; have := hlu 3
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dualV_apply, dualV_apply]; have := hlu (![1, 0, 3, 2] i); omega
  all_goals simp only [dualV, v4_0, v4_1, v4_2, v4_3]; omega

theorem noChainBal_swap {l u : Fin 4 → ℕ} {q : Fin 4} (h : NoChainBal l u (![2, 3, 0, 1] q)) :
    NoChainBal (swapV l) (swapV u) q := by
  intro j h1 h2 hb
  rw [swapV_apply] at h1 h2
  rw [ext_swap, num_swap] at hb
  refine h j h1 h2 ?_
  convert hb using 1
  exact num_congr l u fun x _ => by simp only [swapE, swapV_apply]

theorem noChainBal_dual {n : ℕ} {l u : Fin 4 → ℕ} (hl : ∀ i, l i ≤ n) (hu : ∀ i, u i ≤ n)
    {q : Fin 4} (h : NoChainBal l u (![1, 0, 3, 2] q)) :
    NoChainBal (dualV n u) (dualV n l) q := by
  intro j h1 h2 hb
  rw [dualV_apply] at h1 h2
  rw [ext_dual hl hu, num_dual hl hu] at hb
  have hn := hu (![1, 0, 3, 2] q)
  have hn' := hl (![1, 0, 3, 2] q)
  rw [num_congr l u (q := fun x => ¬ x.2.2 (![1, 0, 3, 2] q) ≤ n - j - 1) fun x hx => by
    have := ((mem_X.1 hx).1 (![1, 0, 3, 2] q)).2
    simp only [dualE, dualV_apply]
    omega, bal_num_not] at hb
  exact h (n - j - 1) (by omega) (by omega) hb

/-- The cutoff for `b₁` and `b₂`; `b₂` is `b₁` of the dual profile. -/
theorem cutoff01 {l u : Fin 4 → ℕ} (hP : ProfileOK l u) (he : 0 < ext l u)
    (h0 : NoChainBal l u 0) (h1 : NoChainBal l u 1) : u 0 ≤ l 0 + 8 ∧ u 1 ≤ l 1 + 8 := by
  refine ⟨cutoff0 hP he h0 h1, ?_⟩
  have hlu := hP.1; have h2 := hP.2.2.1; have h4 := hP.2.2.2.2.1
  have hu : ∀ i, u i ≤ u 1 + u 3 := by
    intro i; fin_cases i <;> simp <;> omega
  have hl : ∀ i, l i ≤ u 1 + u 3 := fun i => (hlu i).trans (hu i)
  have := cutoff0 (profileOK_dual hP hu) (by rwa [ext_dual hl hu])
    (noChainBal_dual hl hu h1) (noChainBal_dual hl hu h0)
  simp only [dualV, v4_0] at this
  have := hlu 1; have := hu 1
  omega

/-- The cutoff (Lemma 3.4, with `8` for `17`): without a balanced pair, `u q ≤ l q + 8`. -/
theorem cutoff {l u : Fin 4 → ℕ} (hP : ProfileOK l u) (hb : ¬ HasBal l u) (q : Fin 4) :
    u q ≤ l q + 8 := by
  have he := pos_of_not_hasBal hb
  have hn := noChainBal_of_not_hasBal hb
  obtain ⟨c0, c1⟩ := cutoff01 hP he (hn 0) (hn 1)
  obtain ⟨c2, c3⟩ := cutoff01 (profileOK_swap hP) (by rwa [ext_swap])
    (noChainBal_swap (hn 2)) (noChainBal_swap (hn 3))
  simp only [swapV, v4_0, v4_1] at c2 c3
  fin_cases q <;> assumption

end TwoPairs
