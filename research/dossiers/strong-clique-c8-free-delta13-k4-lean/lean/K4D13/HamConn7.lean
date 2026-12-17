module

public import KGen.HamAvg
public import KGen.CCKP43M.Defs_B
public import KGen.Defs

/-!
  #1 `K4D13.HamConn7`: Directed-`HamAvg` on `Fin 6` (**Theorem 4.2**: every 7-vertex
  simple graph with `|E(K)| ≥ 19` is Hamilton-connected) and **Corollary 4.3**
  (`dense7_ext_deg_le_one`: every exterior vertex has `≤ 1` neighbor in a dense 7-vertex core).
-/

namespace K4D13

open SimpleGraph KGen

@[expose] public section

private lemma sum_univ_eq_u_v_R {W : Type*} [Fintype W] [DecidableEq W]
    {u v : W} (huv : u ≠ v) (g : W → ℕ) :
    ∑ y : W, g y = g u + g v + ∑ y ∈ (Finset.univ.erase u).erase v, g y := by
  let R := (Finset.univ.erase u).erase v
  have hvR : v ∉ R := Finset.notMem_erase v _
  have huR : u ∉ insert v R := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨huv, fun h => Finset.notMem_erase u _ (Finset.mem_erase.mp h).2⟩
  have hpart : insert u (insert v R) = Finset.univ := by
    ext y
    simp only [R, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    by_cases hyu : y = u
    · left; exact hyu
    · right; by_cases hyv : y = v
      · left; exact hyv
      · right; exact ⟨hyv, hyu⟩
  conv_lhs => rw [← hpart]
  rw [Finset.sum_insert huR, Finset.sum_insert hvR, add_assoc]

private lemma sum_fin6_eq_zero_add_succ (g : Fin 6 → ℕ) :
    ∑ a : Fin 6, g a = g 0 + ∑ i : Fin 5, g i.succ := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin 6))]
  refine congrArg (g 0 + ·) (Eq.symm ?_)
  refine Finset.sum_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h; exact Fin.succ_inj.mp h
  · intro x hx
    have hx0 : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
    refine ⟨⟨x.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro _ _; rfl

private lemma sum_adj_eq_degree {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (x : W) :
    ∑ y : W, (if K.Adj x y then 1 else 0) = K.degree x := by
  have hfil : Finset.univ.filter (K.Adj x) = K.neighborFinset x := by
    ext y; simp [K.mem_neighborFinset]
  rw [← K.card_neighborFinset_eq_degree, ← hfil, Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma hamWt_six_all_one {w : Fin 6 → Fin 6 → ℕ}
    (hw1 : ∀ a b, w a b ≤ 1) {π : Equiv.Perm (Fin 6)}
    (hge : 6 ≤ hamWt (by decide) w π) :
    ∀ i : Fin 6, w (π i) (π (succMod 6 (by decide) i)) = 1 := by
  intro i
  by_contra hne
  have hi0 : w (π i) (π (succMod 6 (by decide) i)) = 0 := by
    have hle := hw1 (π i) (π (succMod 6 (by decide) i)); omega
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin 6 => w (π j) (π (succMod 6 (by decide) j))) (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, w (π j) (π (succMod 6 (by decide) j)) ≤ 5 := by
    calc ∑ j ∈ Finset.univ.erase i, w (π j) (π (succMod 6 (by decide) j))
        ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => hw1 _ _
      _ = (Finset.univ.erase i).card := by simp
      _ = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hle : hamWt (by decide) w π ≤ 5 := by unfold hamWt; omega
  omega

private lemma mod6_shift_ne_zero {k₀ t : ℕ} (ht1 : 1 ≤ t) (ht5 : t ≤ 5) :
    (k₀ + t) % 6 ≠ k₀ % 6 := by
  have h1 : (k₀ + t) % 6 = (k₀ % 6 + t) % 6 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : t < 6)]
  rw [h1]
  have hk : k₀ % 6 < 6 := Nat.mod_lt _ (by omega)
  omega

private lemma mod6_shift_inj {k₀ a b : ℕ} (ha : a < 6) (hb : b < 6)
    (heq : (k₀ + a) % 6 = (k₀ + b) % 6) : a = b := by
  have h1 : (k₀ + a) % 6 = (k₀ % 6 + a) % 6 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (k₀ + b) % 6 = (k₀ % 6 + b) % 6 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  rw [h1, h2] at heq
  have hk : k₀ % 6 < 6 := Nat.mod_lt _ (by omega)
  omega

private lemma succMod6_shift (k₀ t : ℕ) :
    succMod 6 (by decide) ⟨(k₀ + t) % 6, Nat.mod_lt _ (by decide)⟩ =
      ⟨(k₀ + (t + 1)) % 6, Nat.mod_lt _ (by decide)⟩ := by
  ext; dsimp [succMod]
  rw [Nat.add_mod ((k₀ + t) % 6) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- **Theorem 4.2 (`HamConn7`):** Every 7-vertex simple graph `K` with `|E(K)| ≥ 19` is
Hamilton-connected: for any `u ≠ v`, there is a 7-vertex simple path from `u` to `v`. -/
theorem hamConn_seven_of_edges_ge_19 {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hn : Fintype.card W = 7) (he : 19 ≤ K.edgeFinset.card)
    {u v : W} (huv : u ≠ v) :
    ∃ (P : List W), P.length = 7 ∧ P.Nodup ∧ P.IsChain K.Adj ∧
      P.head? = some u ∧ P.getLast? = some v := by
  let R := (Finset.univ.erase u).erase v
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hR_card : R.card = 5 := by
    dsimp [R]; rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hn]
  refine Trunc.induction_on (Fintype.truncEquivFin R) fun eR0 => ?_
  let eR : R ≃ Fin 5 := eR0.trans (Fin.castOrderIso (by rw [Fintype.card_coe R, hR_card])).toEquiv
  let r : Fin 5 → W := fun j => (eR.symm j).1
  have hr_mem : ∀ j : Fin 5, r j ∈ R := fun j => (eR.symm j).2
  have hr_inj : Function.Injective r := fun a b h => eR.symm.injective (Subtype.ext h)
  have huR : u ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hvR : v ∉ R := Finset.notMem_erase v _
  have hR_img : Finset.univ.image r = R := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hr_mem j
    · rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin, hR_card]
  let w : Fin 6 → Fin 6 → ℕ := fun a b =>
    if a = b then 0
    else if a.1 = 0 then
      if b.1 = 0 then 0
      else if K.Adj u (r ⟨b.1 - 1, by omega⟩) then 1 else 0
    else if b.1 = 0 then
      if K.Adj (r ⟨a.1 - 1, by omega⟩) v then 1 else 0
    else if K.Adj (r ⟨a.1 - 1, by omega⟩) (r ⟨b.1 - 1, by omega⟩) then 1 else 0
  have hw1 : ∀ a b, w a b ≤ 1 := fun a b => by
    dsimp [w]; split_ifs <;> omega
  have hw_diag : ∀ a, w a a = 0 := fun a => by dsimp [w]; rw [if_pos rfl]
  have hsum_w : ∑ a : Fin 6, ∑ b ∈ Finset.univ.erase a, w a b = ∑ x ∈ R, K.degree x := by
    have herase_eq : ∀ a : Fin 6, ∑ b ∈ Finset.univ.erase a, w a b = ∑ b : Fin 6, w a b := fun a => by
      have h0 := Finset.add_sum_erase Finset.univ (w a) (Finset.mem_univ a)
      rw [hw_diag a, zero_add] at h0; exact h0
    rw [Finset.sum_congr rfl fun a _ => herase_eq a, sum_fin6_eq_zero_add_succ]
    have ha0 : (∑ b : Fin 6, w 0 b) = ∑ j : Fin 5, (if K.Adj (r j) u then 1 else 0) := by
      rw [sum_fin6_eq_zero_add_succ]
      have hz : w 0 0 = 0 := hw_diag 0
      have hs : ∀ j : Fin 5, w 0 j.succ = if K.Adj (r j) u then 1 else 0 := fun j => by
        have hne : (0 : Fin 6) ≠ j.succ := (Fin.succ_ne_zero j).symm
        dsimp [w]; rw [if_neg hne]; simp [K.adj_comm u (r j)]
      rw [hz, zero_add, Finset.sum_congr rfl fun j _ => hs j]
    have hai : ∀ i : Fin 5, (∑ b : Fin 6, w i.succ b) =
        (if K.Adj (r i) v then 1 else 0) + ∑ j : Fin 5, (if K.Adj (r i) (r j) then 1 else 0) := fun i => by
      rw [sum_fin6_eq_zero_add_succ]
      have h0 : w i.succ 0 = if K.Adj (r i) v then 1 else 0 := by
        simp [w, Fin.succ_ne_zero i]
      have hs : ∀ j : Fin 5, w i.succ j.succ = if K.Adj (r i) (r j) then 1 else 0 := fun j => by
        by_cases hij : i = j
        · subst hij; rw [hw_diag, if_neg (K.loopless.irrefl _)]
        · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
          dsimp [w]; rw [if_neg hne]
      rw [h0, Finset.sum_congr rfl fun j _ => hs j]
    rw [ha0, Finset.sum_congr rfl fun i _ => hai i, Finset.sum_add_distrib, ← add_assoc,
      ← Finset.sum_add_distrib]
    have hpt : ∑ i : Fin 5, ((if K.Adj (r i) u then 1 else 0) + (if K.Adj (r i) v then 1 else 0)) +
        ∑ i : Fin 5, ∑ j : Fin 5, (if K.Adj (r i) (r j) then 1 else 0) =
        ∑ i : Fin 5, K.degree (r i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdeg := sum_adj_eq_degree K (r i)
      rw [sum_univ_eq_u_v_R huv] at hdeg
      change (if K.Adj (r i) u then 1 else 0) + (if K.Adj (r i) v then 1 else 0) +
        ∑ y ∈ R, (if K.Adj (r i) y then 1 else 0) = K.degree (r i) at hdeg
      rw [← hR_img, Finset.sum_image (fun a _ b _ h => hr_inj h)] at hdeg
      omega
    rw [hpt, ← hR_img, Finset.sum_image (fun a _ b _ h => hr_inj h)]
  have hdeg_le : ∀ x : W, K.degree x ≤ 6 := fun x => by
    rw [← K.card_neighborFinset_eq_degree]
    have hsub : K.neighborFinset x ⊆ Finset.univ.erase x := fun y hy =>
      Finset.mem_erase.mpr ⟨((K.mem_neighborFinset x y).mp hy).ne.symm, Finset.mem_univ y⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hn] at hle
  have hsum_R_ge : 26 ≤ ∑ x ∈ R, K.degree x := by
    have hhand := K.sum_degrees_eq_twice_card_edges
    rw [sum_univ_eq_u_v_R huv] at hhand
    have hdu := hdeg_le u
    have hdv := hdeg_le v
    dsimp only [R]
    omega
  have havg := weighted_cycle_ham_avg (by decide : 2 ≤ 6) (by decide : 0 < 6) w
  have hfac : 5 * (Nat.factorial 6 * 5) < 5 * ∑ π : Equiv.Perm (Fin 6), hamWt (by decide) w π := by
    calc 5 * (Nat.factorial 6 * 5)
        = Nat.factorial 6 * 25 := by omega
      _ < Nat.factorial 6 * ∑ a : Fin 6, ∑ b ∈ Finset.univ.erase a, w a b :=
          Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos 6)
      _ = 5 * ∑ π : Equiv.Perm (Fin 6), hamWt (by decide) w π := havg.symm
  have htot : Fintype.card (Equiv.Perm (Fin 6)) * 5 <
      ∑ π : Equiv.Perm (Fin 6), hamWt (by decide) w π := by
    rw [Fintype.card_perm, Fintype.card_fin]; omega
  have hpi : ∃ π₀ : Equiv.Perm (Fin 6), 6 ≤ hamWt (by decide) w π₀ := by
    by_contra hnone
    have hle : ∀ π : Equiv.Perm (Fin 6), hamWt (by decide) w π ≤ 5 := fun π => by
      have : ¬ 6 ≤ hamWt (by decide) w π := fun h => hnone ⟨π, h⟩
      omega
    have hbd : ∑ π : Equiv.Perm (Fin 6), hamWt (by decide) w π ≤
        Fintype.card (Equiv.Perm (Fin 6)) * 5 := by
      calc ∑ π : Equiv.Perm (Fin 6), hamWt (by decide) w π
          ≤ ∑ _ : Equiv.Perm (Fin 6), 5 := Finset.sum_le_sum fun π _ => hle π
        _ = Fintype.card (Equiv.Perm (Fin 6)) * 5 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨π₀, hπ₀⟩ := hpi
  have hall := hamWt_six_all_one hw1 hπ₀
  let k₀ : Fin 6 := π₀.symm 0
  let p : ℕ → Fin 6 := fun t => π₀ ⟨(k₀.1 + t) % 6, Nat.mod_lt _ (by decide)⟩
  have hp0 : p 0 = 0 := by
    have harg : (⟨k₀.1 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = k₀ :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt k₀.isLt)
    dsimp [p]; rw [harg]; exact π₀.apply_symm_apply 0
  have hpw : ∀ t : ℕ, w (p t) (p (t + 1)) = 1 := fun t => by
    have h1 := hall ⟨(k₀.1 + t) % 6, Nat.mod_lt _ (by decide)⟩
    rwa [succMod6_shift k₀.1 t] at h1
  have hp_ne0 : ∀ t : ℕ, 1 ≤ t → t ≤ 5 → p t ≠ 0 := fun t ht1 ht5 h => by
    have heq := π₀.injective (h.trans (π₀.apply_symm_apply 0).symm)
    have hv := congrArg Fin.val heq
    dsimp [k₀] at hv
    exact mod6_shift_ne_zero (k₀ := k₀.1) ht1 ht5 (hv.trans (Nat.mod_eq_of_lt k₀.isLt).symm)
  have hp_inj : ∀ a b : ℕ, a < 6 → b < 6 → p a = p b → a = b := fun a b ha hb h => by
    have heq := π₀.injective h
    have hv := congrArg Fin.val heq
    exact mod6_shift_inj ha hb hv
  let v_of : Fin 6 → W := fun x => if x.1 = 0 then u else r ⟨x.1 - 1, by omega⟩
  have hv_r : ∀ t : ℕ, 1 ≤ t → t ≤ 5 → v_of (p t) = r ⟨(p t).1 - 1, by omega⟩ := fun t ht1 ht5 => by
    have hne : (p t).1 ≠ 0 := fun h => hp_ne0 t ht1 ht5 (Fin.ext h)
    dsimp [v_of]; rw [if_neg hne]
  have hv_memR : ∀ t : ℕ, 1 ≤ t → t ≤ 5 → v_of (p t) ∈ R := fun t ht1 ht5 => by
    rw [hv_r t ht1 ht5]; exact hr_mem _
  have hv_inj : ∀ a b : ℕ, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → v_of (p a) = v_of (p b) → a = b :=
    fun a b ha1 ha5 hb1 hb5 h => by
      rw [hv_r a ha1 ha5, hv_r b hb1 hb5] at h
      have h1 := congrArg Fin.val (hr_inj h)
      dsimp at h1
      have hpa : (p a).1 ≠ 0 := fun h0 => hp_ne0 a ha1 ha5 (Fin.ext h0)
      have hpb : (p b).1 ≠ 0 := fun h0 => hp_ne0 b hb1 hb5 (Fin.ext h0)
      exact hp_inj a b (by omega) (by omega) (Fin.ext (by omega))
  have hadj_01 : K.Adj u (v_of (p 1)) := by
    have h1 := hpw 0
    have hne : p 1 ≠ 0 := hp_ne0 1 (by decide) (by decide)
    rw [hv_r 1 (by decide) (by decide)]
    by_contra hn
    simp [w, hp0, hne.symm, hn] at h1
  have hadj_mid : ∀ t : ℕ, 1 ≤ t → t ≤ 4 → K.Adj (v_of (p t)) (v_of (p (t + 1))) :=
    fun t ht1 ht4 => by
      have ht := hpw t
      have hne1 : p t ≠ 0 := hp_ne0 t ht1 (by omega)
      have hne2 : p (t + 1) ≠ 0 := hp_ne0 (t + 1) (by omega) (by omega)
      have hne_ab : p t ≠ p (t + 1) := fun h => by
        have := hp_inj t (t + 1) (by omega) (by omega) h; omega
      rw [hv_r t ht1 (by omega), hv_r (t + 1) (by omega) (by omega)]
      by_contra hn
      simp [w, hne_ab, hne1, hne2, hn] at ht
  have hadj_56 : K.Adj (v_of (p 5)) v := by
    have h5 := hpw 5
    have hp6 : p 6 = 0 := by
      have harg : (⟨(k₀.1 + 6) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = k₀ :=
        Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt])
      dsimp [p]; rw [harg]; exact π₀.apply_symm_apply 0
    rw [hp6] at h5
    have hne5 : p 5 ≠ 0 := hp_ne0 5 (by decide) (by decide)
    rw [hv_r 5 (by decide) (by decide)]
    by_contra hn
    simp [w, hne5, hn] at h5
  let P : List W := [u, v_of (p 1), v_of (p 2), v_of (p 3), v_of (p 4), v_of (p 5), v]
  refine ⟨P, rfl, ?_, ?_, rfl, rfl⟩
  · have h1 : ∀ {a b : ℕ}, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → a ≠ b → v_of (p a) ≠ v_of (p b) :=
      fun ha1 ha5 hb1 hb5 hne heq => hne (hv_inj _ _ ha1 ha5 hb1 hb5 heq)
    simp only [P, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, and_true]
    refine ⟨⟨fun h => huR (h.symm ▸ hv_memR 1 (by decide) (by decide)),
        fun h => huR (h.symm ▸ hv_memR 2 (by decide) (by decide)),
        fun h => huR (h.symm ▸ hv_memR 3 (by decide) (by decide)),
        fun h => huR (h.symm ▸ hv_memR 4 (by decide) (by decide)),
        fun h => huR (h.symm ▸ hv_memR 5 (by decide) (by decide)),
        huv⟩,
      ⟨h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        fun h => hvR (h ▸ hv_memR 1 (by decide) (by decide))⟩,
      ⟨h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        fun h => hvR (h ▸ hv_memR 2 (by decide) (by decide))⟩,
      ⟨h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        fun h => hvR (h ▸ hv_memR 3 (by decide) (by decide))⟩,
      ⟨h1 (by decide) (by decide) (by decide) (by decide) (by decide),
        fun h => hvR (h ▸ hv_memR 4 (by decide) (by decide))⟩,
      fun h => hvR (h ▸ hv_memR 5 (by decide) (by decide))⟩
  · refine List.IsChain.cons_cons hadj_01
      (List.IsChain.cons_cons (hadj_mid 1 (by decide) (by decide))
      (List.IsChain.cons_cons (hadj_mid 2 (by decide) (by decide))
      (List.IsChain.cons_cons (hadj_mid 3 (by decide) (by decide))
      (List.IsChain.cons_cons (hadj_mid 4 (by decide) (by decide))
      (List.IsChain.cons_cons hadj_56 (List.isChain_singleton v))))))

/-- **Corollary 4.3 (`dense7_ext_deg_le_one`):** In a `C_8`-free graph `G`, if a 7-vertex
subset `U'` induces at least `19` edges, every exterior vertex `w ∉ U'` has `≤ 1` neighbor in `U'`. -/
theorem dense7_ext_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC8 : KGen.IsC2kFree G 4)
    {U' : Finset V} (hU' : U'.card = 7)
    (hE19 : 19 ≤ (G.induce (U' : Set V)).edgeFinset.card)
    {w : V} (hw : w ∉ U') :
    (U'.filter fun u => G.Adj u w).card ≤ 1 := by
  by_contra hgt
  have htwo : 1 < (U'.filter fun u => G.Adj u w).card := by omega
  obtain ⟨x, hxF, y, hyF, hxy⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨hxU, hadjx⟩ := Finset.mem_filter.mp hxF
  obtain ⟨hyU, hadjy⟩ := Finset.mem_filter.mp hyF
  have huv : (⟨x, hxU⟩ : U') ≠ ⟨y, hyU⟩ := fun h => hxy (congrArg Subtype.val h)
  have hcardU' : Fintype.card (U' : Set V) = 7 :=
    ((Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)).trans (Fintype.card_coe U')).trans hU'
  obtain ⟨P, hPlen, hPnd, hPch, hPhd, hPlast⟩ :=
    hamConn_seven_of_edges_ge_19 (G.induce (U' : Set V)) hcardU' hE19 huv
  let P' := P.map Subtype.val
  have hP'_len : P'.length = 7 := by simp [P', hPlen]
  have hP'_nd : P'.Nodup := hPnd.map Subtype.val_injective
  have hP'_ch : P'.IsChain G.Adj := by
    rw [List.isChain_map]; exact hPch.imp fun _ _ h => h
  have hP'_hd : P'.head? = some x := by dsimp [P']; rw [List.head?_map, hPhd]; rfl
  have hP'_last : P'.getLast? = some y := by dsimp [P']; rw [List.getLast?_map, hPlast]; rfl
  obtain ⟨u₀, p, hp, hplen⟩ := KGen.CCKP43M.glue_path_cycle P' [w]
    (by simp [hP'_len]) hP'_hd hP'_last hP'_nd hP'_ch
    (List.cons_ne_nil w []) (List.nodup_singleton w) (List.isChain_singleton w)
    (fun q hq => by
      simp only [List.mem_singleton] at hq
      subst hq
      intro hmem
      obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
      exact hw (hz ▸ z.2))
    hadjy hadjx.symm
  exact hC8 ⟨u₀, p, hp, by simp only [List.length_singleton, hP'_len] at hplen; exact hplen⟩

end
end K4D13
