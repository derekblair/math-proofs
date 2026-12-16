import MathProofs.StrongCliqueBound.KGLow.Step5Bipartite_Sharp
import MathProofs.StrongCliqueBound.KGLow.No3T_Accounting
import MathProofs.StrongCliqueBound.KGLow.Staircase_Expand

/-!
  #8 `KGLow.Staircase_Realize`: Staircase validity (`IsStaircaseValid`), degree-≤ 2
  staircase bound `κ(e_t) ≤ m - 1 - ⌊t/2⌋`, common-neighbor capacity `≥ t + 1` via
  `Step5Bipartite_Sharp`, and **Lemma 6.1** (`c2k_of_staircase_simpleCycle_2k`, `PROOF_R1.md` §6.1).
-/

namespace KGLow

open SimpleGraph KGen

section

/-- Staircase validity of an ordered subset `u : Fin m → V` with respect to `k, Δ, f`. -/
def IsStaircaseValid {V : Type*} (k Δ : ℕ) (f : V → ℕ) {m : ℕ} (u : Fin m → V) : Prop :=
  ∀ a : Fin m, f (u a) ≤ max (Δ - 2 * k + 2) (Δ - k - 2 * (m - 1 - a.1))

private lemma succMod_inj {L : ℕ} (hL : 0 < L) {i₁ i₂ : Fin L}
    (h : succMod L hL i₁ = succMod L hL i₂) : i₁ = i₂ := by
  have hv := congrArg Fin.val h
  dsimp [succMod] at hv
  by_cases h1 : i₁.1 + 1 < L <;> by_cases h2 : i₂.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
  · have hi2 : i₂.1 + 1 = L := by omega
    rw [Nat.mod_eq_of_lt h1, hi2, Nat.mod_self] at hv; exact Fin.ext (by omega)
  · have hi1 : i₁.1 + 1 = L := by omega
    rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
  · have hi1 : i₁.1 + 1 = L := by omega
    have hi2 : i₂.1 + 1 = L := by omega
    exact Fin.ext (by omega)

private lemma disjoint_extNbrs_U {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Sym2 V)) (U : Finset V) (x : V) :
    Disjoint (KGen.extNbrs C U x) U := by
  rw [Finset.disjoint_left]
  intro w hw
  exact (Finset.mem_filter.mp hw).2.1

/-- **Lemma 6.1 (`Staircase_Realize`):** No staircase-valid `{1, 2}`-weighted simple cycle of
weight `2 * k` can exist in a `C_{2k}`-free graph (`Δ ≥ 4k - 2`, strong clique `C`). -/
theorem c2k_of_staircase_simpleCycle_2k {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 4 * k - 2 ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : CCKP43.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {m L : ℕ} (hm : 3 ≤ m) (u : Fin m → V)
    (hu_mem : ∀ a : Fin m, u a ∈ U) (hu_inj : Function.Injective u)
    (hstair : IsStaircaseValid k Δ (scoreF G C U Δ) u)
    (c : SimpleCycle m L) (hc_wt : cycWt (edgeWeight G u) c = 2 * k) :
    False := by
  have hL : 3 ≤ L := c.hL
  have hL0 : 0 < L := by omega
  let g := c.f
  let I_bad : Finset (Fin L) := Finset.univ.filter
    (fun i : Fin L => ¬ G.Adj (u (g i)) (u (g (succMod L hL0 i))))
  have hbad_le : I_bad.card ≤ k := by
    have hle : 2 * I_bad.card ≤ 2 * k := by
      calc 2 * I_bad.card = ∑ _i ∈ I_bad, 2 := by simp [Nat.mul_comm]
        _ = ∑ i ∈ I_bad, edgeWeight G u (g i) (g (succMod L hL0 i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hni := (Finset.mem_filter.mp hi).2
          dsimp [edgeWeight]; simp [hni]
        _ ≤ ∑ i : Fin L, edgeWeight G u (g i) (g (succMod L hL0 i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I_bad) (fun _ _ _ => Nat.zero_le _)
        _ = cycWt (edgeWeight G u) c := rfl
        _ = 2 * k := hc_wt
    omega
  let κ : Fin L → ℕ := fun i => max (g i).1 (g (succMod L hL0 i)).1
  let eList : List (Fin L) := sortRel (fun i j : Fin L => κ j ≤ κ i) I_bad.toList
  have he_perm : List.Perm eList I_bad.toList := sortRel_perm _ _
  have he_nd : eList.Nodup := he_perm.nodup_iff.mpr I_bad.nodup_toList
  have he_len : eList.length ≤ k := by rw [he_perm.length_eq, Finset.length_toList]; exact hbad_le
  have he_mem : ∀ i : Fin L,
      i ∈ eList ↔ ¬ G.Adj (u (c.f i)) (u (c.f (succMod L (Nat.lt_of_lt_of_le (by decide) c.hL) i))) :=
    fun i => by
      rw [he_perm.mem_iff, Finset.mem_toList]
      simp [I_bad, g]
  have he_pair : eList.Pairwise (fun i j => κ j ≤ κ i) :=
    sortRel_pairwise (fun i j => Nat.le_total (κ j) (κ i))
      (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁) _
  have hclaim1 : ∀ (t : ℕ) (ht : t < eList.length), κ (eList[t]'ht) + t / 2 ≤ m - 1 := by
    intro t ht
    by_contra hlt
    let q := t / 2
    have hge : m - q ≤ κ (eList[t]'ht) := by omega
    have hκ_lt : κ (eList[t]'ht) < m := max_lt (g _).isLt (g _).isLt
    have hq1 : 1 ≤ q := by omega
    let T_q : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => m - q ≤ x.1)
    have hTq_card : T_q.card ≤ q := by
      have hinj_val : Set.InjOn Fin.val (T_q : Set (Fin m)) := fun _ _ _ _ h => Fin.ext h
      have him : Set.MapsTo Fin.val (T_q : Set (Fin m)) (Finset.Ico (m - q) m : Set ℕ) :=
        fun x hx => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2, x.isLt⟩
      have hsub := Finset.card_le_card_of_injOn Fin.val him hinj_val
      rw [Nat.card_Ico] at hsub
      omega
    let S_t : Finset (Fin L) := (eList.take (t + 1)).toFinset
    have hSt_nd : (eList.take (t + 1)).Nodup := he_nd.take
    have hSt_card : S_t.card = t + 1 := by
      rw [List.toFinset_card_of_nodup hSt_nd, List.length_take_of_le (by omega)]
    have hcover : ∀ i ∈ S_t, g i ∈ T_q ∨ g (succMod L hL0 i) ∈ T_q := by
      intro i hi
      obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hi)
      rw [List.length_take_of_le (by omega)] at hs
      have hst_κ : κ (eList[t]'ht) ≤ κ (eList[s]'(by omega)) := by
        by_cases hst : s = t
        · subst hst; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp he_pair) s t (by omega) ht (by omega)
      have hκ_s : m - q ≤ κ (eList[s]'(by omega)) := le_trans hge hst_κ
      simp only [List.getElem_take]
      dsimp [κ] at hκ_s ⊢
      rcases Nat.le_total (g (eList[s]'(by omega))).1
          (g (succMod L hL0 (eList[s]'(by omega)))).1 with hle | hle
      · right; rw [max_eq_right hle] at hκ_s; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ_s⟩
      · left; rw [max_eq_left hle] at hκ_s; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ_s⟩
    have hstep1 : t + 1 ≤ ∑ i ∈ S_t, ∑ x ∈ T_q,
        ((if g i = x then 1 else 0) + (if g (succMod L hL0 i) = x then 1 else 0)) := by
      rw [← hSt_card, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun i hi => ?_
      let fsum : Fin m → ℕ := fun x =>
        (if g i = x then 1 else 0) + (if g (succMod L hL0 i) = x then 1 else 0)
      rcases hcover i hi with hx | hx
      · have h1 : 1 ≤ fsum (g i) := by dsimp [fsum]; simp
        exact le_trans h1 (Finset.single_le_sum (f := fsum) (fun _ _ => Nat.zero_le _) hx)
      · have h1 : 1 ≤ fsum (g (succMod L hL0 i)) := by dsimp [fsum]; simp
        exact le_trans h1 (Finset.single_le_sum (f := fsum) (fun _ _ => Nat.zero_le _) hx)
    have hstep2 : ∑ i ∈ S_t, ∑ x ∈ T_q,
          ((if g i = x then 1 else 0) + (if g (succMod L hL0 i) = x then 1 else 0)) ≤
        2 * T_q.card := by
      rw [Finset.sum_comm]
      calc ∑ x ∈ T_q, ∑ i ∈ S_t,
            ((if g i = x then 1 else 0) + (if g (succMod L hL0 i) = x then 1 else 0))
          ≤ ∑ _x ∈ T_q, 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [Finset.sum_add_distrib]
            have hA : ∑ i ∈ S_t, (if g i = x then 1 else 0) ≤ 1 := by
              rw [← Finset.card_filter]
              refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ =>
                c.hinj ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm)
            have hB : ∑ i ∈ S_t, (if g (succMod L hL0 i) = x then 1 else 0) ≤ 1 := by
              rw [← Finset.card_filter]
              refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ =>
                succMod_inj hL0 (c.hinj ((Finset.mem_filter.mp hi₁).2.trans
                  (Finset.mem_filter.mp hi₂).2.symm))
            omega
        _ = 2 * T_q.card := by simp [Nat.mul_comm]
    omega
  have hcap : ∀ (t : ℕ) (ht : t < eList.length),
      t + 1 ≤ ((G.neighborFinset (u (c.f (eList[t]'ht))) ∩
        G.neighborFinset (u (c.f (succMod L (Nat.lt_of_lt_of_le (by decide) c.hL) (eList[t]'ht))))) \ U).card := by
    intro t ht
    have hκ : max (c.f (eList[t]'ht)).1 (c.f (succMod L hL0 (eList[t]'ht))).1 + t / 2 ≤ m - 1 :=
      hclaim1 t ht
    have h1 := le_trans (le_max_left _ _) (Nat.le_sub_of_add_le hκ)
    have h2 := le_trans (le_max_right _ _) (Nat.le_sub_of_add_le hκ)
    have ha_idx : t / 2 ≤ m - 1 - (c.f (eList[t]'ht)).1 := by omega
    have hb_idx : t / 2 ≤ m - 1 - (c.f (succMod L hL0 (eList[t]'ht))).1 := by omega
    have hq_k : k + 2 * (t / 2) ≤ Δ := by omega
    have hhalf_bound : ∀ x : Fin m, t / 2 ≤ m - 1 - x.1 →
        min (2 * k - 2) (k + 2 * (t / 2)) ≤ (KGen.extNbrs C U (u x)).card := fun x hxq => by
      have hfx := hstair x
      have hsub : Δ - k - 2 * (m - 1 - x.1) ≤ Δ - k - 2 * (t / 2) := Nat.sub_le_sub_left (by omega) (Δ - k)
      have hmax : scoreF G C U Δ (u x) ≤ max (Δ - 2 * k + 2) (Δ - k - 2 * (t / 2)) :=
        le_trans hfx (max_le_max_left _ hsub)
      have heq := card_extNbrs_add_scoreF_eq G C hC.1 U Δ (hdeg (u x) (hu_mem x))
      omega
    have hNa := hhalf_bound (c.f (eList[t]'ht)) ha_idx
    have hNb := hhalf_bound (c.f (succMod L hL0 (eList[t]'ht))) hb_idx
    have hne_i : succMod L hL0 (eList[t]'ht) ≠ eList[t]'ht := succMod_ne (by omega : 2 ≤ L) _
    have hab_ne : c.f (eList[t]'ht) ≠ c.f (succMod L hL0 (eList[t]'ht)) := fun h => hne_i (c.hinj h).symm
    have huab_ne : u (c.f (eList[t]'ht)) ≠ u (c.f (succMod L hL0 (eList[t]'ht))) := hu_inj.ne hab_ne
    have hnadj : ¬ G.Adj (u (c.f (eList[t]'ht))) (u (c.f (succMod L hL0 (eList[t]'ht)))) :=
      (he_mem (eList[t]'ht)).mp (List.getElem_mem ht)
    have hstep5 := common_neighbors_ge_of_nonadj_sharp hk hC2k hC
      (hu_mem _) (hu_mem _) huab_ne hnadj
      (disjoint_extNbrs_U C U _) (disjoint_extNbrs_U C U _)
      (fun w hw => (Finset.mem_filter.mp hw).2.2) (fun w hw => (Finset.mem_filter.mp hw).2.2)
    have htk : t + 1 ≤ k := by omega
    have htq : t + 1 ≤ 2 * (t / 2) + 2 := by omega
    omega
  obtain ⟨u₀, p, hp, hplen⟩ := c2k_of_simpleCycle_2k_list G U hk (by omega : 1 ≤ m) u hu_mem hu_inj
    c hc_wt eList he_nd he_mem hcap
  exact hC2k ⟨u₀, p, hp, hplen⟩

end
end KGLow
