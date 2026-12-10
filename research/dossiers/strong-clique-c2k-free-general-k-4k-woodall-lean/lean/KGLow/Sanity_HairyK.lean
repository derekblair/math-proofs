module

public import KGLow.Main
public import KGen.CCKP43M.Defs_B

/-!
  #17 `KGLow.Sanity_HairyK`: Exact general-`k` sharpness family `hairyKDelta k Δ` (`H_{k, Δ}`),
  anti-vacuity theorem instantiating `KGLow.c2kfree_strongClique_le_maxDegree`, concrete
  boundary witnesses (`(3,10),(4,14),(8,30),(9,34),(10,40)`), and `Fin 0` non-vacuity.
  Adapted from `KGen.Sanity_HairyK` (`PORT_DIFF_LOG.md`, **E1** / **E5** clean).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- Boolean adjacency predicate for `H_{k, Δ}` on `Fin ((2 * k - 1) * (Δ + 3 - 2 * k))`:
    vertices `< 2 * k - 1` form a `K_{2k - 1}` core, and each remaining vertex `v ≥ 2 * k - 1`
    is a leaf attached uniquely to core vertex `v % (2 * k - 1)`. -/
def hairyKDeltaAdj (k Δ : ℕ) (u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) : Bool :=
  let c := 2 * k - 1
  (u.1 != v.1) &&
    ((decide (u.1 < c) && decide (v.1 < c)) ||
     (decide (u.1 < c) && decide (c ≤ v.1) && decide (v.1 % c = u.1)) ||
     (decide (v.1 < c) && decide (c ≤ u.1) && decide (u.1 % c = v.1)))

lemma hairyKDeltaAdj_symm (k Δ : ℕ) {u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} :
    hairyKDeltaAdj k Δ u v = true → hairyKDeltaAdj k Δ v u = true := by
  simp only [hairyKDeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
    and_assoc]
  intro h
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with (⟨hu, hv⟩ | ⟨hu, hv, hmod⟩) | ⟨hv, hu, hmod⟩
  · exact Or.inl (Or.inl ⟨hv, hu⟩)
  · exact Or.inr ⟨hu, hv, hmod⟩
  · exact Or.inl (Or.inr ⟨hv, hu, hmod⟩)

lemma hairyKDeltaAdj_irrefl (k Δ : ℕ) (u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) :
    hairyKDeltaAdj k Δ u u ≠ true := by
  simp [hairyKDeltaAdj]

/-- The extremal `C_{2k}`-free graph `H_{k, Δ}` with maximum degree `Δ` and
    `(2 * k - 1) * (Δ - k + 1)` strong-clique edges. -/
def hairyKDelta (k Δ : ℕ) : SimpleGraph (Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) where
  Adj u v := hairyKDeltaAdj k Δ u v = true
  symm := ⟨fun _ _ h => hairyKDeltaAdj_symm k Δ h⟩
  loopless := ⟨hairyKDeltaAdj_irrefl k Δ⟩

/-- Computable `DecidableRel` instance for `hairyKDelta k Δ`. -/
instance instDecidableRelHairyKDelta (k Δ : ℕ) : DecidableRel (hairyKDelta k Δ).Adj :=
  fun u v => inferInstanceAs (Decidable (hairyKDeltaAdj k Δ u v = true))

private lemma hairyKDelta_adj_iff (k Δ : ℕ) (u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) :
    (hairyKDelta k Δ).Adj u v ↔
      u.1 ≠ v.1 ∧
        ((u.1 < 2 * k - 1 ∧ v.1 < 2 * k - 1) ∨
         (u.1 < 2 * k - 1 ∧ 2 * k - 1 ≤ v.1 ∧ v.1 % (2 * k - 1) = u.1) ∨
         (v.1 < 2 * k - 1 ∧ 2 * k - 1 ≤ u.1 ∧ u.1 % (2 * k - 1) = v.1)) := by
  change hairyKDeltaAdj k Δ u v = true ↔ _
  simp only [hairyKDeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
    or_assoc, and_assoc]

private lemma hairyKDelta_neighborFinset_leaf {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : 2 * k - 1 ≤ u.1) :
    (hairyKDelta k Δ).neighborFinset u =
      {⟨u.1 % (2 * k - 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega))
        (Nat.le_mul_of_pos_right _ (by omega))⟩} := by
  have hc : 0 < 2 * k - 1 := by omega
  ext v
  rw [SimpleGraph.mem_neighborFinset, hairyKDelta_adj_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, ⟨hu', _⟩ | ⟨hu', _⟩ | ⟨hv', _, hmod⟩⟩
    · omega
    · omega
    · exact Fin.ext hmod.symm
  · rintro rfl
    have hlt : u.1 % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt u.1 hc
    exact ⟨by dsimp only; omega, Or.inr (Or.inr ⟨hlt, hu, rfl⟩)⟩

private lemma hairyKDelta_degree_leaf {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : 2 * k - 1 ≤ u.1) :
    (hairyKDelta k Δ).degree u = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hairyKDelta_neighborFinset_leaf hk hΔ hu,
    Finset.card_singleton]

private lemma hairyKDelta_coreVerts_card (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ) :
    (Finset.univ.filter
      (fun v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k)) => v.1 < 2 * k - 1)).card = 2 * k - 1 := by
  let c := 2 * k - 1
  let N := c * (Δ + 3 - 2 * k)
  have hm : 0 < Δ + 3 - 2 * k := by omega
  let emb : Fin c ↪ Fin N :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_right c hm)⟩,
      fun a b h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
  have hsub : Finset.univ.filter (fun v : Fin N => v.1 < c) =
      (Finset.univ : Finset (Fin c)).map emb := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hv; exact ⟨⟨v.1, hv⟩, rfl⟩
    · rintro ⟨i, hi⟩
      have hv : v.1 = i.1 := congrArg (Fin.val : Fin N → ℕ) hi.symm
      rw [hv]; exact i.2
  rw [hsub, Finset.card_map, Finset.card_fin]

private lemma hairyKDelta_degree_core {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : u.1 < 2 * k - 1) :
    (hairyKDelta k Δ).degree u = Δ := by
  let c := 2 * k - 1
  let N := c * (Δ + 3 - 2 * k)
  let A := (Finset.univ.filter (fun v : Fin N => v.1 < c)).erase u
  let B := Finset.univ.filter (fun v : Fin N => c ≤ v.1 ∧ v.1 % c = u.1)
  have hunion : (hairyKDelta k Δ).neighborFinset u = A ∪ B := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, hairyKDelta_adj_iff, Finset.mem_union,
      Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hne, ⟨_, hv⟩ | ⟨_, hvc, hmod⟩ | ⟨hv, _, _⟩⟩
      · exact Or.inl ⟨fun h => hne (congrArg Fin.val h.symm), Finset.mem_univ _, hv⟩
      · exact Or.inr ⟨Finset.mem_univ _, hvc, hmod⟩
      · omega
    · rintro (⟨hvu, _, hv⟩ | ⟨_, hvc, hmod⟩)
      · exact ⟨fun h => hvu (Fin.ext h.symm), Or.inl ⟨hu, hv⟩⟩
      · exact ⟨by omega, Or.inr (Or.inl ⟨hu, hvc, hmod⟩)⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hvA).2).2
    have h2 := (Finset.mem_filter.mp hvB).2.1
    omega
  have hA_card : A.card = 2 * k - 2 := by
    have hcore := hairyKDelta_coreVerts_card k Δ hk hΔ
    have hu_in : u ∈ Finset.univ.filter (fun v : Fin N => v.1 < c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    dsimp only [A]
    rw [Finset.card_erase_of_mem hu_in]
    change (Finset.univ.filter
      (fun v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k)) => v.1 < 2 * k - 1)).card - 1 = 2 * k - 2
    rw [hcore]
    omega
  have hB_card : B.card = Δ + 2 - 2 * k := by
    have hu' : u.1 < c := hu
    have hc_pos : 0 < c := by dsimp [c]; omega
    let embB : Fin (Δ + 2 - 2 * k) ↪ Fin N :=
      ⟨fun j => ⟨c * (j.1 + 1) + u.1, by
          have hj : j.1 + 2 ≤ Δ + 3 - 2 * k := by omega
          have hj2 : j.1 + 2 = (j.1 + 1) + 1 := by omega
          calc c * (j.1 + 1) + u.1 < c * (j.1 + 1) + c := Nat.add_lt_add_left hu' _
            _ = c * (j.1 + 2) := by rw [hj2, Nat.mul_add c (j.1 + 1) 1, Nat.mul_one]
            _ ≤ c * (Δ + 3 - 2 * k) := Nat.mul_le_mul_left c hj⟩,
        fun a b h => by
          have hv : c * (a.1 + 1) + u.1 = c * (b.1 + 1) + u.1 := congrArg (Fin.val : Fin N → ℕ) h
          have h1 : (c * (a.1 + 1) + u.1) / c = a.1 + 1 := by
            rw [Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hu', Nat.add_zero]
          have h2 : (c * (b.1 + 1) + u.1) / c = b.1 + 1 := by
            rw [Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hu', Nat.add_zero]
          rw [hv] at h1
          exact Fin.ext (by omega)⟩
    have hsub : B = (Finset.univ : Finset (Fin (Δ + 2 - 2 * k))).map embB := by
      ext v
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hvc, hmod⟩
        have hq_pos : 1 ≤ v.1 / c := Nat.div_pos hvc hc_pos
        have hq_ub : v.1 / c < Δ + 3 - 2 * k := Nat.div_lt_of_lt_mul v.2
        refine ⟨⟨v.1 / c - 1, by omega⟩, Fin.ext ?_⟩
        change c * (v.1 / c - 1 + 1) + u.1 = v.1
        have hs1 : v.1 / c - 1 + 1 = v.1 / c := by omega
        rw [hs1, ← hmod, Nat.div_add_mod]
      · rintro ⟨j, hj⟩
        have hv : v.1 = c * (j.1 + 1) + u.1 := congrArg (Fin.val : Fin N → ℕ) hj.symm
        rw [hv]
        refine ⟨Nat.le_add_right_of_le (Nat.le_mul_of_pos_right c (Nat.succ_pos j.1)), ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu']
    rw [hsub, Finset.card_map, Finset.card_fin]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hunion, Finset.card_union_of_disjoint hdisj,
    hA_card, hB_card]
  omega

/-- **Sharpness for ALL `k ≥ 3` and ALL `Δ ≥ 2 * k - 1` (Proposition 1.1):** -/
theorem hairyKDelta_sharp (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ) :
    (hairyKDelta k Δ).maxDegree = Δ ∧
    (¬ ∃ (u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) (p : (hairyKDelta k Δ).Walk u u),
      p.IsCycle ∧ p.length = 2 * k) ∧
    (∀ e ∈ (hairyKDelta k Δ).edgeFinset, e ∈ (hairyKDelta k Δ).edgeSet) ∧
    (∀ e₁ ∈ (hairyKDelta k Δ).edgeFinset, ∀ e₂ ∈ (hairyKDelta k Δ).edgeFinset,
      ∀ (he₁ : e₁ ∈ (hairyKDelta k Δ).edgeSet) (he₂ : e₂ ∈ (hairyKDelta k Δ).edgeSet),
      (hairyKDelta k Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) := by
  let c := 2 * k - 1
  let N := c * (Δ + 3 - 2 * k)
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hmax_le : (hairyKDelta k Δ).maxDegree ≤ Δ := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ Δ fun v => ?_
    by_cases hv : v.1 < c
    · rw [hairyKDelta_degree_core hk hΔ hv]
    · rw [hairyKDelta_degree_leaf hk hΔ (by omega)]; omega
  have hmax_ge : Δ ≤ (hairyKDelta k Δ).maxDegree := by
    let v0 : Fin N := ⟨0, hN_pos⟩
    have hdeg0 := hairyKDelta_degree_core hk hΔ (u := v0) (by dsimp [v0, c]; omega)
    have hle := (hairyKDelta k Δ).degree_le_maxDegree v0
    omega
  have hmax : (hairyKDelta k Δ).maxDegree = Δ := le_antisymm hmax_le hmax_ge
  have hC2k : ¬ ∃ (u : Fin N) (p : (hairyKDelta k Δ).Walk u u), p.IsCycle ∧ p.length = 2 * k := by
    rintro ⟨u, p, hp, hplen⟩
    have hcore : ∀ i < 2 * k, (p.getVert i).1 < c := by
      intro i _
      obtain ⟨a, b, hab, ha, hb⟩ := KGen.CCKP43M.isCycle_exists_two_adj hp (p.getVert_mem_support i)
      by_contra hge
      have ha' := ((hairyKDelta k Δ).mem_neighborFinset _ _).mpr ha
      have hb' := ((hairyKDelta k Δ).mem_neighborFinset _ _).mpr hb
      rw [hairyKDelta_neighborFinset_leaf hk hΔ (by omega), Finset.mem_singleton] at ha' hb'
      exact hab (ha'.trans hb'.symm)
    let S := (Finset.range (2 * k)).image fun i => (p.getVert i).1
    have hS_inj : Set.InjOn (fun i => (p.getVert i).1) (Finset.range (2 * k) : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (Fin.ext heq)
    have hS_card : S.card = 2 * k := by rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
    have hS_sub : S ⊆ Finset.range c := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (hcore i (Finset.mem_range.mp hi))
    have hle := Finset.card_le_card hS_sub
    rw [hS_card, Finset.card_range] at hle
    omega
  have hedges : ∀ e ∈ (hairyKDelta k Δ).edgeFinset, e ∈ (hairyKDelta k Δ).edgeSet :=
    fun _ he => SimpleGraph.mem_edgeFinset.mp he
  have hstrong : ∀ e₁ ∈ (hairyKDelta k Δ).edgeFinset, ∀ e₂ ∈ (hairyKDelta k Δ).edgeFinset,
      ∀ (he₁ : e₁ ∈ (hairyKDelta k Δ).edgeSet) (he₂ : e₂ ∈ (hairyKDelta k Δ).edgeSet),
      (hairyKDelta k Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := by
    intro e₁ _ e₂ _ he₁ he₂
    refine (KGen.CCKP43M.strongAdj_iff_lineGraph_edist_le_two (hairyKDelta k Δ)
      ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).mp ?_
    have hcore_ep : ∀ {e : Sym2 (Fin N)}, e ∈ (hairyKDelta k Δ).edgeSet → ∃ a ∈ e, a.1 < c := by
      intro e he
      rcases e with ⟨x, y⟩
      have hxy := (hairyKDelta_adj_iff k Δ x y).mp he
      rcases hxy.2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩
      · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
      · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
      · exact ⟨y, Sym2.mem_mk_right _ _, hy⟩
    obtain ⟨a, ha, hac⟩ := hcore_ep he₁
    obtain ⟨b, hb, hbc⟩ := hcore_ep he₂
    refine ⟨a, b, ha, hb, ?_⟩
    by_cases hab : a = b
    · exact Or.inl hab
    · refine Or.inr ((hairyKDelta_adj_iff k Δ a b).mpr ?_)
      exact ⟨fun h => hab (Fin.ext h), Or.inl ⟨hac, hbc⟩⟩
  have hcard : (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) := by
    let Cverts := Finset.univ.filter (fun v : Fin N => v.1 < c)
    let Lverts := Finset.univ.filter (fun v : Fin N => ¬ v.1 < c)
    have hC_card : Cverts.card = c := hairyKDelta_coreVerts_card k Δ hk hΔ
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun v => v.1 < c)
    have hL_card : Lverts.card = c * (Δ + 2 - 2 * k) := by
      have hmul : c * (Δ + 3 - 2 * k) = c + c * (Δ + 2 - 2 * k) := by
        rw [show Δ + 3 - 2 * k = 1 + (Δ + 2 - 2 * k) by omega, Nat.mul_add, Nat.mul_one]
      rw [Finset.card_fin] at hpart
      have hsumN : Cverts.card + Lverts.card = c * (Δ + 3 - 2 * k) := hpart
      omega
    have hdeg_sum := SimpleGraph.sum_degrees_eq_twice_card_edges (hairyKDelta k Δ)
    have hsplit_sum : ∑ v : Fin N, (hairyKDelta k Δ).degree v =
        ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v + ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun v : Fin N => v.1 < c)]
    have hC_sum : ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v = c * Δ := by
      calc ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v = ∑ _v ∈ Cverts, Δ :=
            Finset.sum_congr rfl fun v hv => hairyKDelta_degree_core hk hΔ (Finset.mem_filter.mp hv).2
        _ = Cverts.card * Δ := by simp
        _ = c * Δ := by rw [hC_card]
    have hL_sum : ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v = c * (Δ + 2 - 2 * k) := by
      calc ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v = ∑ _v ∈ Lverts, 1 :=
            Finset.sum_congr rfl fun v hv =>
              hairyKDelta_degree_leaf hk hΔ (by have := (Finset.mem_filter.mp hv).2; omega)
        _ = Lverts.card := by simp
        _ = c * (Δ + 2 - 2 * k) := hL_card
    have hcomb : c * Δ + c * (Δ + 2 - 2 * k) = 2 * ((2 * k - 1) * (Δ - k + 1)) := by
      rw [← Nat.mul_add]
      have h1 : Δ + (Δ + 2 - 2 * k) = 2 * (Δ - k + 1) := by omega
      rw [h1, Nat.mul_left_comm c 2 (Δ - k + 1)]
    have htwo : 2 * (hairyKDelta k Δ).edgeFinset.card = 2 * ((2 * k - 1) * (Δ - k + 1)) :=
      calc 2 * (hairyKDelta k Δ).edgeFinset.card
          = ∑ v : Fin N, (hairyKDelta k Δ).degree v := hdeg_sum.symm
        _ = ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v + ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v :=
            hsplit_sum
        _ = c * Δ + c * (Δ + 2 - 2 * k) := by rw [hC_sum, hL_sum]
        _ = 2 * ((2 * k - 1) * (Δ - k + 1)) := hcomb
    exact Nat.eq_of_mul_eq_mul_left (by decide) htwo
  exact ⟨hmax, hC2k, hedges, hstrong, hcard⟩

/-- **Anti-Vacuity & Exact Equality for ALL `k ≥ 3, threshR1 k ≤ Δ` (E5):**
    Instantiates `KGLow.c2kfree_strongClique_le_maxDegree` directly on `hairyKDelta k Δ`. -/
theorem hairyKDelta_attains_theoremR1 (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) :
    (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) ∧
    (hairyKDelta k Δ).edgeFinset.card ≤ (2 * k - 1) * ((hairyKDelta k Δ).maxDegree - k + 1) := by
  have h4k := four_mul_sub_two_le_threshR1 hk
  have hs := hairyKDelta_sharp k Δ hk (by omega)
  have hΔ_max : threshR1 k ≤ (hairyKDelta k Δ).maxDegree := by rw [hs.1]; exact hΔ
  have hle := c2kfree_strongClique_le_maxDegree (hairyKDelta k Δ) hk hΔ_max hs.2.1
    (hairyKDelta k Δ).edgeFinset hs.2.2.1 hs.2.2.2.1
  exact ⟨hs.2.2.2.2, hle⟩

private lemma boundary_witness (k Δ c E : ℕ) (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (hc : 2 * k - 1 = c) (hE : (2 * k - 1) * (Δ - k + 1) = E) :
    (hairyKDelta k Δ).edgeFinset.card = E ∧
    (hairyKDelta k Δ).maxDegree = Δ ∧
    (hairyKDelta k Δ).edgeFinset.card ≤ c * ((hairyKDelta k Δ).maxDegree - k + 1) := by
  subst hc
  have h4k := four_mul_sub_two_le_threshR1 hk
  have hs := hairyKDelta_sharp k Δ hk (by omega)
  have ha := hairyKDelta_attains_theoremR1 k Δ hk hΔ
  exact ⟨ha.1.trans hE, hs.1, ha.2⟩

/-- Concrete boundary witness for `k = 3, Δ = 10` (`40` edges, `maxDegree = 10`). -/
theorem boundary_k3_d10 :
    (hairyKDelta 3 10).edgeFinset.card = 40 ∧
    (hairyKDelta 3 10).maxDegree = 10 ∧
    (hairyKDelta 3 10).edgeFinset.card ≤ 5 * ((hairyKDelta 3 10).maxDegree - 3 + 1) :=
  boundary_witness 3 10 5 40 (by omega) (by simp [threshR1]) rfl rfl

/-- Concrete boundary witness for `k = 4, Δ = 14` (`77` edges, `maxDegree = 14`). -/
theorem boundary_k4_d14 :
    (hairyKDelta 4 14).edgeFinset.card = 77 ∧
    (hairyKDelta 4 14).maxDegree = 14 ∧
    (hairyKDelta 4 14).edgeFinset.card ≤ 7 * ((hairyKDelta 4 14).maxDegree - 4 + 1) :=
  boundary_witness 4 14 7 77 (by omega) (by simp [threshR1]) rfl rfl

/-- Concrete boundary witness for `k = 8, Δ = 30` (`345` edges, `maxDegree = 30`). -/
theorem boundary_k8_d30 :
    (hairyKDelta 8 30).edgeFinset.card = 345 ∧
    (hairyKDelta 8 30).maxDegree = 30 ∧
    (hairyKDelta 8 30).edgeFinset.card ≤ 15 * ((hairyKDelta 8 30).maxDegree - 8 + 1) :=
  boundary_witness 8 30 15 345 (by omega) (by simp [threshR1]) rfl rfl

/-- Concrete boundary witness for `k = 9, Δ = 34` (`442` edges, `maxDegree = 34`). -/
theorem boundary_k9_d34 :
    (hairyKDelta 9 34).edgeFinset.card = 442 ∧
    (hairyKDelta 9 34).maxDegree = 34 ∧
    (hairyKDelta 9 34).edgeFinset.card ≤ 17 * ((hairyKDelta 9 34).maxDegree - 9 + 1) :=
  boundary_witness 9 34 17 442 (by omega) (by simp [threshR1]) rfl rfl

/-- Concrete boundary witness for `k = 10, Δ = 40` (`589` edges, `maxDegree = 40`). -/
theorem boundary_k10_d40 :
    (hairyKDelta 10 40).edgeFinset.card = 589 ∧
    (hairyKDelta 10 40).maxDegree = 40 ∧
    (hairyKDelta 10 40).edgeFinset.card ≤ 19 * ((hairyKDelta 10 40).maxDegree - 10 + 1) :=
  boundary_witness 10 40 19 589 (by omega) (by simp [threshR1]) rfl rfl

/-- Empty-graph (`Fin 0`) non-vacuity check instantiating `c2kfree_strongClique_le_fin`. -/
theorem empty_graph_nonvacuity (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ (2 * k - 1) * (Δ - k + 1) := by
  have hdeg : (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ := by
    rw [SimpleGraph.maxDegree_bot_eq_zero]; omega
  have hC2k : ¬ ∃ (u : Fin 0) (p : (⊥ : SimpleGraph (Fin 0)).Walk u u),
      p.IsCycle ∧ p.length = 2 * k := by
    rintro ⟨u, _⟩; exact Fin.elim0 u
  have hle := c2kfree_strongClique_le_fin (⊥ : SimpleGraph (Fin 0)) hk hΔ hdeg hC2k
    ∅ (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨hdeg, hle⟩

end

end KGLow
