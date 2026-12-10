module

public import KGen.Main
public import KGen.CCKP43M.Defs_B

/-!
  #27a `KGen.Stability`: Corollary A2(1) linear stability for `k ≥ 3, Δ ≥ 5 * k - 1`
  (split out cleanly from `StabilityUnique` to stay well under LOC and memory limits).
-/

namespace KGen

open SimpleGraph

@[expose] public section

private lemma nat_stability_slack {k Δ Ccard : ℕ}
    (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (hbig : (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (5 * k - 1) ≤ Ccard) :
    (2 * k - 1) * (Δ - k + 1) + 1 ≤ Ccard + (Δ - (5 * k - 2)) := by
  have hk_sub_le : (2 * k - 1) * (k - 1) ≤ (2 * k - 2) * Δ := by
    have h1 : 2 * k - 1 ≤ 2 * (2 * k - 2) := by omega
    calc (2 * k - 1) * (k - 1) ≤ (2 * (2 * k - 2)) * (k - 1) := Nat.mul_le_mul_right _ h1
      _ = (2 * k - 2) * (2 * (k - 1)) := by rw [Nat.mul_comm 2 (2 * k - 2), Nat.mul_assoc]
      _ ≤ (2 * k - 2) * Δ := Nat.mul_le_mul_left _ (by omega)
  have hmul1 : (2 * k - 1) * (Δ - k + 1) + (2 * k - 1) * (k - 1) = (2 * k - 1) * Δ := by
    rw [← Nat.mul_add]; congr 1; omega
  have hmul2 : (2 * k - 1) * Δ = (2 * k - 2) * Δ + Δ := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

private lemma list_isChain_of_nodup_clique {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (hU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) :
    ∀ L : List V, L.Nodup → (∀ z ∈ L, z ∈ U) → L.IsChain G.Adj
  | [], _, _ => .nil
  | [a], _, _ => .singleton a
  | a :: b :: t, hnd, hmem => by
    have hab : a ≠ b := fun heq => by
      subst heq
      exact (List.nodup_cons.mp hnd).1 (by simp)
    refine List.isChain_cons_cons.mpr
      ⟨hU a (hmem a (by simp)) b (hmem b (by simp)) hab, ?_⟩
    exact list_isChain_of_nodup_clique G U hU (b :: t) (List.nodup_cons.mp hnd).2
      (fun z hz => hmem z (by simp [hz]))

private lemma list_append_singleton_getLast {V : Type*} :
    ∀ (l : List V) (y : V),
      (l ++ [y]).getLast (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil y [])) = y
  | [], _ => rfl
  | _ :: t, y => by
    simp only [List.cons_append]
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil y []))]
    exact list_append_singleton_getLast t y

private lemma largeD_stability_absurd {k Δ Ccard T : ℕ}
    (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (hkT : k - 1 ≤ 2 * T)
    (hlarge : Ccard + T * (Δ - (5 * k - 2)) ≤ (2 * k - 1) * (Δ - k + 1))
    (hslack : (2 * k - 1) * (Δ - k + 1) + 1 ≤ Ccard + (Δ - (5 * k - 2))) :
    False := by
  have hT_pos : 1 ≤ T := by omega
  have hterm : Δ - (5 * k - 2) ≤ T * (Δ - (5 * k - 2)) :=
    Nat.le_mul_of_pos_left _ hT_pos
  have _ := hΔ
  omega

private lemma stability_nbrs_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset (Sym2 V)} (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    {U : Finset V} {k Δ : ℕ} (hk : 3 ≤ k)
    (hmax : G.maxDegree ≤ Δ) (hUc : U.card = 2 * k - 1)
    (hclique : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y)
    {u : V} (hu : u ∈ U) :
    (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2) := by
  let A := U.erase u
  let B := Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C
  have hsubA : A ⊆ G.neighborFinset u := fun v hv => by
    obtain ⟨hne, hvU⟩ := Finset.mem_erase.mp hv
    exact (G.mem_neighborFinset u v).mpr (hclique u hu v hvU hne.symm)
  have hsubB : B ⊆ G.neighborFinset u := fun w hw => by
    have hs : s(u, w) ∈ C := (Finset.mem_filter.mp hw).2.2
    exact (G.mem_neighborFinset u w).mpr (hC_sub _ hs)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact (Finset.mem_filter.mp hwB).2.1 (Finset.mem_erase.mp hwA).2
  have hsum : A.card + B.card ≤ (G.neighborFinset u).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsubA hsubB)
  have hA : A.card = 2 * k - 2 := by
    rw [Finset.card_erase_of_mem hu, hUc]; omega
  have hdeg : (G.neighborFinset u).card ≤ Δ := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree u).trans hmax
  change B.card ≤ Δ - (2 * k - 2)
  omega

private lemma stability_non_core_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (hUc : U.card = 2 * k - 1)
    (hclique : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y)
    {w : V} (hw : w ∉ U) :
    (U.filter fun u => G.Adj u w).card ≤ 1 := by
  by_contra hgt
  have htwo : 1 < (U.filter fun u => G.Adj u w).card := by omega
  obtain ⟨x, hxF, y, hyF, hxy⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨hxU, hadjx⟩ := Finset.mem_filter.mp hxF
  obtain ⟨hyU, hadjy⟩ := Finset.mem_filter.mp hyF
  let R := (U.erase x).erase y
  let L0 := R.toList
  have hR_card : R.card = 2 * k - 3 := by
    have hyR : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
    rw [Finset.card_erase_of_mem hyR, Finset.card_erase_of_mem hxU, hUc]; omega
  have hL0_len : L0.length = 2 * k - 3 := by
    dsimp [L0]; rw [Finset.length_toList, hR_card]
  have hL0_nd : L0.Nodup := Finset.nodup_toList R
  have hL0_mem : ∀ z ∈ L0, z ∈ U ∧ z ≠ x ∧ z ≠ y := fun z hz => by
    have hzR : z ∈ R := (Finset.mem_toList).mp hz
    have h1 := Finset.mem_erase.mp hzR
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨h2.2, h2.1, h1.1⟩
  let M : List V := x :: (L0 ++ [y])
  have hM_mem : ∀ z ∈ M, z ∈ U := fun z hz => by
    simp only [M, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hzL | rfl
    · exact hxU
    · exact (hL0_mem z hzL).1
    · exact hyU
  have hL0y_nd : (L0 ++ [y]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL0_nd, List.nodup_singleton y, fun z hzL b hby => ?_⟩
    rw [List.mem_singleton] at hby
    subst hby
    exact (hL0_mem z hzL).2.2
  have hM_nd : M.Nodup := by
    refine List.nodup_cons.mpr ⟨fun hxM => ?_, hL0y_nd⟩
    simp only [List.mem_append, List.mem_singleton] at hxM
    rcases hxM with hxL | rfl
    · exact (hL0_mem x hxL).2.1 rfl
    · exact hxy rfl
  have hM_ch : M.IsChain G.Adj := list_isChain_of_nodup_clique G U hclique M hM_nd hM_mem
  let P : List V := w :: M
  have hP_len : P.length = 2 * k := by
    dsimp [P, M]
    simp only [List.length_cons, List.length_append, List.length_nil, hL0_len]
    omega
  have hwM : w ∉ M := fun hmem => hw (hM_mem w hmem)
  have hP_nd : P.Nodup := List.nodup_cons.mpr ⟨hwM, hM_nd⟩
  have hP_ch : P.IsChain G.Adj := by
    dsimp [P, M]
    exact List.isChain_cons_cons.mpr ⟨hadjx.symm, hM_ch⟩
  have hP_ne : P ≠ [] := List.cons_ne_nil w M
  have hclose : G.Adj (P.getLast hP_ne) (P.head hP_ne) := by
    dsimp [P, M]
    change G.Adj (((x :: L0) ++ [y]).getLast
      (List.append_ne_nil_of_right_ne_nil (x :: L0) (List.cons_ne_nil y []))) w
    rw [list_append_singleton_getLast (x :: L0) y]
    exact hadjy
  obtain ⟨u, p, hp, hplen⟩ := CCKP43M.list_to_isCycle P (by omega) hP_nd hP_ch hclose
  exact hC2k ⟨u, p, hp, hplen.trans hP_len⟩

/-- **Corollary A2(1) — Unconditional General-`k` Linear Stability (`k ≥ 3, Δ ≥ 5k - 1`):** -/
theorem c2kfree_strongClique_stability
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (5 * k - 1) ≤ C.card) :
    ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2)) := by
  have hdeg : ∀ x : V, G.degree x ≤ Δ := fun x => (G.degree_le_maxDegree x).trans hmax
  have hC_sc : CCKP43M.IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (CCKP43M.strongAdj_iff_lineGraph_edist_le_two G
        ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  have hslack1 : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + (Δ - (5 * k - 2)) :=
    nat_stability_slack hk hΔ hbig
  obtain ⟨U, hUT⟩ := tutte_berge_exists_strongClique G hk hC2k C hC_sc
  have hsmallT : 2 * compHalfSum (edgeInducedGraph G C hC_sc.1) U ≤ k - 2 := by
    by_contra hnot
    have hkT : k - 1 ≤ 2 * compHalfSum (edgeInducedGraph G C hC_sc.1) U := by omega
    have hlarge := largeD_bound_slack G C hC_sc.1 U hk (by omega) hUT hkT (fun x _ => hdeg x)
    exact largeD_stability_absurd hk hΔ hkT
      (by have hle : C.card + compHalfSum (edgeInducedGraph G C hC_sc.1) U * (Δ - (5 * k - 2)) ≤
            C.card + (inducedEdges G U).card +
            (2 * k - 1 - compHalfSum (edgeInducedGraph G C hC_sc.1) U - U.card) * Δ +
            compHalfSum (edgeInducedGraph G C hC_sc.1) U * (Δ - (5 * k - 2)) +
            (2 * k - 1 - compHalfSum (edgeInducedGraph G C hC_sc.1) U) *
              (2 * compHalfSum (edgeInducedGraph G C hC_sc.1) U - (k - 1)) := by omega
          exact hle.trans hlarge)
      hslack1
  obtain ⟨hT0, hUc, hclique, _, _⟩ := smallD_extremal_structure G C hk (by omega) hC2k hC_sc
    U hUT hsmallT (fun x _ => hdeg x) (Nat.le_of_succ_le hslack1)
  have hhit : ∀ e ∈ C, ∃ u ∈ U, u ∈ e := fun e heC => by
    have havoid := card_filter_avoid_U_le G C hC_sc.1 U
    have heq0 : (C.filter (fun e => ∀ v ∈ e, v ∉ U)).card = 0 := by
      have : compHalfSum (edgeInducedGraph G C hC_sc.1) U = 0 := hT0
      rw [this] at havoid
      omega
    have hnotmem : e ∉ C.filter (fun e => ∀ v ∈ e, v ∉ U) := by
      rw [Finset.card_eq_zero.mp heq0]; exact Finset.notMem_empty e
    by_contra hno
    apply hnotmem
    refine Finset.mem_filter.mpr ⟨heC, fun v hv hvU => hno ⟨v, hvU, hv⟩⟩
  refine ⟨U, hUc, hclique, hhit, ?_, ?_⟩
  · intro w hw
    exact stability_non_core_deg_le_one G hk hC2k hUc hclique hw
  · intro u hu
    exact stability_nbrs_bound G hC_sub hk hmax hUc hclique hu

end

end KGen
