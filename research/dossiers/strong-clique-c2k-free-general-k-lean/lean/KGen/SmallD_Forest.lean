module

public import KGen.SmallD_Closure

/-!
  #24a `KGen.SmallD_Forest`: Linear-forest packing for dense complements (`t * (k + 2) ≤ |E(F)|`)
  and lifting of vertex-disjoint paths in `F` to a heavy Hamilton permutation `π₀`.
-/

namespace KGen

open SimpleGraph

@[expose] public section

private lemma matching_to_pathList {α : Type*} [Fintype α] [DecidableEq α]
    (F : SimpleGraph α) [DecidableRel F.Adj] (M : Finset (Sym2 α))
    (hMF : M ⊆ F.edgeFinset)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : α, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    ∃ paths : List (List α),
      (∀ L ∈ paths, L.length = 2 ∧ L.IsChain F.Adj) ∧
      paths.flatten.Nodup ∧
      (∀ v ∈ paths.flatten, ∃ e ∈ M, v ∈ e) ∧
      paths.length = M.card := by
  classical
  induction M using Finset.induction_on with
  | empty => exact ⟨[], fun _ h => by simp at h, .nil, fun _ h => by simp at h, rfl⟩
  | @insert e S heS ih =>
    have hSF : S ⊆ F.edgeFinset := fun x hx => hMF (Finset.mem_insert_of_mem hx)
    have hS_disj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ v : α, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ :=
      fun e₁ h1 e₂ h2 => hM_disj e₁ (Finset.mem_insert_of_mem h1) e₂ (Finset.mem_insert_of_mem h2)
    obtain ⟨paths, hL_prop, hflat_nd, hv_mem, hlen⟩ := ih hSF hS_disj
    have heF : e ∈ F.edgeFinset := hMF (Finset.mem_insert_self e S)
    rcases e with ⟨a, b⟩
    have hadj : F.Adj a b := (F.mem_edgeFinset).mp heF
    have hne : a ≠ b := F.ne_of_adj hadj
    have ha_not : a ∉ paths.flatten := by
      intro ha
      obtain ⟨e', he'S, ha'⟩ := hv_mem a ha
      have heq := hM_disj s(a, b) (Finset.mem_insert_self _ _) e'
        (Finset.mem_insert_of_mem he'S) a (Sym2.mem_mk_left _ _) ha'
      rw [← heq] at he'S
      exact heS he'S
    have hb_not : b ∉ paths.flatten := by
      intro hb
      obtain ⟨e', he'S, hb'⟩ := hv_mem b hb
      have heq := hM_disj s(a, b) (Finset.mem_insert_self _ _) e'
        (Finset.mem_insert_of_mem he'S) b (Sym2.mem_mk_right _ _) hb'
      rw [← heq] at he'S
      exact heS he'S
    refine ⟨[a, b] :: paths, ?_, ?_, ?_, ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL'
      · exact ⟨rfl, List.isChain_cons_cons.mpr ⟨hadj, .singleton _⟩⟩
      · exact hL_prop L hL'
    · change (a :: b :: paths.flatten).Nodup
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hb_not, hflat_nd⟩⟩
      simp [hne, ha_not]
    · intro v hv
      change v ∈ a :: b :: paths.flatten at hv
      simp only [List.mem_cons] at hv
      rcases hv with hva | hvb | hv'
      · exact ⟨s(a, b), Finset.mem_insert_self _ _, hva ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨s(a, b), Finset.mem_insert_self _ _, hvb ▸ Sym2.mem_mk_right _ _⟩
      · obtain ⟨e', he'S, hv'⟩ := hv_mem v hv'
        exact ⟨e', Finset.mem_insert_of_mem he'S, hv'⟩
    · simp [Finset.card_insert_of_notMem heS, hlen]

private lemma isChain_map {α β : Type*} {R1 : α → α → Prop} {R2 : β → β → Prop}
    (f : α → β) (hf : ∀ x y, R1 x y → R2 (f x) (f y)) :
    ∀ {L : List α}, L.IsChain R1 → (L.map f).IsChain R2
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: _t, h =>
    List.isChain_cons_cons.mpr ⟨hf a b (List.isChain_cons_cons.mp h).1,
      isChain_map f hf (List.isChain_cons_cons.mp h).2⟩

private lemma flatten_map_map {α β : Type*} (f : α → β) :
    ∀ Q : List (List α), (Q.map (List.map f)).flatten = Q.flatten.map f
  | [] => rfl
  | L :: R => by
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, flatten_map_map f R]

private lemma exists_two_mem {α : Type*} [DecidableEq α] {S : Finset α} (hS : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨e⟩ := Fintype.truncEquivFin W
  have hW2 : Fintype.card W = 2 := by simpa using hW_card
  let z1 : α := (e.symm ⟨0, by rw [hW2]; decide⟩).1
  let z2 : α := (e.symm ⟨1, by rw [hW2]; decide⟩).1
  have hz12 : z1 ≠ z2 := fun h => by
    have := congrArg Fin.val (e.symm.injective (Subtype.ext h))
    simp at this
  exact ⟨z1, hW_sub (e.symm ⟨0, by rw [hW2]; decide⟩).2,
    z2, hW_sub (e.symm ⟨1, by rw [hW2]; decide⟩).2, hz12⟩

private lemma exists_matching_or_deg_lt {α : Type*} [Fintype α] [DecidableEq α]
    (F : SimpleGraph α) [DecidableRel F.Adj] (t : ℕ)
    (_ht : 1 ≤ t) (hbound : (2 * t) * (2 * t - 1) < F.edgeFinset.card)
    (hdeg : ∀ v : α, F.degree v < 2 * t) :
    ∃ M : Finset (Sym2 α),
      M ⊆ F.edgeFinset ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : α, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) ∧
      M.card = t + 1 := by
  classical
  let matchings := F.edgeFinset.powerset.filter
    (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : α, v ∈ e₁ → v ∈ e₂ → e₁ = e₂)
  have hne : matchings.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => by simp at h⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image matchings Finset.card hne
  obtain ⟨hM_pow, hM_disj⟩ := Finset.mem_filter.mp hM_mem
  have hMF : M ⊆ F.edgeFinset := Finset.mem_powerset.mp hM_pow
  by_cases hcard : t + 1 ≤ M.card
  · obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨M', hM'sub.trans hMF, fun e₁ h1 e₂ h2 => hM_disj e₁ (hM'sub h1) e₂ (hM'sub h2), hM'card⟩
  · exfalso
    have hMt : M.card ≤ t := by omega
    let VM := Finset.univ.filter (fun v : α => ∃ e ∈ M, v ∈ e)
    have hVM_card : VM.card ≤ 2 * t := by
      have hsub : VM ⊆ M.biUnion (fun e => Finset.univ.filter (fun v : α => v ∈ e)) := by
        intro v hv
        obtain ⟨e, heM, hve⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨e, heM, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hve⟩⟩
      have hle := Finset.card_le_card hsub
      have hbi : (M.biUnion (fun e => Finset.univ.filter (fun v : α => v ∈ e))).card ≤
          ∑ e ∈ M, (Finset.univ.filter (fun v : α => v ∈ e)).card :=
        Finset.card_biUnion_le
      have htwo : ∑ e ∈ M, (Finset.univ.filter (fun v : α => v ∈ e)).card ≤ ∑ _e ∈ M, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        rcases e with ⟨a, b⟩
        have hsub2 : Finset.univ.filter (fun v : α => v ∈ s(a, b)) ⊆ {a, b} := by
          intro v hv
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton] at hv ⊢
          exact hv.2
        exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
      have hsum2 : (∑ _e ∈ M, 2) = 2 * M.card := by simp [Nat.mul_comm]
      omega
    have hcover : ∀ e ∈ F.edgeFinset, ∃ v ∈ VM, v ∈ e := by
      intro e heF
      by_contra hnone
      push Not at hnone
      have he_notM : e ∉ M := fun heM => by
        rcases e with ⟨a, b⟩
        exact hnone a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), heM,
          Sym2.mem_mk_left _ _⟩) (Sym2.mem_mk_left _ _)
      have hins_mem : insert e M ∈ matchings := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨heF, hMF⟩), ?_⟩
        intro e₁ h1 e₂ h2 v hv1 hv2
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
        · rfl
        · exfalso
          exact hnone v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e₂, h2', hv2⟩) hv1
        · exfalso
          exact hnone v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e₁, h1', hv1⟩) hv2
        · exact hM_disj e₁ h1' e₂ h2' v hv1 hv2
      have hle_max := hM_max (insert e M) hins_mem
      rw [Finset.card_insert_of_notMem he_notM] at hle_max
      omega
    have hF_le : F.edgeFinset.card ≤ ∑ v ∈ VM, F.degree v := by
      calc F.edgeFinset.card = ∑ _e ∈ F.edgeFinset, 1 := by simp
        _ ≤ ∑ e ∈ F.edgeFinset, (VM.filter (fun v => v ∈ e)).card := by
          refine Finset.sum_le_sum fun e he => Finset.card_pos.mpr ?_
          obtain ⟨v, hvVM, hve⟩ := hcover e he
          exact ⟨v, Finset.mem_filter.mpr ⟨hvVM, hve⟩⟩
        _ = ∑ v ∈ VM, (F.edgeFinset.filter (fun e => v ∈ e)).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
        _ ≤ ∑ v ∈ VM, F.degree v := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hsub : F.edgeFinset.filter (fun e => v ∈ e) ⊆
              (F.neighborFinset v).image (fun w => s(v, w)) := by
            intro e he
            obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
            rcases e with ⟨a, b⟩
            have hadj : F.Adj a b := (F.mem_edgeFinset).mp heF
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact Finset.mem_image.mpr ⟨b, (F.mem_neighborFinset v b).mpr hadj, rfl⟩
            · exact Finset.mem_image.mpr ⟨a, (F.mem_neighborFinset v a).mpr hadj.symm, Sym2.eq_swap⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hsum_deg : ∑ v ∈ VM, F.degree v ≤ VM.card * (2 * t - 1) := by
      calc ∑ v ∈ VM, F.degree v ≤ ∑ _v ∈ VM, (2 * t - 1) :=
            Finset.sum_le_sum fun v _ => Nat.le_pred_of_lt (hdeg v)
        _ = VM.card * (2 * t - 1) := by simp
    have hmul : VM.card * (2 * t - 1) ≤ (2 * t) * (2 * t - 1) :=
      Nat.mul_le_mul_right _ hVM_card
    omega

/-- Construct a vertex-disjoint list of `F`-paths with at least `t + 1` total edges and
    at most `2 * (t + 1)` total vertices whenever `t * (k + 2) ≤ F.edgeFinset.card`. -/
theorem exists_pathList_of_edgeCard {α : Type*} [Fintype α] [DecidableEq α]
    (F : SimpleGraph α) [DecidableRel F.Adj] :
    ∀ t k : ℕ, 1 ≤ t → 4 * t ≤ k + 3 → Fintype.card α ≤ 2 * k - 2 →
      t * (k + 2) ≤ F.edgeFinset.card →
      ∃ paths : List (List α),
        (∀ L ∈ paths, 2 ≤ L.length ∧ L.IsChain F.Adj) ∧
        paths.flatten.Nodup ∧
        t + 1 ≤ (paths.map (fun L => L.length - 1)).sum ∧
        paths.flatten.length ≤ 2 * (t + 1) := by
  intro t
  induction t using Nat.strong_induction_on generalizing α with
  | h t ih =>
    intro k ht hkt hcardα hm
    by_cases hhigh : ∃ v : α, 2 * t ≤ F.degree v
    · obtain ⟨v, hv⟩ := hhigh
      by_cases ht1 : t = 1
      · subst ht1
        have hv2 : 2 ≤ (F.neighborFinset v).card := by simpa using hv
        obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem hv2
        have hadj1 : F.Adj z1 v := ((F.mem_neighborFinset v z1).mp hz1).symm
        have hadj2 : F.Adj v z2 := (F.mem_neighborFinset v z2).mp hz2
        refine ⟨[[z1, v, z2]], ?_, ?_, by simp, by simp⟩
        · intro L hL
          simp only [List.mem_singleton] at hL
          subst hL
          exact ⟨by simp, List.isChain_cons_cons.mpr ⟨hadj1,
            List.isChain_cons_cons.mpr ⟨hadj2, .singleton _⟩⟩⟩
        · simp [List.nodup_cons, hadj1.ne, hz12, hadj2.ne]
      · have hv_deg_ub : F.degree v ≤ 2 * k - 3 := by
          have hsub : F.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
            Finset.mem_erase.mpr ⟨((F.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
          have hle : F.degree v ≤ Fintype.card α - 1 :=
            (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
          omega
        let α' := {w : α // w ≠ v}
        let F' : SimpleGraph α' := F.comap Subtype.val
        have hcardα' : Fintype.card α' ≤ 2 * k - 2 := by
          rw [Fintype.card_subtype_compl]
          omega
        have hF'_edge : F.edgeFinset.card - F.degree v ≤ F'.edgeFinset.card := by
          let E_v := F.edgeFinset.filter (fun e => v ∈ e)
          let E_rest := F.edgeFinset.filter (fun e => v ∉ e)
          have hpart : E_v.card + E_rest.card = F.edgeFinset.card :=
            Finset.card_filter_add_card_filter_not (s := F.edgeFinset) (p := fun e => v ∈ e)
          have hEv_le : E_v.card ≤ F.degree v := by
            have hsub : E_v ⊆ (F.neighborFinset v).image (fun w => s(v, w)) := by
              intro e he
              obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
              rcases e with ⟨a, b⟩
              have hadj : F.Adj a b := (F.mem_edgeFinset).mp heF
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact Finset.mem_image.mpr ⟨b, (F.mem_neighborFinset v b).mpr hadj, rfl⟩
              · exact Finset.mem_image.mpr ⟨a, (F.mem_neighborFinset v a).mpr hadj.symm, Sym2.eq_swap⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
          have hrest_sub : E_rest ⊆ F'.edgeFinset.image (Sym2.map Subtype.val) := by
            intro e he
            obtain ⟨heF, hnotv⟩ := Finset.mem_filter.mp he
            rcases e with ⟨a, b⟩
            have hadj : F.Adj a b := (F.mem_edgeFinset).mp heF
            have ha : a ≠ v := fun h => hnotv (h ▸ Sym2.mem_mk_left _ _)
            have hb : b ≠ v := fun h => hnotv (h ▸ Sym2.mem_mk_right _ _)
            exact Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), (F'.mem_edgeFinset).mpr hadj, rfl⟩
          have hrest_le : E_rest.card ≤ F'.edgeFinset.card :=
            (Finset.card_le_card hrest_sub).trans Finset.card_image_le
          omega
        by_cases ht2 : t = 2
        · subst ht2
          have hF'_pos : 0 < F'.edgeFinset.card := by omega
          rw [Finset.card_pos] at hF'_pos
          obtain ⟨e0, he0⟩ := hF'_pos
          rcases e0 with ⟨⟨x, hxv⟩, ⟨y, hyv⟩⟩
          have hxy_adj : F.Adj x y := (F'.mem_edgeFinset).mp he0
          have hv_rem : 2 ≤ ((F.neighborFinset v) \ ({x, y} : Finset α)).card := by
            have hle : ((F.neighborFinset v) ∩ ({x, y} : Finset α)).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans
                ((Finset.card_insert_le _ _).trans (by simp))
            have hsub := Finset.card_sdiff_add_card_inter (F.neighborFinset v) ({x, y} : Finset α)
            have hdeg4 : 4 ≤ (F.neighborFinset v).card := by simpa using hv
            omega
          obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem hv_rem
          have hz1_mem := Finset.mem_sdiff.mp hz1
          have hz2_mem := Finset.mem_sdiff.mp hz2
          have hadj1 : F.Adj z1 v := ((F.mem_neighborFinset v z1).mp hz1_mem.1).symm
          have hadj2 : F.Adj v z2 := (F.mem_neighborFinset v z2).mp hz2_mem.1
          have hz1_xy : z1 ≠ x ∧ z1 ≠ y := by simpa [Finset.mem_insert, Finset.mem_singleton] using hz1_mem.2
          have hz2_xy : z2 ≠ x ∧ z2 ≠ y := by simpa [Finset.mem_insert, Finset.mem_singleton] using hz2_mem.2
          refine ⟨[[z1, v, z2], [x, y]], ?_, ?_, by simp, by simp⟩
          · intro L hL
            rcases List.mem_cons.mp hL with rfl | hL'
            · exact ⟨by simp, List.isChain_cons_cons.mpr ⟨hadj1,
                List.isChain_cons_cons.mpr ⟨hadj2, .singleton _⟩⟩⟩
            · simp only [List.mem_singleton] at hL'
              subst hL'
              exact ⟨le_rfl, List.isChain_cons_cons.mpr ⟨hxy_adj, .singleton _⟩⟩
          · simp [List.nodup_cons, hadj1.ne, hadj2.ne, hz12, hz1_xy.1, hz1_xy.2,
              hxv.symm, hyv.symm, hz2_xy.1, hz2_xy.2, hxy_adj.ne]
        · have ht3 : 3 ≤ t := by omega
          have hm' : (t - 2) * (k + 2) ≤ F'.edgeFinset.card := by
            have hmul_sub : (t - 2) * (k + 2) + 2 * (k + 2) = t * (k + 2) := by
              rw [← Nat.add_mul]
              congr 1
              omega
            omega
          obtain ⟨Q, hQ_prop, hQ_nd, hQ_sum, hQ_len⟩ :=
            ih (t - 2) (by omega) F' k (by omega) (by omega) hcardα' hm'
          let Q' : List (List α) := Q.map (List.map Subtype.val)
          have hQ'_flat : Q'.flatten = Q.flatten.map Subtype.val :=
            flatten_map_map Subtype.val Q
          have hQ'_nd : Q'.flatten.Nodup := by
            rw [hQ'_flat]
            exact hQ_nd.map Subtype.val_injective
          have hv_not_Q' : v ∉ Q'.flatten := by
            rw [hQ'_flat, List.mem_map]
            rintro ⟨⟨w, hw⟩, _, heqw⟩
            exact hw heqw
          have hQ'_len_le : Q'.flatten.length ≤ 2 * t - 2 := by
            rw [hQ'_flat, List.length_map]; omega
          have hQ'_used_card : Q'.flatten.toFinset.card ≤ 2 * t - 2 :=
            (List.toFinset_card_le Q'.flatten).trans hQ'_len_le
          have hv_rem : 2 ≤ ((F.neighborFinset v) \ Q'.flatten.toFinset).card := by
            have hsub := Finset.card_sdiff_add_card_inter (F.neighborFinset v) Q'.flatten.toFinset
            have hinter : ((F.neighborFinset v) ∩ Q'.flatten.toFinset).card ≤ Q'.flatten.toFinset.card :=
              Finset.card_le_card Finset.inter_subset_right
            have hdeg_v : 2 * t ≤ (F.neighborFinset v).card := by simpa using hv
            omega
          obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem hv_rem
          have hz1_mem := Finset.mem_sdiff.mp hz1
          have hz2_mem := Finset.mem_sdiff.mp hz2
          have hadj1 : F.Adj z1 v := ((F.mem_neighborFinset v z1).mp hz1_mem.1).symm
          have hadj2 : F.Adj v z2 := (F.mem_neighborFinset v z2).mp hz2_mem.1
          have hz1_not : z1 ∉ Q'.flatten := fun h => hz1_mem.2 (List.mem_toFinset.mpr h)
          have hz2_not : z2 ∉ Q'.flatten := fun h => hz2_mem.2 (List.mem_toFinset.mpr h)
          refine ⟨[z1, v, z2] :: Q', ?_, ?_, ?_, ?_⟩
          · intro L hL
            rcases List.mem_cons.mp hL with rfl | hL'
            · exact ⟨by simp, List.isChain_cons_cons.mpr ⟨hadj1,
                List.isChain_cons_cons.mpr ⟨hadj2, .singleton _⟩⟩⟩
            · obtain ⟨L0, hL0Q, rfl⟩ := List.mem_map.mp hL'
              obtain ⟨hL0_len, hL0_ch⟩ := hQ_prop L0 hL0Q
              refine ⟨by simpa using hL0_len, ?_⟩
              exact isChain_map Subtype.val (fun _ _ h => h) hL0_ch
          · change (z1 :: v :: z2 :: Q'.flatten).Nodup
            simp [List.nodup_cons, hadj1.ne, hadj2.ne, hz12, hz1_not, hv_not_Q', hz2_not, hQ'_nd]
          · have hsum_Q' : (Q'.map (fun L => L.length - 1)).sum =
                (Q.map (fun L => L.length - 1)).sum := by
              simp [Q', Function.comp_def]
              rfl
            simp only [List.map_cons, List.length_cons, List.length_nil, Nat.zero_add,
              List.sum_cons, hsum_Q']
            omega
          · simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
            rw [hQ'_flat, List.length_map]
            omega
    · push Not at hhigh
      have hmul_lt : 2 * t * (2 * t - 1) < F.edgeFinset.card := by
        have hlt : 4 * t - 2 < k + 2 := by omega
        have hprod : t * (4 * t - 2) < t * (k + 2) := Nat.mul_lt_mul_of_pos_left hlt ht
        have heq : 2 * t * (2 * t - 1) = t * (4 * t - 2) := by
          have : 2 * (2 * t - 1) = 4 * t - 2 := by omega
          rw [Nat.mul_assoc, Nat.mul_left_comm 2 t (2 * t - 1), this]
        omega
      obtain ⟨M, hMF, hM_disj, hM_card⟩ := exists_matching_or_deg_lt F t ht hmul_lt hhigh
      obtain ⟨paths, hprop, hnd, _, hlen⟩ := matching_to_pathList F M hMF hM_disj
      refine ⟨paths, fun L hL => ⟨(hprop L hL).1.ge, (hprop L hL).2⟩, hnd, ?_, ?_⟩
      · have aux : ∀ ps : List (List α), (∀ L ∈ ps, L.length = 2) →
            ps.length ≤ (ps.map (fun L => L.length - 1)).sum := by
          intro ps hps
          induction ps with
          | nil => simp
          | cons L rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hL2 := hps L List.mem_cons_self
            have hrest := ih (fun X hX => hps X (List.mem_cons_of_mem _ hX))
            omega
        have h1 := aux paths (fun L hL => (hprop L hL).1)
        omega
      · have aux : ∀ ps : List (List α), (∀ L ∈ ps, L.length = 2) →
            ps.flatten.length ≤ 2 * ps.length := by
          intro ps hps
          induction ps with
          | nil => simp
          | cons L rest ih =>
            simp only [List.flatten_cons, List.length_append, List.length_cons]
            have hL2 := hps L List.mem_cons_self
            have hrest := ih (fun X hX => hps X (List.mem_cons_of_mem _ hX))
            omega
        have h1 := aux paths (fun L hL => (hprop L hL).1)
        omega

end

end KGen
