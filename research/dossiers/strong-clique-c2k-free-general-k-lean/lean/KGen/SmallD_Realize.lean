module

public import KGen.Step5Bipartite
public import KGen.CycleInterp_Main

/-!
  #23a `KGen.SmallD_Realize`: Weighted cycle expansion and `C_{2k}` realization on `U'`.
-/

namespace KGen

open SimpleGraph

@[expose] public section

/-- Weight matrix on `Fin n` via `f : Fin n → V`: `1` on `G`-edges, `2` on non-edges. -/
def edgeWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (f : Fin n → V) (a b : Fin n) : ℕ :=
  if G.Adj (f a) (f b) then 1 else 2

lemma edgeWeight_symm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (f : Fin n → V) (a b : Fin n) :
    edgeWeight G f a b = edgeWeight G f b a := by
  simp only [edgeWeight, G.adj_comm]

lemma edgeWeight_pos {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (f : Fin n → V) (a b : Fin n) :
    1 ≤ edgeWeight G f a b := by
  dsimp [edgeWeight]; split_ifs <;> omega

lemma edgeWeight_le_two {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (f : Fin n → V) (a b : Fin n) :
    edgeWeight G f a b ≤ 2 := by
  dsimp [edgeWeight]; split_ifs <;> omega

private lemma exists_inj_choices {V : Type*} [DecidableEq V] {L : ℕ} (v0 : V) (k : ℕ)
    (J : Fin L → Finset V) (S : Finset (Fin L)) (hS : S.card ≤ k)
    (hJ : ∀ i ∈ S, k ≤ (J i).card) :
    ∃ φ : Fin L → V, (∀ i ∈ S, φ i ∈ J i) ∧ Set.InjOn φ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => v0, fun _ h => by simp at h, by simp⟩
  | @insert a S' ha ih =>
    have hS' : S'.card ≤ k := by
      have := Finset.card_insert_of_notMem ha
      omega
    have hS'_lt : S'.card < k := by
      have := Finset.card_insert_of_notMem ha
      omega
    obtain ⟨φ', hφ'_mem, hφ'_inj⟩ := ih hS' (fun i hi => hJ i (Finset.mem_insert_of_mem hi))
    have hnon : ((J a) \ (S'.image φ')).Nonempty := by
      rw [← Finset.card_pos]
      have hsub := Finset.card_sdiff_add_card_inter (J a) (S'.image φ')
      have hinter : ((J a) ∩ (S'.image φ')).card ≤ S'.card :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
      have hJa : k ≤ (J a).card := hJ a (Finset.mem_insert_self a S')
      omega
    obtain ⟨z, hz⟩ := hnon
    obtain ⟨hz_Ja, hz_not⟩ := Finset.mem_sdiff.mp hz
    refine ⟨fun i => if i = a then z else φ' i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp [hz_Ja]
      · have hia : i ≠ a := fun heq => ha (heq ▸ hi')
        simp [hia, hφ'_mem i hi']
    · intro i hi j hj hij
      dsimp only at hij
      by_cases hia : i = a <;> by_cases hja : j = a
      · exact hia.trans hja.symm
      · exfalso
        have hj' : j ∈ S' := (Finset.mem_insert.mp hj).resolve_left hja
        rw [if_pos hia, if_neg hja] at hij
        exact hz_not (Finset.mem_image.mpr ⟨j, hj', hij.symm⟩)
      · exfalso
        have hi' : i ∈ S' := (Finset.mem_insert.mp hi).resolve_left hia
        rw [if_neg hia, if_pos hja] at hij
        exact hz_not (Finset.mem_image.mpr ⟨i, hi', hij⟩)
      · have hi' : i ∈ S' := (Finset.mem_insert.mp hi).resolve_left hia
        have hj' : j ∈ S' := (Finset.mem_insert.mp hj).resolve_left hja
        rw [if_neg hia, if_neg hja] at hij
        exact hφ'_inj hi' hj' hij

private lemma succMod_eq_mod {L : ℕ} (hL : 3 ≤ L) (i : ℕ) :
    succMod L (by omega) ⟨i % L, Nat.mod_lt i (by omega)⟩ =
      ⟨(i + 1) % L, Nat.mod_lt (i + 1) (by omega)⟩ := by
  apply Fin.ext
  dsimp [succMod]
  exact Nat.mod_add_mod i L 1

private def segOf {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V)
    (i : ℕ) : List V :=
  let idx : Fin L := ⟨i % L, Nat.mod_lt i (by omega)⟩
  if G.Adj (f (g idx)) (f (g (succMod L (by omega) idx))) then [f (g idx)]
  else [f (g idx), φ idx]

private def expandSeg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V) :
    ℕ → ℕ → List V
  | _, 0 => []
  | i, m + 1 => segOf G hL f g φ i ++ expandSeg G hL f g φ (i + 1) m

private lemma segOf_ne_nil {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V)
    (i : ℕ) : segOf G hL f g φ i ≠ [] := by
  dsimp [segOf]; split_ifs <;> simp

private lemma segOf_head {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V)
    (i : ℕ) (h : segOf G hL f g φ i ≠ []) :
    (segOf G hL f g φ i).head h = f (g ⟨i % L, Nat.mod_lt i (by omega)⟩) := by
  dsimp [segOf] at h ⊢; split_ifs <;> rfl

private lemma expandSeg_ne_nil {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V)
    (i m : ℕ) : expandSeg G hL f g φ i (m + 1) ≠ [] := by
  dsimp [expandSeg]
  exact List.append_ne_nil_of_left_ne_nil (segOf_ne_nil G hL f g φ i) _

private lemma expandSeg_head {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V)
    (i m : ℕ) (h : expandSeg G hL f g φ i (m + 1) ≠ []) :
    (expandSeg G hL f g φ i (m + 1)).head h = f (g ⟨i % L, Nat.mod_lt i (by omega)⟩) := by
  dsimp [expandSeg] at h ⊢
  rw [List.head_append_of_ne_nil (segOf_ne_nil G hL f g φ i)]
  exact segOf_head G hL f g φ i _

private lemma expandSeg_getLast {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V) :
    ∀ (i m : ℕ) (h : expandSeg G hL f g φ i (m + 1) ≠ []),
      (expandSeg G hL f g φ i (m + 1)).getLast h =
        (segOf G hL f g φ (i + m)).getLast (segOf_ne_nil G hL f g φ (i + m))
  | i, 0, _ => by simp [expandSeg]
  | i, m + 1, h => by
    have hr := expandSeg_ne_nil G hL f g φ (i + 1) m
    change (segOf G hL f g φ i ++ expandSeg G hL f g φ (i + 1) (m + 1)).getLast _ = _
    rw [List.getLast_append_of_right_ne_nil _ _ hr]
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using expandSeg_getLast G hL f g φ (i + 1) m hr

private lemma expandSeg_length {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V) :
    ∀ i m : ℕ, (expandSeg G hL f g φ i m).length =
      ∑ j ∈ Finset.range m, (segOf G hL f g φ (i + j)).length
  | _, 0 => rfl
  | i, m + 1 => by
    simp only [expandSeg, List.length_append, expandSeg_length G hL f g φ (i + 1) m]
    rw [Finset.sum_range_succ' (fun j => (segOf G hL f g φ (i + j)).length) m]
    rw [Nat.add_zero, Nat.add_comm (segOf G hL f g φ i).length]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_assoc, Nat.add_comm 1 k]

private lemma mem_expandSeg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n L : ℕ} (hL : 3 ≤ L) (f : Fin n → V) (g : Fin L → Fin n) (φ : Fin L → V) :
    ∀ {i m : ℕ} {x : V}, x ∈ expandSeg G hL f g φ i m →
      ∃ j < m, x ∈ segOf G hL f g φ (i + j)
  | _, 0, _, hx => by simp [expandSeg] at hx
  | i, m + 1, x, hx => by
    simp only [expandSeg, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact ⟨0, Nat.zero_lt_succ m, hx1⟩
    · obtain ⟨j, hj, hx'⟩ := mem_expandSeg G hL f g φ hx2
      rw [Nat.add_assoc, Nat.add_comm 1 j] at hx'
      exact ⟨j + 1, Nat.succ_lt_succ hj, hx'⟩

/-- Any simple cycle `c` of weight `2 * k` in `(U', edgeWeight G f)` where every non-edge
    in `U'` has at least `k` common `G`-neighbors outside `U` yields a `C_{2k}` in `G`. -/
theorem c2k_of_simpleCycle_2k {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {U U' : Finset V} (hU' : U' ⊆ U)
    {k n L : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (f : Fin n → V) (hf_mem : ∀ a, f a ∈ U') (hf_inj : Function.Injective f)
    (hcommon : ∀ a b : Fin n, a ≠ b → ¬ G.Adj (f a) (f b) →
      k ≤ ((G.neighborFinset (f a) ∩ G.neighborFinset (f b)) \ U).card)
    (c : SimpleCycle n L) (hc_wt : cycWt (edgeWeight G f) c = 2 * k) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  let g := c.f
  have hL : 3 ≤ L := c.hL
  let J : Fin L → Finset V := fun i =>
    (G.neighborFinset (f (g i)) ∩ G.neighborFinset (f (g (succMod L (by omega) i)))) \ U
  let I_bad := Finset.univ.filter
    (fun i : Fin L => ¬ G.Adj (f (g i)) (f (g (succMod L (by omega) i))))
  have hbad_le : I_bad.card ≤ k := by
    have hle : 2 * I_bad.card ≤ 2 * k := by
      calc 2 * I_bad.card = ∑ _i ∈ I_bad, 2 := by simp [Nat.mul_comm]
        _ = ∑ i ∈ I_bad, edgeWeight G f (g i) (g (succMod L (by omega) i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hni := (Finset.mem_filter.mp hi).2
          dsimp [edgeWeight]; simp [hni]
        _ ≤ ∑ i : Fin L, edgeWeight G f (g i) (g (succMod L (by omega) i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I_bad)
            (fun _ _ _ => Nat.zero_le _)
        _ = cycWt (edgeWeight G f) c := rfl
        _ = 2 * k := hc_wt
    omega
  have hJ : ∀ i ∈ I_bad, k ≤ (J i).card := fun i hi => by
    have hnadj := (Finset.mem_filter.mp hi).2
    have hne : g i ≠ g (succMod L (by omega) i) :=
      fun heq => succMod_ne (by omega : 2 ≤ L) i (c.hinj heq).symm
    exact hcommon (g i) (g (succMod L (by omega) i)) hne hnadj
  obtain ⟨φ, hφ_mem, hφ_inj⟩ := exists_inj_choices (f ⟨0, hn⟩) k J I_bad hbad_le hJ
  have hφ_out : ∀ i ∈ I_bad, φ i ∉ U := fun i hi => (Finset.mem_sdiff.mp (hφ_mem i hi)).2
  let P := expandSeg G hL f g φ 0 L
  have hlen : P.length = 2 * k := by
    dsimp [P]
    rw [expandSeg_length, ← hc_wt]
    have hrange : ∑ j ∈ Finset.range L, (segOf G hL f g φ (0 + j)).length =
        ∑ i : Fin L, edgeWeight G f (g i) (g (succMod L (by omega) i)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => (segOf G hL f g φ (0 + j)).length) L]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_idx : (⟨(0 + i.1) % L, Nat.mod_lt (0 + i.1) (by omega)⟩ : Fin L) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
      dsimp [segOf, edgeWeight]
      rw [hi_idx]
      split_ifs <;> simp
    exact hrange
  have h3 : 3 ≤ P.length := by rw [hlen]; omega
  have hseg_adj_next : ∀ i : ℕ,
      G.Adj ((segOf G hL f g φ i).getLast (segOf_ne_nil G hL f g φ i))
        (f (g ⟨(i + 1) % L, Nat.mod_lt (i + 1) (by omega)⟩)) := fun i => by
    let idx : Fin L := ⟨i % L, Nat.mod_lt i (by omega)⟩
    rw [← succMod_eq_mod hL i]
    dsimp [segOf]
    split_ifs with hadj
    · simpa using hadj
    · simp only [List.getLast_cons_cons, List.getLast_singleton]
      have hidx_bad : idx ∈ I_bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hmem := (Finset.mem_sdiff.mp (hφ_mem idx hidx_bad)).1
      exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hmem).2).symm
  have hseg_chain : ∀ i : ℕ, (segOf G hL f g φ i).IsChain G.Adj := fun i => by
    let idx : Fin L := ⟨i % L, Nat.mod_lt i (by omega)⟩
    dsimp [segOf]
    split_ifs with hadj
    · exact .singleton _
    · refine List.isChain_cons_cons.mpr ⟨?_, .singleton _⟩
      have hidx_bad : idx ∈ I_bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hmem := (Finset.mem_sdiff.mp (hφ_mem idx hidx_bad)).1
      exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hmem).1
  have hnd : P.Nodup := by
    have aux : ∀ m i : ℕ, i + m ≤ L → (expandSeg G hL f g φ i m).Nodup := by
      intro m
      induction m with
      | zero => intro _ _; simp [expandSeg]
      | succ m ih =>
        intro i him
        have ih' := ih (i + 1) (by omega)
        dsimp [expandSeg]
        refine List.nodup_append.mpr ⟨?_, ih', ?_⟩
        · dsimp [segOf]
          by_cases hadj : G.Adj (f (g ⟨i % L, Nat.mod_lt i (by omega)⟩))
              (f (g (succMod L (by omega) ⟨i % L, Nat.mod_lt i (by omega)⟩)))
          · simp [hadj]
          · simp only [hadj, ↓reduceIte, List.nodup_cons, List.mem_singleton]
            refine ⟨fun heq => ?_, by simp⟩
            have hidx_bad : ⟨i % L, Nat.mod_lt i (by omega)⟩ ∈ I_bad :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
            exact hφ_out _ hidx_bad (heq ▸ hU' (hf_mem _))
        · intro a ha b hb heq
          subst heq
          obtain ⟨r, hr, hbr⟩ := mem_expandSeg G hL f g φ hb
          have hj_lt : i + 1 + r < L := by omega
          have hi_lt : i < L := by omega
          let idx1 : Fin L := ⟨i % L, Nat.mod_lt i (by omega)⟩
          let idx2 : Fin L := ⟨(i + 1 + r) % L, Nat.mod_lt _ (by omega)⟩
          have hij_ne : idx1 ≠ idx2 := by
            intro hfin
            have hv := congrArg Fin.val hfin
            dsimp [idx1, idx2] at hv
            rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hv
            omega
          have ha' : a = f (g idx1) ∨ (idx1 ∈ I_bad ∧ a = φ idx1) := by
            dsimp [segOf, idx1] at ha ⊢
            split_ifs at ha with hadj
            · simp only [List.mem_singleton] at ha
              exact Or.inl ha
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, h1⟩
          have hb' : a = f (g idx2) ∨ (idx2 ∈ I_bad ∧ a = φ idx2) := by
            dsimp [segOf, idx2] at hbr ⊢
            split_ifs at hbr with hadj
            · simp only [List.mem_singleton] at hbr
              exact Or.inl hbr
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
              rcases hbr with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, h1⟩
          rcases ha' with rfl | ⟨hi1, rfl⟩ <;> rcases hb' with hb_eq | ⟨hi2, hb_eq⟩
          · exact hij_ne (c.hinj (hf_inj hb_eq))
          · exact hφ_out _ hi2 (hb_eq ▸ hU' (hf_mem _))
          · exact hφ_out _ hi1 (hb_eq ▸ hU' (hf_mem _))
          · exact hij_ne (hφ_inj hi1 hi2 hb_eq)
    exact aux L 0 (by omega)
  have hch : P.IsChain G.Adj := by
    have aux : ∀ m i : ℕ, (expandSeg G hL f g φ i m).IsChain G.Adj := by
      intro m
      induction m with
      | zero => intro _; simp [expandSeg]
      | succ m ih =>
        intro i
        cases m with
        | zero =>
          simp only [expandSeg, List.append_nil]
          exact hseg_chain i
        | succ m' =>
          dsimp [expandSeg]
          refine (hseg_chain i).append (ih (i + 1)) ?_
          intro a ha b hb
          rw [List.getLast?_eq_some_getLast (segOf_ne_nil G hL f g φ i), Option.mem_some_iff] at ha
          change b ∈ (expandSeg G hL f g φ (i + 1) (m' + 1)).head? at hb
          rw [List.head?_eq_some_head (expandSeg_ne_nil G hL f g φ (i + 1) m'),
            Option.mem_some_iff] at hb
          rw [← ha, ← hb, expandSeg_head]
          exact hseg_adj_next i
    exact aux L 0
  have hP_ne : P ≠ [] := fun h => by simp [h] at h3
  have hclose : G.Adj (P.getLast hP_ne) (P.head hP_ne) := by
    have hPL : L = L - 1 + 1 := by omega
    have hP_eq : P = expandSeg G hL f g φ 0 (L - 1 + 1) := by dsimp [P]; rw [← hPL]
    have hlast : P.getLast hP_ne =
        (segOf G hL f g φ (0 + (L - 1))).getLast (segOf_ne_nil G hL f g φ (0 + (L - 1))) := by
      have := expandSeg_getLast G hL f g φ 0 (L - 1) (by rw [← hP_eq]; exact hP_ne)
      simpa [hP_eq] using this
    have hhead : P.head hP_ne = f (g ⟨0 % L, Nat.mod_lt 0 (by omega)⟩) := by
      have := expandSeg_head G hL f g φ 0 (L - 1) (by rw [← hP_eq]; exact hP_ne)
      simpa [hP_eq] using this
    rw [hlast, hhead, Nat.zero_add]
    have hmod : (L - 1 + 1) % L = 0 % L := by
      rw [← hPL, Nat.mod_self, Nat.zero_mod]
    simpa [hmod] using hseg_adj_next (L - 1)
  obtain ⟨u, p, hp, hplen⟩ := KGen.CCKP43M.list_to_isCycle P h3 hnd hch hclose
  exact ⟨u, p, hp, hplen.trans hlen⟩

end

end KGen
