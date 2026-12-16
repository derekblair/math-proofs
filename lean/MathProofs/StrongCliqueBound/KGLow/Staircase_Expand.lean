import MathProofs.StrongCliqueBound.KGen.Defs
import MathProofs.StrongCliqueBound.KGen.CycleInterp_Main

/-!
  #8a `KGLow.Staircase_Expand`: Pure list insertion sort (`sortRel`, avoiding `Finset.Sort`),
  greedy distinct subdivision on a list (`exists_inj_list`), and `C_{2k}` cycle realization
  from `{1, 2}`-weighted simple cycles with linear common-neighbor capacity (`PROOF_R1.md` §6.1).
-/

namespace KGLow

open SimpleGraph KGen

section

/-- Pure insertion helper for `sortRel`. -/
def insertRel {α : Type*} (rel : α → α → Prop) [DecidableRel rel] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if rel x y then x :: y :: ys else y :: insertRel rel x ys

/-- Pure list insertion sort along any decidable relation `rel`. -/
def sortRel {α : Type*} (rel : α → α → Prop) [DecidableRel rel] : List α → List α
  | [] => []
  | x :: xs => insertRel rel x (sortRel rel xs)

lemma insertRel_perm {α : Type*} (rel : α → α → Prop) [DecidableRel rel] (x : α) :
    ∀ xs : List α, List.Perm (insertRel rel x xs) (x :: xs)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp [insertRel]
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertRel_perm rel x ys).cons y).trans (List.Perm.swap x y ys)

lemma sortRel_perm {α : Type*} (rel : α → α → Prop) [DecidableRel rel] :
    ∀ xs : List α, List.Perm (sortRel rel xs) xs
  | [] => List.Perm.nil
  | x :: xs => (insertRel_perm rel x (sortRel rel xs)).trans ((sortRel_perm rel xs).cons x)

private lemma insertRel_pairwise {α : Type*} {rel : α → α → Prop} [DecidableRel rel]
    (htot : ∀ x y, rel x y ∨ rel y x) (htrans : ∀ x y z, rel x y → rel y z → rel x z)
    (x : α) : ∀ {xs : List α}, xs.Pairwise rel → (insertRel rel x xs).Pairwise rel
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, .cons hy hys => by
    dsimp [insertRel]
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact htrans x y z hxy (hy z hzy)
    · have hyx : rel y x := (htot x y).resolve_left hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insertRel_pairwise htot htrans x hys⟩
      rcases List.mem_cons.mp ((insertRel_perm rel x ys).mem_iff.mp hz) with rfl | hzy
      · exact hyx
      · exact hy z hzy

lemma sortRel_pairwise {α : Type*} {rel : α → α → Prop} [DecidableRel rel]
    (htot : ∀ x y, rel x y ∨ rel y x) (htrans : ∀ x y z, rel x y → rel y z → rel x z) :
    ∀ xs : List α, (sortRel rel xs).Pairwise rel
  | [] => List.Pairwise.nil
  | x :: xs => insertRel_pairwise htot htrans x (sortRel_pairwise htot htrans xs)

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

/-- Greedy distinct choice `φ` on an ordered `Nodup` list `l` when `(J l[t]).card ≥ t + 1`. -/
lemma exists_inj_list {α V : Type*} [DecidableEq α] [DecidableEq V] (v0 : V)
    (l : List α) (hl : l.Nodup) (J : α → Finset V)
    (hJ : ∀ (t : ℕ) (ht : t < l.length), t + 1 ≤ (J (l[t]'ht)).card) :
    ∃ φ : α → V, (∀ a ∈ l, φ a ∈ J a) ∧ Set.InjOn φ l.toFinset := by
  have aux : ∀ (m : ℕ) (hm : m ≤ l.length),
      ∃ φ : α → V,
        (∀ (t : ℕ) (ht : t < m), φ (l[t]'(Nat.lt_of_lt_of_le ht hm)) ∈
          J (l[t]'(Nat.lt_of_lt_of_le ht hm))) ∧
        (∀ (t₁ t₂ : ℕ) (ht₁ : t₁ < m) (ht₂ : t₂ < m),
          φ (l[t₁]'(Nat.lt_of_lt_of_le ht₁ hm)) =
            φ (l[t₂]'(Nat.lt_of_lt_of_le ht₂ hm)) → t₁ = t₂) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ => v0, fun t ht => absurd ht (by omega), fun t₁ _ ht₁ => absurd ht₁ (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨φ', hφ'_mem, hφ'_inj⟩ := ih (by omega)
      let used : Finset V := (l.take m).toFinset.image φ'
      have hused : used.card ≤ m :=
        Finset.card_image_le.trans ((List.toFinset_card_le _).trans (by rw [List.length_take]; omega))
      have hJm : m + 1 ≤ (J (l[m]'(by omega))).card := hJ m (by omega)
      have hnon : ((J (l[m]'(by omega))) \ used).Nonempty := by
        rw [← Finset.card_pos]
        have hsub := Finset.card_sdiff_add_card_inter (J (l[m]'(by omega))) used
        have hinter : ((J (l[m]'(by omega))) ∩ used).card ≤ m :=
          (Finset.card_le_card Finset.inter_subset_right).trans hused
        omega
      obtain ⟨z, hz⟩ := hnon
      obtain ⟨hzJ, hznot⟩ := Finset.mem_sdiff.mp hz
      let a := l[m]'(by omega)
      have htake : ∀ t (ht : t < m), l[t]'(by omega) ∈ l.take m := fun t ht => by
        rw [List.mem_iff_getElem]
        exact ⟨t, by rw [List.length_take]; omega, by simp⟩
      refine ⟨fun x => if x = a then z else φ' x, ?_, ?_⟩
      · intro t ht
        by_cases htm : t = m
        · subst htm; simp [a, hzJ]
        · have htm' : t < m := by omega
          have hne : l[t]'(by omega) ≠ a := fun heq =>
            htm ((List.Nodup.getElem_inj_iff hl).mp heq)
          simp only [hne, ↓reduceIte]
          exact hφ'_mem t htm'
      · intro t₁ t₂ ht₁ ht₂ heq
        by_cases h1 : t₁ = m <;> by_cases h2 : t₂ = m
        · omega
        · exfalso
          have ht₂' : t₂ < m := by omega
          have hne : l[t₂]'(by omega) ≠ a := fun h => h2 ((List.Nodup.getElem_inj_iff hl).mp h)
          have h1eq : l[t₁]'(Nat.lt_of_lt_of_le ht₁ hm) = a := by simp [h1, a]
          dsimp only at heq; rw [h1eq, ite_eq_left rfl, ite_eq_right hne] at heq
          exact hznot (Finset.mem_image.mpr ⟨l[t₂]'(by omega), List.mem_toFinset.mpr (htake t₂ ht₂'), heq.symm⟩)
        · exfalso
          have ht₁' : t₁ < m := by omega
          have hne : l[t₁]'(by omega) ≠ a := fun h => h1 ((List.Nodup.getElem_inj_iff hl).mp h)
          have h2eq : l[t₂]'(Nat.lt_of_lt_of_le ht₂ hm) = a := by simp [h2, a]
          dsimp only at heq; rw [ite_eq_right hne, h2eq, ite_eq_left rfl] at heq
          exact hznot (Finset.mem_image.mpr ⟨l[t₁]'(by omega), List.mem_toFinset.mpr (htake t₁ ht₁'), heq⟩)
        · have hne₁ : l[t₁]'(by omega) ≠ a := fun h => h1 ((List.Nodup.getElem_inj_iff hl).mp h)
          have hne₂ : l[t₂]'(by omega) ≠ a := fun h => h2 ((List.Nodup.getElem_inj_iff hl).mp h)
          dsimp only at heq; rw [ite_eq_right hne₁, ite_eq_right hne₂] at heq
          exact hφ'_inj t₁ t₂ (by omega) (by omega) heq
  obtain ⟨φ, hmem, hinj⟩ := aux l.length le_rfl
  refine ⟨φ, fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx; exact hmem t ht
  · obtain ⟨t₁, ht₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx₁)
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx₂)
    have ht := hinj t₁ t₂ ht₁ ht₂ heq; subst ht; rfl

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
    rw [Finset.sum_range_succ' (fun j => (segOf G hL f g φ (i + j)).length) m,
      Nat.add_zero, Nat.add_comm (segOf G hL f g φ i).length]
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

/-- Expand a `{1, 2}`-weighted simple cycle `c` of weight `2 * k` into a simple `C_{2k}` in `G`
given any `Nodup` enumeration `eList` of its weight-2 steps whose common-neighbor capacity
outside `U` satisfies `(J eList[t]).card ≥ t + 1`. -/
theorem c2k_of_simpleCycle_2k_list {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {k n L : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (f : Fin n → V) (hf_mem : ∀ a, f a ∈ U) (hf_inj : Function.Injective f)
    (c : SimpleCycle n L) (hc_wt : cycWt (edgeWeight G f) c = 2 * k)
    (eList : List (Fin L)) (he_nd : eList.Nodup)
    (he_mem : ∀ i : Fin L,
      i ∈ eList ↔ ¬ G.Adj (f (c.f i)) (f (c.f (succMod L (Nat.lt_of_lt_of_le (by decide) c.hL) i))))
    (hcap : ∀ (t : ℕ) (ht : t < eList.length),
      t + 1 ≤ ((G.neighborFinset (f (c.f (eList[t]'ht))) ∩
        G.neighborFinset (f (c.f (succMod L (Nat.lt_of_lt_of_le (by decide) c.hL) (eList[t]'ht))))) \ U).card) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  let g := c.f
  have hL : 3 ≤ L := c.hL
  let J : Fin L → Finset V := fun i =>
    (G.neighborFinset (f (g i)) ∩ G.neighborFinset (f (g (succMod L (by omega) i)))) \ U
  let I_bad := Finset.univ.filter
    (fun i : Fin L => ¬ G.Adj (f (g i)) (f (g (succMod L (by omega) i))))
  obtain ⟨φ, hφ_mem, hφ_inj_list⟩ := exists_inj_list (f ⟨0, hn⟩) eList he_nd J hcap
  have hmem_Ibad : ∀ i, i ∈ eList ↔ i ∈ I_bad := fun i => by simp [he_mem i, I_bad, g]
  have hφ_bad : ∀ i ∈ I_bad, φ i ∈ J i := fun i hi => hφ_mem i ((hmem_Ibad i).mpr hi)
  have hφ_inj : Set.InjOn φ I_bad := fun i₁ hi₁ i₂ hi₂ heq =>
    hφ_inj_list (List.mem_toFinset.mpr ((hmem_Ibad i₁).mpr hi₁))
      (List.mem_toFinset.mpr ((hmem_Ibad i₂).mpr hi₂)) heq
  have hφ_out : ∀ i ∈ I_bad, φ i ∉ U := fun i hi => (Finset.mem_sdiff.mp (hφ_bad i hi)).2
  let P := expandSeg G hL f g φ 0 L
  have hlen : P.length = 2 * k := by
    dsimp [P]
    rw [expandSeg_length, ← hc_wt,
      ← Fin.sum_univ_eq_sum_range (fun j : ℕ => (segOf G hL f g φ (0 + j)).length) L]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_idx : (⟨(0 + i.1) % L, Nat.mod_lt (0 + i.1) (by omega)⟩ : Fin L) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
    dsimp [segOf, edgeWeight]; rw [hi_idx]; split_ifs <;> simp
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
      exact ((G.mem_neighborFinset _ _).mp
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hφ_bad idx hidx_bad)).1).2).symm
  have hseg_chain : ∀ i : ℕ, (segOf G hL f g φ i).IsChain G.Adj := fun i => by
    let idx : Fin L := ⟨i % L, Nat.mod_lt i (by omega)⟩
    dsimp [segOf]
    split_ifs with hadj
    · exact .singleton _
    · refine List.isChain_cons_cons.mpr ⟨?_, .singleton _⟩
      have hidx_bad : idx ∈ I_bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      exact (G.mem_neighborFinset _ _).mp
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hφ_bad idx hidx_bad)).1).1
  have hnd : P.Nodup := by
    have aux : ∀ m i : ℕ, i + m ≤ L → (expandSeg G hL f g φ i m).Nodup := by
      intro m; induction m with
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
            exact ⟨fun heq => hφ_out _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
              (heq ▸ hf_mem _), by simp⟩
        · intro a ha b hb heq
          subst heq
          obtain ⟨r, hr, hbr⟩ := mem_expandSeg G hL f g φ hb
          have hj_lt : i + 1 + r < L := by omega
          have hi_lt : i < L := by omega
          let idx1 : Fin L := ⟨i % L, Nat.mod_lt i (by omega)⟩
          let idx2 : Fin L := ⟨(i + 1 + r) % L, Nat.mod_lt _ (by omega)⟩
          have hij_ne : idx1 ≠ idx2 := fun hfin => by
            have hv := congrArg Fin.val hfin
            dsimp [idx1, idx2] at hv
            rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hv; omega
          have ha' : a = f (g idx1) ∨ (idx1 ∈ I_bad ∧ a = φ idx1) := by
            dsimp [segOf, idx1] at ha ⊢
            split_ifs at ha with hadj
            · simp only [List.mem_singleton] at ha; exact Or.inl ha
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, h1⟩
          have hb' : a = f (g idx2) ∨ (idx2 ∈ I_bad ∧ a = φ idx2) := by
            dsimp [segOf, idx2] at hbr ⊢
            split_ifs at hbr with hadj
            · simp only [List.mem_singleton] at hbr; exact Or.inl hbr
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
              rcases hbr with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, h1⟩
          rcases ha' with rfl | ⟨hi1, rfl⟩ <;> rcases hb' with hb_eq | ⟨hi2, hb_eq⟩
          · exact hij_ne (c.hinj (hf_inj hb_eq))
          · exact hφ_out _ hi2 (hb_eq ▸ hf_mem _)
          · exact hφ_out _ hi1 (hb_eq ▸ hf_mem _)
          · exact hij_ne (hφ_inj hi1 hi2 hb_eq)
    exact aux L 0 (by omega)
  have hch : P.IsChain G.Adj := by
    have aux : ∀ m i : ℕ, (expandSeg G hL f g φ i m).IsChain G.Adj := by
      intro m; induction m with
      | zero => intro _; simp [expandSeg]
      | succ m ih =>
        intro i; cases m with
        | zero => simp only [expandSeg, List.append_nil]; exact hseg_chain i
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
        (segOf G hL f g φ (L - 1)).getLast (segOf_ne_nil G hL f g φ (L - 1)) := by
      have := expandSeg_getLast G hL f g φ 0 (L - 1) (by rw [← hP_eq]; exact hP_ne)
      simpa [hP_eq] using this
    have hhead : P.head hP_ne = f (g ⟨0 % L, Nat.mod_lt 0 (by omega)⟩) := by
      have := expandSeg_head G hL f g φ 0 (L - 1) (by rw [← hP_eq]; exact hP_ne)
      simpa [hP_eq] using this
    rw [hlast, hhead]
    have hmod : (L - 1 + 1) % L = 0 % L := by rw [← hPL, Nat.mod_self, Nat.zero_mod]
    simpa [hmod] using hseg_adj_next (L - 1)
  obtain ⟨u, p, hp, hplen⟩ := CCKP43.list_to_isCycle P h3 hnd hch hclose
  exact ⟨u, p, hp, hplen.trans hlen⟩

end
end KGLow
