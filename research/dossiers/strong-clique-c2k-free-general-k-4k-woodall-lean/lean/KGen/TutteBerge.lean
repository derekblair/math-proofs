module

public import KGen.TutteBergeEasy
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Data.Fintype.Sum

/-
  `LD3/TutteBerge.lean`: Self-contained derivation of the Tutte–Berge formula
  (`PROOF_1A.md` Theorem 3.3) from Mathlib's `SimpleGraph.tutte` via the `(q - 2)`-apex reduction.
-/

namespace KGen

open scoped Classical
open SimpleGraph KGen.CCKP43M

@[expose] public section

/-- Universal apex join `H ∨ K_m` on `V ⊕ Fin m`. -/
def apexJoin {V : Type*} (H : SimpleGraph V) (m : ℕ) : SimpleGraph (V ⊕ Fin m) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => H.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr a, Sum.inr b => a ≠ b
  symm := ⟨fun x y h => by
    cases x with
    | inl u => cases y with | inl v => exact H.symm.symm _ _ h | inr _ => trivial
    | inr a => cases y with | inl _ => trivial | inr b => exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact H.loopless.irrefl u h
    | inr a => exact h rfl⟩

lemma apexJoin_no_perfectMatching {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hq : 2 ≤ Fintype.card V - 2 * matchingNumber H) :
    ¬ ∃ M : (apexJoin H (Fintype.card V - 2 * matchingNumber H - 2)).Subgraph,
      M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  let m := Fintype.card V - 2 * matchingNumber H - 2
  change M.IsPerfectMatching at hM
  let M_V : Finset (Sym2 V) :=
    H.edgeFinset.filter fun e => Sym2.map Sum.inl e ∈ M.edgeSet
  have hM_V : IsMatchingSet H M_V := by
    refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1, ?_⟩
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    have he₁M : Sym2.map Sum.inl e₁ ∈ M.edgeSet := (Finset.mem_filter.mp he₁).2
    have he₂M : Sym2.map Sum.inl e₂ ∈ M.edgeSet := (Finset.mem_filter.mp he₂).2
    induction e₁ using Sym2.ind with
    | _ u₁ w₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ w₂ =>
        simp only [Sym2.map_mk, Subgraph.mem_edgeSet] at he₁M he₂M
        rw [Sym2.mem_iff] at hv₁ hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with hv2 | hv2
        · subst hv2
          have := hM.1.eq_of_adj_left he₁M he₂M
          injection this with h
          rw [h]
        · subst hv2
          have := hM.1.eq_of_adj_left he₁M he₂M.symm
          injection this with h
          rw [h, Sym2.eq_swap]
        · subst hv2
          have := hM.1.eq_of_adj_left he₁M.symm he₂M
          injection this with h
          rw [h, Sym2.eq_swap]
        · subst hv2
          have := hM.1.eq_of_adj_left he₁M.symm he₂M.symm
          injection this with h
          rw [h]
  have hMV_card : (MVerts M_V).card ≤ 2 * matchingNumber H := by
    rw [card_MVerts_eq_two_mul hM_V]
    exact Nat.mul_le_mul_left 2 (card_le_matchingNumber hM_V)
  let V_A : Finset V := Finset.univ.filter fun v => ∃ a : Fin m, M.Adj (Sum.inl v) (Sum.inr a)
  have hVA_card : V_A.card ≤ m := by
    by_cases hm : 0 < m
    · let a₀ : Fin m := ⟨0, hm⟩
      have hex : ∀ v ∈ V_A, ∃ a : Fin m, M.Adj (Sum.inl v) (Sum.inr a) :=
        fun v hv => (Finset.mem_filter.mp hv).2
      let f : V → Fin m := fun v =>
        if hv : v ∈ V_A then (hex v hv).choose else a₀
      calc
        V_A.card ≤ (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
          intro v₁ hv₁ v₂ hv₂ heq
          have hv₁' : v₁ ∈ V_A := Finset.mem_coe.mp hv₁
          have hv₂' : v₂ ∈ V_A := Finset.mem_coe.mp hv₂
          dsimp [f] at heq
          rw [dif_pos hv₁', dif_pos hv₂'] at heq
          have hadj₁ : M.Adj (Sum.inr (hex v₁ hv₁').choose) (Sum.inl v₁) :=
            (hex v₁ hv₁').choose_spec.symm
          have hadj₂ : M.Adj (Sum.inr (hex v₂ hv₂').choose) (Sum.inl v₂) :=
            (hex v₂ hv₂').choose_spec.symm
          rw [← heq] at hadj₂
          have hsin := hM.1.eq_of_adj_left hadj₁ hadj₂
          injection hsin
        _ = m := Finset.card_fin m
    · have hm0 : m = 0 := by omega
      have hV_A_empty : V_A = ∅ := by
        ext v
        simp only [V_A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists]
        intro a
        exact absurd a.isLt (by omega)
      rw [hV_A_empty]
      simp
  have hcover : Finset.univ ⊆ MVerts M_V ∪ V_A := by
    intro v _
    rw [Finset.mem_union]
    obtain ⟨y, hy, _⟩ := Subgraph.isPerfectMatching_iff.mp hM (Sum.inl v)
    cases y with
    | inl w =>
      left
      have hadj : H.Adj v w := M.adj_sub hy
      refine mem_MVerts_iff.mpr ⟨s(v, w), Finset.mem_filter.mpr ⟨?_, ?_⟩, Sym2.mem_mk_left v w⟩
      · exact SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hadj)
      · simpa [Sym2.map_mk] using (Subgraph.mem_edgeSet).mpr hy
    | inr a =>
      right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, a, hy⟩
  have hle_univ : Fintype.card V ≤ (MVerts M_V).card + V_A.card := by
    calc
      Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ (MVerts M_V ∪ V_A).card := Finset.card_le_card hcover
      _ ≤ (MVerts M_V).card + V_A.card := Finset.card_union_le _ _
  have h2mu := two_mul_matchingNumber_le_card H
  omega

lemma tutteViolator_apexJoin_apices_subset {V : Type*} [Fintype V] (H : SimpleGraph V) (m : ℕ)
    (heven : Even (Fintype.card (V ⊕ Fin m))) {S' : Set (V ⊕ Fin m)}
    (hviol : (apexJoin H m).IsTutteViolator S') :
    ∀ a : Fin m, Sum.inr a ∈ S' := by
  let S_fin : Finset (V ⊕ Fin m) := S'.toFinset
  have hS_coe : (S_fin : Set (V ⊕ Fin m)) = S' := Set.coe_toFinset S'
  have hS_card : S'.ncard = S_fin.card := by
    rw [← hS_coe, Set.ncard_coe_finset]
  have hodd_eq :
      ((⊤ : (apexJoin H m).Subgraph).deleteVerts S').coe.oddComponents.ncard =
        oddCompCard (apexJoin H m) S_fin := by
    unfold oddCompCard delGraph
    rw [hS_coe]
  have hlt : S_fin.card < oddCompCard (apexJoin H m) S_fin := by
    simpa [SimpleGraph.IsTutteViolator, hS_card, hodd_eq] using hviol
  have hmod : oddCompCard (apexJoin H m) S_fin % 2 = S_fin.card % 2 :=
    oddCompCard_mod_two_of_even (apexJoin H m) S_fin heven
  have hge2 : 2 ≤ oddCompCard (apexJoin H m) S_fin := by omega
  intro a
  by_contra ha
  have ha_fin : Sum.inr a ∉ S_fin := by simpa [S_fin] using ha
  have haW :
      Sum.inr a ∈ ((⊤ : (apexJoin H m).Subgraph).deleteVerts (S_fin : Set (V ⊕ Fin m))).verts :=
    ⟨Set.mem_univ _, ha_fin⟩
  let x₀ : ((⊤ : (apexJoin H m).Subgraph).deleteVerts (S_fin : Set (V ⊕ Fin m))).verts :=
    ⟨Sum.inr a, haW⟩
  have hreach : ∀ y, (delGraph (apexJoin H m) S_fin).Reachable x₀ y := by
    intro y
    by_cases hy : y = x₀
    · subst hy; exact Reachable.refl _
    · have hy_ne : y.1 ≠ Sum.inr a := fun h => hy (Subtype.ext h)
      have hadj : (delGraph (apexJoin H m) S_fin).Adj x₀ y := by
        refine ⟨haW, y.2, ?_⟩
        cases hy1 : y.1 with
        | inl v => trivial
        | inr b =>
          intro heq
          apply hy_ne
          rw [hy1, heq]
      exact hadj.reachable
  have hsub : Subsingleton (delGraph (apexJoin H m) S_fin).ConnectedComponent := by
    refine ⟨fun c₁ c₂ => ?_⟩
    induction c₁ using ConnectedComponent.ind with
    | _ y₁ =>
      induction c₂ using ConnectedComponent.ind with
      | _ y₂ =>
        have h1 : (delGraph (apexJoin H m) S_fin).connectedComponentMk x₀ =
            (delGraph (apexJoin H m) S_fin).connectedComponentMk y₁ :=
          ConnectedComponent.sound (hreach y₁)
        have h2 : (delGraph (apexJoin H m) S_fin).connectedComponentMk x₀ =
            (delGraph (apexJoin H m) S_fin).connectedComponentMk y₂ :=
          ConnectedComponent.sound (hreach y₂)
        exact h1.symm.trans h2
  have hle1 : oddCompCard (apexJoin H m) S_fin ≤ 1 := by
    unfold oddCompCard
    have hcomp_card :
        (Finset.univ : Finset (delGraph (apexJoin H m) S_fin).ConnectedComponent).card ≤ 1 :=
      Finset.card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
    have hodd_sub :
        (delGraph (apexJoin H m) S_fin).oddComponents.ncard ≤
          (Finset.univ : Finset (delGraph (apexJoin H m) S_fin).ConnectedComponent).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun c _ => Finset.mem_coe.mpr (Finset.mem_univ c))
    exact hodd_sub.trans hcomp_card
  omega

noncomputable def delGraphApexJoinEquiv {V : Type*} [Fintype V] (H : SimpleGraph V) (m : ℕ)
    (S' : Finset (V ⊕ Fin m)) (hapices : ∀ a : Fin m, Sum.inr a ∈ S') :
    ((⊤ : (apexJoin H m).Subgraph).deleteVerts (S' : Set (V ⊕ Fin m))).verts ≃
      ((⊤ : H.Subgraph).deleteVerts
        ((Finset.univ.filter fun v : V => Sum.inl v ∈ S' : Finset V) : Set V)).verts where
  toFun
    | ⟨Sum.inl v, hx⟩ => ⟨v, Set.mem_univ _, by
        have hxS : Sum.inl v ∉ S' := hx.2
        simp [hxS]⟩
    | ⟨Sum.inr a, hx⟩ => absurd (hapices a) hx.2
  invFun y := ⟨Sum.inl y.1, Set.mem_univ _, by
    have hy : y.1 ∉ Finset.univ.filter (fun v : V => Sum.inl v ∈ S') := y.2.2
    simpa using hy⟩
  left_inv x := by
    rcases x with ⟨x1, hx1⟩
    cases x1 with
    | inl v => rfl
    | inr a => exact absurd (hapices a) hx1.2
  right_inv y := by
    rcases y with ⟨y1, hy1⟩
    rfl

/-- Graph isomorphism `((apexJoin H m) - S') ≃g (H - U)` when every apex lies in `S'`. -/
noncomputable def delGraph_apexJoin_iso {V : Type*} [Fintype V] (H : SimpleGraph V) (m : ℕ)
    (S' : Finset (V ⊕ Fin m)) (hapices : ∀ a : Fin m, Sum.inr a ∈ S') :
    delGraph (apexJoin H m) S' ≃g
      delGraph H (Finset.univ.filter fun v : V => Sum.inl v ∈ S') where
  toEquiv := delGraphApexJoinEquiv H m S' hapices
  map_rel_iff' := by
    intro x₁ x₂
    rcases x₁ with ⟨x₁, hx₁⟩
    rcases x₂ with ⟨x₂, hx₂⟩
    cases x₁ with
    | inr a => exact absurd (hapices a) hx₁.2
    | inl v₁ =>
      cases x₂ with
      | inr b => exact absurd (hapices b) hx₂.2
      | inl v₂ =>
        change (delGraph H _).Adj ⟨v₁, _⟩ ⟨v₂, _⟩ ↔
          (delGraph (apexJoin H m) S').Adj ⟨Sum.inl v₁, hx₁⟩ ⟨Sum.inl v₂, hx₂⟩
        constructor
        · intro h
          exact ⟨hx₁, hx₂, h.2.2⟩
        · intro h
          exact ⟨⟨Set.mem_univ _, by simpa using hx₁.2⟩,
            ⟨Set.mem_univ _, by simpa using hx₂.2⟩, h.2.2⟩

lemma oddCompCard_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  have hnc : ∀ c : G₁.ConnectedComponent,
      c.supp.ncard = (φ.connectedComponentEquiv c).supp.ncard := by
    intro c
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (ConnectedComponent.isoEquivSupp φ c)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv φ.connectedComponentEquiv ?_
  intro c
  simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, hnc c]

/-- `MINOR-3` fix: trivial graph isomorphism `delGraph H ∅ ≃g H`. -/
def delGraph_empty_iso {V : Type*} (H : SimpleGraph V) :
    delGraph H ∅ ≃g H where
  toFun x := x.1
  invFun v := ⟨v, Set.mem_univ _, by simp⟩
  left_inv x := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    simp [delGraph]

/-- **Theorem 3.3 (`PROOF_1A.md`):** Tutte–Berge formula for every finite simple graph `H`. -/
theorem tutte_berge_exists {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ U : Finset V,
      U.card + compHalfSum H U = matchingNumber H ∧
      2 * matchingNumber H + oddCompCard H U = Fintype.card V + U.card := by
  have h2mu := two_mul_matchingNumber_le_card H
  let q := Fintype.card V - 2 * matchingNumber H
  rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with hq0 | hq1 | hq2
  · have hq0' : Fintype.card V = 2 * matchingNumber H := by dsimp [q] at hq0; omega
    have hpm : ∃ M : H.Subgraph, M.IsPerfectMatching :=
      (exists_isPerfectMatching_iff_two_mul_matchingNumber H).mpr hq0'.symm
    obtain ⟨M, hM⟩ := hpm
    have hodd0 : oddCompCard H ∅ = 0 := by
      unfold oddCompCard
      rw [oddCompCard_congr_iso (delGraph_empty_iso H)]
      have hemp : H.oddComponents = ∅ := by
        ext c
        simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, Nat.not_odd_iff_even]
        have hev := ConnectedComponent.even_card_of_isPerfectMatching c hM
        rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hev
      rw [hemp, Set.ncard_empty]
    have hdec := card_verts_eq_tutteBerge_decomp H ∅
    simp only [Finset.card_empty] at hdec
    refine ⟨∅, ?_, ?_⟩
    · simp only [Finset.card_empty]
      omega
    · simp only [Finset.card_empty]
      omega
  · have hq1' : Fintype.card V = 2 * matchingNumber H + 1 := by dsimp [q] at hq1; omega
    have hdec := card_verts_eq_tutteBerge_decomp H ∅
    have hle := (matchingNumber_le_tutteBerge H ∅).2
    simp only [Finset.card_empty] at hdec hle
    refine ⟨∅, ?_, ?_⟩
    · simp only [Finset.card_empty]
      omega
    · simp only [Finset.card_empty]
      omega
  · let m := q - 2
    have hq2' : 2 ≤ Fintype.card V - 2 * matchingNumber H := hq2
    have hm_eq : m + 2 = Fintype.card V - 2 * matchingNumber H := by dsimp [m, q]; omega
    let H' := apexJoin H m
    have hno_pm : ¬ ∃ M : H'.Subgraph, M.IsPerfectMatching :=
      apexJoin_no_perfectMatching H hq2'
    have hviol_ex : ∃ S' : Set (V ⊕ Fin m), H'.IsTutteViolator S' := by
      by_contra hnone
      push Not at hnone
      exact hno_pm (SimpleGraph.tutte.mpr hnone)
    obtain ⟨S', hviol⟩ := hviol_ex
    have heven : Even (Fintype.card (V ⊕ Fin m)) := by
      refine ⟨Fintype.card V - matchingNumber H - 1, ?_⟩
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
    let S_fin : Finset (V ⊕ Fin m) := S'.toFinset
    have hS_coe : (S_fin : Set (V ⊕ Fin m)) = S' := Set.coe_toFinset S'
    have hapices : ∀ a : Fin m, Sum.inr a ∈ S_fin := fun a =>
      Set.mem_toFinset.mpr (tutteViolator_apexJoin_apices_subset H m heven hviol a)
    let U : Finset V := Finset.univ.filter fun v : V => Sum.inl v ∈ S_fin
    have hS_card : S_fin.card = U.card + m := by
      have hcongr : Fintype.card S_fin = Fintype.card (U ⊕ Fin m) := by
        refine Fintype.card_congr ?_
        exact
          { toFun := fun x =>
              match hx : x.1 with
              | Sum.inl v => Sum.inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ x.2⟩⟩
              | Sum.inr a => Sum.inr a
            invFun := fun y =>
              match y with
              | Sum.inl v => ⟨Sum.inl v.1, (Finset.mem_filter.mp v.2).2⟩
              | Sum.inr a => ⟨Sum.inr a, hapices a⟩
            left_inv := fun x => by
              rcases x with ⟨x1, hx1⟩
              cases x1 <;> rfl
            right_inv := fun y => by
              cases y <;> rfl }
      simpa [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using hcongr
    have hS_ncard : S'.ncard = U.card + m := by
      rw [← hS_coe, Set.ncard_coe_finset, hS_card]
    have hodd_iso : oddCompCard H' S_fin = oddCompCard H U := by
      unfold oddCompCard
      exact oddCompCard_congr_iso (delGraph_apexJoin_iso H m S_fin hapices)
    have hlt : U.card + m < oddCompCard H U := by
      rw [← hS_ncard, ← hodd_iso]
      unfold oddCompCard delGraph
      rw [hS_coe]
      exact hviol
    have hmod : oddCompCard H U % 2 = (U.card + m) % 2 := by
      have h1 := oddCompCard_mod_two_of_even H' S_fin heven
      rw [hodd_iso, hS_card] at h1
      exact h1
    have hge_odd : U.card + m + 2 ≤ oddCompCard H U := by omega
    have hle_tb := (matchingNumber_le_tutteBerge H U).2
    have hdec := card_verts_eq_tutteBerge_decomp H U
    refine ⟨U, ?_, ?_⟩ <;> omega

#print axioms tutte_berge_exists


end

end KGen
