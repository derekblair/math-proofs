import Mathlib
open scoped BigOperators
namespace BipartiteWeakSaturation
def moment (d : ℕ) (a : ℚ) : Fin d → ℚ := fun k => a ^ k.val
lemma moment_independent_fin {d : ℕ} (a : Fin d → ℚ) (ha : Function.Injective a) :
    LinearIndependent ℚ (fun i => moment d (a i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hh : ∀ k : Fin d, ∑ j, g j * a j ^ k.val = 0 := by
    intro k
    have hhg := congrArg (fun f : Fin d → ℚ => f k) hg
    simpa [moment, Finset.sum_apply, smul_eq_mul] using hhg
  have hz : g = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha hh
  intro i
  simp [hz]

lemma moment_independent_card {I : Type*} [Fintype I] {d : ℕ}
    (a : I → ℚ) (ha : Function.Injective a) (hcard : Fintype.card I = d) :
    LinearIndependent ℚ (fun i => moment d (a i)) := by
  let e := Fintype.equivFinOfCardEq hcard
  have hh : Function.Injective (a ∘ e.symm) := ha.comp e.symm.injective
  have hli := (moment_independent_fin (a ∘ e.symm) hh).comp e e.injective
  simpa [Function.comp_def] using hli

lemma moment_relation_all_nonzero {I : Type*} [Fintype I] {d : ℕ}
    (a : I → ℚ) (ha : Function.Injective a) (hcard : Fintype.card I = d+1) :
    ∃ c : I → ℚ, (∑ i, c i • moment d (a i)) = 0 ∧ ∀ i, c i ≠ 0 := by
  classical
  have hnli : ¬ LinearIndependent ℚ (fun i => moment d (a i)) := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, hcard] at hh
    omega
  obtain ⟨c, hc, hne⟩ := Fintype.not_linearIndependent_iff.mp hnli
  refine ⟨c, hc, ?_⟩
  intro i hi
  let J := (Finset.univ : Finset I).erase i
  have hj : J.card = d := by simp [J, Finset.card_erase_of_mem, hcard]
  have hli : LinearIndependent ℚ (fun j : J => moment d (a j)) :=
    moment_independent_card (a ∘ Subtype.val) (ha.comp Subtype.val_injective)
      (by simpa using hj)
  have hsum : (∑ j : J, c j • moment d (a j)) = 0 := by
    have hconv : (∑ j : J, c j • moment d (a j)) = ∑ j ∈ J, c j • moment d (a j) :=
      Finset.sum_coe_sort J (fun j : I => c j • moment d (a j))
    rw [hconv]
    have hh := Finset.sum_erase_add (Finset.univ : Finset I)
      (fun j => c j • moment d (a j)) (Finset.mem_univ i)
    rw [hi, zero_smul, add_zero] at hh
    exact hh.trans hc
  have hh := Fintype.linearIndependent_iff.mp hli (fun j => c j) hsum
  obtain ⟨k, hk⟩ := hne
  by_cases hki : k = i
  · exact hk (hki ▸ hi)
  · exact hk (hh ⟨k, by simp [J, hki]⟩)
#print axioms moment_independent_fin
#print axioms moment_independent_card
#print axioms moment_relation_all_nonzero

lemma rat_fin_injective (n : ℕ) : Function.Injective (fun i : Fin n => (i.val : ℚ)) := by
  intro i j h
  apply Fin.ext
  change (i.val : ℚ) = (j.val : ℚ) at h
  exact_mod_cast h

noncomputable def anchorBasis (d : ℕ) (hd : 0 < d) :
    Module.Basis (Fin d) ℚ (Fin d → ℚ) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hli := moment_independent_fin (fun i : Fin d => (i.val : ℚ)) (rat_fin_injective d)
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
  exact Module.Basis.mk hli (le_of_eq hspan.symm)

noncomputable def coords (d : ℕ) (hd : 0<d) {n : ℕ} (u : Fin n) :
    Fin d → ℚ := (anchorBasis d hd).equivFun (moment d (u.val : ℚ))

lemma anchor_coords {d n : ℕ} (hd : 0<d) (hle : d ≤ n) (i k : Fin d) :
    coords d hd (Fin.castLE hle i) k = if i = k then 1 else 0 := by
  unfold coords
  have h : anchorBasis d hd i = moment d (i.val : ℚ) := by
    unfold anchorBasis
    simp [Module.Basis.mk_apply]
  change (anchorBasis d hd).equivFun (moment d (i.val : ℚ)) k = _
  rw [← h]
  exact Module.Basis.equivFun_self _ _ _


open scoped Sym2
abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

def edgeOf {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  ⟨s(u,v), by simpa using h⟩

lemma edge_lt {n : ℕ} (e : Edge n) : e.val.inf < e.val.sup := by
  have h := e.property
  obtain ⟨x,y⟩ := e
  induction x using Sym2.ind with
  | _ a b =>
    simp only [Sym2.inf_mk, Sym2.sup_mk] at *
    rcases lt_or_gt_of_ne (by simpa using y : a ≠ b) with hab | hba
    · simpa [min_eq_left hab.le, max_eq_right hab.le] using hab
    · simpa [min_eq_right hba.le, max_eq_left hba.le] using hba

noncomputable def edgeVec (d : ℕ) (hd : 0<d) {n : ℕ} (e : Edge n) : Edge d → ℚ :=
  fun j =>
    ((e.val.sup.val : ℚ) - (e.val.inf.val : ℚ)) *
      (coords d hd e.val.inf j.val.inf * coords d hd e.val.sup j.val.sup -
       coords d hd e.val.inf j.val.sup * coords d hd e.val.sup j.val.inf)

lemma edgeVec_pair (d : ℕ) (hd : 0<d) {n : ℕ}
    (u v : Fin n) (h : u ≠ v) (j : Edge d) :
    edgeVec d hd (edgeOf u v h) j =
      ((v.val : ℚ) - (u.val : ℚ)) *
        (coords d hd u j.val.inf * coords d hd v j.val.sup -
         coords d hd u j.val.sup * coords d hd v j.val.inf) := by
  rcases le_total u v with huv | hvu
  · simp [edgeVec, edgeOf, Sym2.inf_mk, Sym2.sup_mk, min_eq_left huv, max_eq_right huv]
  · simp [edgeVec, edgeOf, Sym2.inf_mk, Sym2.sup_mk, min_eq_right hvu, max_eq_left hvu]
    ring


def anchorEdge {d n : ℕ} (hle : d ≤ n) (e : Edge d) : Edge n :=
  edgeOf (Fin.castLE hle e.val.inf) (Fin.castLE hle e.val.sup)
    (by intro h; apply (edge_lt e).ne; exact Fin.ext (by simpa using congrArg (fun z : Fin n => z.val) h))

lemma anchor_feature {d n : ℕ} (hd : 0<d) (hle : d ≤ n) (e j : Edge d) :
    edgeVec d hd (anchorEdge hle e) j =
      if e = j then ((e.val.sup.val : ℚ) - (e.val.inf.val : ℚ)) else 0 := by
  classical
  unfold anchorEdge
  rw [edgeVec_pair]
  simp only [anchor_coords, Fin.val_castLE]
  by_cases h : e = j
  · subst j
    simp [(edge_lt e).ne, (edge_lt e).ne.symm]
  · have hn : ¬ (e.val.inf = j.val.inf ∧ e.val.sup = j.val.sup) := by
      intro hh
      exact h (Subtype.ext ((Sym2.inf_eq_inf_and_sup_eq_sup).mp hh))
    have hs : ¬ (e.val.inf = j.val.sup ∧ e.val.sup = j.val.inf) := by
      intro hh
      have he := edge_lt e
      rw [hh.1, hh.2] at he
      exact (not_lt_of_ge (edge_lt j).le) he
    split_ifs <;> simp_all


lemma full_edge_span {d n : ℕ} (hd : 0<d) (hle : d ≤ n) :
    Submodule.span ℚ (Set.range (edgeVec d hd : Edge n → Edge d → ℚ)) = ⊤ := by
  classical
  let W := Submodule.span ℚ (Set.range (edgeVec d hd : Edge n → Edge d → ℚ))
  have hs : Set.range (Pi.basisFun ℚ (Edge d)) ⊆ W := by
    rintro _ ⟨e, rfl⟩
    let a : ℚ := (e.val.sup.val : ℚ) - (e.val.inf.val : ℚ)
    have ha : a ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      exact (edge_lt e).ne ((rat_fin_injective d h).symm)
    have hv : edgeVec d hd (anchorEdge hle e) ∈ W :=
      Submodule.subset_span ⟨anchorEdge hle e, rfl⟩
    have he : edgeVec d hd (anchorEdge hle e) = a • Pi.basisFun ℚ (Edge d) e := by
      ext j
      rw [anchor_feature, Pi.basisFun_apply]
      by_cases h : e = j
      · subst j
        simp [a]
      · simp [h, Ne.symm h, a]
    rw [he] at hv
    have hh := W.smul_mem a⁻¹ hv
    simpa [smul_smul, ha] using hh
  apply top_unique
  rw [← (Pi.basisFun ℚ (Edge d)).span_eq]
  exact Submodule.span_le.2 hs

#print axioms anchor_feature
#print axioms full_edge_span

def cutVtx {n : ℕ} (A B : Finset (Fin n)) : (↥A ⊕ ↥B) → Fin n :=
  Sum.elim Subtype.val Subtype.val

lemma cutVtx_injective {n : ℕ} (A B : Finset (Fin n)) (hAB : Disjoint A B) :
    Function.Injective (cutVtx A B) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      exact congrArg Sum.inl (Subtype.ext h)
    | inr b =>
      exfalso
      change (a.val : Fin n) = b.val at h
      apply (Finset.disjoint_left.mp hAB) a.property
      rw [h]
      exact b.property
  | inr a =>
    cases y with
    | inl b =>
      exfalso
      change (a.val : Fin n) = b.val at h
      apply (Finset.disjoint_left.mp hAB) b.property
      rw [← h]
      exact a.property
    | inr b =>
      exact congrArg Sum.inr (Subtype.ext h)

lemma cut_coefficients {n d : ℕ} (hd : 0<d) (A B : Finset (Fin n))
    (hAB : Disjoint A B) (hc : A.card + B.card = d+1) :
    ∃ ca : A → ℚ, ∃ cb : B → ℚ,
      (∀ a, ca a ≠ 0) ∧ (∀ b, cb b ≠ 0) ∧
      ∀ k : Fin d, (∑ a : A, ca a * coords d hd (a : Fin n) k) +
        (∑ b : B, cb b * coords d hd (b : Fin n) k) = 0 := by
  classical
  let label : (↥A ⊕ ↥B) → ℚ := fun i => ((cutVtx A B i).val : ℚ)
  have hinj : Function.Injective label :=
    (rat_fin_injective n).comp (cutVtx_injective A B hAB)
  have hcard : Fintype.card (↥A ⊕ ↥B) = d+1 := by simpa using hc
  obtain ⟨c, hsum, hnonzero⟩ := moment_relation_all_nonzero label hinj hcard
  let ca : A → ℚ := fun a => c (Sum.inl a)
  let cb : B → ℚ := fun b => c (Sum.inr b)
  refine ⟨ca, cb, fun a => hnonzero _, fun b => hnonzero _, ?_⟩
  have hsum' : (∑ i : ↥A ⊕ ↥B, c i • coords d hd (cutVtx A B i)) = 0 := by
    have h := congrArg (anchorBasis d hd).equivFun hsum
    simpa [coords, label, map_sum, map_smul] using h
  intro k
  have h := congrArg (fun v : Fin d → ℚ => v k) hsum'
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, cutVtx, ca, cb] using h

def cutEdge {n : ℕ} (A B : Finset (Fin n)) (hAB : Disjoint A B) (p : ↥A × ↥B) : Edge n :=
    edgeOf p.1 p.2 (by intro h; exact (Finset.disjoint_left.mp hAB) p.1.property (h ▸ p.2.property))

lemma cutEdge_injective {n : ℕ} (A B : Finset (Fin n)) (hAB : Disjoint A B) :
    Function.Injective (cutEdge A B hAB) := by
  intro p q he
  have h := Sym2.eq_iff.mp (congrArg Subtype.val he)
  rcases h with h | h
  · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · exfalso
    exact (Finset.disjoint_left.mp hAB) p.1.property (h.1 ▸ q.2.property)

#print axioms cut_coefficients
#print axioms cutEdge_injective

lemma cut_vector_relation {n d : ℕ} (hd : 0<d) (A B : Finset (Fin n))
    (hAB : Disjoint A B) (hc : A.card + B.card = d+1) :
    ∃ c : (↥A × ↥B) → ℚ, (∀ p, c p ≠ 0) ∧
      (∑ p, c p • edgeVec d hd (cutEdge A B hAB p)) = 0 := by
  classical
  obtain ⟨ca, cb, hca, hcb, hsum⟩ := cut_coefficients hd A B hAB hc
  have hden (a : A) (b : B) : (b.val.val : ℚ) - (a.val.val : ℚ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hh
    have he := rat_fin_injective n hh
    exact (Finset.disjoint_left.mp hAB) a.property (he ▸ b.property)
  let c : ↥A × ↥B → ℚ := fun p =>
    ca p.1 * cb p.2 / ((p.2.val.val : ℚ) - (p.1.val.val : ℚ))
  refine ⟨c, fun p => div_ne_zero (mul_ne_zero (hca _) (hcb _)) (hden _ _), ?_⟩
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  calc
    _ = ∑ a : A, ∑ b : B,
        ((ca a * coords d hd (a : Fin n) j.val.inf) *
           (cb b * coords d hd (b : Fin n) j.val.sup) -
         (ca a * coords d hd (a : Fin n) j.val.sup) *
           (cb b * coords d hd (b : Fin n) j.val.inf)) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      dsimp [c, cutEdge]
      rw [edgeVec_pair]
      field_simp [hden a b]
    _ = (∑ a : A, ca a * coords d hd (a : Fin n) j.val.inf) *
        (∑ b : B, cb b * coords d hd (b : Fin n) j.val.sup) -
        (∑ a : A, ca a * coords d hd (a : Fin n) j.val.sup) *
        (∑ b : B, cb b * coords d hd (b : Fin n) j.val.inf) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 0 := by
      have h1 := hsum j.val.inf
      have h2 := hsum j.val.sup
      have h1' : (∑ b : B, cb b * coords d hd (b : Fin n) j.val.inf) =
         -(∑ a : A, ca a * coords d hd (a : Fin n) j.val.inf) := by linear_combination h1
      have h2' : (∑ b : B, cb b * coords d hd (b : Fin n) j.val.sup) =
         -(∑ a : A, ca a * coords d hd (a : Fin n) j.val.sup) := by linear_combination h2
      rw [h1',h2']
      ring

#print axioms cut_vector_relation

lemma force_cut {n d : ℕ} (hd : 0<d) (A B : Finset (Fin n)) (hAB : Disjoint A B)
    (hc : A.card+B.card=d+1) (E : Finset (Edge n)) (p : ↥A × ↥B)
    (hother : ∀ q, q ≠ p → cutEdge A B hAB q ∈ E) :
    edgeVec d hd (cutEdge A B hAB p) ∈
      Submodule.span ℚ ((edgeVec d hd) '' (↑E : Set (Edge n))) := by
  classical
  obtain ⟨c, hnonzero, hsum⟩ := cut_vector_relation hd A B hAB hc
  let W : Submodule ℚ (Edge d → ℚ) :=
    Submodule.span ℚ ((edgeVec d hd) '' (↑E : Set (Edge n)))
  have hrest : (∑ q ∈ (Finset.univ : Finset (↥A × ↥B)).erase p,
      c q • edgeVec d hd (cutEdge A B hAB q)) ∈ W := by
    apply Submodule.sum_mem
    intro q hq
    apply W.smul_mem
    apply Submodule.subset_span
    exact ⟨cutEdge A B hAB q, hother q (Finset.mem_erase.mp hq).1, rfl⟩
  let r : Edge d → ℚ := ∑ q ∈ (Finset.univ : Finset (↥A × ↥B)).erase p,
      c q • edgeVec d hd (cutEdge A B hAB q)
  have heq : r + c p • edgeVec d hd (cutEdge A B hAB p) = 0 := by
    dsimp [r]
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    exact hsum
  have hv : c p • edgeVec d hd (cutEdge A B hAB p) = -r := by
    calc
      _ = (r + c p • edgeVec d hd (cutEdge A B hAB p)) - r := by abel
      _ = -r := by rw [heq, zero_sub]
  have hvW : c p • edgeVec d hd (cutEdge A B hAB p) ∈ W := by
    rw [hv]
    exact W.neg_mem hrest
  have h := W.smul_mem (c p)⁻¹ hvW
  change edgeVec d hd (cutEdge A B hAB p) ∈ W
  simpa [smul_smul, hnonzero p] using h

inductive WeakReach (n s t : ℕ) (S : Finset (Edge n)) : Finset (Edge n) → Prop where
  | base : WeakReach n s t S S
  | add (E : Finset (Edge n)) (A B : Finset (Fin n)) (hAB : Disjoint A B)
      (ha : A.card=s) (hb : B.card=t) (p : ↥A × ↥B)
      (hmissing : cutEdge A B hAB p ∉ E)
      (hother : ∀ q, q ≠ p → cutEdge A B hAB q ∈ E)
      (prev : WeakReach n s t S E) :
      WeakReach n s t S (insert (cutEdge A B hAB p) E)

lemma weakReach_span {n s t d : ℕ} (hd : 0<d) (hcard : s+t=d+1)
    {S T : Finset (Edge n)} (h : WeakReach n s t S T) :
    Submodule.span ℚ ((edgeVec d hd) '' (↑T : Set (Edge n))) ≤
    Submodule.span ℚ ((edgeVec d hd) '' (↑S : Set (Edge n))) := by
  classical
  induction h with
  | base => exact le_rfl
  | add E A B hAB ha hb p hm ho prev ih =>
    apply le_trans _ ih
    apply Submodule.span_le.2
    rintro v ⟨e, he, rfl⟩
    rcases Finset.mem_insert.mp he with rfl | he
    · exact force_cut hd A B hAB (by rw [ha,hb,hcard]) E p ho
    · exact Submodule.subset_span ⟨e, he, rfl⟩

theorem weak_saturation_lower_bound {n s t : ℕ} (hs : 0<s) (ht : 0<t) (hn : s+t≤n)
    (S : Finset (Edge n)) (h : WeakReach n s t S Finset.univ) :
    Nat.choose (s+t-1) 2 ≤ S.card := by
  classical
  let d := s+t-1
  have hd : 0<d := by dsimp [d]; omega
  have hle : d≤n := by dsimp [d]; omega
  have hcard : s+t=d+1 := by dsimp [d]; omega
  let v : Edge n → Edge d → ℚ := edgeVec d hd
  have hspan := weakReach_span hd hcard h
  have hfull : Submodule.span ℚ (v '' (↑S : Set (Edge n))) = ⊤ := by
    apply top_unique
    rw [← full_edge_span hd hle]
    simpa [v, Set.image_univ] using hspan
  have hfin := finrank_span_finset_le_card (R := ℚ) (S.image v)
  change Module.finrank ℚ (Submodule.span ℚ (↑(S.image v) : Set (Edge d → ℚ))) ≤ _ at hfin
  rw [Finset.coe_image, hfull, finrank_top, Module.finrank_pi, Sym2.card_subtype_not_diag,
    Fintype.card_fin] at hfin
  exact hfin.trans Finset.card_image_le

theorem explicit_impossible {S : Finset (Edge 17)}
    (h : WeakReach 17 3 12 S Finset.univ) : ¬ S.card ≤ 89 := by
  have hh := weak_saturation_lower_bound (n:=17) (s:=3) (t:=12)
    (by decide) (by decide) (by decide) S h
  have h91 : Nat.choose (3+12-1) 2 = 91 := by decide
  rw [h91] at hh
  omega

#print axioms force_cut
#print axioms weakReach_span
#print axioms weak_saturation_lower_bound
#print axioms explicit_impossible

lemma WeakReach.trans {n s t : ℕ} {S T U : Finset (Edge n)}
    (hST : WeakReach n s t S T) (hTU : WeakReach n s t T U) :
    WeakReach n s t S U := by
  induction hTU with
  | base => exact hST
  | add E A B hAB ha hb p hm ho prev ih =>
    exact WeakReach.add E A B hAB ha hb p hm ho ih

def ReachCard (n s t k : ℕ) : Prop :=
  ∃ S : Finset (Edge n), S.card = k ∧ WeakReach n s t S Finset.univ

lemma existsReachCard (n s t : ℕ) : ∃ k, ReachCard n s t k :=
  ⟨(Finset.univ : Finset (Edge n)).card, Finset.univ, rfl, WeakReach.base⟩

noncomputable def wsat (n s t : ℕ) : ℕ := by
  classical
  exact Nat.find (existsReachCard n s t)

lemma wsat_spec (n s t : ℕ) : ReachCard n s t (wsat n s t) := by
  classical
  exact Nat.find_spec (existsReachCard n s t)

lemma wsat_le_of_reach {n s t : ℕ} (S : Finset (Edge n)) (h : WeakReach n s t S Finset.univ) :
    wsat n s t ≤ S.card := by
  classical
  exact Nat.find_min' (existsReachCard n s t) ⟨S, rfl, h⟩

def CopyFree (n s t : ℕ) (S : Finset (Edge n)) : Prop :=
  ∀ (A B : Finset (Fin n)) (hAB : Disjoint A B), A.card=s → B.card=t →
    ¬ (∀ p : ↥A × ↥B, cutEdge A B hAB p ∈ S)

lemma wsat_attained_copyFree {n s t : ℕ} (hs : 0<s) (ht : 0<t) :
    ∃ S : Finset (Edge n), S.card = wsat n s t ∧
      WeakReach n s t S Finset.univ ∧ CopyFree n s t S := by
  classical
  obtain ⟨S, hS, hreach⟩ := wsat_spec n s t
  refine ⟨S, hS, hreach, ?_⟩
  intro A B hAB ha hb hcomplete
  have ha' : A.Nonempty := Finset.card_pos.mp (by omega)
  have hb' : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ham⟩ := ha'
  obtain ⟨b, hbm⟩ := hb'
  let p : ↥A × ↥B := (⟨a,ham⟩,⟨b,hbm⟩)
  let e := cutEdge A B hAB p
  have he : e ∈ S := hcomplete p
  let R := S.erase e
  have hm : cutEdge A B hAB p ∉ R := by simp [R,e]
  have ho : ∀ q, q ≠ p → cutEdge A B hAB q ∈ R := by
    intro q hq
    apply Finset.mem_erase.mpr
    exact ⟨fun h => hq (cutEdge_injective A B hAB h), hcomplete q⟩
  have hstep : WeakReach n s t R (insert e R) :=
    WeakReach.add R A B hAB ha hb p hm ho WeakReach.base
  have hstep' : WeakReach n s t R S := by
    simpa [R, Finset.insert_erase he] using hstep
  have hR := wsat_le_of_reach R (hstep'.trans hreach)
  have hcard : R.card = S.card - 1 := Finset.card_erase_of_mem he
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨e, he⟩
  omega

theorem wsat_lower_bound {n s t : ℕ} (hs : 0<s) (ht : 0<t) (hn : s+t≤n) :
    Nat.choose (s+t-1) 2 ≤ wsat n s t := by
  obtain ⟨S, hS, hreach⟩ := wsat_spec n s t
  rw [← hS]
  exact weak_saturation_lower_bound hs ht hn S hreach

theorem theorem13_upper_false : ¬ wsat 17 3 12 ≤ 89 := by
  have hh := wsat_lower_bound (n:=17) (s:=3) (t:=12)
    (by decide) (by decide) (by decide)
  have h91 : Nat.choose (3+12-1) 2=91 := by decide
  rw [h91] at hh
  omega

lemma choose_two_shift_three (t : ℕ) :
    Nat.choose (t+5) 2 = Nat.choose (t+2) 2 + 3*t+9 := by
  have h1 := Nat.choose_succ_succ (t+2) 1
  have h2 := Nat.choose_succ_succ (t+3) 1
  have h3 := Nat.choose_succ_succ (t+4) 1
  change Nat.choose (t+3) 2 = Nat.choose (t+2) 1 + Nat.choose (t+2) 2 at h1
  change Nat.choose (t+4) 2 = Nat.choose (t+3) 1 + Nat.choose (t+3) 2 at h2
  change Nat.choose (t+5) 2 = Nat.choose (t+4) 1 + Nat.choose (t+4) 2 at h3
  simp only [Nat.choose_one_right] at h1 h2 h3
  omega

theorem conjecture61_false :
    ¬ ∃ C : ℕ, ∀ t : ℕ, 5≤t →
      |((wsat (t+5) 3 t : ℕ) : ℤ) -
        (Nat.choose (t+5) 2 : ℤ) + 2*(3+(t : ℤ))+2*(t : ℤ)| ≤ 2*(C : ℤ) := by
  rintro ⟨C,h⟩
  let t := 2*C+5
  have ht : 5≤t := by dsimp [t]; omega
  have hlow := wsat_lower_bound (n:=t+5) (s:=3) (t:=t) (by decide) (by omega) (by omega)
  have hlow' : (t+2).choose 2 ≤ wsat (t+5) 3 t := by
    have he : 3+t-1=t+2 := by omega
    rw [he] at hlow
    exact hlow
  have hdelta := choose_two_shift_three t
  have hlowZ : ((t+2).choose 2 : ℤ) ≤ (wsat (t+5) 3 t : ℤ) := by exact_mod_cast hlow'
  have hdeltaZ : (Nat.choose (t+5) 2 : ℤ) =
      (Nat.choose (t+2) 2 : ℤ) + 3*(t:ℤ)+9 := by exact_mod_cast hdelta
  have hu := (abs_le.mp (h t ht)).2
  rw [hdeltaZ] at hu
  dsimp [t] at *
  omega

#print axioms wsat_attained_copyFree
#print axioms wsat_lower_bound
#print axioms theorem13_upper_false
#print axioms conjecture61_false
end BipartiteWeakSaturation
