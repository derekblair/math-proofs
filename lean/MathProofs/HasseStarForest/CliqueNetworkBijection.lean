import MathProofs.HasseStarForest.CliqueNetwork

/-!
# The conserving subsets of the injector network are exactly the multicolored cliques

This is the combinatorial half of §1 of the written reduction.  A subset `S` of the items of a
`Network` *conserves* when it carries the prescribed supply `T` across every cut; by
`Cut.exact_load_iff` that is the source supply together with conservation of size at every
internal node.  The main theorem `signedCount_eq` reads the signed count of the conserving
subsets:

* `injector_nf`: in a conserving subset the source item is selected and every injector passes
  on exactly one real edge and exactly one carry (`SerialFlowConservation.injector_normal_form`);
  the carries are the residuals `U` minus the payloads of the edges chosen so far
  (`SerialFlowConservation.path_prefix`).
* `pair_nf`: the pair node of an injector passes its incoming edge on to exactly one candidate of
  either color, the endpoints of the edge (`SerialFlowConservation.pair_role_one_of_pointwise`).
* `color_nf`: the color node selects exactly one candidate, and every endpoint of a selected
  edge incident with the color has that candidate's code (`SerialFlowConservation.color_selector_one`,
  `color_roles_extract`, `SelectableFlowMoments.encoded_moments_constant`); the codes are
  injective, so the endpoints are the candidate.
* `conserves_eq_subsetOf`: so `S` is the subset `subsetOf v` of a multicolored clique `v`, and
  conversely `subsetOf v` conserves for every multicolored clique (`subsetOf_conserves`).
* Every conserving subset has `4m + k + 1` items (`card_conserves`), and `subsetOf` is injective
  on the cliques, so `signedCount = (-1) ^ (4m + k + 1) * #cliques` (`signedCount_eq`).
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut SerialFlowConservation

/-! ### The carries entering the injectors -/

section Carry

variable {k : ℕ} {G : PartiteGraph k} {sh : Shape k G}

/-- The carries entering the injectors, indexed by `t : Fin (m + 1)`: the source item enters the
first injector, the carries out of injector `a` enter injector `a + 1`. -/
noncomputable def carr (S : Finset (Item k G sh)) : Fin (sh.m + 1) → Finset (Fin (sh.U + 1)) :=
  Fin.cases (if Item.source ∈ S then {Fin.last sh.U} else ∅) (fun a => carries S a)

/-- Their total payload. -/
noncomputable def Qsum (S : Finset (Item k G sh)) (t : Fin (sh.m + 1)) : ℕ := ∑ c ∈ carr S t, (c : ℕ)

theorem carr_zero (S : Finset (Item k G sh)) :
    carr S 0 = if Item.source ∈ S then {Fin.last sh.U} else ∅ := rfl

theorem carr_succ (S : Finset (Item k G sh)) (a : Fin sh.m) :
    carr S a.succ = carries S a := rfl

theorem Qsum_succ (S : Finset (Item k G sh)) (a : Fin sh.m) :
    Qsum S a.succ = ∑ q ∈ carries S a, (q : ℕ) := by
  rw [Qsum, carr_succ]

/-- The same, indexed by a natural number. -/
noncomputable def carrN (S : Finset (Item k G sh)) (t : ℕ) : Finset (Fin (sh.U + 1)) :=
  carr S ⟨t % (sh.m + 1), Nat.mod_lt _ (Nat.succ_pos sh.m)⟩

theorem carrN_eq (S : Finset (Item k G sh)) {t : ℕ} (h : t < sh.m + 1) :
    carrN S t = carr S ⟨t, h⟩ := by
  unfold carrN
  exact congrArg (carr S) (Fin.ext (Nat.mod_eq_of_lt h))

/-- The total payload of the carries entering injector `t`, indexed by a natural number. -/
noncomputable def QN (S : Finset (Item k G sh)) (t : ℕ) : ℕ := ∑ c ∈ carrN S t, (c : ℕ)

theorem QN_eq (S : Finset (Item k G sh)) {t : ℕ} (h : t < sh.m + 1) :
    QN S t = Qsum S ⟨t, h⟩ := by
  rw [QN, carrN_eq S h]
  rfl

theorem carrN_zero (S : Finset (Item k G sh)) : carrN S 0 = carr S 0 := by
  rw [carrN_eq S (Nat.succ_pos sh.m)]
  rfl

theorem carrN_castSucc (S : Finset (Item k G sh)) (a : Fin sh.m) :
    carrN S a.val = carr S (Fin.castSucc a) :=
  carrN_eq S (by omega)

theorem carrN_succ (S : Finset (Item k G sh)) (a : Fin sh.m) :
    carrN S (a.val + 1) = carr S a.succ :=
  carrN_eq S (by omega)

theorem castSucc_eq (a : Fin sh.m) : (Fin.castSucc a : Fin (sh.m + 1)) = ⟨a.val, by omega⟩ := rfl

theorem succ_eq (a : Fin sh.m) : (a.succ : Fin (sh.m + 1)) = ⟨a.val + 1, by omega⟩ := rfl

theorem QN_zero (S : Finset (Item k G sh)) : QN S 0 = Qsum S 0 := by
  rw [QN, carrN_zero]
  rfl

theorem QN_castSucc (S : Finset (Item k G sh)) (a : Fin sh.m) :
    QN S a.val = Qsum S (Fin.castSucc a) := by
  rw [QN, carrN_castSucc]
  rfl

theorem QN_succ (S : Finset (Item k G sh)) (a : Fin sh.m) :
    QN S (a.val + 1) = Qsum S a.succ := by
  rw [QN, carrN_succ]
  rfl

/-- The real edges selected at injector `a`, as items. -/
noncomputable def edgesN (S : Finset (Item k G sh)) (a : ℕ) : Finset (Item k G sh) :=
  if h : a < sh.m then (edgeSel S ⟨a, h⟩).image (Item.edge ⟨a, h⟩) else ∅

/-- All the real edges available to injector `a`, as items. -/
noncomputable def domainN (sh : Shape k G) (a : ℕ) : Finset (Item k G sh) :=
  if h : a < sh.m then (Finset.univ : Finset (Edge sh ⟨a, h⟩)).image (Item.edge ⟨a, h⟩) else ∅

theorem edgesN_eq (S : Finset (Item k G sh)) {a : ℕ} (h : a < sh.m) :
    edgesN S a = (edgeSel S ⟨a, h⟩).image (Item.edge ⟨a, h⟩) := dite_eq_left h

theorem domainN_eq (sh : Shape k G) {a : ℕ} (h : a < sh.m) :
    domainN sh a = (Finset.univ : Finset (Edge sh ⟨a, h⟩)).image (Item.edge ⟨a, h⟩) := dite_eq_left h

theorem sum_edgesN {M : Type*} [AddCommMonoid M] (S : Finset (Item k G sh)) {a : ℕ} (h : a < sh.m)
    (f : Item k G sh → M) :
    ∑ e ∈ edgesN S a, f e = ∑ xy ∈ edgeSel S ⟨a, h⟩, f (Item.edge ⟨a, h⟩ xy) := by
  rw [edgesN_eq S h, Finset.sum_image (fun x _ y _ h' => edge_injective sh _ h')]

theorem card_edgesN (S : Finset (Item k G sh)) {a : ℕ} (h : a < sh.m) :
    (edgesN S a).card = (edgeSel S ⟨a, h⟩).card := by
  rw [edgesN_eq S h, Finset.card_image_of_injective _ (edge_injective sh _)]

theorem edgesN_subset_domainN (S : Finset (Item k G sh)) {a : ℕ} (h : a < sh.m) :
    edgesN S a ⊆ domainN sh a := by
  rw [edgesN_eq S h, domainN_eq sh h]
  exact Finset.image_subset_image (Finset.subset_univ _)

theorem card_domainN (sh : Shape k G) {a : ℕ} (h : a < sh.m) :
    (domainN sh a).card = Fintype.card (Edge sh ⟨a, h⟩) := by
  rw [domainN_eq sh h, Finset.card_image_of_injective _ (edge_injective sh _), Finset.card_univ]

end Carry

/-! ### Bounds, and the node balances of a conserving subset -/

/-! ### The subset of items that a multicolored clique selects -/

section Cliques

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

/-- The real edge that the clique `v` selects at injector `a`. -/
def edgeOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) : Edge net.toShape a :=
  ⟨(v (leftC net.toShape a), v (rightC net.toShape a)), hv _ _ (leftC_lt_rightC net.toShape a)⟩

/-- Its payload. -/
def edgePay (v : ∀ i, G.V i) (a : Fin net.m) : ℕ :=
  codeOf G net.B (v (leftC net.toShape a)) + net.C * codeOf G net.B (v (rightC net.toShape a))

/-- The same, indexed by a natural number (zero beyond the last injector). -/
def edgePayN (v : ∀ i, G.V i) (a : ℕ) : ℕ :=
  if h : a < net.m then edgePay net v ⟨a, h⟩ else 0

theorem edgePayN_lt (v : ∀ i, G.V i) (a : Fin net.m) :
    edgePayN net v a.val = edgePay net v a := dite_eq_left a.isLt

theorem edgePay_le (v : ∀ i, G.V i) (a : Fin net.m) :
    edgePay net v a ≤ (1 + net.C) * Amax G net.B := by
  have h1 := codeOf_le G net.B (v (leftC net.toShape a))
  have h2 := codeOf_le G net.B (v (rightC net.toShape a))
  have h3 := Nat.mul_le_mul_left net.C h2
  unfold edgePay
  calc
    _ ≤ Amax G net.B + net.C * Amax G net.B := by omega
    _ = (1 + net.C) * Amax G net.B := by ring

theorem sum_edgePayN_le_U (v : ∀ i, G.V i) (t : ℕ) :
    ∑ i ∈ Finset.range t, edgePayN net v i ≤ net.U := by
  classical
  refine le_trans ?_ net.hU
  calc
    _ ≤ ∑ i ∈ Finset.range t, if i < net.m then (1 + net.C) * Amax G net.B else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i < net.m
      · simp only [edgePayN, hi, dite_true]
        exact edgePay_le net v ⟨i, hi⟩
      · simp only [edgePayN, hi, dite_false]
        simp
    _ = ((Finset.range t).filter (fun i => i < net.m)).card * ((1 + net.C) * Amax G net.B) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ net.m * ((1 + net.C) * Amax G net.B) := by
      refine Nat.mul_le_mul_right _ ?_
      refine le_trans (Finset.card_le_card fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) ?_
      simp
    _ = net.m * (1 + net.C) * Amax G net.B := by ring

/-- The carry leaving injector `a`: `U` minus the payloads of the edges chosen at the injectors
`0, …, a`. -/
def residual (v : ∀ i, G.V i) (t : ℕ) : ℕ := net.U - ∑ i ∈ Finset.range t, edgePayN net v i

/-- The label of the carry item leaving injector `a`. -/
def carryOf (v : ∀ i, G.V i) (a : Fin net.m) : Fin (net.U + 1) :=
  ⟨residual net v (a.val + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

/-- The subset of items that the multicolored clique `v` selects. -/
noncomputable def subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) : Finset (net.Item) :=
  insert Item.source
    ((Finset.univ.biUnion fun a : Fin net.m =>
        {Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
          Item.left a (v (leftC net.toShape a)), Item.right a (v (rightC net.toShape a))}) ∪
      Finset.univ.biUnion fun i : Fin k => {Item.sel i (v i)})

@[simp] theorem mem_subsetOf_source : Item.source ∈ subsetOf net v hv := by
  simp [subsetOf]

theorem mem_subsetOf_sel {i : Fin k} {x : G.V i} :
    Item.sel i x ∈ subsetOf net v hv ↔ x = v i := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro (h | (⟨a, h | h | h | h⟩ | ⟨j, hj⟩))
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · injection hj with h1 h2
      all_goals cases h1
      all_goals first | exact h2 | exact eq_of_heq h2
  · rintro rfl
    exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem mem_subsetOf_edge {a : Fin net.m} {xy : Edge net.toShape a} :
    Item.edge a xy ∈ subsetOf net v hv ↔ xy = edgeOf net v hv a := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro (h | (⟨a', h | h | h | h⟩ | ⟨j, hj⟩))
    · exact absurd h (by simp)
    · injection h with h1 h2
      all_goals cases h1
      all_goals first | exact h2 | exact eq_of_heq h2
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr (Or.inl ⟨a, Or.inl rfl⟩)

theorem mem_subsetOf_carry {a : Fin net.m} {r : Fin (net.U + 1)} :
    Item.carry a r ∈ subsetOf net v hv ↔ r = carryOf net v a := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro (h | (⟨a', h | h | h | h⟩ | ⟨j, hj⟩))
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · injection h with h1 h2
      all_goals cases h1
      all_goals first | exact h2 | exact eq_of_heq h2
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr (Or.inl ⟨a, Or.inr (Or.inl rfl)⟩)

theorem mem_subsetOf_left {a : Fin net.m} {x : G.V (leftC net.toShape a)} :
    Item.left a x ∈ subsetOf net v hv ↔ x = v (leftC net.toShape a) := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro (h | (⟨a', h | h | h | h⟩ | ⟨j, hj⟩))
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · injection h with h1 h2
      all_goals cases h1
      all_goals first | exact h2 | exact eq_of_heq h2
    · exact absurd h (by simp)
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr (Or.inl ⟨a, Or.inr (Or.inr (Or.inl rfl))⟩)

theorem mem_subsetOf_right {a : Fin net.m} {y : G.V (rightC net.toShape a)} :
    Item.right a y ∈ subsetOf net v hv ↔ y = v (rightC net.toShape a) := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro (h | (⟨a', h | h | h | h⟩ | ⟨j, hj⟩))
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · injection h with h1 h2
      all_goals cases h1
      all_goals first | exact h2 | exact eq_of_heq h2
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr (Or.inl ⟨a, Or.inr (Or.inr (Or.inr rfl))⟩)

/-- The item families that the clique selects are singletons. -/
theorem edgeSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    edgeSel (subsetOf net v hv) a = {edgeOf net v hv a} := by
  ext xy
  rw [mem_edgeSel, mem_subsetOf_edge, Finset.mem_singleton]

theorem carries_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    carries (subsetOf net v hv) a = {carryOf net v a} := by
  ext r
  rw [mem_carries, mem_subsetOf_carry, Finset.mem_singleton]

theorem leftSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    leftSel (subsetOf net v hv) a = {v (leftC net.toShape a)} := by
  ext x
  rw [mem_leftSel, mem_subsetOf_left, Finset.mem_singleton]

theorem rightSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    rightSel (subsetOf net v hv) a = {v (rightC net.toShape a)} := by
  ext y
  rw [mem_rightSel, mem_subsetOf_right, Finset.mem_singleton]

theorem selSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (i : Fin k) :
    selSel (subsetOf net v hv) i = {v i} := by
  ext x
  rw [mem_selSel, mem_subsetOf_sel, Finset.mem_singleton]

end Cliques

section NormalForm

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

theorem sum_eq_card_mul {ι : Type*} (T : Finset ι) (w : ι → ℕ) (c : ℕ) (h : ∀ i ∈ T, w i = c) :
    ∑ i ∈ T, w i = T.card * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

theorem sum_const_add {ι : Type*} (T : Finset ι) (c : ℕ) (f : ι → ℕ) :
    ∑ a ∈ T, (c + f a) = T.card * c + ∑ a ∈ T, f a := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

theorem W_pos : 0 < net.W := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => Nat.zero_le _) net.hW

theorem T_pos : 0 < net.T := by
  have h : 0 < net.W * (net.H + 2 * net.m) + net.U := Nat.mul_pos (W_pos net) (by have := net.hHm; omega)
  exact_mod_cast h

/-- A family of items carries at most the total payload of all items. -/
theorem sum_family_le_total {ι : Type*} (T : Finset ι) (c : ι → net.Item)
    (hc : Function.Injective c) (g : net.Item → ℕ) :
    ∑ i ∈ T, g (c i) ≤ ∑ e : net.Item, g e :=
  calc
    ∑ i ∈ T, g (c i) = ∑ e ∈ T.image c, g e := (Finset.sum_image (fun x _ y _ h => hc h)).symm
    _ ≤ ∑ e ∈ Finset.univ, g e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem payload_family_lt {ι : Type*} (T : Finset ι) (c : ι → net.Item)
    (hc : Function.Injective c) : ∑ i ∈ T, net.payload (c i) < net.W :=
  lt_of_le_of_lt (sum_family_le_total T c hc (net.payload)) net.hW

theorem payload_lt (T : Finset (net.Item)) : ∑ e ∈ T, net.payload e < net.W :=
  lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.subset_univ T)) net.hW

theorem U_lt_W : net.U < net.W := by
  have h : net.U = ∑ e ∈ ({Item.source} : Finset (net.Item)), net.payload e := by simp
  rw [h]
  exact payload_lt net _

/-- A subset conserves when it carries the supply across every cut. -/
def Conserves (net : Network k G) (S : Finset (net.Item)) : Prop :=
  ∀ t ∈ Finset.range (1 + 2 * net.m + k), Cut.cutLoad (net.src) (net.dst) (net.d) S (t + 1) = net.T

theorem conserve_out_zero {S : Finset (net.Item)} (h : Conserves net S) :
    Cut.outflow (net.src) (net.d) S 0 = net.T :=
  ((Cut.exact_load_iff (forward net.toShape) (net.d) S (net.T) (by omega)).1 h).1

/-- At every internal node, the size leaving `S`'s items equals the size entering it. -/
theorem conserve_node {S : Finset (net.Item)} (h : Conserves net S) {t : ℕ} (h1 : 1 ≤ t)
    (hK : t < 1 + 2 * net.m + k) :
    ∑ e ∈ leave S t, net.d e = ∑ e ∈ enter S t, net.d e := by
  have ho := ((Cut.exact_load_iff (forward net.toShape) (net.d) S (net.T) (by omega)).1 h).2 t h1 hK
  rw [outflow_eq, inflow_eq] at ho
  exact Nat.cast_inj.mp ho

theorem sum_d (T : Finset (net.Item)) :
    ∑ e ∈ T, net.d e = net.W * ∑ e ∈ T, net.tag e + ∑ e ∈ T, net.payload e := by
  simp only [Network.d_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A node balance of sizes splits into its tag half and its payload half. -/
theorem split_d {T₁ T₂ : Finset (net.Item)} (h₁ : ∑ e ∈ T₁, net.payload e < net.W)
    (h₂ : ∑ e ∈ T₂, net.payload e < net.W) (h : ∑ e ∈ T₁, net.d e = ∑ e ∈ T₂, net.d e) :
    (∑ e ∈ T₁, net.tag e = ∑ e ∈ T₂, net.tag e) ∧
      (∑ e ∈ T₁, net.payload e = ∑ e ∈ T₂, net.payload e) := by
  rw [sum_d, sum_d] at h
  exact split_weight h₁ h₂ h

/-- The source item of a conserving subset is selected and carries the supply. -/
theorem source_mem_of_conserves {S : Finset (net.Item)} (h : Conserves net S) :
    Item.source ∈ S ∧ ((net.d Item.source : ℕ) : ℤ) = net.T := by
  have ho := conserve_out_zero net h
  rw [outflow_eq, sum_leave_zero (g := fun e => (net.d e : ℕ))] at ho
  by_cases hsrc : Item.source ∈ S
  · simp only [hsrc, ite_true] at ho
    exact ⟨hsrc, ho⟩
  · simp only [hsrc, ite_false] at ho
    exact absurd ho (by have := T_pos net; simp; linarith)

theorem sum_tag_carries (S : Finset (net.Item)) (a : Fin net.m) :
    ∑ q ∈ carries S a, net.tag (Item.carry a q) =
      (carries S a).card * (net.H + 2 * (net.m - 1 - a.val)) :=
  sum_eq_card_mul _ _ _ fun _ _ => tag_carry ..

theorem sum_tag_edge (S : Finset (net.Item)) (a : Fin net.m) :
    ∑ xy ∈ edgeSel S a, net.tag (Item.edge a xy) = (edgeSel S a).card * 2 :=
  sum_eq_card_mul _ _ _ fun _ _ => tag_edge ..

theorem sum_tag_left (S : Finset (net.Item)) (a : Fin net.m) :
    ∑ x ∈ leftSel S a, net.tag (Item.left a x) = (leftSel S a).card * 1 :=
  sum_eq_card_mul _ _ _ fun _ _ => tag_left ..

theorem sum_tag_right (S : Finset (net.Item)) (a : Fin net.m) :
    ∑ y ∈ rightSel S a, net.tag (Item.right a y) = (rightSel S a).card * 1 :=
  sum_eq_card_mul _ _ _ fun _ _ => tag_right ..

theorem sum_tag_sel (S : Finset (net.Item)) (i : Fin k) :
    ∑ x ∈ selSel S i, net.tag (Item.sel i x) = (selSel S i).card * (k - 1) :=
  sum_eq_card_mul _ _ _ fun _ _ => tag_sel ..

/-- The payload of the edge selected at injector `i`, indexed by a natural number. -/
def payN (net : Network k G) (e : (a : Fin net.m) → Edge net.toShape a) (i : ℕ) : ℕ :=
  if h : i < net.m then net.payload (Item.edge ⟨i, h⟩ (e ⟨i, h⟩)) else 0

/-- **The injector normal form.**  In a conserving subset the source item is selected and every
injector passes exactly one real edge and exactly one carry; the carry out of injector `a` is
`U` minus the payloads of the edges chosen at the injectors `0, …, a`. -/
theorem injector_nf {S : Finset (net.Item)} (h : Conserves net S) :
    ∃ (e : (a : Fin net.m) → Edge net.toShape a) (q : Fin net.m → Fin (net.U + 1)),
      (∀ a, edgeSel S a = {e a}) ∧ (∀ a, carries S a = {q a}) ∧
      ∀ a : Fin net.m, (q a : ℕ) + ∑ i ∈ Finset.range (a.val + 1), payN net e i = net.U := by
  classical
  obtain ⟨hsrc, _hdT⟩ := source_mem_of_conserves net h
  have hcarr0 : carr S 0 = {Fin.last net.U} := by simp only [carr_zero, hsrc, ite_true]
  have hcarr_lt : ∀ t : Fin (net.m + 1), ∑ c ∈ carr S t, (c : ℕ) < net.W := by
    intro t
    induction t using Fin.cases with
    | zero => rw [hcarr0]; simpa using U_lt_W net
    | succ a => rw [carr_succ]; exact payload_family_lt _ _ (carry_injective _ _)
  -- the tag and payload balances at every injector
  have bal : ∀ a : Fin net.m,
      ((carr S (Fin.castSucc a)).card * (net.H + 2 * (net.m - a.val))
        = (carries S a).card * (net.H + 2 * (net.m - 1 - a.val)) + 2 * (edgeSel S a).card) ∧
      (Qsum S (Fin.castSucc a)
        = (∑ q ∈ carries S a, (q : ℕ)) + ∑ xy ∈ edgeSel S a, net.payload (Item.edge a xy)) := by
    intro a
    have hcon := conserve_node h (t := 1 + a.val) (by omega) (by have := a.isLt; omega)
    obtain ⟨h1, h2⟩ := split_d (payload_lt net _) (payload_lt net _) hcon
    rw [sum_leave_inj S net.tag a, sum_tag_edge, sum_tag_carries] at h1
    rw [sum_leave_inj S net.payload a] at h2
    by_cases ha0 : a.val = 0
    · have a0 : a = 0 := Fin.ext ha0
      subst a0
      simp only [Fin.val_zero, Nat.add_zero] at h1 h2
      rw [sum_enter_one] at h1 h2
      simp [hsrc, Network.tag_apply, Network.payload_apply, Qsum, carr_zero] at h1 h2 ⊢
      exact ⟨by omega, by omega⟩
    · have hb : a.val - 1 < net.m := by have := a.isLt; omega
      have hnode : 1 + a.val = 2 + (a.val - 1) := by omega
      rw [hnode] at h1 h2
      rw [sum_enter_succ S net.tag ⟨a.val - 1, hb⟩ (by omega), sum_tag_carries,
        sum_enter_succ S net.payload ⟨a.val - 1, hb⟩ (by omega)] at h1 h2
      simp only [Fin.val_mk, Network.payload_apply, payload_carry] at h1 h2
      have hsub : net.m - 1 - (a.val - 1) = net.m - a.val := by omega
      rw [hsub] at h1
      have hcarr : carr S (Fin.castSucc a) = carries S ⟨a.val - 1, hb⟩ := by
        rw [← carr_succ]
        congr 1
        apply Fin.ext
        simp
        omega
      refine ⟨by rw [hcarr]; omega, ?_⟩
      rw [Qsum, hcarr]
      omega
  -- the normal form of the record
  obtain ⟨-, -, hnf⟩ :=
    injector_normal_form net.m net.H net.W net.U (carrN S) (edgesN S) (domainN net.toShape)
      (fun _ e => net.payload e) (by have := net.hHm; omega)
      (by rw [carrN_zero, hcarr0]; exact Finset.subset.refl _)
      (by rw [carrN_zero, hcarr0]; simp)
      (U_lt_W net)
      (fun a ha => edgesN_subset_domainN S ha)
      (fun a ha => by
        rw [card_domainN]
        have hle := Finset.single_le_sum
          (f := fun a : Fin net.m => (Fintype.card (Edge net.toShape a) : ℕ))
          (fun _ _ => le_refl 0) (Finset.mem_univ ⟨a, ha⟩)
        have hHe : 2 * (∑ a : Fin net.m, (Fintype.card (Edge net.toShape a) : ℕ)) + 2 < net.H :=
          net.hHe
        omega)
      (fun a ha => by
        rw [carrN_castSucc S ⟨a, ha⟩]
        exact hcarr_lt _)
      (fun a ha => by
        rw [carrN_succ S ⟨a, ha⟩]
        exact add_lt_add (payload_family_lt _ _ (carry_injective _ _)) (payload_lt net _))
      (fun a ha => by
        obtain ⟨h1, h2⟩ := bal ⟨a, ha⟩
        have hm : net.m - (a + 1) = net.m - 1 - a := by omega
        have hbeta : (∑ e ∈ edgesN S a, (fun (_ : ℕ) (e : net.Item) => net.payload e) a e)
            = ∑ e ∈ edgesN S a, net.payload e := Finset.sum_congr rfl fun e _ => rfl
        rw [hm, carrN_castSucc S ⟨a, ha⟩, carrN_succ S ⟨a, ha⟩, card_edgesN S ha,
          sum_edgesN S ha net.payload, ← hbeta]
        simp only [Qsum] at h2
        rw [h1, mul_add, h2]
        ring)
  -- read it off
  have hcard' : ∀ a : Fin net.m, (edgeSel S a).card = 1 := by
    intro a
    rw [← card_edgesN S a.isLt]
    obtain ⟨e₀, he₀, -, -, hedges, -, -, -⟩ := hnf a.val a.isLt
    rw [hedges]
    simp
  choose e he using fun a => Finset.card_eq_one.mp (hcard' a)
  have step : ∀ a : Fin net.m, ∃ r : Fin (net.U + 1),
      carr S a.succ = {r} ∧
        Qsum S (Fin.castSucc a) = (r : ℕ) + net.payload (net.Item.edge a (e a)) := by
    intro a
    obtain ⟨e₀, -, -, r, hedges, hq, hr, hqr⟩ := hnf a.val a.isLt
    rw [carrN_castSucc S a] at hq
    rw [carrN_succ S a] at hr
    have hsingle : edgesN S a.val = {net.Item.edge a (e a)} := by
      rw [edgesN_eq S a.isLt, he a, Finset.image_singleton]
    have heq : Item.edge a (e a) = e₀ :=
      Finset.singleton_inj.mp (by rw [← hsingle, hedges])
    rw [heq] at hqr
    exact ⟨r, hr, by rw [Qsum, hq, Finset.sum_singleton]; exact hqr⟩
  choose q hq hqp using step
  refine ⟨e, q, he, fun a => by rw [← hq a, carr_succ], ?_⟩
  -- the carries are the residuals (`path_prefix`)
  have hrec : ∀ i < net.m, QN S i = QN S (i + 1) + payN net e i := by
    intro i hi
    rw [QN_castSucc S ⟨i, hi⟩, QN_succ S ⟨i, hi⟩, hqp ⟨i, hi⟩]
    have hq1 := hq ⟨i, hi⟩
    rw [carr_succ] at hq1
    rw [Qsum, hq1, Finset.sum_singleton]
    simp only [payN, hi, dite_true]
  have hres := path_prefix (payN net e) (QN S) net.m hrec
  have h0 : QN S 0 = net.U := by
    rw [QN_zero, Qsum, hcarr0]
    simp
  intro a
  have h1 := hres (a.val + 1) (by omega)
  rw [h0] at h1
  rw [QN_succ, Qsum, hq a, carr_succ, Finset.sum_singleton] at h1
  exact h1

end NormalForm

/-! ### The subset of a multicolored clique conserves, and has `4m + k + 1` items -/

section Conserves

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

theorem residual_zero (v : ∀ i, G.V i) : residual net v 0 = net.U := by
  simp [residual]

theorem residual_succ_add (v : ∀ i, G.V i) (a : Fin net.m) :
    residual net v (a.val + 1) + edgePay net v a = residual net v a.val := by
  have hle := sum_edgePayN_le_U net v (a.val + 1)
  have hsplit : ∑ i ∈ Finset.range (a.val + 1), edgePayN net v i
      = (∑ i ∈ Finset.range a.val, edgePayN net v i) + edgePay net v a := by
    rw [Finset.sum_range_succ, edgePayN_lt]
  unfold residual
  rw [hsplit]
  have h1 : (∑ i ∈ Finset.range a.val, edgePayN net v i) + edgePay net v a ≤ net.U := by
    rw [← hsplit]; exact hle
  omega

/-- Conservation is the source supply and conservation at every internal node. -/
theorem conserves_iff_load (S : Finset (net.Item)) :
    Conserves net S ↔
      Cut.outflow (net.src) (net.d) S 0 = net.T ∧
        ∀ t, 1 ≤ t → t < 1 + 2 * net.m + k →
          Cut.outflow (net.src) (net.d) S t = Cut.inflow (net.dst) (net.d) S t :=
  Cut.exact_load_iff (forward net.toShape) (net.d) S (net.T) (by omega)

theorem pairItems_disjoint {v : ∀ i, G.V i} {hv : IsMClique G v} {a b : Fin net.m} (hab : a ≠ b) :
    Disjoint ({Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
        Item.left a (v (leftC net.toShape a)), Item.right a (v (rightC net.toShape a))} :
          Finset (net.Item))
      {Item.edge b (edgeOf net v hv b), Item.carry b (carryOf net v b),
        Item.left b (v (leftC net.toShape b)), Item.right b (v (rightC net.toShape b))} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with h | h | h | h
  all_goals
    first
      | exact hab (inj_of_eq (by simp) (by simp) h)
      | exact absurd h (fun h => nomatch h)

theorem selItems_disjoint {v : ∀ i, G.V i} {i j : Fin k} (hij : i ≠ j) :
    Disjoint ({Item.sel i (v i)} : Finset (net.Item)) {Item.sel j (v j)} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_singleton] at hx hx'
  have h : Item.sel i (v i) = Item.sel j (v j) := hx.trans hx'.symm
  exact hij (inr_of_eq (by simp) (by simp) h)

theorem card_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) :
    (subsetOf net v hv).card = 4 * net.m + k + 1 := by
  classical
  have hsrc : Item.source ∉ ((Finset.univ.biUnion fun a : Fin net.m =>
      {Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
        Item.left a (v (leftC net.toShape a)), Item.right a (v (rightC net.toShape a))}) ∪
      Finset.univ.biUnion fun i : Fin k => {Item.sel i (v i)}) := by
    simp
  have hdisj : Disjoint (Finset.univ.biUnion fun a : Fin net.m =>
      {Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
        Item.left a (v (leftC net.toShape a)), Item.right a (v (rightC net.toShape a))})
      (Finset.univ.biUnion fun i : Fin k => {Item.sel i (v i)}) := by
    rw [Finset.disjoint_biUnion_left]
    intro a _
    rw [Finset.disjoint_biUnion_right]
    intro i
    simp
  unfold subsetOf
  rw [Finset.card_insert_of_notMem hsrc, Finset.card_union_of_disjoint hdisj,
    Finset.card_biUnion (fun a _ b _ hab => pairItems_disjoint hab),
    Finset.card_biUnion (fun i _ j _ hij => selItems_disjoint hij)]
  simp <;> omega

/-- **The subset of a multicolored clique conserves.** -/
theorem subsetOf_conserves (v : ∀ i, G.V i) (hv : IsMClique G v) :
    Conserves net (subsetOf net v hv) := by
  classical
  refine (conserves_iff_load net _).2 ?_
  simp only [← Network.m_toShape]
  constructor
  · rw [outflow_eq, sum_leave_zero]
    simp [Network.d_apply, Network.T_coe, Network.tag_apply, Network.payload_apply]
  · intro t ht1 htK
    by_cases htm : t ≤ net.toShape.m
    · -- an injector
      have ha' : t - 1 < net.toShape.m := by omega
      obtain ⟨a, rfl⟩ : ∃ a : Fin net.toShape.m, t = 1 + a.val :=
        ⟨⟨t - 1, ha'⟩, by simp; omega⟩
      rw [outflow_eq, inflow_eq, sum_leave_inj _ net.d a, edgeSel_subsetOf,
        carries_subsetOf, Finset.sum_singleton, Finset.sum_singleton]
      by_cases ha0 : a.val = 0
      · have a0 : a = 0 := Fin.ext ha0
        subst a0
        simp only [Fin.val_zero, Nat.add_zero]
        rw [sum_enter_one]
        simp only [mem_subsetOf_source, ite_true]
        simp only [Network.d_apply, Network.tag_apply, Network.payload_apply, tag_edge, tag_carry, tag_source, edgeOf,
          payload_edge, payload_carry, payload_source, carryOf, Fin.val_mk, Fin.val_zero,
          Nat.sub_zero, zero_add]
        have hm := m_pos net.toShape
        have h1 : 2 + (net.H + 2 * (net.toShape.m - 1)) = net.H + 2 * net.toShape.m := by omega
        have h2 := residual_succ_add net v 0
        simp only [Fin.val_zero, zero_add, residual_zero, edgePay] at h2
        push_cast
        linear_combination net.W * h1 + h2
      · have hb : a.val - 1 < net.toShape.m := by have := a.isLt; omega
        have hnode : 1 + a.val = 2 + (a.val - 1) := by omega
        rw [hnode, sum_enter_succ _ net.d ⟨a.val - 1, hb⟩ (by omega), carries_subsetOf,
          Finset.sum_singleton]
        simp only [Network.d_apply, Network.tag_apply, Network.payload_apply, tag_edge, tag_carry, edgeOf, payload_edge,
          payload_carry, carryOf, Fin.val_mk]
        have h1 : 2 + (net.H + 2 * (net.toShape.m - 1 - a.val))
            = net.H + 2 * (net.toShape.m - 1 - (a.val - 1)) := by omega
        have ha1 : a.val - 1 + 1 = a.val := by omega
        rw [ha1]
        have h2 := residual_succ_add net v a
        simp only [edgePay] at h2
        push_cast
        linear_combination net.W * h1 + h2
    · by_cases ht2m : t ≤ 2 * net.toShape.m
      · -- a pair node
        have ha' : t - 1 - net.toShape.m < net.toShape.m := by omega
        obtain ⟨a, rfl⟩ : ∃ a : Fin net.toShape.m, t = 1 + net.toShape.m + a.val :=
          ⟨⟨t - 1 - net.toShape.m, ha'⟩, by simp; omega⟩
        rw [outflow_eq, inflow_eq, sum_leave_pair _ net.d a, leftSel_subsetOf,
          rightSel_subsetOf, Finset.sum_singleton, Finset.sum_singleton,
          sum_enter_pair _ net.d a, edgeSel_subsetOf, Finset.sum_singleton]
        simp only [Network.d_apply, Network.tag_apply, Network.payload_apply, tag_left, tag_right, tag_edge, payload_left, payload_right, edgeOf, payload_edge,
          edgeOf]
        push_cast
        ring
      · -- a color node
        have hi' : t - 1 - 2 * net.toShape.m < k := by omega
        obtain ⟨i, rfl⟩ : ∃ i : Fin k, t = 1 + 2 * net.toShape.m + i.val :=
          ⟨⟨t - 1 - 2 * net.toShape.m, hi'⟩, by simp; omega⟩
        rw [outflow_eq, inflow_eq, sum_leave_col _ net.d i, selSel_subsetOf,
          Finset.sum_singleton, sum_enter_col _ net.d i]
        simp only [leftSel_subsetOf, rightSel_subsetOf, Finset.sum_singleton]
        simp only [Network.d_apply, Network.tag_apply, Network.payload_apply, tag_left, tag_right, tag_sel, payload_left, payload_right, payload_sel]
        rw [Finset.sum_congr rfl (fun a ha => by rw [mem_lefts.mp ha]),
          Finset.sum_congr rfl (fun a ha => by rw [mem_rights.mp ha])]
        simp only [sum_const_add, card_lefts, card_rights, mul_one, Finset.sum_const, nsmul_eq_mul]
        push_cast
        have hdr : net.W * (dL net.toShape i + dR net.toShape i) = net.W * (k - 1) := by
          rw [dL_add_dR]
        rw [← hdr]
        ring

/-- `subsetOf` is injective on the multicolored cliques. -/
theorem subsetOf_injective {v w : ∀ i, G.V i} {hv : IsMClique G v} {hw : IsMClique G w}
    (h : subsetOf net v hv = subsetOf net w hw) : v = w := by
  funext i
  have hmem : Item.sel i (v i) ∈ subsetOf net v hv := mem_subsetOf_sel.mpr rfl
  rw [h, mem_subsetOf_sel] at hmem
  exact hmem

/-- **The conserving subsets are exactly the subsets of the multicolored cliques.** -/
theorem conserves_iff {S : Finset (net.Item)} :
    Conserves net S ↔ ∃ (v : ∀ i, G.V i) (hv : IsMClique G v), subsetOf net v hv = S :=
  ⟨fun h => by obtain ⟨v, hv, rfl⟩ := conserves_eq_subsetOf h; exact ⟨v, hv, rfl⟩,
   fun ⟨v, hv, rfl⟩ => subsetOf_conserves net v hv⟩

/-- **Every conserving subset has `4m + k + 1` items.** -/
theorem card_conserves {S : Finset (net.Item)} (h : Conserves net S) :
    S.card = 4 * net.m + k + 1 := by
  obtain ⟨v, hv, hS⟩ := (conserves_iff net).1 h
  rw [← hS, card_subsetOf]

open Classical in
/-- The conserving subsets, as a finset (with the classical decidability of `signedCount`). -/
noncomputable def conservingSet (net : Network k G) : Finset (Finset (net.Item)) :=
  Finset.powerset Finset.univ |>.filter fun S => ∀ t ∈ Finset.range (1 + 2 * net.m + k),
    Cut.cutLoad (net.src) (net.dst) (net.d) S (t + 1) = net.T

theorem mem_conservingSet {S : Finset (net.Item)} :
    S ∈ conservingSet net ↔ Conserves net S := by
  simp [conservingSet, Conserves]

theorem cutError_eq_zero_iff (S : Finset (net.Item)) (t : ℕ) :
    SignedFilter.cutError (net.src) (net.dst) (net.d) S (net.T) t = 0 ↔
      Cut.cutLoad (net.src) (net.dst) (net.d) S (t + 1) = net.T := by
  simp [SignedFilter.cutError]

/-- **The signed count of the conserving subsets of the network is the number of multicolored
cliques, up to the sign of a subset of `4m + k + 1` items.** -/
theorem signedCount_eq :
    SignedFilter.signedCount (net.src) (net.dst) (net.d) (net.T)
      = (-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G) := by
  classical
  have h1 : SignedFilter.signedCount (net.src) (net.dst) (net.d) (net.T)
      = ∑ S ∈ conservingSet net, ((-1 : ℤ) ^ (S.card : ℕ)) := by
    simp only [SignedFilter.signedCount, conservingSet, Finset.sum_filter, SignedFilter.cutError,
      sub_eq_zero]
  rw [h1]
  calc
    (∑ S ∈ conservingSet net, ((-1 : ℤ) ^ (S.card : ℕ)))
        = ∑ c : {f : ∀ i, G.V i // IsMClique G f},
            ((-1 : ℤ) ^ ((subsetOf net c.1 c.2).card : ℕ)) := by
      refine (Finset.sum_nbij (fun c : {f : ∀ i, G.V i // IsMClique G f} => subsetOf net c.1 c.2)
        (fun c _ => mem_conservingSet.mpr (subsetOf_conserves net c.1 c.2))
        (fun c _ d _ h => Subtype.ext (subsetOf_injective h)) ?_ ?_).symm
      · intro S hS
        obtain ⟨v, hv, rfl⟩ := (conserves_iff net).1 (mem_conservingSet.mp hS)
        exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
      · intro c _
        rfl
    _ = ((-1 : ℤ) ^ (4 * net.m + k + 1)) * (mcliques G).card := by
      rw [Finset.sum_congr rfl (fun c _ => by rw [card_subsetOf])]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl

end Conserves

end HasseStarForest.CliqueNetwork
