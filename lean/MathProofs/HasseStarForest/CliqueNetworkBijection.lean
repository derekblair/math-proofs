import MathProofs.HasseStarForest.CliqueNetwork
import MathProofs.HasseStarForest.SelectableFlowMoments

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
def edgeOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) : Edge net.sh a :=
  ⟨(v (leftC net.sh a), v (rightC net.sh a)), hv _ _ (leftC_lt_rightC net.sh a)⟩

/-- Its payload. -/
def edgePay (v : ∀ i, G.V i) (a : Fin net.m) : ℕ :=
  codeOf G net.B (v (leftC net.sh a)) + net.C * codeOf G net.B (v (rightC net.sh a))

/-- The same, indexed by a natural number (zero beyond the last injector). -/
def edgePayN (v : ∀ i, G.V i) (a : ℕ) : ℕ :=
  if h : a < net.m then edgePay net v ⟨a, h⟩ else 0

theorem edgePayN_lt (v : ∀ i, G.V i) (a : Fin net.m) :
    edgePayN net v a.val = edgePay net v a := dite_eq_left a.isLt

theorem edgePay_le (v : ∀ i, G.V i) (a : Fin net.m) :
    edgePay net v a ≤ (1 + net.C) * Amax G net.B := by
  have h1 := codeOf_le G net.B (v (leftC net.sh a))
  have h2 := codeOf_le G net.B (v (rightC net.sh a))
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
          Item.left a (v (leftC net.sh a)), Item.right a (v (rightC net.sh a))}) ∪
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
      all_goals exact eq_of_heq h2
  · rintro rfl
    exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem mem_subsetOf_edge {a : Fin net.m} {xy : Edge net.sh a} :
    Item.edge a xy ∈ subsetOf net v hv ↔ xy = edgeOf net v hv a := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro (h | (⟨a', h | h | h | h⟩ | ⟨j, hj⟩))
    · exact absurd h (by simp)
    · injection h with h1 h2
      all_goals cases h1
      all_goals exact eq_of_heq h2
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
      all_goals exact h2
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr (Or.inl ⟨a, Or.inr (Or.inl rfl)⟩)

theorem mem_subsetOf_left {a : Fin net.m} {x : G.V (leftC net.sh a)} :
    Item.left a x ∈ subsetOf net v hv ↔ x = v (leftC net.sh a) := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro (h | (⟨a', h | h | h | h⟩ | ⟨j, hj⟩))
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · injection h with h1 h2
      all_goals cases h1
      all_goals exact eq_of_heq h2
    · exact absurd h (by simp)
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr (Or.inl ⟨a, Or.inr (Or.inr (Or.inl rfl))⟩)

theorem mem_subsetOf_right {a : Fin net.m} {y : G.V (rightC net.sh a)} :
    Item.right a y ∈ subsetOf net v hv ↔ y = v (rightC net.sh a) := by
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
      all_goals exact eq_of_heq h2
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
    leftSel (subsetOf net v hv) a = {v (leftC net.sh a)} := by
  ext x
  rw [mem_leftSel, mem_subsetOf_left, Finset.mem_singleton]

theorem rightSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    rightSel (subsetOf net v hv) a = {v (rightC net.sh a)} := by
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
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

theorem sum_const_add {ι : Type*} (T : Finset ι) (c : ℕ) (f : ι → ℕ) :
    ∑ a ∈ T, (c + f a) = T.card * c + ∑ a ∈ T, f a := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

theorem W_pos : 0 < net.W := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => Nat.zero_le _) net.hW

theorem T_pos : 0 < net.T := by
  have hHm := net.hHm
  have h : 0 < net.W * (net.H + 2 * net.m) + net.U :=
    Nat.add_pos_left (Nat.mul_pos (W_pos net) (by omega)) _
  exact_mod_cast h

/-- A family of items carries at most the total payload of all items. -/
theorem sum_family_le_total {ι : Type*} (T : Finset ι) (c : ι → net.Item)
    (hc : Function.Injective c) (g : net.Item → ℕ) :
    ∑ i ∈ T, g (c i) ≤ ∑ e : net.Item, g e :=
  calc
    ∑ i ∈ T, g (c i) = ∑ e ∈ T.image c, g e := (Finset.sum_image (fun _ _ _ _ h => hc h)).symm
    _ ≤ ∑ e ∈ Finset.univ, g e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem payload_family_lt {ι : Type*} (T : Finset ι) (c : ι → net.Item)
    (hc : Function.Injective c) : ∑ i ∈ T, net.payload (c i) < net.W :=
  lt_of_le_of_lt (sum_family_le_total net T c hc net.payload) net.hW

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
  ((Cut.exact_load_iff (forward net.sh) (net.d) S (net.T) (by omega)).1 h).1

/-- At every internal node, the size leaving `S`'s items equals the size entering it. -/
theorem conserve_node {S : Finset (net.Item)} (h : Conserves net S) {t : ℕ} (h1 : 1 ≤ t)
    (hK : t < 1 + 2 * net.m + k) :
    ∑ e ∈ leave S t, net.d e = ∑ e ∈ enter S t, net.d e := by
  have ho := ((Cut.exact_load_iff (forward net.sh) (net.d) S (net.T) (by omega)).1 h).2 t h1 hK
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
    exact absurd ho (by have := T_pos net; omega)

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
def payN (net : Network k G) (e : (a : Fin net.m) → Edge net.sh a) (i : ℕ) : ℕ :=
  if h : i < net.m then net.payload (Item.edge ⟨i, h⟩ (e ⟨i, h⟩)) else 0

/-- The carries out of an injector and the edges at it are disjoint item families, so their
payloads together stay below `W`. -/
theorem payload_carry_edge_lt (S : Finset (net.Item)) (a : Fin net.m) :
    (∑ q ∈ carries S a, (q : ℕ)) + (∑ xy ∈ edgeSel S a, net.payload (Item.edge a xy)) < net.W := by
  classical
  have hdisj : Disjoint ((carries S a).image (Item.carry a)) ((edgeSel S a).image (Item.edge a)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨q, -, rfl⟩ := hx
    obtain ⟨xy, -, h⟩ := hy
    exact absurd h (fun h => nomatch h)
  have hsum : (∑ e ∈ (carries S a).image (Item.carry a), net.payload e)
      + (∑ e ∈ (edgeSel S a).image (Item.edge a), net.payload e)
      = ∑ e ∈ (carries S a).image (Item.carry a) ∪ (edgeSel S a).image (Item.edge a), net.payload e :=
    (Finset.sum_union hdisj).symm
  have hlt := payload_lt net
    ((carries S a).image (Item.carry a) ∪ (edgeSel S a).image (Item.edge a))
  rw [Finset.sum_image (fun x _ y _ h => carry_injective _ _ h),
    Finset.sum_image (fun x _ y _ h => edge_injective _ _ h)] at hsum
  simp only [payload_carry] at hsum
  rw [hsum]
  exact hlt

/-- **The injector normal form.**  In a conserving subset the source item is selected and every
injector passes exactly one real edge and exactly one carry; the carry out of injector `a` is
`U` minus the payloads of the edges chosen at the injectors `0, …, a`. -/
theorem injector_nf {S : Finset (net.Item)} (h : Conserves net S) :
    ∃ (e : (a : Fin net.m) → Edge net.sh a) (q : Fin net.m → Fin (net.U + 1)),
      (∀ a, edgeSel S a = {e a}) ∧ (∀ a, carries S a = {q a}) ∧
      ∀ a : Fin net.m, (q a : ℕ) + ∑ i ∈ Finset.range (a.val + 1), payN net e i = net.U := by
  classical
  obtain ⟨hsrc, _hdT⟩ := source_mem_of_conserves net h
  have hcarr0 : carr S 0 = {Fin.last net.U} := by simp only [carr_zero, hsrc, ite_true]
  have hcarr_lt : ∀ t : Fin (net.m + 1), ∑ c ∈ carr S t, (c : ℕ) < net.W := by
    intro t
    induction t using Fin.cases with
    | zero => rw [hcarr0]; simpa using U_lt_W net
    | succ a =>
        rw [carr_succ]
        exact payload_family_lt net (carries S a) (Item.carry a) (carry_injective net.sh a)
  -- the tag and payload balances at every injector
  have bal : ∀ a : Fin net.m,
      ((carr S (Fin.castSucc a)).card * (net.H + 2 * (net.m - a.val))
        = (carries S a).card * (net.H + 2 * (net.m - 1 - a.val)) + 2 * (edgeSel S a).card) ∧
      (Qsum S (Fin.castSucc a)
        = (∑ q ∈ carries S a, (q : ℕ)) + ∑ xy ∈ edgeSel S a, net.payload (Item.edge a xy)) := by
    intro a
    have hcon := conserve_node net h (t := 1 + a.val) (by omega) (by have := a.isLt; omega)
    obtain ⟨h1, h2⟩ := split_d net (payload_lt net _) (payload_lt net _) hcon
    rw [sum_leave_inj S net.tag a, sum_tag_edge, sum_tag_carries] at h1
    rw [sum_leave_inj S net.payload a] at h2
    by_cases ha0 : a.val = 0
    · have a0 : a = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (m_pos net.sh)⟩ := Fin.ext ha0
      subst a0
      simp only [Nat.add_zero, Fin.castSucc_mk] at h1 h2 ⊢
      rw [sum_enter_one] at h1 h2
      simp [hsrc, Network.payload_apply, Qsum, carr_zero] at h1 h2 ⊢
      exact ⟨by omega, by omega⟩
    · have hb : a.val - 1 < net.m := by have := a.isLt; omega
      have hnode : 1 + a.val = 2 + (a.val - 1) := by omega
      rw [hnode] at h1 h2
      have hb' : (⟨a.val - 1, hb⟩ : Fin net.m).val + 1 < net.m := by
        show a.val - 1 + 1 < net.m
        omega
      rw [sum_enter_succ S net.tag ⟨a.val - 1, hb⟩ hb', sum_tag_carries] at h1
      rw [sum_enter_succ S net.payload ⟨a.val - 1, hb⟩ hb'] at h2
      simp only [Network.payload_apply, payload_carry] at h1 h2
      have hsub : net.m - 1 - (a.val - 1) = net.m - a.val := by omega
      rw [hsub] at h1
      have hsucc : ((⟨a.val - 1, hb⟩ : Fin net.m).succ : Fin (net.m + 1)) = Fin.castSucc a :=
        Fin.ext (Nat.sub_add_cancel (by omega))
      have hcarr : carr S (Fin.castSucc a) = carries S ⟨a.val - 1, hb⟩ := by
        rw [← carr_succ S ⟨a.val - 1, hb⟩, hsucc]
      refine ⟨?_, ?_⟩
      · rw [hcarr]
        linear_combination -h1
      · rw [Qsum, hcarr]
        simp only [Network.payload_apply]
        linear_combination -h2
  -- the normal form of the record
  obtain ⟨-, -, hnf⟩ :=
    injector_normal_form net.m net.H net.W net.U (carrN S) (edgesN S) (domainN net.sh)
      (fun _ e => net.payload e) (by have := net.hHm; omega)
      (by rw [carrN_zero, hcarr0])
      (by
        simp only [carrN_zero, hcarr0, Finset.card_singleton, one_mul, Finset.sum_singleton,
          Fin.val_last])
      (U_lt_W net)
      (fun a ha => edgesN_subset_domainN S ha)
      (fun a ha => by
        have hle : (Fintype.card (Edge net.sh ⟨a, ha⟩) : ℕ)
            ≤ ∑ x : Fin net.m, (Fintype.card (Edge net.sh x) : ℕ) :=
          Finset.single_le_sum (s := (Finset.univ : Finset (Fin net.m)))
            (f := fun a : Fin net.m => (Fintype.card (Edge net.sh a) : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have hHe : 2 * (∑ a : Fin net.m, (Fintype.card (Edge net.sh a) : ℕ)) + 2 < net.H := net.hHe
        rw [card_domainN]
        show 2 * (Fintype.card (Edge net.sh ⟨a, ha⟩) : ℕ) < net.H
        have h3 : 2 * (Fintype.card (Edge net.sh ⟨a, ha⟩) : ℕ)
            ≤ 2 * (∑ x : Fin net.m, (Fintype.card (Edge net.sh x) : ℕ)) :=
          Nat.mul_le_mul_left 2 hle
        omega)
      (fun a ha => by
        rw [carrN_castSucc S ⟨a, ha⟩]
        exact hcarr_lt _)
      (fun a ha => by
        rw [carrN_succ S ⟨a, ha⟩, carr_succ, sum_edgesN S ha net.payload]
        exact payload_carry_edge_lt net S ⟨a, ha⟩)
      (fun a ha => by
        obtain ⟨h1, h2⟩ := bal ⟨a, ha⟩
        have hm : net.m - (a + 1) = net.m - 1 - a := by omega
        rw [hm, carrN_castSucc S ⟨a, ha⟩, carrN_succ S ⟨a, ha⟩, card_edgesN S ha,
          sum_edgesN S ha net.payload]
        simp only [Qsum] at h2
        rw [carr_succ]
        linear_combination net.W * h1 + h2)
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
        Qsum S (Fin.castSucc a) = (r : ℕ) + net.payload (Item.edge a (e a)) := by
    intro a
    obtain ⟨e₀, -, q, r, hedges, hq, hr, hqr⟩ := hnf a.val a.isLt
    rw [carrN_castSucc S a] at hq
    rw [carrN_succ S a] at hr
    have hsingle : edgesN S a.val = {Item.edge a (e a)} := by
      rw [edgesN_eq S a.isLt, he a, Finset.image_singleton]
    have heq : Item.edge a (e a) = e₀ :=
      Finset.singleton_inj.mp (by rw [← hsingle, hedges])
    rw [← heq] at hqr
    exact ⟨r, hr, by rw [Qsum, hq, Finset.sum_singleton]; exact hqr⟩
  choose q hq hqp using step
  refine ⟨e, q, he, fun a => by rw [← hq a, carr_succ], ?_⟩
  -- the carries are the residuals (`path_prefix`)
  have hrec : ∀ i < net.m, QN S i = QN S (i + 1) + payN net e i := by
    intro i hi
    rw [QN_castSucc S ⟨i, hi⟩, QN_succ S ⟨i, hi⟩, hqp ⟨i, hi⟩]
    have hq1 := hq ⟨i, hi⟩
    rw [Qsum, hq1, Finset.sum_singleton]
    simp only [payN, hi, dite_true]
  have hres := path_prefix (payN net e) (QN S) net.m hrec
  have h0 : QN S 0 = net.U := by
    rw [QN_zero, Qsum, hcarr0]
    simp
  intro a
  have h1 := hres (a.val + 1) (by omega)
  rw [h0] at h1
  rw [QN_succ, Qsum, hq a, Finset.sum_singleton] at h1
  exact h1

/-- The pairs in which `i` is the left color, as a type. -/
abbrev LeftInc (net : Network k G) (i : Fin k) := {a : Fin net.m // leftC net.sh a = i}

/-- The pairs in which `i` is the right color, as a type. -/
abbrev RightInc (net : Network k G) (i : Fin k) := {a : Fin net.m // rightC net.sh a = i}

instance (net : Network k G) (i : Fin k) : Fintype (LeftInc net i) :=
  inferInstanceAs (Fintype {a : Fin net.m // leftC net.sh a = i})

instance (net : Network k G) (i : Fin k) : Fintype (RightInc net i) :=
  inferInstanceAs (Fintype {a : Fin net.m // rightC net.sh a = i})

/-- The payload entering the color node `i` through the endpoints `x`, `y` of the chosen edges:
the left endpoints of the pairs in which `i` is the left color, the right endpoints of the pairs
in which it is the right color. -/
def inPayload (net : Network k G) (x y : Fin net.m → ℕ) (i : Fin k) : ℕ :=
  (∑ a : LeftInc net i, x a.val) + net.C * ∑ a : RightInc net i, y a.val

/-- **The pair normal form.**  The pair node of injector `a` passes its incoming real edge on to
exactly one candidate of either color: the two endpoints of the edge. -/
theorem pair_nf {S : Finset (net.Item)} (h : Conserves net S)
    (e : (a : Fin net.m) → Edge net.sh a) (he : ∀ a, edgeSel S a = {e a}) (a : Fin net.m) :
    leftSel S a = {(e a).1.1} ∧ rightSel S a = {(e a).1.2} := by
  have hcon := conserve_node net h (t := 1 + net.m + a.val) (by omega)
    (by have := a.isLt; omega)
  have hea : e a = ⟨((e a).1.1, (e a).1.2), (e a).2⟩ := rfl
  obtain ⟨h1, h2⟩ := split_d net (payload_lt net _) (payload_lt net _) hcon
  rw [sum_leave_pair S net.tag a, sum_enter_pair S net.tag a, he a, Finset.sum_singleton,
    sum_tag_left net, sum_tag_right net, mul_one, Network.tag_apply, tag_edge] at h1
  rw [sum_leave_pair S net.payload a, sum_enter_pair S net.payload a, he a,
    Finset.sum_singleton] at h2
  rw [hea] at h2
  simp only [payload_left, payload_right, payload_edge] at h2
  have hin : codeOf G net.B ((e a).1.1) + net.C * codeOf G net.B ((e a).1.2) < net.W := by
    have hp := payload_lt net ({Item.edge a (e a)} : Finset (net.Item))
    rw [hea] at hp
    simpa only [Finset.sum_singleton, Network.payload_apply, payload_edge] using hp
  have hout : (∑ x ∈ leftSel S a, codeOf G net.B x) + net.C * ∑ y ∈ rightSel S a, codeOf G net.B y
      < net.W := by
    have hout' : (∑ x ∈ leftSel S a, net.payload (Item.left a x))
        + ∑ y ∈ rightSel S a, net.payload (Item.right a y) < net.W := by
      rw [← sum_leave_pair S net.payload a]
      exact payload_lt net _
    simpa only [Network.payload_apply, payload_left, payload_right, ← Finset.mul_sum] using hout'
  refine pair_role_one_of_pointwise (leftSel S a) (rightSel S a)
    (codeOf G net.B (i := leftC net.sh a)) (codeOf G net.B (i := rightC net.sh a)) (e a).1.1 (e a).1.2
    (codeOf_inj G net.B) (codeOf_inj G net.B)
    (codeOf_pos G net.B _) (codeOf_pos G net.B _) (codeOf_le G net.B _)
    (fun x _ => codeOf_le G net.B x)
    (by
      have h2A : 2 * Amax G net.B ≤ k * Amax G net.B := Nat.mul_le_mul_right _ net.hk
      have := net.hC
      omega)
    hin hout ?_
  rw [Finset.mul_sum]
  linear_combination -(net.W * h1) - h2

/-- **The color normal form.**  The color node of `i` selects exactly one candidate `v`, and
every endpoint of a selected real edge incident with `i` has the code of `v`. -/
theorem color_nf {S : Finset (net.Item)} (h : Conserves net S)
    (e : (a : Fin net.m) → Edge net.sh a) (he : ∀ a, edgeSel S a = {e a}) (i : Fin k) :
    ∃ v : G.V i, selSel S i = {v} ∧
      (∀ a, leftC net.sh a = i → G.code i v = G.code (leftC net.sh a) (e a).1.1) ∧
      (∀ a, rightC net.sh a = i → G.code i v = G.code (rightC net.sh a) (e a).1.2) := by
  classical
  have hpair := pair_nf net h e he
  -- the incidences of the color, as sums over the pairs
  have hsubL : ∀ F : Fin net.m → ℕ, (∑ a : LeftInc net i, F a.val)
      = ∑ a ∈ lefts net.sh i, F a :=
    fun F => (Finset.sum_subtype (lefts net.sh i) (fun x => mem_lefts) F).symm
  have hsubR : ∀ F : Fin net.m → ℕ, (∑ a : RightInc net i, F a.val)
      = ∑ a ∈ rights net.sh i, F a :=
    fun F => (Finset.sum_subtype (rights net.sh i) (fun x => mem_rights) F).symm
  have hcon := conserve_node net h (t := 1 + 2 * net.m + i.val) (by omega)
    (by have := i.isLt; omega)
  have hL : ∀ g : net.Item → ℕ, (∑ a ∈ lefts net.sh i, ∑ x ∈ leftSel S a, g (Item.left a x))
      = ∑ a ∈ lefts net.sh i, g (Item.left a ((e a).1.1)) :=
    fun g => Finset.sum_congr rfl fun a ha => by rw [(hpair a).1, Finset.sum_singleton]
  have hR : ∀ g : net.Item → ℕ, (∑ a ∈ rights net.sh i, ∑ y ∈ rightSel S a, g (Item.right a y))
      = ∑ a ∈ rights net.sh i, g (Item.right a ((e a).1.2)) :=
    fun g => Finset.sum_congr rfl fun a ha => by rw [(hpair a).2, Finset.sum_singleton]
  obtain ⟨h1, h2⟩ := split_d net (payload_lt net _) (payload_lt net _) hcon
  rw [sum_leave_col S net.tag i, sum_enter_col S net.tag i, hL net.tag, hR net.tag] at h1
  simp only [tag_sel, tag_left, tag_right, Finset.sum_const, nsmul_eq_mul, card_lefts, card_rights]
    at h1
  rw [sum_leave_col S net.payload i, sum_enter_col S net.payload i, hL net.payload,
    hR net.payload] at h2
  simp only [payload_sel, payload_left, payload_right] at h2
  have hPinlt : inPayload net (fun a => codeOf G net.B (e a).1.1)
      (fun a => codeOf G net.B (e a).1.2) i < net.W := by
    have hdisj : Disjoint ((lefts net.sh i).image (fun a : Fin net.m => Item.left a ((e a).1.1)))
        ((rights net.sh i).image (fun a : Fin net.m => Item.right a ((e a).1.2))) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_image] at hx hy
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨b, -, h⟩ := hy
      exact absurd h (fun h => nomatch h)
    have hsum := payload_lt net
      ((lefts net.sh i).image (fun a : Fin net.m => Item.left a ((e a).1.1)) ∪
        (rights net.sh i).image (fun a : Fin net.m => Item.right a ((e a).1.2)))
    rw [Finset.sum_union hdisj,
      Finset.sum_image (s := lefts net.sh i) (g := fun a : Fin net.m => Item.left a ((e a).1.1))
        (fun x _ y _ h => by injection h with h1 _),
      Finset.sum_image (s := rights net.sh i) (g := fun a : Fin net.m => Item.right a ((e a).1.2))
        (fun x _ y _ h => by injection h with h1 _)] at hsum
    simp only [payload_left, payload_right, ← Finset.mul_sum,
      ← hsubL (fun a => codeOf G net.B (e a).1.1),
      ← hsubR (fun a => codeOf G net.B (e a).1.2)] at hsum
    exact hsum
  -- the balance at the color node
  have hbal : net.W * (k - 1)
        + inPayload net (fun a => codeOf G net.B (e a).1.1) (fun a => codeOf G net.B (e a).1.2) i
      = net.W * ((selSel S i).card * (k - 1))
          + ∑ x ∈ selSel S i, net.payload (Item.sel i x) := by
    have h1' : (k - 1 : ℕ) = (selSel S i).card * (k - 1) := by
      have hd := dL_add_dR net.sh i
      have hh := h1
      simp only [Nat.cast_id, mul_one] at hh
      omega
    simp only [inPayload, payload_sel]
    rw [hsubL (fun a => codeOf G net.B (e a).1.1), hsubR (fun a => codeOf G net.B (e a).1.2),
      Finset.mul_sum]
    linear_combination net.W * h1' - h2
  obtain ⟨v, hv, hvp⟩ := color_selector_one k net.W
    (inPayload net (fun a => codeOf G net.B (e a).1.1) (fun a => codeOf G net.B (e a).1.2) i)
    (selSel S i) (fun x => net.payload (Item.sel i x)) net.hk hPinlt
    (by
      have hb := payload_lt net ((selSel S i).image (Item.sel i))
      rwa [Finset.sum_image (s := selSel S i) (g := Item.sel i)
        (fun x _ y _ h => by injection h with h1 _)] at hb)
    hbal
  have hvp' : inPayload net (fun a => codeOf G net.B (e a).1.1) (fun a => codeOf G net.B (e a).1.2) i
      = (dL net.sh i + net.C * dR net.sh i) * codeOf G net.B v := hvp
  have hB : ∀ c : ℕ, c ≤ k → c * G.N ^ 2 < net.B :=
    fun c hc => lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) net.hB
  have hex := color_roles_extract
    (Finset.univ : Finset {a : Fin net.m // leftC net.sh a = i})
    (Finset.univ : Finset {a : Fin net.m // rightC net.sh a = i})
    (fun a => codeOf G net.B (e a).1.1) (fun a => codeOf G net.B (e a).1.2)
    (by
      rw [Finset.card_univ]
      show Fintype.card {a : Fin net.m // leftC net.sh a = i} = dL net.sh i
      rfl) (dL_le net.sh i) (codeOf_le G net.B v)
    (fun a _ => codeOf_le G net.B _) (by have := net.hC; omega) hvp'
  have hdR_le : dR net.sh i ≤ k := by have := dL_add_dR net.sh i; omega
  have hexL := SelectableFlowMoments.encoded_moments_constant
    (fun a : {a : Fin net.m // leftC net.sh a = i} => G.code (leftC net.sh a.1) (e a.1).1.1)
    (fun a => G.code_le _ _) (G.code_le _ v) (hB _ (dL_le net.sh i)) hex.1
  have hexR := SelectableFlowMoments.encoded_moments_constant
    (fun a : {a : Fin net.m // rightC net.sh a = i} => G.code (rightC net.sh a.1) (e a.1).1.2)
    (fun a => G.code_le _ _) (G.code_le _ v) (hB _ hdR_le) hex.2
  refine ⟨v, hv, ?_, ?_⟩
  · intro a hl
    exact (hexL ⟨a, hl⟩).symm
  · intro a hr
    exact (hexR ⟨a, hr⟩).symm

/-- **A conserving subset is the subset of a multicolored clique.** -/
theorem conserves_eq_subsetOf {S : Finset (net.Item)} (h : Conserves net S) :
    ∃ (v : ∀ i, G.V i) (hv : IsMClique G v), S = subsetOf net v hv := by
  classical
  obtain ⟨hsrc, _hdT⟩ := source_mem_of_conserves net h
  obtain ⟨e, q, he, hq, hres⟩ := injector_nf net h
  choose v hvsel hvl hvr using color_nf net h e he
  have hvleft : ∀ a : Fin net.m, v (leftC net.sh a) = (e a).1.1 :=
    fun a => G.code_inj _ (hvl (leftC net.sh a) a rfl)
  have hvright : ∀ a : Fin net.m, v (rightC net.sh a) = (e a).1.2 :=
    fun a => G.code_inj _ (hvr (rightC net.sh a) a rfl)
  have hvclique : IsMClique G v := by
    intro i j hij
    obtain ⟨a, ha⟩ : ∃ a : Fin net.m, net.ord a = ⟨(i, j), hij⟩ := ⟨_, net.ord.apply_symm_apply _⟩
    have hla : leftC net.sh a = i := by
      show (net.ord a : Pair k).1.1 = i
      rw [ha]
    have hra : rightC net.sh a = j := by
      show (net.ord a : Pair k).1.2 = j
      rw [ha]
    subst hla
    subst hra
    have h1 : (v (leftC net.sh a), v (rightC net.sh a))
        ∈ G.edgeSet (leftC net.sh a) (rightC net.sh a) := by
      rw [hvleft a, hvright a]; exact (e a).2
    exact h1
  have heo : ∀ a : Fin net.m, edgeOf net v hvclique a = e a :=
    fun a => Subtype.ext (Prod.ext (hvleft a) (hvright a))
  -- the carries are the residuals of the clique
  have hpay : ∀ i, payN net e i = edgePayN net v i := by
    intro i
    by_cases hi : i < net.m
    · unfold payN edgePayN edgePay
      rw [dite_eq_left hi, dite_eq_left hi]
      have hea : (e ⟨i, hi⟩) = ⟨((e ⟨i, hi⟩).1.1, (e ⟨i, hi⟩).1.2), (e ⟨i, hi⟩).2⟩ := rfl
      rw [hea]
      simp only [payload_edge]
      rw [hvleft ⟨i, hi⟩, hvright ⟨i, hi⟩]
    · unfold payN edgePayN
      rw [dite_eq_right hi, dite_eq_right hi]
  have hcarry : ∀ a : Fin net.m, q a = carryOf net v a := by
    intro a
    apply Fin.ext
    have h1 := hres a
    rw [Finset.sum_congr rfl (fun i _ => hpay i)] at h1
    show (q a : ℕ) = net.U - ∑ i ∈ Finset.range (a.val + 1), edgePayN net v i
    exact Nat.eq_sub_of_add_eq h1
  refine ⟨v, hvclique, ?_⟩
  ext x
  cases x with
  | source => simp [hsrc]
  | edge a xy =>
    rw [← mem_edgeSel, he a, Finset.mem_singleton, mem_subsetOf_edge net, heo a]
  | carry a r =>
    rw [← mem_carries, hq a, Finset.mem_singleton, mem_subsetOf_carry net, hcarry a]
  | left a x =>
    rw [← mem_leftSel, (pair_nf net h e he a).1, Finset.mem_singleton, mem_subsetOf_left net,
      hvleft a]
  | right a y =>
    rw [← mem_rightSel, (pair_nf net h e he a).2, Finset.mem_singleton, mem_subsetOf_right net,
      hvright a]
  | sel i x =>
    rw [← mem_selSel, hvsel i, Finset.mem_singleton, mem_subsetOf_sel net]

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
  Cut.exact_load_iff (forward net.sh) (net.d) S (net.T) (by omega)

theorem pairItems_disjoint {v : ∀ i, G.V i} {hv : IsMClique G v} {a b : Fin net.m} (hab : a ≠ b) :
    Disjoint ({Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
        Item.left a (v (leftC net.sh a)), Item.right a (v (rightC net.sh a))} :
          Finset (net.Item))
      {Item.edge b (edgeOf net v hv b), Item.carry b (carryOf net v b),
        Item.left b (v (leftC net.sh b)), Item.right b (v (rightC net.sh b))} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with h | h | h | h
  all_goals exact hab (inj_of_eq (by simp) (by simp) h)

theorem selItems_disjoint {v : ∀ i, G.V i} {i j : Fin k} (hij : i ≠ j) :
    Disjoint ({Item.sel i (v i)} : Finset (net.Item)) {Item.sel j (v j)} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_singleton] at hx hx'
  have h : Item.sel i (v i) = Item.sel j (v j) := hx.symm.trans hx'
  exact hij (inr_of_eq (by simp) (by simp) h)

theorem card_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) :
    (subsetOf net v hv).card = 4 * net.m + k + 1 := by
  classical
  have hsrc : Item.source ∉ ((Finset.univ.biUnion fun a : Fin net.m =>
      {Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
        Item.left a (v (leftC net.sh a)), Item.right a (v (rightC net.sh a))}) ∪
      Finset.univ.biUnion fun i : Fin k => {Item.sel i (v i)}) := by
    simp
  have hdisj : Disjoint (Finset.univ.biUnion fun a : Fin net.m =>
      {Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
        Item.left a (v (leftC net.sh a)), Item.right a (v (rightC net.sh a))})
      (Finset.univ.biUnion fun i : Fin k => {Item.sel i (v i)}) := by
    rw [Finset.disjoint_biUnion_left]
    intro a _
    rw [Finset.disjoint_biUnion_right]
    intro i
    simp
  unfold subsetOf
  rw [Finset.card_insert_of_notMem hsrc, Finset.card_union_of_disjoint hdisj,
    Finset.card_biUnion (fun a _ b _ hab => pairItems_disjoint net hab),
    Finset.card_biUnion (fun i _ j _ hij => selItems_disjoint net hij)]
  simp [mul_comm]

/-- The sizes of the items of the clique's subset, each by `rfl`. -/
theorem d_source' : net.d Item.source = net.W * (net.H + 2 * net.m) + net.U := rfl

theorem d_edge (a : Fin net.m) (x : G.V (leftC net.sh a)) (y : G.V (rightC net.sh a))
    (h : (x, y) ∈ G.edgeSet (leftC net.sh a) (rightC net.sh a)) :
    net.d (Item.edge a ⟨(x, y), h⟩)
      = net.W * 2 + (codeOf G net.B x + net.C * codeOf G net.B y) := by
  rw [Network.d_apply, Network.tag_apply, Network.payload_apply, tag_edge, payload_edge]

theorem d_edge' (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    net.d (Item.edge a (edgeOf net v hv a))
      = net.W * 2 + (codeOf G net.B (v (leftC net.sh a))
          + net.C * codeOf G net.B (v (rightC net.sh a))) :=
  d_edge net a _ _ _

theorem d_carry' (a : Fin net.m) (q : Fin (net.U + 1)) :
    net.d (Item.carry a q) = net.W * (net.H + 2 * (net.m - 1 - a.val)) + (q : ℕ) := rfl

theorem d_carryOf (v : ∀ i, G.V i) (a : Fin net.m) :
    net.d (Item.carry a (carryOf net v a))
      = net.W * (net.H + 2 * (net.m - 1 - a.val)) + residual net v (a.val + 1) :=
  d_carry' net a _

theorem d_left' (a : Fin net.m) (x : G.V (leftC net.sh a)) :
    net.d (Item.left a x) = net.W * 1 + codeOf G net.B x := rfl

theorem d_right' (a : Fin net.m) (y : G.V (rightC net.sh a)) :
    net.d (Item.right a y) = net.W * 1 + net.C * codeOf G net.B y := rfl

theorem d_sel' (i : Fin k) (x : G.V i) :
    net.d (Item.sel i x)
      = net.W * (k - 1) + (dL net.sh i + net.C * dR net.sh i) * codeOf G net.B x := rfl

/-- **The subset of a multicolored clique conserves.** -/
theorem subsetOf_conserves (v : ∀ i, G.V i) (hv : IsMClique G v) :
    Conserves net (subsetOf net v hv) := by
  classical
  refine (conserves_iff_load net _).2 ⟨?_, ?_⟩
  · rw [outflow_eq, sum_leave_zero]
    simp only [mem_subsetOf_source, ite_true, d_source']
  · intro t ht1 htK
    have htK' : t < 1 + 2 * net.m + k := htK
    by_cases htm : t ≤ net.m
    · -- an injector
      have ha' : t - 1 < net.m := by omega
      obtain ⟨a, rfl⟩ : ∃ a : Fin net.m, t = 1 + a.val :=
        ⟨⟨t - 1, ha'⟩, by show t = 1 + (t - 1); omega⟩
      rw [outflow_eq, inflow_eq, sum_leave_inj _ net.d a, edgeSel_subsetOf, carries_subsetOf,
        Finset.sum_singleton, Finset.sum_singleton, d_edge', d_carryOf]
      by_cases ha0 : a.val = 0
      · rw [ha0]
        simp only [Nat.add_zero, Nat.sub_zero, zero_add]
        rw [sum_enter_one]
        simp only [mem_subsetOf_source, ite_true, d_source']
        have hm := m_pos net.sh
        have h1 : (((2 + (net.H + 2 * (net.m - 1)) : ℕ) : ℤ))
            = ((net.H + 2 * net.m : ℕ) : ℤ) := by
          have h : 2 + (net.H + 2 * (net.m - 1)) = net.H + 2 * net.m := by omega
          have h1 := h
          exact_mod_cast h1
        have h2 : (((residual net v (0 + 1) + (codeOf G net.B (v (leftC net.sh a))
            + net.C * codeOf G net.B (v (rightC net.sh a))) : ℕ) : ℤ)) = ((net.U : ℕ) : ℤ) := by
          have h2 := residual_succ_add net v a
          rw [ha0] at h2
          rw [residual_zero] at h2
          exact_mod_cast h2
        push_cast at h1 h2 ⊢
        linear_combination net.W * h1 + h2
      · have hb : a.val - 1 < net.m := by have := a.isLt; omega
        have hnode : 1 + a.val = 2 + (a.val - 1) := by omega
        have hb' : (⟨a.val - 1, hb⟩ : Fin net.m).val + 1 < net.m := by
          show a.val - 1 + 1 < net.m
          omega
        rw [hnode, sum_enter_succ _ net.d ⟨a.val - 1, hb⟩ hb', carries_subsetOf,
          Finset.sum_singleton, d_carryOf]
        have h1 : (((2 + (net.H + 2 * (net.m - 1 - a.val)) : ℕ) : ℤ))
            = ((net.H + 2 * (net.m - 1 - (a.val - 1)) : ℕ) : ℤ) := by
          have h : 2 + (net.H + 2 * (net.m - 1 - a.val))
              = net.H + 2 * (net.m - 1 - (a.val - 1)) := by omega
          exact_mod_cast h
        have ha1 : a.val - 1 + 1 = a.val := by omega
        rw [ha1]
        have h2 : (((residual net v (a.val + 1) + (codeOf G net.B (v (leftC net.sh a))
            + net.C * codeOf G net.B (v (rightC net.sh a))) : ℕ) : ℤ))
            = ((residual net v a.val : ℕ) : ℤ) := by
          have h2 := residual_succ_add net v a
          simp only [edgePay] at h2
          exact_mod_cast h2
        push_cast at h1 h2 ⊢
        linear_combination net.W * h1 + h2
    · by_cases ht2m : t ≤ 2 * net.m
      · -- a pair node
        have ha' : t - 1 - net.m < net.m := by omega
        obtain ⟨a, rfl⟩ : ∃ a : Fin net.m, t = 1 + net.m + a.val :=
          ⟨⟨t - 1 - net.m, ha'⟩, by show t = 1 + net.m + (t - 1 - net.m); omega⟩
        rw [outflow_eq, inflow_eq, sum_leave_pair _ net.d a, leftSel_subsetOf,
          rightSel_subsetOf, Finset.sum_singleton, Finset.sum_singleton,
          sum_enter_pair _ net.d a, edgeSel_subsetOf, Finset.sum_singleton, d_edge', d_left', d_right']
        push_cast
        ring
      · -- a color node
        have hi' : t - 1 - 2 * net.m < k := by omega
        obtain ⟨i, rfl⟩ : ∃ i : Fin k, t = 1 + 2 * net.m + i.val :=
          ⟨⟨t - 1 - 2 * net.m, hi'⟩, by
            show t = 1 + 2 * net.m + (t - 1 - 2 * net.m)
            omega⟩
        rw [outflow_eq, inflow_eq, sum_leave_col _ net.d i, selSel_subsetOf,
          Finset.sum_singleton, sum_enter_col _ net.d i]
        simp only [leftSel_subsetOf, rightSel_subsetOf, Finset.sum_singleton, d_left', d_right', d_sel']
        have hL : (∑ a ∈ lefts net.sh i, (net.W * 1 + codeOf G net.B (v (leftC net.sh a))))
            = ∑ _a ∈ lefts net.sh i, (net.W * 1 + codeOf G net.B (v i)) :=
          Finset.sum_congr rfl fun a ha => by rw [mem_lefts.mp ha]
        have hR : (∑ a ∈ rights net.sh i,
              (net.W * 1 + net.C * codeOf G net.B (v (rightC net.sh a))))
            = ∑ _a ∈ rights net.sh i, (net.W * 1 + net.C * codeOf G net.B (v i)) :=
          Finset.sum_congr rfl fun a ha => by rw [mem_rights.mp ha]
        rw [hL, hR]
        simp only [card_lefts, card_rights, mul_one, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        push_cast
        have hdr : (((net.W * (dL net.sh i + dR net.sh i) : ℕ) : ℤ)) = ((net.W * (k - 1) : ℕ) : ℤ) := by
          have h : net.W * (dL net.sh i + dR net.sh i) = net.W * (k - 1) := by rw [dL_add_dR]
          exact_mod_cast h
        push_cast at hdr
        rw [← hdr]
        ring

/-- `subsetOf` is injective on the multicolored cliques. -/
theorem subsetOf_injective {v w : ∀ i, G.V i} {hv : IsMClique G v} {hw : IsMClique G w}
    (h : subsetOf net v hv = subsetOf net w hw) : v = w := by
  funext i
  have hmem : Item.sel i (v i) ∈ subsetOf net v hv := (mem_subsetOf_sel net).mpr rfl
  rw [h, mem_subsetOf_sel net] at hmem
  exact hmem

/-- **The conserving subsets are exactly the subsets of the multicolored cliques.** -/
theorem conserves_iff {S : Finset (net.Item)} :
    Conserves net S ↔ ∃ (v : ∀ i, G.V i) (hv : IsMClique G v), subsetOf net v hv = S :=
  ⟨fun h => by
    obtain ⟨v, hv, rfl⟩ := conserves_eq_subsetOf net h
    exact ⟨v, hv, rfl⟩,
   fun h => by
    obtain ⟨v, hv, hS⟩ := h
    rw [← hS]
    exact subsetOf_conserves net v hv⟩

/-- **Every conserving subset has `4m + k + 1` items.** -/
theorem card_conserves {S : Finset (net.Item)} (h : Conserves net S) :
    S.card = 4 * net.m + k + 1 := by
  obtain ⟨v, hv, hS⟩ := (conserves_iff net).1 h
  rw [← hS, card_subsetOf net]

open Classical in
/-- The conserving subsets, as a finset. -/
noncomputable def conservingSet (net : Network k G) : Finset (Finset (net.Item)) :=
  Finset.powerset Finset.univ |>.filter fun S => ∀ t ∈ Finset.range (1 + 2 * net.m + k),
    SignedFilter.cutError net.src net.dst net.d S net.T t = 0

theorem mem_conservingSet {S : Finset (net.Item)} :
    S ∈ conservingSet net ↔ Conserves net S := by
  simp only [conservingSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    SignedFilter.cutError, sub_eq_zero]
  exact Iff.rfl

theorem cutError_eq_zero_iff (S : Finset (net.Item)) (t : ℕ) :
    SignedFilter.cutError (net.src) (net.dst) (net.d) S (net.T) t = 0 ↔
      Cut.cutLoad (net.src) (net.dst) (net.d) S (t + 1) = net.T := by
  simp [SignedFilter.cutError, sub_eq_zero]

/-- **The signed count of the conserving subsets of the network is the number of multicolored
cliques, up to the sign of a subset of `4m + k + 1` items.** -/
theorem signedCount_eq :
    SignedFilter.signedCount (net.src) (net.dst) (net.d) (net.T)
      = (-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G) := by
  classical
  have h1 : SignedFilter.signedCount (net.src) (net.dst) (net.d) (net.T)
      = ∑ S ∈ conservingSet net, ((-1 : ℤ) ^ (S.card : ℕ)) := by
    unfold SignedFilter.signedCount conservingSet
    rw [@Finset.sum_filter _ _ _ _ _ (fun _ => Classical.propDecidable _) _]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> rfl
  rw [h1]
  calc
    (∑ S ∈ conservingSet net, ((-1 : ℤ) ^ (S.card : ℕ)))
        = ∑ c : {f : ∀ i, G.V i // IsMClique G f},
            ((-1 : ℤ) ^ ((subsetOf net c.1 c.2).card : ℕ)) := by
      refine (Finset.sum_nbij (fun c : {f : ∀ i, G.V i // IsMClique G f} => subsetOf net c.1 c.2)
        (fun c _ => (mem_conservingSet net).mpr (subsetOf_conserves net c.1 c.2))
        (fun c _ d _ h => Subtype.ext (subsetOf_injective net h)) ?_ ?_).symm
      · intro S hS
        obtain ⟨v, hv, rfl⟩ := (conserves_iff net).1 ((mem_conservingSet net).mp hS)
        exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
      · intro c _
        rfl
    _ = ((-1 : ℤ) ^ (4 * net.m + k + 1)) * (mcliqueCount G) := by
      rw [Finset.sum_congr rfl (fun c _ => by rw [card_subsetOf net c.1 c.2])]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.card_univ]
      rfl

end Conserves

end HasseStarForest.CliqueNetwork
