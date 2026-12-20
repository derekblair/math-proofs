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
def carr (S : Finset (Item k G sh)) : Fin (sh.m + 1) → Finset (Fin (sh.U + 1)) :=
  Fin.cases (if Item.source ∈ S then {Fin.last sh.U} else ∅) (fun a => carries S a)

/-- Their total payload. -/
def Qsum (S : Finset (Item k G sh)) (t : Fin (sh.m + 1)) : ℕ := ∑ c ∈ carr S t, (c : ℕ)

theorem carr_zero (S : Finset (Item k G sh)) :
    carr S 0 = if Item.source ∈ S then {Fin.last sh.U} else ∅ := rfl

theorem carr_succ (S : Finset (Item k G sh)) (a : Fin sh.m) :
    carr S a.succ = carries S a := rfl

theorem Qsum_succ (S : Finset (Item k G sh)) (a : Fin sh.m) :
    Qsum S a.succ = ∑ q ∈ carries S a, (q : ℕ) := by
  rw [Qsum, carr_succ]

/-- The same, indexed by a natural number. -/
def carrN (S : Finset (Item k G sh)) (t : ℕ) : Finset (Fin (sh.U + 1)) :=
  carr S ⟨t % (sh.m + 1), Nat.mod_lt _ (Nat.succ_pos sh.m)⟩

theorem carrN_eq (S : Finset (Item k G sh)) {t : ℕ} (h : t < sh.m + 1) :
    carrN S t = carr S ⟨t, h⟩ := by
  unfold carrN
  exact congrArg (carr S) (Fin.ext (Nat.mod_eq_of_lt h))

/-- The total payload of the carries entering injector `t`, indexed by a natural number. -/
def QN (S : Finset (Item k G sh)) (t : ℕ) : ℕ := ∑ c ∈ carrN S t, (c : ℕ)

theorem QN_eq (S : Finset (Item k G sh)) {t : ℕ} (h : t < sh.m + 1) :
    QN S t = Qsum S ⟨t, h⟩ := by
  rw [QN, carrN_eq S h]

/-- The real edges selected at injector `a`, as items. -/
def edgesN (S : Finset (Item k G sh)) (a : ℕ) : Finset (Item k G sh) :=
  if h : a < sh.m then (edgeSel S ⟨a, h⟩).image (Item.edge ⟨a, h⟩) else ∅

/-- All the real edges available to injector `a`, as items. -/
def domainN (sh : Shape k G) (a : ℕ) : Finset (Item k G sh) :=
  if h : a < sh.m then (Finset.univ : Finset (Edge sh ⟨a, h⟩)).image (Item.edge ⟨a, h⟩) else ∅

theorem edgesN_eq (S : Finset (Item k G sh)) {a : ℕ} (h : a < sh.m) :
    edgesN S a = (edgeSel S ⟨a, h⟩).image (Item.edge ⟨a, h⟩) := dif_pos h

theorem domainN_eq (sh : Shape k G) {a : ℕ} (h : a < sh.m) :
    domainN sh a = (Finset.univ : Finset (Edge sh ⟨a, h⟩)).image (Item.edge ⟨a, h⟩) := dif_pos h

theorem sum_edgesN {M : Type*} [AddCommMonoid M] (S : Finset (Item k G sh)) {a : ℕ} (h : a < sh.m)
    (f : Item k G sh → M) :
    ∑ e ∈ edgesN S a, f e = ∑ xy ∈ edgeSel S ⟨a, h⟩, f (Item.edge ⟨a, h⟩ xy) := by
  rw [edgesN_eq S h, Finset.sum_image (fun x _ y _ h' => edge_injective sh _ h') f]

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
    edgePayN net v a.val = edgePay net v a := dif_pos a.isLt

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
      · rw [dif_pos hi]; exact edgePay_le net v ⟨i, hi⟩
      · rw [dif_neg hi]; simp
    _ = ((Finset.range t).filter (fun i => i < net.m)).card * ((1 + net.C) * Amax G net.B) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ net.m * ((1 + net.C) * Amax G net.B) := by
      refine Nat.mul_le_mul_right _ ?_
      refine Finset.card_le_card ?_
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp [hi.2]
    _ = net.m * (1 + net.C) * Amax G net.B := by ring

/-- The carry leaving injector `a`: `U` minus the payloads of the edges chosen at the injectors
`0, …, a`. -/
def residual (v : ∀ i, G.V i) (t : ℕ) : ℕ := net.U - ∑ i ∈ Finset.range t, edgePayN net v i

/-- The label of the carry item leaving injector `a`. -/
def carryOf (v : ∀ i, G.V i) (a : Fin net.m) : Fin (net.U + 1) :=
  ⟨residual net v (a.val + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

/-- The subset of items that the multicolored clique `v` selects. -/
def subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) : Finset (Item net) :=
  insert Item.source
    (⋃ a : Fin net.m, {Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
        Item.left a (v (leftC net.toShape a)), Item.right a (v (rightC net.toShape a))}
      ∪ ⋃ i : Fin k, {Item.sel i (v i)})

@[simp] theorem mem_subsetOf_source : Item.source ∈ subsetOf net v hv := by
  simp [subsetOf]

theorem mem_subsetOf_sel {i : Fin k} {x : G.V i} :
    Item.sel i x ∈ subsetOf net v hv ↔ x = v i := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · intro hmem
    rcases hmem with h | ⟨a, h⟩ | ⟨j, hj⟩
    · exact absurd h (by simp)
    · rcases h with h | h | h | h <;> exact absurd h (by simp)
    · injection hj with h1 h2
      subst h1
      exact h2
  · rintro rfl
    exact Or.inr ⟨Or.inr ⟨i, rfl⟩⟩

theorem mem_subsetOf_edge {a : Fin net.m} {xy : Edge net.toShape a} :
    Item.edge a xy ∈ subsetOf net v hv ↔ xy = edgeOf net v hv a := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · intro hmem
    rcases hmem with h | ⟨a', h⟩ | ⟨j, hj⟩
    · exact absurd h (by simp)
    · rcases h with h | h | h | h
      · injection h with h1 h2
        subst h1
        exact h2
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr ⟨Or.inl ⟨a, Or.inl rfl⟩⟩

theorem mem_subsetOf_carry {a : Fin net.m} {r : Fin (net.U + 1)} :
    Item.carry a r ∈ subsetOf net v hv ↔ r = carryOf net v a := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · intro hmem
    rcases hmem with h | ⟨a', h⟩ | ⟨j, hj⟩
    · exact absurd h (by simp)
    · rcases h with h | h | h | h
      · exact absurd h (by simp)
      · injection h with h1 h2
        subst h1
        exact h2
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr ⟨Or.inl ⟨a, Or.inr (Or.inl rfl)⟩⟩

theorem mem_subsetOf_left {a : Fin net.m} {x : G.V (leftC net.toShape a)} :
    Item.left a x ∈ subsetOf net v hv ↔ x = v (leftC net.toShape a) := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · intro hmem
    rcases hmem with h | ⟨a', h⟩ | ⟨j, hj⟩
    · exact absurd h (by simp)
    · rcases h with h | h | h | h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · injection h with h1 h2
        subst h1
        exact h2
      · exact absurd h (by simp)
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr ⟨Or.inl ⟨a, Or.inr (Or.inr (Or.inl rfl))⟩⟩

theorem mem_subsetOf_right {a : Fin net.m} {y : G.V (rightC net.toShape a)} :
    Item.right a y ∈ subsetOf net v hv ↔ y = v (rightC net.toShape a) := by
  simp only [subsetOf, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · intro hmem
    rcases hmem with h | ⟨a', h⟩ | ⟨j, hj⟩
    · exact absurd h (by simp)
    · rcases h with h | h | h | h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · injection h with h1 h2
        subst h1
        exact h2
    · exact absurd hj (by simp)
  · rintro rfl
    exact Or.inr ⟨Or.inl ⟨a, Or.inr (Or.inr (Or.inr rfl)))⟩⟩

/-- The item families that the clique selects are singletons. -/
theorem edgeSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    edgeSel (subsetOf net v hv) a = {edgeOf net v hv a} := by
  ext xy
  rw [mem_edgeSel, mem_subsetOf_edge]

theorem carries_subsetOf (v : ∀ i, G.V i) (a : Fin net.m) :
    carries (subsetOf net v hv) a = {carryOf net v a} := by
  ext r
  rw [mem_carries, mem_subsetOf_carry]

theorem leftSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    leftSel (subsetOf net v hv) a = {v (leftC net.toShape a)} := by
  ext x
  rw [mem_leftSel, mem_subsetOf_left]

theorem rightSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (a : Fin net.m) :
    rightSel (subsetOf net v hv) a = {v (rightC net.toShape a)} := by
  ext y
  rw [mem_rightSel, mem_subsetOf_right]

theorem selSel_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) (i : Fin k) :
    selSel (subsetOf net v hv) i = {v i} := by
  ext x
  rw [mem_selSel, mem_subsetOf_sel]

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

theorem T_pos : 0 < T net := by
  have h : 0 < net.W * (net.H + 2 * net.m) + net.U := Nat.mul_pos (W_pos net) (by omega)
  exact_mod_cast h

/-- A family of items carries at most the total payload of all items. -/
theorem sum_family_le_total {ι : Type*} (T : Finset ι) (c : ι → Item net)
    (hc : Function.Injective c) (g : Item net → ℕ) :
    ∑ i ∈ T, g (c i) ≤ ∑ e : Item net, g e :=
  calc
    ∑ i ∈ T, g (c i) = ∑ e ∈ T.image c, g e := (Finset.sum_image (fun x _ y _ h => hc h) g).symm
    _ ≤ ∑ e ∈ Finset.univ, g e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem payload_family_lt {ι : Type*} (T : Finset ι) (c : ι → Item net)
    (hc : Function.Injective c) : ∑ i ∈ T, payload net (c i) < net.W :=
  lt_of_le_of_lt (sum_family_le_total T c hc (payload net)) net.hW

theorem payload_lt (T : Finset (Item net)) : ∑ e ∈ T, payload net e < net.W :=
  lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.subset_univ T)) net.hW

theorem U_lt_W : net.U < net.W := by
  have h : net.U = ∑ e ∈ ({Item.source} : Finset (Item net)), payload net e := by simp
  rw [h]
  exact payload_lt _

/-- A subset conserves when it carries the supply across every cut. -/
def Conserves (net : Network k G) (S : Finset (Item net)) : Prop :=
  ∀ t ∈ Finset.range (1 + 2 * net.m + k), Cut.cutLoad (src net) (dst net) (d net) S (t + 1) = T net

theorem conserve_out_zero {S : Finset (Item net)} (h : Conserves net S) :
    Cut.outflow (src net) (d net) S 0 = T net :=
  ((Cut.exact_load_iff (forward net.toShape) (d net) S (T net) (by omega)).1 h).1

/-- At every internal node, the size leaving `S`'s items equals the size entering it. -/
theorem conserve_node {S : Finset (Item net)} (h : Conserves net S) {t : ℕ} (h1 : 1 ≤ t)
    (hK : t < 1 + 2 * net.m + k) :
    ∑ e ∈ leave S t, d net e = ∑ e ∈ enter S t, d net e := by
  have ho := ((Cut.exact_load_iff (forward net.toShape) (d net) S (T net) (by omega)).1 h).2 t h1 hK
  rw [outflow_eq, inflow_eq] at ho
  exact Nat.cast_inj.mp ho

theorem sum_d (T : Finset (Item net)) :
    ∑ e ∈ T, d net e = net.W * ∑ e ∈ T, tag net e + ∑ e ∈ T, payload net e := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => rfl

/-- A node balance of sizes splits into its tag half and its payload half. -/
theorem split_d {T₁ T₂ : Finset (Item net)} (h₁ : ∑ e ∈ T₁, payload net e < net.W)
    (h₂ : ∑ e ∈ T₂, payload net e < net.W) (h : ∑ e ∈ T₁, d net e = ∑ e ∈ T₂, d net e) :
    (∑ e ∈ T₁, tag net e = ∑ e ∈ T₂, tag net e) ∧
      (∑ e ∈ T₁, payload net e = ∑ e ∈ T₂, payload net e) := by
  rw [sum_d, sum_d] at h
  exact split_weight h₁ h₂ h

/-- The source item of a conserving subset is selected and carries the supply. -/
theorem source_mem_of_conserves {S : Finset (Item net)} (h : Conserves net S) :
    Item.source ∈ S ∧ ((d net Item.source : ℕ) : ℤ) = T net := by
  have ho := conserve_out_zero h
  rw [outflow_eq, sum_leave_zero (g := fun e => (d net e : ℕ))] at ho
  by_cases hsrc : Item.source ∈ S
  · rw [if_pos hsrc] at ho
    exact ⟨hsrc, ho⟩
  · rw [if_neg hsrc] at ho
    exact absurd ho (by have := T_pos net; simp; linarith)

theorem sum_tag_carries (S : Finset (Item net)) (a : Fin net.m) :
    ∑ q ∈ carries S a, tag net (Item.carry a q) =
      (carries S a).card * (net.H + 2 * (net.m - 1 - a.val)) :=
  sum_eq_card_mul _ _ _ fun q _ => tag_carry ..

theorem sum_tag_edge (S : Finset (Item net)) (a : Fin net.m) :
    ∑ xy ∈ edgeSel S a, tag net (Item.edge a xy) = (edgeSel S a).card * 2 :=
  sum_eq_card_mul _ _ _ fun xy _ => tag_edge ..

theorem sum_tag_left (S : Finset (Item net)) (a : Fin net.m) :
    ∑ x ∈ leftSel S a, tag net (Item.left a x) = (leftSel S a).card * 1 :=
  sum_eq_card_mul _ _ _ fun x _ => tag_left ..

theorem sum_tag_right (S : Finset (Item net)) (a : Fin net.m) :
    ∑ y ∈ rightSel S a, tag net (Item.right a y) = (rightSel S a).card * 1 :=
  sum_eq_card_mul _ _ _ fun y _ => tag_right ..

theorem sum_tag_sel (S : Finset (Item net)) (i : Fin k) :
    ∑ x ∈ selSel S i, tag net (Item.sel i x) = (selSel S i).card * (k - 1) :=
  sum_eq_card_mul _ _ _ fun x _ => tag_sel ..

/-- The payload of the edge selected at injector `i`, indexed by a natural number. -/
def payN (net : Network k G) (e : (a : Fin net.m) → Edge net.toShape a) (i : ℕ) : ℕ :=
  if h : i < net.m then payload net (Item.edge ⟨i, h⟩ (e ⟨i, h⟩)) else 0

/-- **The injector normal form.**  In a conserving subset the source item is selected and every
injector passes exactly one real edge and exactly one carry; the carry out of injector `a` is
`U` minus the payloads of the edges chosen at the injectors `0, …, a`. -/
theorem injector_nf {S : Finset (Item net)} (h : Conserves net S) :
    ∃ (e : (a : Fin net.m) → Edge net.toShape a) (q : Fin net.m → Fin (net.U + 1)),
      (∀ a, edgeSel S a = {e a}) ∧ (∀ a, carries S a = {q a}) ∧
      ∀ a : Fin net.m, (q a : ℕ) + ∑ i ∈ Finset.range (a.val + 1), payN net e i = net.U := by
  classical
  obtain ⟨hsrc, _hdT⟩ := source_mem_of_conserves h
  have hcarr0 : carr S 0 = {Fin.last net.U} := by rw [carr_zero, if_pos hsrc]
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
        = (∑ q ∈ carries S a, (q : ℕ)) + ∑ xy ∈ edgeSel S a, payload net (Item.edge a xy)) := by
    intro a
    have hcon := conserve_node h (t := 1 + a.val) (by omega) (by have := a.isLt; omega)
    obtain ⟨h1, h2⟩ := split_d (payload_lt _) (payload_lt _) hcon
    rw [sum_leave_inj S (fun e => tag net e) a, sum_tag_edge, sum_tag_carries] at h1
    rw [sum_leave_inj S (fun e => payload net e) a] at h2
    by_cases ha0 : a.val = 0
    · have a0 : a = 0 := Fin.ext ha0
      subst a0
      rw [sum_enter_one, if_pos hsrc] at h1 h2
      rw [Fin.castSucc_zero, carr_zero, if_pos hsrc]
      simp only [tag_source, payload_source, Finset.card_singleton, one_mul, Finset.sum_singleton,
        Fin.val_last]
      exact ⟨by omega, by omega⟩
    · have hb : a.val - 1 < net.m := by have := a.isLt; omega
      have hnode : 1 + a.val = 2 + (a.val - 1) := by omega
      rw [hnode] at h1 h2
      rw [sum_enter_succ S (fun e => tag net e) ⟨a.val - 1, hb⟩ (by omega), sum_tag_carries,
        sum_enter_succ S (fun e => payload net e) ⟨a.val - 1, hb⟩ (by omega)] at h1 h2
      have hsub : net.m - 1 - (a.val - 1) = net.m - a.val := by omega
      rw [hsub] at h1
      have hcarr : carr S (Fin.castSucc a) = carries S ⟨a.val - 1, hb⟩ :=
        carr_succ S ⟨a.val - 1, hb⟩
      rw [hcarr]
      exact ⟨by omega, by rw [Qsum]; omega⟩
  -- the normal form of the record
  obtain ⟨-, -, hnf⟩ :=
    injector_normal_form net.m net.H net.W net.U (carrN S) (edgesN S) (domainN net.toShape)
      (fun _ e => payload net e) (by have := net.hHm; omega)
      (by rw [carrN_eq S (by omega), hcarr0]; exact Finset.subset.refl _)
      (by rw [carrN_eq S (by omega), hcarr0]; simp)
      (U_lt_W net)
      (fun a ha => edgesN_subset_domainN S ha)
      (fun a ha => by
        rw [card_domainN]
        have hle := Finset.single_le_sum
          (f := fun a : Fin net.m => (Fintype.card (Edge net.toShape a) : ℕ))
          (fun _ _ => le_refl 0) (Finset.mem_univ ⟨a, ha⟩)
        have := net.hHe
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega)
      (fun a ha => by rw [carrN_eq S (by omega)]; exact hcarr_lt _)
      (fun a ha => by
        rw [carrN_eq S (by omega)]
        have hsucc : (Fin.succ ⟨a, ha⟩ : Fin (net.m + 1)) = ⟨a + 1, by omega⟩ := rfl
        rw [← hsucc, carr_succ]
        exact add_lt_add (payload_family_lt _ _ (carry_injective _ _)) (payload_lt _))
      (fun a ha => by
        obtain ⟨h1, h2⟩ := bal ⟨a, ha⟩
        have hm : net.m - (a + 1) = net.m - 1 - a := by omega
        rw [hm, carrN_eq S (by omega), carrN_eq S (by omega)]
        have hcs : Fin.castSucc (⟨a, ha⟩ : Fin net.m) = ⟨a, by omega⟩ := rfl
        have hss : (Fin.succ ⟨a, ha⟩ : Fin (net.m + 1)) = ⟨a + 1, by omega⟩ := rfl
        rw [hcs] at h1 h2
        rw [hss, carr_succ] at h1 h2
        rw [card_edgesN S ha, sum_edgesN S ha]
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
        Qsum S (Fin.castSucc a) = (r : ℕ) + payload net (Item.edge a (e a)) := by
    intro a
    obtain ⟨e₀, he₀, q, r, hedges, hq, hr, hqr⟩ := hnf a.val a.isLt
    have hin : carrN S a.val = carr S (Fin.castSucc a) := carrN_eq S a.isLt
    have hout : carrN S (a.val + 1) = carr S a.succ := carrN_eq S (by omega)
    rw [hin] at hq
    rw [hout] at hr
    have hsingle : edgesN S a.val = {Item.edge a (e a)} := by
      rw [edgesN_eq S a.isLt, he a, Finset.image_singleton]
    have heq : Item.edge a (e a) = e₀ := by rw [hedges, hsingle] at he₀; exact he₀.symm
    rw [heq] at hqr
    exact ⟨r, hr, by rw [Qsum, hq, Finset.sum_singleton]; exact hqr⟩
  choose q hq hqp using step
  refine ⟨e, q, he, fun a => by rw [← hq a, carr_succ], ?_⟩
  -- the carries are the residuals (`path_prefix`)
  have hrec : ∀ i < net.m, QN S i = QN S (i + 1) + payN net e i := by
    intro i hi
    rw [QN_eq S (by omega), QN_eq S (by omega)]
    have hcs : Fin.castSucc (⟨i, hi⟩ : Fin net.m) = ⟨i, by omega⟩ := rfl
    have hss : (Fin.succ ⟨i, hi⟩ : Fin (net.m + 1)) = ⟨i + 1, by omega⟩ := rfl
    rw [← hcs, ← hss, hqp ⟨i, hi⟩]
    have hq1 := hq ⟨i, hi⟩
    rw [hss, carr_succ] at hq1
    rw [Qsum, hq1, Finset.sum_singleton]
    simp only [payN, dif_pos hi]
  have hres := path_prefix (payN net e) (QN S) net.m hrec
  intro a
  have h1 := hres (a.val + 1) (by omega)
  rw [QN_eq S (by omega)] at h1
  have hss : (Fin.succ a : Fin (net.m + 1)) = ⟨a.val + 1, by omega⟩ := rfl
  rw [← hss, Qsum, hq a, Finset.sum_singleton] at h1
  have h0 : QN S 0 = net.U := by
    rw [QN_eq S (by omega)]
    have h00 : (⟨0, by omega⟩ : Fin (net.m + 1)) = 0 := rfl
    rw [h00, Qsum, hcarr0]
    simp
  rw [h0] at h1
  exact h1

/-- **The pair normal form.**  The pair node of injector `a` passes its incoming real edge on to
exactly one candidate of either color: the two endpoints of the edge. -/
theorem pair_nf {S : Finset (Item net)} (h : Conserves net S)
    (e : (a : Fin net.m) → Edge net.toShape a) (he : ∀ a, edgeSel S a = {e a}) (a : Fin net.m) :
    leftSel S a = {(e a).1.1} ∧ rightSel S a = {(e a).1.2} := by
  obtain ⟨⟨x, y⟩, hy⟩ := e a
  have hcon := conserve_node h (t := 1 + net.toShape.m + a.val) (by omega)
    (by have := a.isLt; omega)
  rw [sum_leave_pair S (fun e => d net e) a, sum_enter_pair S (fun e => d net e) a, he a,
    Finset.sum_singleton] at hcon
  have hin : codeOf G net.B x + net.C * codeOf G net.B y < net.W := by
    have hp := payload_lt ({Item.edge a ⟨(x, y), hy⟩} : Finset (Item net))
    simpa using hp
  have hout : (∑ x ∈ leftSel S a, codeOf G net.B x) + net.C * ∑ y ∈ rightSel S a, codeOf G net.B y
      < net.W := by
    rw [← Finset.mul_sum, ← sum_leave_pair S (fun e => payload net e) a]
    exact payload_lt _
  refine pair_role_one_of_pointwise (leftSel S a) (rightSel S a) (fun x => codeOf G net.B x)
    (fun y => codeOf G net.B y) x y (codeOf_inj G net.B) (codeOf_inj G net.B)
    (codeOf_pos G net.B x) (codeOf_pos G net.B y) (codeOf_le G net.B x)
    (fun x _ => codeOf_le G net.B x) (by have := net.hC; have := net.hk; omega) hin hout ?_
  rw [sum_d, sum_d, sum_tag_left, sum_tag_right] at hcon
  simp only [mul_one, payload_left, payload_right] at hcon
  rw [Finset.mul_sum] at hcon ⊢
  simp only [d, tag_edge, tag_left, tag_right, payload_left, payload_right]
  linear_combination hcon

/-- **The color normal form.**  The color node of `i` selects exactly one candidate `v`, and
every endpoint of a selected real edge incident with `i` has the code of `v`. -/
theorem color_nf {S : Finset (Item net)} (h : Conserves net S)
    (e : (a : Fin net.m) → Edge net.toShape a) (he : ∀ a, edgeSel S a = {e a}) (i : Fin k) :
    ∃ v : G.V i, selSel S i = {v} ∧
      (∀ a (hl : leftC net.toShape a = i), G.code i v = G.code (leftC net.toShape a) (e a).1.1) ∧
      (∀ a (hr : rightC net.toShape a = i), G.code i v = G.code (rightC net.toShape a) (e a).1.2) := by
  classical
  have hpair := pair_nf h e he
  have hcon := conserve_node h (t := 1 + 2 * net.toShape.m + i.val) (by omega)
    (by have := i.isLt; omega)
  rw [sum_leave_col S (fun e => d net e) i, sum_enter_col S (fun e => d net e) i] at hcon
  rw [Finset.sum_congr rfl (fun a _ => by rw [(hpair a).1, Finset.sum_singleton]),
    Finset.sum_congr rfl (fun a _ => by rw [(hpair a).2, Finset.sum_singleton])] at hcon
  -- the incoming payload, as a sum over the incidences
  have hsubL : ∀ F : Fin net.m → ℕ,
      (∑ a : {a : Fin net.m // leftC net.toShape a = i}, F a)
        = ∑ a ∈ lefts net.toShape i, F a := by
    intro F
    exact (Finset.sum_subtype _ (fun a => leftC net.toShape a = i) fun a ha => mem_lefts.mp ha F).symm
  have hsubR : ∀ F : Fin net.m → ℕ,
      (∑ a : {a : Fin net.m // rightC net.toShape a = i}, F a)
        = ∑ a ∈ rights net.toShape i, F a := by
    intro F
    exact (Finset.sum_subtype _ (fun a => rightC net.toShape a = i) fun a ha => mem_rights.mp ha F).symm
  have hPinlt : (∑ a : {a : Fin net.m // leftC net.toShape a = i}, codeOf G net.B (e a).1.1)
      + net.C * ∑ a : {a : Fin net.m // rightC net.toShape a = i}, codeOf G net.B (e a).1.2
        < net.W := by
    have h1 : (∑ a : {a : Fin net.m // leftC net.toShape a = i}, codeOf G net.B (e a).1.1)
        ≤ ∑ e : Item net, payload net e := by
      rw [hsubL]
      refine le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ?_
      exact sum_family_le_total _ (fun a => Item.left a (e a).1.1) (left_injective _ _)
    have h2 : net.C * ∑ a : {a : Fin net.m // rightC net.toShape a = i}, codeOf G net.B (e a).1.2
        ≤ ∑ e : Item net, payload net e := by
      rw [Finset.mul_sum, hsubR]
      refine le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ?_
      exact sum_family_le_total _ (fun a => Item.right a (e a).1.2) (right_injective _ _)
    exact add_lt_add (lt_of_le_of_lt h1 net.hW) (lt_of_le_of_lt h2 net.hW)
  -- the balance at the color node
  have hbal : net.W * (k - 1)
        + ((∑ a : {a : Fin net.m // leftC net.toShape a = i}, codeOf G net.B (e a).1.1)
          + net.C * ∑ a : {a : Fin net.m // rightC net.toShape a = i}, codeOf G net.B (e a).1.2)
      = net.W * ((selSel S i).card * (k - 1)) + ∑ x ∈ selSel S i, payload net (Item.sel i x) := by
    rw [sum_d, sum_tag_sel] at hcon
    simp only [d, tag_left, tag_right, payload_left, payload_right] at hcon
    rw [sum_const_add, sum_const_add, card_lefts, card_rights, ← Finset.mul_sum, hsubL, hsubR] at hcon
    simp only [mul_one] at hcon
    linear_combination net.W * (dL_add_dR net.toShape i) + hcon
  obtain ⟨v, hv, hvp⟩ := color_selector_one k net.W
    ((∑ a : {a : Fin net.m // leftC net.toShape a = i}, codeOf G net.B (e a).1.1)
      + net.C * ∑ a : {a : Fin net.m // rightC net.toShape a = i}, codeOf G net.B (e a).1.2)
    (selSel S i) (fun x => payload net (Item.sel i x)) net.hk hPinlt (payload_lt _) hbal
  have hvp' : (∑ a : {a : Fin net.m // leftC net.toShape a = i}, codeOf G net.B (e a).1.1)
      + net.C * ∑ a : {a : Fin net.m // rightC net.toShape a = i}, codeOf G net.B (e a).1.2
      = (dL net.toShape i + net.C * dR net.toShape i) * codeOf G net.B v := by
    rw [← hvp]; rfl
  have hex := color_roles_extract (Finset.univ : Finset {a : Fin net.m // leftC net.toShape a = i})
    (Finset.univ : Finset {a : Fin net.m // rightC net.toShape a = i})
    (fun a => codeOf G net.B (e a).1.1) (fun a => codeOf G net.B (e a).1.2)
    (by rw [Finset.card_univ, ← card_lefts]) (dL_le net.toShape i) (codeOf_le G net.B v)
    (fun a _ => codeOf_le G net.B _) (by omega) hvp'
  have hdR_le : dR net.toShape i ≤ k := by have := dL_add_dR net.toShape i; omega
  have hB : ∀ c : ℕ, c ≤ k → c * G.N ^ 2 < net.B := fun c hc =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) net.hB
  have hexL := encoded_moments_constant
    (fun a : {a : Fin net.m // leftC net.toShape a = i} => G.code (leftC net.toShape a.1) (e a.1).1.1)
    (fun a => G.code_le _ _ _) (G.code_le _ _ v) (hB _ (dL_le net.toShape i)) hex.1
  have hexR := encoded_moments_constant
    (fun a : {a : Fin net.m // rightC net.toShape a = i} => G.code (rightC net.toShape a.1) (e a.1).1.2)
    (fun a => G.code_le _ _ _) (G.code_le _ _ v) (hB _ hdR_le) hex.2
  refine ⟨v, hv, ?_, ?_⟩
  · intro a hl
    simpa using hexL ⟨a, hl⟩
  · intro a hr
    simpa using hexR ⟨a, hr⟩

/-- **A conserving subset is the subset of a multicolored clique.** -/
theorem conserves_eq_subsetOf {S : Finset (Item net)} (h : Conserves net S) :
    ∃ (v : ∀ i, G.V i) (hv : IsMClique G v), S = subsetOf net v hv := by
  classical
  obtain ⟨hsrc, _hdT⟩ := source_mem_of_conserves h
  obtain ⟨e, q, he, hq, hres⟩ := injector_nf h
  choose v hvsel hvl hvr using color_nf h e he
  have hvleft : ∀ a : Fin net.m, v (leftC net.toShape a) = (e a).1.1 :=
    fun a => G.code_inj _ (hvl (leftC net.toShape a) a rfl)
  have hvright : ∀ a : Fin net.m, v (rightC net.toShape a) = (e a).1.2 :=
    fun a => G.code_inj _ (hvr (rightC net.toShape a) a rfl)
  have hvclique : IsMClique G v := by
    intro i j hij
    obtain ⟨a, ha⟩ : ∃ a : Fin net.m, net.ord a = ⟨(i, j), hij⟩ := ⟨_, net.ord.apply_symm_apply _⟩
    have hla : leftC net.toShape a = i := by rw [leftC, ha]; rfl
    have hra : rightC net.toShape a = j := by rw [rightC, ha]; rfl
    subst hla
    subst hra
    have h1 : (v (leftC net.toShape a), v (rightC net.toShape a))
        ∈ G.edgeSet (leftC net.toShape a) (rightC net.toShape a) := by
      rw [hvleft a, hvright a]; exact (e a).2
    exact h1
  have heo : ∀ a : Fin net.m, edgeOf net v hvclique a = e a :=
    fun a => Subtype.ext (Prod.ext (hvleft a) (hvright a))
  -- the carries are the residuals of the clique
  have hpay : ∀ i, payN net e i = edgePayN net v i := by
    intro i
    by_cases hi : i < net.m
    · simp only [payN, edgePayN, dif_pos hi]
      rw [hvleft ⟨i, hi⟩, hvright ⟨i, hi⟩]
    · simp only [payN, edgePayN, dif_neg hi]
  have hcarry : ∀ a : Fin net.m, q a = carryOf net v a := by
    intro a
    apply Fin.ext
    have h1 := hres a
    rw [Finset.sum_congr rfl (fun i _ => hpay i)] at h1
    unfold carryOf residual
    omega
  refine ⟨v, hvclique, ?_⟩
  ext x
  cases x with
  | source => simp [hsrc]
  | edge a xy =>
    rw [mem_edgeSel, he a, Finset.mem_singleton, mem_subsetOf_edge, heo a]
  | carry a r =>
    rw [mem_carries, hq a, Finset.mem_singleton, mem_subsetOf_carry, hcarry a]
  | left a x =>
    rw [mem_leftSel, (pair_nf h e he a).1, Finset.mem_singleton, mem_subsetOf_left, hvleft a]
  | right a y =>
    rw [mem_rightSel, (pair_nf h e he a).2, Finset.mem_singleton, mem_subsetOf_right, hvright a]
  | sel i x =>
    rw [mem_selSel, hvsel i, Finset.mem_singleton, mem_subsetOf_sel]

end NormalForm

/-! ### The subset of a multicolored clique conserves, and has `4m + k + 1` items -/

section Conserves

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

theorem residual_zero (v : ∀ i, G.V i) : residual net v 0 = net.U := by
  simp [residual]

theorem residual_succ_add (v : ∀ i, G.V i) (a : Fin net.m) :
    residual net v (a.val + 1) + edgePay net v a = residual net v a.val := by
  have hle := sum_edgePayN_le_U net v (a.val + 1)
  rw [residual, residual, Finset.sum_range_succ, edgePayN_lt]
  omega

/-- Conservation is the source supply and conservation at every internal node. -/
theorem conserves_iff_load (S : Finset (Item net)) :
    Conserves net S ↔
      Cut.outflow (src net) (d net) S 0 = T net ∧
        ∀ t, 1 ≤ t → t < 1 + 2 * net.m + k →
          Cut.outflow (src net) (d net) S t = Cut.inflow (dst net) (d net) S t :=
  Cut.exact_load_iff (forward net.toShape) (d net) S (T net) (by omega)

theorem pairItems_disjoint {v : ∀ i, G.V i} {hv : IsMClique G v} {a b : Fin net.m} (hab : a ≠ b) :
    Disjoint {Item.edge a (edgeOf net v hv a), Item.carry a (carryOf net v a),
        Item.left a (v (leftC net.toShape a)), Item.right a (v (rightC net.toShape a))}
      {Item.edge b (edgeOf net v hv b), Item.carry b (carryOf net v b),
        Item.left b (v (leftC net.toShape b)), Item.right b (v (rightC net.toShape b))} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with h | h | h | h
  all_goals first
    | (injection h with h1 _; exact hab h1)
    | exact absurd h (fun h => nomatch h)

theorem selItems_disjoint {v : ∀ i, G.V i} {i j : Fin k} (hij : i ≠ j) :
    Disjoint {Item.sel i (v i)} {Item.sel j (v j)} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_singleton] at hx hx'
  have h : Item.sel i (v i) = Item.sel j (v j) := hx.trans hx'.symm
  injection h with h1 _
  exact hij h1

theorem card_subsetOf (v : ∀ i, G.V i) (hv : IsMClique G v) :
    (subsetOf net v hv).card = 4 * net.m + k + 1 := by
  classical
  have hsrc : Item.source ∉ (⋃ a : Fin net.m, {Item.edge a (edgeOf net v hv a),
      Item.carry a (carryOf net v a), Item.left a (v (leftC net.toShape a)),
      Item.right a (v (rightC net.toShape a))} ∪ ⋃ i : Fin k, {Item.sel i (v i)}) := by
    simp
  have hdisj : Disjoint (⋃ a : Fin net.m, {Item.edge a (edgeOf net v hv a),
      Item.carry a (carryOf net v a), Item.left a (v (leftC net.toShape a)),
      Item.right a (v (rightC net.toShape a))}) (⋃ i : Fin k, {Item.sel i (v i)}) := by
    rw [Finset.disjoint_biUnion_left]
    intro a _
    simp
  rw [subsetOf, Finset.card_insert_of_notMem hsrc, Finset.card_union hdisj,
    Finset.card_biUnion (fun a _ b _ hab => pairItems_disjoint hab),
    Finset.card_biUnion (fun i _ j _ hij => selItems_disjoint hij)]
  simp

/-- **The subset of a multicolored clique conserves.** -/
theorem subsetOf_conserves (v : ∀ i, G.V i) (hv : IsMClique G v) :
    Conserves net (subsetOf net v hv) := by
  classical
  refine (conserves_iff_load net _).2 ?_
  simp only [← m_toShape]
  constructor
  · rw [outflow_eq, sum_leave_zero]
    simp [d, T]
  · intro t ht1 htK
    by_cases htm : t ≤ net.toShape.m
    · -- an injector
      have ha' : t - 1 < net.toShape.m := by omega
      obtain ⟨a, rfl⟩ : ∃ a : Fin net.toShape.m, t = 1 + a.val :=
        ⟨⟨t - 1, ha'⟩, by simp; omega⟩
      rw [outflow_eq, inflow_eq, sum_leave_inj _ (fun e => d net e) a, edgeSel_subsetOf,
        carries_subsetOf, Finset.sum_singleton, Finset.sum_singleton]
      by_cases ha0 : a.val = 0
      · have a0 : a = 0 := Fin.ext ha0
        subst a0
        rw [sum_enter_one, if_pos mem_subsetOf_source]
        simp only [d, tag_edge, tag_carry, tag_source, payload_edgeOf, payload_carry,
          payload_source, Fin.val_zero, Nat.sub_zero, Finset.sum_singleton]
        have h1 : 2 + (net.H + 2 * (net.toShape.m - 1 - 0)) = net.H + 2 * net.toShape.m := by
          have := m_pos net.toShape; omega
        have h2 : edgePay net v 0 + residual net v (0 + 1) = net.U := by
          rw [← residual_succ_add net v 0]; simp [residual_zero]
        push_cast
        linear_combination net.W * h1 + h2
      · have hb : a.val - 1 < net.toShape.m := by have := a.isLt; omega
        have hnode : 1 + a.val = 2 + (a.val - 1) := by omega
        rw [hnode, sum_enter_succ _ (fun e => d net e) ⟨a.val - 1, hb⟩ (by omega),
          carries_subsetOf, Finset.sum_singleton]
        simp only [d, tag_edge, tag_carry, payload_edgeOf, payload_carry, carryOf, Fin.val_mk]
        have h1 : 2 + (net.H + 2 * (net.toShape.m - 1 - a.val))
            = net.H + 2 * (net.toShape.m - 1 - (a.val - 1)) := by omega
        have ha1 : a.val - 1 + 1 = a.val := by omega
        rw [ha1]
        have h2 := residual_succ_add net v a
        push_cast
        linear_combination net.W * h1 + h2
    · by_cases ht2m : t ≤ 2 * net.toShape.m
      · -- a pair node
        have ha' : t - 1 - net.toShape.m < net.toShape.m := by omega
        obtain ⟨a, rfl⟩ : ∃ a : Fin net.toShape.m, t = 1 + net.toShape.m + a.val :=
          ⟨⟨t - 1 - net.toShape.m, ha'⟩, by simp; omega⟩
        rw [outflow_eq, inflow_eq, sum_leave_pair _ (fun e => d net e) a, leftSel_subsetOf,
          rightSel_subsetOf, Finset.sum_singleton, Finset.sum_singleton,
          sum_enter_pair _ (fun e => d net e) a, edgeSel_subsetOf, Finset.sum_singleton]
        simp only [d, tag_left, tag_right, tag_edge, payload_left, payload_right, payload_edgeOf,
          edgeOf]
        push_cast
        ring
      · -- a color node
        have hi' : t - 1 - 2 * net.toShape.m < k := by omega
        obtain ⟨i, rfl⟩ : ∃ i : Fin k, t = 1 + 2 * net.toShape.m + i.val :=
          ⟨⟨t - 1 - 2 * net.toShape.m, hi'⟩, by simp; omega⟩
        rw [outflow_eq, inflow_eq, sum_leave_col _ (fun e => d net e) i, selSel_subsetOf,
          Finset.sum_singleton, sum_enter_col _ (fun e => d net e) i,
          Finset.sum_congr rfl (fun a _ => by rw [leftSel_subsetOf, Finset.sum_singleton]),
          Finset.sum_congr rfl (fun a _ => by rw [rightSel_subsetOf, Finset.sum_singleton])]
        simp only [d, tag_left, tag_right, tag_sel, payload_left, payload_right, payload_sel]
        rw [Finset.sum_congr rfl (fun a ha => by rw [mem_lefts.mp ha]),
          Finset.sum_congr rfl (fun a ha => by rw [mem_rights.mp ha])]
        simp only [sum_const_add, card_lefts, card_rights, mul_one, Finset.sum_const, nsmul_eq_mul]
        push_cast
        linear_combination net.W * (dL_add_dR net.toShape i)

/-- `subsetOf` is injective on the multicolored cliques. -/
theorem subsetOf_injective {v w : ∀ i, G.V i} {hv : IsMClique G v} {hw : IsMClique G w}
    (h : subsetOf net v hv = subsetOf net w hw) : v = w := by
  funext i
  have hmem : Item.sel i (v i) ∈ subsetOf net v hv := mem_subsetOf_sel.mpr rfl
  rw [h, mem_subsetOf_sel] at hmem
  exact hmem.symm

/-- **The conserving subsets are exactly the subsets of the multicolored cliques.** -/
theorem conserves_iff {S : Finset (Item net)} :
    Conserves net S ↔ ∃ (v : ∀ i, G.V i) (hv : IsMClique G v), subsetOf net v hv = S :=
  ⟨fun h => by obtain ⟨v, hv, rfl⟩ := conserves_eq_subsetOf h; exact ⟨v, hv, rfl⟩,
   fun ⟨v, hv, rfl⟩ => subsetOf_conserves net v hv⟩

/-- **Every conserving subset has `4m + k + 1` items.** -/
theorem card_conserves {S : Finset (Item net)} (h : Conserves net S) :
    S.card = 4 * net.m + k + 1 := by
  obtain ⟨v, hv, hS⟩ := (conserves_iff net).1 h
  rw [hS, card_subsetOf]

/-- The conserving subsets, as a finset. -/
def conservingSet (net : Network k G) : Finset (Finset (Item net)) :=
  Finset.powerset Finset.univ |>.filter fun S => ∀ t ∈ Finset.range (1 + 2 * net.m + k),
    Cut.cutLoad (src net) (dst net) (d net) S (t + 1) = T net

theorem mem_conservingSet {S : Finset (Item net)} :
    S ∈ conservingSet net ↔ Conserves net S := by
  simp [conservingSet, Conserves]

theorem cutError_eq_zero_iff (S : Finset (Item net)) (t : ℕ) :
    SignedFilter.cutError (src net) (dst net) (d net) S (T net) t = 0 ↔
      Cut.cutLoad (src net) (dst net) (d net) S (t + 1) = T net := by
  simp [SignedFilter.cutError]

/-- **The signed count of the conserving subsets of the network is the number of multicolored
cliques, up to the sign of a subset of `4m + k + 1` items.** -/
theorem signedCount_eq :
    SignedFilter.signedCount (src net) (dst net) (d net) (T net)
      = (-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G) := by
  classical
  have h1 : SignedFilter.signedCount (src net) (dst net) (d net) (T net)
      = ∑ S ∈ conservingSet net, ((-1 : ℤ) ^ (S.card : ℕ)) := by
    simp only [SignedFilter.signedCount, conservingSet, Finset.sum_filter, cutError_eq_zero_iff]
  rw [h1]
  calc
    (∑ S ∈ conservingSet net, ((-1 : ℤ) ^ (S.card : ℕ)))
        = ∑ c : {f : ∀ i, G.V i // IsMClique G f},
            ((-1 : ℤ) ^ ((subsetOf net c.1 c.2).card : ℕ)) := by
      refine Eq.trans (Finset.sum_nbij (fun c _ => subsetOf net c.1 c.2)
        (fun c _ => mem_conservingSet.mpr (subsetOf_conserves net c.1 c.2))
        (fun c _ d _ h => Subtype.ext (subsetOf_injective h)) ?_
        (fun S => (-1 : ℤ) ^ (S.card : ℕ))) ?_
      · intro S hS
        obtain ⟨v, hv, rfl⟩ := (conserves_iff net).1 (mem_conservingSet.mp hS)
        exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
      · exact Finset.sum_attach _ _
    _ = ((-1 : ℤ) ^ (4 * net.m + k + 1)) * (mcliques G).card := by
      rw [Finset.sum_congr rfl (fun c _ => by rw [card_subsetOf])]
      rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
      rfl

end Conserves

end HasseStarForest.CliqueNetwork
