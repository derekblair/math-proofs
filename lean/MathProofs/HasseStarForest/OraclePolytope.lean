import MathProofs.HasseStarForest.OrderPolytope
import MathProofs.HasseStarForest.FiberedIntegral
import MathProofs.HasseStarForest.ItemPolynomial

/-! # The volume of the oracle polytope

The oracle poset `Node K E P D` has `K` anchors in a chain, one root per item with private
predecessors `P e`, and padding labels `D i` below anchor `i`.  Its order polytope
`OrderPolytope.orderPolytope` is evaluated here by Fubini's theorem, integrating out the
padding labels, the private predecessors and the roots, and leaving the anchors in the ordered
simplex.

* `oracleSplit` reads a valuation of the nodes by kind of node, in the order of integration,
  and preserves Lebesgue measure.
* `oracleRegion` is the image of the order polytope: a fibered product whose fibers are the
  intervals of the padding labels, of the private predecessors and of the roots
  (`mem_orderPolytope_iff`).
* `integral_indicator_oraclePolytope`: the integral of the indicator of the order polytope is
  the ordered-simplex integral of the oracle polynomial over `∏ e, d e`; as a statement about
  the volume and the exact ordered moment, `volume_mul_prod_eq_orderedMoment`.

Everything is stated for arbitrary finite padding `D i`; the oracle poset of the reduction takes
`D i` the padding labels of `IntervalStarConstruction.pad`. -/

namespace HasseStarForest.OraclePolytope

open scoped BigOperators ENNReal

open MeasureTheory Set

open IntervalStarHasse Cut OrderedIntegral FiberedIntegral ItemPolynomial OrderPolytope
  IntervalStarOracleSize

/-- The private predecessors of an item form a finite type. -/
instance (d : E → ℕ) (e : E) : Fintype (starLeaves d e) :=
  inferInstanceAs (Fintype (Fin (d e - 1)))

section Split

variable {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E] {P : E → Type*} [∀ e, Fintype (P e)]
  {D : Fin K → Type*} [∀ i, Fintype (D i)] [Fintype (Node K E P D)]

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
theorem capOf_le_one {dst : E → Option (Fin K)} {e : E} {x : Fin K → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : capOf dst x e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold capOf
  cases hd : dst e with
  | none => simp
  | some j => simpa using hx j

/-- The nodes of the oracle poset, indexed by kind. -/
abbrev NodeSum (K : ℕ) (E : Type*) (P : E → Type*) (D : Fin K → Type*) :=
  Fin K ⊕ (E ⊕ ((Σ e, P e) ⊕ Σ i, D i))

/-- The nodes by kind. -/
noncomputable def nodeEquiv : Node K E P D ≃ NodeSum K E P D where
  toFun
    | .anchor i => .inl i
    | .root e => .inr (.inl e)
    | .pred e l => .inr (.inr (.inl ⟨e, l⟩))
    | .dummy i l => .inr (.inr (.inr ⟨i, l⟩))
  invFun
    | .inl i => .anchor i
    | .inr (.inl e) => .root e
    | .inr (.inr (.inl ⟨e, l⟩)) => .pred e l
    | .inr (.inr (.inr ⟨i, l⟩)) => .dummy i l
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (a | a | a | a) <;> rfl

/-- The coordinates of a valuation of the nodes by kind, in the order of integration: the
anchors with the roots, then the private predecessors, then the padding labels. -/
abbrev Split (K : ℕ) (E : Type*) (P : E → Type*) (D : Fin K → Type*) :=
  (((Fin K → ℝ) × (E → ℝ)) × ((Σ e, P e) → ℝ)) × ((Σ i, D i) → ℝ)

/-- The valuation `v`, read by kind of node. -/
def splitOf (v : Node K E P D → ℝ) : Split K E P D :=
  (((fun i => v (.anchor i), fun e => v (.root e)), fun p => v (.pred p.1 p.2)),
    fun p => v (.dummy p.1 p.2))

theorem measurePreserving_prodCongr_refl {α β γ : Type*} [MeasureSpace α] [MeasureSpace β]
    [MeasureSpace γ] [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    [SigmaFinite (volume : Measure γ)]
    (e : β ≃ᵐ γ) (h : MeasurePreserving e volume volume) :
    MeasurePreserving ((MeasurableEquiv.refl α).prodCongr e) volume volume := by
  refine ⟨?_, ?_⟩
  · exact ((MeasurableEquiv.refl α).prodCongr e).measurable
  · exact ((MeasurePreserving.id (volume : Measure α)).prod h).map_eq

/-- Reading a valuation by kind of node is a measurable equivalence. -/
noncomputable def oracleSplit : (Node K E P D → ℝ) ≃ᵐ Split K E P D :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) nodeEquiv).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : NodeSum K E P D => ℝ)).trans
      (((MeasurableEquiv.refl (Fin K → ℝ)).prodCongr
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : E ⊕ ((Σ e, P e) ⊕ (Σ i, D i)) => ℝ))).trans
        (((MeasurableEquiv.prodAssoc (α := Fin K → ℝ) (β := E → ℝ)
              (γ := ((Σ e, P e) ⊕ (Σ i, D i)) → ℝ)).symm).trans
          (((MeasurableEquiv.refl ((Fin K → ℝ) × (E → ℝ))).prodCongr
              (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Σ e, P e) ⊕ (Σ i, D i) => ℝ))).trans
            ((MeasurableEquiv.prodAssoc (α := (Fin K → ℝ) × (E → ℝ)) (β := (Σ e, P e) → ℝ)
              (γ := (Σ i, D i) → ℝ)).symm)))))

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
theorem oracleSplit_apply (v : Node K E P D → ℝ) :
    (oracleSplit : (Node K E P D → ℝ) ≃ᵐ Split K E P D) v = splitOf v := rfl

omit [DecidableEq E] in
theorem measurePreserving_oracleSplit :
    MeasurePreserving (oracleSplit : (Node K E P D → ℝ) ≃ᵐ Split K E P D) volume volume := by
  refine (volume_measurePreserving_piCongrLeft (fun _ => ℝ) nodeEquiv).trans ?_
  refine (volume_measurePreserving_sumPiEquivProdPi (fun _ : NodeSum K E P D => ℝ)).trans ?_
  refine (measurePreserving_prodCongr_refl _
    (volume_measurePreserving_sumPiEquivProdPi _)).trans ?_
  refine (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm.trans ?_
  refine (measurePreserving_prodCongr_refl _
    (volume_measurePreserving_sumPiEquivProdPi _)).trans ?_
  exact (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm

end Split

/-! ### The oracle region in split coordinates -/

section Region

variable {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E] {P : E → Type*} [∀ e, Fintype (P e)]
  {D : Fin K → Type*} [∀ i, Fintype (D i)] [Fintype (Node K E P D)]

/-- Anchors and roots: the anchors form a point of the ordered simplex and each root lies
between its start anchor and its end anchor or the cap. -/
def RootRegion (src : E → Fin K) (dst : E → Option (Fin K)) : Set ((Fin K → ℝ) × (E → ℝ)) :=
  fibProd (orderedSimplex K 1) fun a e => Set.Icc (a (src e)) (capOf dst a e)

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
theorem mem_RootRegion {src : E → Fin K} {dst : E → Option (Fin K)} {p : (Fin K → ℝ) × (E → ℝ)} :
    p ∈ RootRegion src dst ↔ p.1 ∈ orderedSimplex K 1 ∧
      ∀ e, p.2 e ∈ Set.Icc (p.1 (src e)) (capOf dst p.1 e) := Iff.rfl

/-- Anchors, roots and private predecessors: each private predecessor lies between `0` and its
root. -/
def PredRegion (src : E → Fin K) (dst : E → Option (Fin K)) :
    Set (((Fin K → ℝ) × (E → ℝ)) × ((Σ e, P e) → ℝ)) :=
  fibProd (RootRegion src dst) fun q p => Set.Icc 0 (q.2 p.1)

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
theorem mem_PredRegion {src : E → Fin K} {dst : E → Option (Fin K)}
    {q : ((Fin K → ℝ) × (E → ℝ)) × ((Σ e, P e) → ℝ)} :
    q ∈ PredRegion src dst ↔ q.1 ∈ RootRegion src dst ∧
      ∀ (e : E) (l : P e), q.2 ⟨e, l⟩ ∈ Set.Icc 0 (q.1.2 e) := by
  rw [PredRegion, mem_fibProd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i l => h2 ⟨i, l⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p => h2 p.1 p.2⟩

/-- The oracle region: the padding labels lie between `0` and their anchor. -/
def oracleRegion (src : E → Fin K) (dst : E → Option (Fin K)) : Set (Split K E P D) :=
  fibProd (PredRegion src dst) fun q p => Set.Icc 0 (q.1.1 p.1)

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
theorem mem_oracleRegion {src : E → Fin K} {dst : E → Option (Fin K)} {p : Split K E P D} :
    p ∈ oracleRegion src dst ↔ p.1 ∈ PredRegion src dst ∧
      ∀ (i : Fin K) (l : D i), p.2 ⟨i, l⟩ ∈ Set.Icc 0 (p.1.1.1 i) := by
  rw [oracleRegion, mem_fibProd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i l => h2 ⟨i, l⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p => h2 p.1 p.2⟩

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
/-- Every item points forward, so the anchors form a chain in the oracle order. -/
theorem anchor_chain (src : E → Fin K) (dst : E → Option (Fin K)) (i : Fin K) (n : ℕ) (hn : n < K)
    (h : (i : ℕ) ≤ n) :
    Relation.ReflTransGen (Generator (P := P) (D := D) src dst) (.anchor i) (.anchor ⟨n, hn⟩) := by
  revert hn
  refine Nat.le_induction (m := (i : ℕ))
    (P := fun n _ => ∀ hn : n < K,
      Relation.ReflTransGen (Generator (P := P) (D := D) src dst) (.anchor i) (.anchor ⟨n, hn⟩))
    ?_ ?_ n h
  · intro _
    exact Relation.ReflTransGen.refl
  · intro n _ ih hn
    refine Relation.ReflTransGen.tail (ih (by omega)) ?_
    exact Generator.anchorNext (P := P) (D := D) n (by simpa using hn)

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
/-- A valuation of the nodes respects the oracle order exactly when, by kind of node, its
anchors form a point of the ordered simplex, each root lies between its start anchor and its end
anchor or the cap, each private predecessor lies between `0` and its root, and each padding
label lies between `0` and its anchor. -/
theorem mem_orderPolytope_iff (q : Node K E P D → ℝ) (src : E → Fin K) (dst : E → Option (Fin K)) :
    q ∈ orderPolytope (X := Node K E P D)
        (Relation.ReflTransGen (Generator (P := P) (D := D) src dst)) ↔
      splitOf q ∈ oracleRegion src dst := by
  rw [mem_orderPolytope, mem_oracleRegion, mem_PredRegion, mem_RootRegion, mem_orderedSimplex]
  constructor
  · rintro ⟨hrange, hgen⟩
    refine ⟨⟨⟨⟨(fun i j hij => hgen _ _ (anchor_chain src dst i j.val j.isLt (Fin.le_def.mp hij))),
      fun i => hrange _⟩, fun e => ?_⟩, fun e l => ?_⟩, fun i l => ?_⟩
    · refine ⟨hgen _ _ (Relation.ReflTransGen.single (Generator.enters e)), ?_⟩
      cases hd : dst e with
      | none =>
          rw [capOf_of_none hd]
          exact (hrange _).2
      | some j =>
          rw [capOf_of_some hd]
          exact hgen _ _ (Relation.ReflTransGen.single (Generator.exits e j hd))
    · exact ⟨(hrange _).1, hgen _ _ (Relation.ReflTransGen.single (Generator.ownPred e l))⟩
    · exact ⟨(hrange _).1, hgen _ _ (Relation.ReflTransGen.single (Generator.dummyIn i l))⟩
  · intro h
    obtain ⟨⟨⟨⟨hmono, hrange⟩, hroot⟩, hpred⟩, hdum⟩ := h
    have hgen : ∀ u v : Node K E P D, Generator (P := P) (D := D) src dst u v → q u ≤ q v := by
      intro u v h
      cases h with
      | anchorNext i hi =>
          have hle : (⟨i, by omega⟩ : Fin K) ≤ ⟨i + 1, hi⟩ := by simp
          exact hmono hle
      | enters e => exact (hroot e).1
      | exits e j hj =>
          have h' := (hroot e).2
          rwa [capOf_of_some hj] at h'
      | ownPred e l => exact (hpred e l).2
      | dummyIn i l => exact (hdum i l).2
    have hroot_le_one : ∀ e, q (.root e) ≤ (1 : ℝ) := by
      intro e
      have h' := hroot e
      cases hd : dst e with
      | none =>
          rw [capOf_of_none hd] at h'
          exact h'.2
      | some j =>
          rw [capOf_of_some hd] at h'
          exact h'.2.trans (hrange j).2
    refine ⟨(fun v => ?_), fun u v h => ?_⟩
    · cases v with
      | anchor i => exact hrange i
      | root e => exact ⟨(hrange (src e)).1.trans (hroot e).1, hroot_le_one e⟩
      | pred e l => exact ⟨(hpred e l).1, (hpred e l).2.trans (hroot_le_one e)⟩
      | dummy i l => exact ⟨(hdum i l).1, (hdum i l).2.trans (hrange i).2⟩
    · induction h with
      | refl => exact le_refl _
      | tail _ h' ih => exact le_trans ih (hgen _ _ h')

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
/-- The order polytope in split coordinates. -/
theorem oracleSplit_image (src : E → Fin K) (dst : E → Option (Fin K)) :
    (oracleSplit : (Node K E P D → ℝ) ≃ᵐ Split K E P D) ''
      (orderPolytope (X := Node K E P D)
        (Relation.ReflTransGen (Generator (P := P) (D := D) src dst)))
      = oracleRegion src dst := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [oracleSplit_apply q]
    exact (mem_orderPolytope_iff q src dst).1 hq
  · intro hp
    have hs : splitOf ((oracleSplit : (Node K E P D → ℝ) ≃ᵐ Split K E P D).symm p) = p := by
      rw [← oracleSplit_apply]
      exact oracleSplit.apply_symm_apply p
    refine ⟨oracleSplit.symm p, ?_, oracleSplit.apply_symm_apply p⟩
    rw [mem_orderPolytope_iff, hs]
    exact hp

-- the instances enter through the measurable equivalence `oracleSplit` of the proof
set_option linter.unusedSectionVars false in
theorem measurableSet_oracleRegion (src : E → Fin K) (dst : E → Option (Fin K)) :
    MeasurableSet (oracleRegion (P := P) (D := D) src dst) := by
  rw [← oracleSplit_image src dst]
  exact ((oracleSplit : (Node K E P D → ℝ) ≃ᵐ Split K E P D).measurableEmbedding.measurableSet_image).2
    (measurableSet_orderPolytope _)

set_option linter.unusedSectionVars false in
theorem volume_oracleRegion_ne_top (src : E → Fin K) (dst : E → Option (Fin K)) :
    volume (oracleRegion (P := P) (D := D) src dst) ≠ ∞ := by
  rw [← oracleSplit_image src dst]
  have h := (measurePreserving_oracleSplit).volume_image
    (oracleSplit : (Node K E P D → ℝ) ≃ᵐ Split K E P D)
    (s := orderPolytope (X := Node K E P D) (Relation.ReflTransGen (Generator (P := P) (D := D) src dst)))
    (measurableSet_orderPolytope (X := Node K E P D)
      (Relation.ReflTransGen (Generator (P := P) (D := D) src dst)))
  rw [h]
  exact volume_orderPolytope_ne_top _

end Region

/-! ### Integrating out the coordinates -/

section Volume

variable {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E] {P : E → Type*} [∀ e, Fintype (P e)]
  {D : Fin K → Type*} [∀ i, Fintype (D i)] [Fintype (Node K E P D)]

/-- After the padding labels are integrated out: the indicator of the remaining conditions times
the padding monomial `∏ i, x i ^ # (D i)` on the anchors. -/
noncomputable def afterPad (src : E → Fin K) (dst : E → Option (Fin K)) (D : Fin K → Type*)
    [∀ i, Fintype (D i)] (q : ((Fin K → ℝ) × (E → ℝ)) × ((Σ e, P e) → ℝ)) : ℝ :=
  Set.indicator (PredRegion src dst) (fun _ => (1 : ℝ)) q * ∏ i, (q.1.1 i) ^ (Fintype.card (D i))

/-- After the private predecessors are integrated out: times `∏ e, z e ^ # (P e)` on the roots. -/
noncomputable def afterPred (src : E → Fin K) (dst : E → Option (Fin K)) (D : Fin K → Type*)
    [∀ i, Fintype (D i)] (P : E → Type*) [∀ e, Fintype (P e)] (p : (Fin K → ℝ) × (E → ℝ)) : ℝ :=
  Set.indicator (RootRegion src dst) (fun _ => (1 : ℝ)) p * (∏ i, (p.1 i) ^ (Fintype.card (D i))) *
    ∏ e, (p.2 e) ^ (Fintype.card (P e))

/-- After the roots are integrated out: over the ordered simplex, the oracle polynomial divided
by `∏ e, (# (P e) + 1)`. -/
noncomputable def afterRoot (src : E → Fin K) (dst : E → Option (Fin K)) (D : Fin K → Type*)
    [∀ i, Fintype (D i)] (P : E → Type*) [∀ e, Fintype (P e)] (a : Fin K → ℝ) : ℝ :=
  Set.indicator (orderedSimplex K 1) (fun _ => (1 : ℝ)) a * (∏ i, a i ^ (Fintype.card (D i))) *
    ∏ e, ((capOf dst a e) ^ (Fintype.card (P e) + 1) - (a (src e)) ^ (Fintype.card (P e) + 1)) /
      ((Fintype.card (P e) : ℝ) + 1)

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [Fintype (Node K E P D)] in
/-- The padding labels: for fixed anchors, roots and predecessors, the integral over the padding
labels is the padding monomial. -/
theorem integral_pad (src : E → Fin K) (dst : E → Option (Fin K))
    (q : ((Fin K → ℝ) × (E → ℝ)) × ((Σ e, P e) → ℝ)) :
    (∫ w : (Σ i, D i) → ℝ,
      Set.indicator (oracleRegion src dst) (fun _ => (1 : ℝ)) (q, w) ∂volume)
      = afterPad src dst D q := by
  unfold afterPad
  rw [oracleRegion, integral_fibProd_fiber (PredRegion src dst)
    (T := fun (q : ((Fin K → ℝ) × (E → ℝ)) × ((Σ e, P e) → ℝ)) (p : Σ i, D i) =>
      Set.Icc 0 (q.1.1 p.1)) q]
  by_cases hq : q ∈ PredRegion src dst
  · have h0 : ∀ i : Fin K, 0 ≤ q.1.1 i := fun i =>
      (orderedSimplex_subset_Icc (mem_RootRegion.1 hq.1).1).1
    have hi : ∀ p : Σ i, D i,
        (∫ t, Set.indicator (Set.Icc 0 (q.1.1 p.1)) (fun _ => (1 : ℝ)) t ∂volume) = q.1.1 p.1 :=
      fun p => (integral_indicator_Icc_one 0 _ (h0 p.1)).trans (sub_zero _)
    rw [Finset.prod_congr rfl (fun p _ => hi p), Fintype.prod_sigma]
    refine congrArg (fun c => Set.indicator (PredRegion src dst) (fun _ => (1 : ℝ)) q * c) ?_
    apply Finset.prod_congr rfl
    intro i _
    show (∏ y, q.1.1 (⟨i, y⟩ : Σ k, D k).1) = q.1.1 i ^ Fintype.card (D i)
    rw [show (fun y => q.1.1 (⟨i, y⟩ : Σ k, D k).1) = fun _ : D i => q.1.1 i from rfl,
      Finset.prod_const, Finset.card_univ]
  · simp [Set.indicator_of_notMem hq]

omit [DecidableEq E] [Fintype (Node K E P D)] in
/-- The private predecessors: for fixed anchors and roots, the integral over the predecessors is
the monomial of the roots. -/
theorem integral_pred (src : E → Fin K) (dst : E → Option (Fin K)) (p : (Fin K → ℝ) × (E → ℝ)) :
    (∫ y : (Σ e, P e) → ℝ, afterPad src dst D (p, y) ∂volume) = afterPred src dst D P p := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin K → ℝ) × (E → ℝ) → ℝ,
      g = fun q => Set.indicator (RootRegion src dst) (fun _ => (1 : ℝ)) q *
        ∏ i, (q.1 i) ^ (Fintype.card (D i)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (Σ e, P e) → ((Fin K → ℝ) × (E → ℝ)) → ℝ → ℝ,
      f = fun i q t => Set.indicator (Set.Icc 0 (q.2 i.1)) (fun _ => (1 : ℝ)) t := ⟨_, rfl⟩
  have hfun : (fun y : (Σ e, P e) → ℝ => afterPad src dst D (p, y)) = fun w => g p * ∏ i, f i p (w i) := by
    funext y
    unfold afterPad
    rw [hg, hf]
    rw [PredRegion, indicator_fibProd (S := RootRegion src dst)
      (T := fun (q : (Fin K → ℝ) × (E → ℝ)) (p : Σ e, P e) => Set.Icc 0 (q.2 p.1)) (p, y)]
    simp only []
    ring
  rw [hfun, integral_prod_pi_pointwise g f p, hg, hf]
  simp only []
  by_cases hp : p ∈ RootRegion src dst
  · have h0 : ∀ e : E, 0 ≤ p.2 e := fun e =>
      ((orderedSimplex_subset_Icc (mem_RootRegion.1 hp).1 (i := src e)).1.trans
        ((mem_RootRegion.1 hp).2 e).1)
    have hi : ∀ i : Σ e, P e,
        (∫ t, Set.indicator (Set.Icc 0 (p.2 i.1)) (fun _ => (1 : ℝ)) t ∂volume) = p.2 i.1 :=
      fun i => (integral_indicator_Icc_one 0 _ (h0 i.1)).trans (sub_zero _)
    rw [Finset.prod_congr rfl (fun i _ => hi i), Fintype.prod_sigma]
    unfold afterPred
    refine congrArg (fun c => Set.indicator (RootRegion src dst) (fun _ => (1 : ℝ)) p *
      (∏ i, (p.1 i) ^ (Fintype.card (D i))) * c) ?_
    apply Finset.prod_congr rfl
    intro e _
    show (∏ y, p.2 (⟨e, y⟩ : Σ e', P e').1) = p.2 e ^ Fintype.card (P e)
    rw [show (fun y => p.2 (⟨e, y⟩ : Σ e', P e').1) = fun _ : P e => p.2 e from rfl,
      Finset.prod_const, Finset.card_univ]
  · unfold afterPred
    simp [Set.indicator_of_notMem hp]

omit [DecidableEq E] [Fintype (Node K E P D)] in
/-- The roots: for fixed anchors in the ordered simplex, the integral over the roots is the
product of the endpoint binomials. -/
theorem integral_root (src : E → Fin K) (dst : E → Option (Fin K)) (a : Fin K → ℝ)
    (hfwd : Cut.Forward src dst) :
    (∫ z : E → ℝ, afterPred src dst D P (a, z) ∂volume) = afterRoot src dst D P a := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin K → ℝ) → ℝ,
      g = fun a => Set.indicator (orderedSimplex K 1) (fun _ => (1 : ℝ)) a *
        ∏ i, (a i) ^ (Fintype.card (D i)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : E → (Fin K → ℝ) → ℝ → ℝ,
      f = fun e a t => Set.indicator (Set.Icc (a (src e)) (capOf dst a e)) (fun _ => (1 : ℝ)) t *
        t ^ (Fintype.card (P e)) := ⟨_, rfl⟩
  have hfun : (fun z : E → ℝ => afterPred src dst D P (a, z)) = fun w => g a * ∏ e, f e a (w e) := by
    funext z
    unfold afterPred
    rw [hg, hf]
    rw [RootRegion, indicator_fibProd (S := orderedSimplex K 1)
      (T := fun (a : Fin K → ℝ) (e : E) => Set.Icc (a (src e)) (capOf dst a e)) (a, z)]
    simp only []
    rw [Finset.prod_mul_distrib]
    ring
  rw [hfun, integral_prod_pi_pointwise g f a, hg, hf]
  simp only []
  by_cases ha : a ∈ orderedSimplex K 1
  · obtain ⟨hmono, hrange⟩ := mem_orderedSimplex.1 ha
    have hle : ∀ e : E, a (src e) ≤ capOf dst a e := by
      intro e
      cases hd : dst e with
      | none =>
          rw [capOf_of_none hd]
          exact (hrange (src e)).2
      | some j =>
          rw [capOf_of_some hd]
          refine hmono (Fin.le_def.mpr (le_of_lt ?_))
          have h1 : (src e).val < (Fin.castSucc j).val := by
            have h3 := hfwd e
            rwa [Cut.dstNode_eq_castSucc.2 hd] at h3
          simpa using h1
    have hi : ∀ e : E,
        (∫ t, Set.indicator (Set.Icc (a (src e)) (capOf dst a e)) (fun _ => (1 : ℝ)) t *
          t ^ (Fintype.card (P e)) ∂volume)
          = ((capOf dst a e) ^ (Fintype.card (P e) + 1) -
              (a (src e)) ^ (Fintype.card (P e) + 1)) / ((Fintype.card (P e) : ℝ) + 1) :=
      fun e => integral_indicator_Icc_mul_pow _ _ _ (hle e)
    unfold afterRoot
    rw [Set.indicator_of_mem ha _, one_mul, Finset.prod_congr rfl (fun e _ => hi e)]
  · unfold afterRoot
    simp [Set.indicator_of_notMem ha]

omit [DecidableEq E] [Fintype (Node K E P D)] in
/-- The closed form after the roots is the oracle polynomial over the ordered simplex, divided
by `∏ e, d e`, when `# (P e) + 1 = d e`. -/
theorem afterRoot_eq (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ)
    (hcard : ∀ e, Fintype.card (P e) + 1 = d e) (a : Fin K → ℝ) :
    afterRoot src dst D P a = Set.indicator (orderedSimplex K 1) (fun _ => (1 : ℝ)) a *
      (MvPolynomial.eval a (oraclePoly ℝ src dst d (fun i => Fintype.card (D i))) /
        ∏ e, ((d e : ℕ) : ℝ)) := by
  by_cases ha : a ∈ orderedSimplex K 1
  · unfold afterRoot
    rw [Set.indicator_of_mem ha _, eval_oraclePoly, mul_div_assoc, Finset.prod_div_distrib]
    simp only [one_mul]
    refine congrArg (fun c => (∏ i, a i ^ (Fintype.card (D i))) * c) ?_
    refine congrArg₂ (fun x y => x / y) ?_ ?_
    · apply Finset.prod_congr rfl
      intro e _
      rw [← hcard e]
    · apply Finset.prod_congr rfl
      intro e _
      exact_mod_cast hcard e
  · unfold afterRoot
    simp [Set.indicator_of_notMem ha]

omit [DecidableEq E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
/-- **The volume of the order polytope.**  Fubini's theorem integrates out the padding labels,
the private predecessors and the roots, and leaves the ordered-simplex integral of the oracle
polynomial, divided by `∏ e, d e`: the order polytope of the oracle poset with `d e - 1`
private predecessors per item and arbitrary finite padding `D i` has integral of indicator
`(∏ d)⁻¹` times the ordered moment of the oracle polynomial. -/
theorem integral_indicator_oraclePolytope (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ)
    (D : Fin K → Type*) [∀ i, Fintype (D i)] [Fintype (Node K E (starLeaves d) D)]
    (hd : ∀ e, 0 < d e) (hfwd : Cut.Forward src dst) :
    (∫ q, Set.indicator
        (orderPolytope (X := Node K E (starLeaves d) D)
          (Relation.ReflTransGen (Generator (P := starLeaves d) (D := D) src dst)))
        (fun _ => (1 : ℝ)) q ∂volume)
      = (∏ e, ((d e : ℕ) : ℝ))⁻¹ * OrderedIntegral.iterIntegral K
          (fun x => MvPolynomial.eval x (oraclePoly ℝ src dst d (fun i => Fintype.card (D i)))) 1 := by
  classical
  -- in split coordinates
  have htrans : (∫ q : Node K E (starLeaves d) D → ℝ,
      Set.indicator (orderPolytope (X := Node K E (starLeaves d) D)
        (Relation.ReflTransGen (Generator (P := starLeaves d) (D := D) src dst)))
        (fun _ => (1 : ℝ)) q ∂volume)
      = ∫ p : Split K E (starLeaves d) D,
        Set.indicator (oracleRegion (P := starLeaves d) (D := D) src dst) (fun _ => (1 : ℝ)) p ∂volume := by
    have h0 : MeasurePreserving
        ((oracleSplit : (Node K E (starLeaves d) D → ℝ) ≃ᵐ Split K E (starLeaves d) D).symm)
        volume volume :=
      MeasurePreserving.symm _ (measurePreserving_oracleSplit (K := K) (E := E) (P := starLeaves d) (D := D))
    have h1 := (h0.integral_comp
        ((oracleSplit : (Node K E (starLeaves d) D → ℝ) ≃ᵐ Split K E (starLeaves d) D).symm.measurableEmbedding)
        (g := fun p => Set.indicator
          (orderPolytope (X := Node K E (starLeaves d) D)
            (Relation.ReflTransGen (Generator (P := starLeaves d) (D := D) src dst)))
          (fun _ => (1 : ℝ)) p)).symm
    refine h1.trans (MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun p => ?_))
    rw [← oracleSplit_image (P := starLeaves d) (D := D) src dst]
    have h2 := Set.indicator_image
      (MeasurableEquiv.injective (oracleSplit : (Node K E (starLeaves d) D → ℝ) ≃ᵐ
        Split K E (starLeaves d) D))
      (s := orderPolytope (X := Node K E (starLeaves d) D)
        (Relation.ReflTransGen (Generator (P := starLeaves d) (D := D) src dst)))
      (f := fun _ => (1 : ℝ))
      (x := (oracleSplit : (Node K E (starLeaves d) D → ℝ) ≃ᵐ Split K E (starLeaves d) D).symm p)
    rw [MeasurableEquiv.apply_symm_apply] at h2
    exact h2.symm
  rw [htrans]
  -- the padding labels
  have hI : Integrable
      (fun p : Split K E (starLeaves d) D =>
        Set.indicator (oracleRegion (P := starLeaves d) (D := D) src dst) (fun _ => (1 : ℝ)) p)
      (volume.prod volume) :=
    integrable_indicator_of_ne_top (measurableSet_oracleRegion (P := starLeaves d) (D := D) src dst)
      (volume_oracleRegion_ne_top (P := starLeaves d) (D := D) src dst)
  rw [show (volume : Measure (Split K E (starLeaves d) D)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod _ hI]
  have h3 : (fun q : ((Fin K → ℝ) × (E → ℝ)) × ((Σ e, starLeaves d e) → ℝ) =>
      ∫ w : (Σ i, D i) → ℝ,
        Set.indicator (oracleRegion (P := starLeaves d) (D := D) src dst) (fun _ => (1 : ℝ)) (q, w)
        ∂volume)
      = fun q => afterPad src dst D q :=
    funext fun q => integral_pad (P := starLeaves d) (D := D) src dst q
  rw [h3]
  have hI2 : Integrable (fun q => afterPad src dst D q) (volume.prod volume) :=
    hI.integral_prod_left.congr (MeasureTheory.ae_of_all _ fun q => congrFun h3 q)
  -- the private predecessors
  rw [show (volume : Measure (((Fin K → ℝ) × (E → ℝ)) × ((Σ e, starLeaves d e) → ℝ))) =
      volume.prod volume from rfl, MeasureTheory.integral_prod _ hI2]
  have h2 : (fun p : (Fin K → ℝ) × (E → ℝ) =>
      ∫ y : (Σ e, starLeaves d e) → ℝ, afterPad src dst D (p, y) ∂volume)
      = fun p => afterPred src dst D (starLeaves d) p :=
    funext fun p => integral_pred (P := starLeaves d) (D := D) src dst p
  rw [h2]
  have hI3 : Integrable (fun p => afterPred src dst D (starLeaves d) p) (volume.prod volume) :=
    hI2.integral_prod_left.congr (MeasureTheory.ae_of_all _ fun p => congrFun h2 p)
  -- the roots
  rw [show (volume : Measure ((Fin K → ℝ) × (E → ℝ))) = volume.prod volume from rfl,
    MeasureTheory.integral_prod _ hI3]
  have h1 : (fun a : Fin K → ℝ => ∫ z : E → ℝ, afterPred src dst D (starLeaves d) (a, z) ∂volume)
      = fun a => afterRoot src dst D (starLeaves d) a :=
    funext fun a => integral_root (P := starLeaves d) (D := D) src dst a hfwd
  rw [h1]
  -- the anchors
  have hcard : ∀ e, Fintype.card (starLeaves d e) + 1 = d e := fun e => by
    have hpos := hd e
    rw [show Fintype.card (starLeaves d e) = Fintype.card (Fin (d e - 1)) from rfl, Fintype.card_fin]
    omega
  rw [show (fun a : Fin K → ℝ => afterRoot src dst D (starLeaves d) a)
      = fun a => (∏ e, ((d e : ℕ) : ℝ))⁻¹ * Set.indicator (orderedSimplex K 1)
          (fun a => MvPolynomial.eval a (oraclePoly ℝ src dst d (fun i => Fintype.card (D i)))) a from
    funext fun a => by
      rw [afterRoot_eq (P := starLeaves d) (D := D) src dst d hcard a, div_eq_mul_inv,
        ← indicator_one_mul (orderedSimplex K 1)
          (fun a => MvPolynomial.eval a (oraclePoly ℝ src dst d (fun i => Fintype.card (D i)))) a]
      ring]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  exact integral_orderedSimplex (MvPolynomial.continuous_eval _) (by norm_num) (by norm_num)

end Volume

end HasseStarForest.OraclePolytope
