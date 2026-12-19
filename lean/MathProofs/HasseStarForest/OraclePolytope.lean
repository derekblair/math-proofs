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

section Split

variable {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E] {P : E → Type*} [∀ e, Fintype (P e)]
  {D : Fin K → Type*} [∀ i, Fintype (D i)] [Fintype (Node K E P D)]

/-- The upper end of the interval of the root of item `e`: its end anchor, or the cap `1` for an
item that ends at the sink. -/
def capOf (dst : E → Option (Fin K)) (x : Fin K → ℝ) (e : E) : ℝ :=
  match dst e with
  | none => 1
  | some j => x j

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
theorem capOf_of_none {dst : E → Option (Fin K)} {e : E} (h : dst e = none) (x : Fin K → ℝ) :
    capOf dst x e = 1 := by simp [capOf, h]

omit [DecidableEq E] [Fintype E] [∀ e, Fintype (P e)] [∀ i, Fintype (D i)] [Fintype (Node K E P D)] in
theorem capOf_of_some {dst : E → Option (Fin K)} {e : E} {j : Fin K} (h : dst e = some j)
    (x : Fin K → ℝ) : capOf dst x e = x j := by simp [capOf, h]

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

end HasseStarForest.OraclePolytope
