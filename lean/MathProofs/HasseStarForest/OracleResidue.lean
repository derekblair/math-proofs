import MathProofs.HasseStarForest.ItemPolynomial
import MathProofs.HasseStarForest.OraclePolytope

/-! # The one-query oracle residue

This file assembles the pieces proved in the sibling modules for the oracle poset
`IntervalStarOracleSize.Oracle p T dst d`, whose labels are the `K` anchors, the item stars and
the padded dummy labels.

* `oracleLe_partialOrder`: for forward items the generator relation is a partial order.
* `LinearExtensions`: the linear extensions of a finite relation, as the order-preserving
  bijections with `Fin (card X)`.
* `normalizedMoment_reduces`: with `n` labels and `n! = p ^ K * u` (`u` a unit modulo `p`),
  `K! * p ^ K * n!` times the ordered moment of the oracle polynomial reduces to
  `u` times the signed number of conserving subsets.
* `volume_eq_iterIntegral`: the ordered moment over the product of the item sizes is the iterated
  integral of the oracle polynomial over the ordered anchor simplex, over the same product.
* `volume_oraclePolytope`: the order polytope of the oracle poset has volume `oracleVolume`, the
  ordered moment of the oracle polynomial over the product of the item sizes (`OraclePolytope`,
  Fubini's theorem); `volumeIdentity` restates it as `VolumeIdentity`.
* `extensionCount_residue_of_stanley` and `extensionCount_zmod_of_stanley`: the statement for the
  number of linear extensions itself, conditional on Stanley's identity `e(P) = n! · V`
  (`StanleyIdentity`), the one classical identity *not* formalized here. -/

namespace HasseStarForest.OracleResidue

open scoped BigOperators

open scoped ENNReal

open MeasureTheory OrderPolytope

open Cut IntervalStarConstruction IntervalPrimeFilter IntervalStarHasse IntervalStarOracleSize
  SignedFilter OrderedIntegral ItemPolynomial OraclePolytope

variable {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]

/-! ### The oracle poset -/

/-- The oracle poset's order: the reflexive-transitive closure of the generator relation. -/
def oracleLe (src : E → Fin K) (dst : E → Option (Fin K)) (P : E → Type*) (D : Fin K → Type*) :
    Node K E P D → Node K E P D → Prop :=
  Relation.ReflTransGen (Generator src dst)

omit [DecidableEq E] [Fintype E] in
/-- For forward items the generator relation is acyclic, so the oracle order is a partial
order. -/
theorem oracleLe_partialOrder (src : E → Fin K) (dst : E → Option (Fin K)) (P : E → Type*)
    (D : Fin K → Type*) (h : ∀ e j, dst e = some j → src e < j) :
    IsPartialOrder (Node K E P D) (oracleLe src dst P D) := by
  unfold oracleLe
  refine IsPartialOrder.mk (toIsPreorder := IsPreorder.mk (toRefl := ⟨fun a => ?_⟩)
    (toIsTrans := ⟨fun a b c hab hbc => ?_⟩)) (toAntisymm := ⟨fun a b hab hba => ?_⟩)
  · exact Relation.ReflTransGen.refl
  · exact hab.trans hbc
  · by_contra hne
    have h1 : Relation.TransGen (Generator src dst) a b :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hab).resolve_left (Ne.symm hne)
    have h2 : Relation.TransGen (Generator src dst) b a :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hba).resolve_left hne
    have r1 := pathRank src dst h h1
    have r2 := pathRank src dst h h2
    omega

/-- Linear extensions of a finite relation `r` on `X`: the bijections with `Fin (card X)` that
respect `r`. -/
def LinearExtensions (X : Type u) [Fintype X] (r : X → X → Prop) : Type u :=
  {f : X ≃ Fin (Fintype.card X) // ∀ a b, r a b → f a ≤ f b}

/-! ### The padding of the actual oracle poset -/

/-- The dummy labels form a finite type: they are indexed by a `Fin`. -/
noncomputable instance dummyLeaves_fintype (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ)
    (i : Fin K) : Fintype (dummyLeaves p T dst d i) :=
  inferInstanceAs (Fintype (Fin (pad (p : ℤ) T (beta dst d) i.val).toNat))

omit [DecidableEq E] in
theorem beta_nonneg_le (dst : E → Option (Fin K)) (d : E → ℕ) (t : ℕ) :
    0 ≤ beta dst d t ∧ beta dst d t ≤ ∑ e, ((d e : ℕ) : ℤ) := by
  classical
  unfold beta
  constructor
  · apply Finset.sum_nonneg
    intro e _
    split_ifs <;> simp
  · apply Finset.sum_le_sum
    intro e _
    split_ifs <;> simp

omit [DecidableEq E] in
/-- The dummy labels of the oracle poset are counted by the padding exponents. -/
theorem dummyLeaves_card (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ) (i : Fin K) :
    Fintype.card (dummyLeaves p T dst d i) = (pad (p : ℤ) T (beta dst d) i.val).toNat := by
  classical
  rw [Fintype.card_congr
    (show dummyLeaves p T dst d i ≃ Fin ((pad (p : ℤ) T (beta dst d) i.val).toNat) from
      Equiv.refl _), Fintype.card_fin]

omit [DecidableEq E] in
/-- The prime bound guarantees a nonnegative padding; this is the hypothesis of the oracle-size
identity. -/
theorem pad_nonneg_of_prime_bound (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ)
    (hpT : 0 ≤ T) (hp : T + 1 + ∑ e, ((d e) : ℤ) < (p : ℤ)) (i : Fin K) :
    0 ≤ pad (p : ℤ) T (beta dst d) i.val :=
  pad_nonneg p T (∑ e, ((d e) : ℤ)) (beta dst d) (le_of_lt hp) hpT (fun t => beta_nonneg_le dst d t) i

omit [DecidableEq E] in
/-- The actual dummy counts satisfy the padding identity. -/
theorem dummyLeaves_pad (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ)
    (hpT : 0 ≤ T) (hp : T + 1 + ∑ e, ((d e) : ℤ) < (p : ℤ)) (i : Fin K) :
    ((Fintype.card (dummyLeaves p T dst d i) : ℕ) : ℤ) = pad (p : ℤ) T (beta dst d) i.val := by
  rw [dummyLeaves_card, Int.toNat_of_nonneg]
  exact pad_nonneg_of_prime_bound p T dst d hpT hp i

omit [DecidableEq E] in
/-- The label count of the oracle poset lies in the half-open band `[K p, (K+1) p)`. -/
theorem oracleCard_band (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ) (hK : 0 < K)
    (hd : ∀ e, 0 < d e) (hpad : ∀ i : Fin K, 0 ≤ pad (p : ℤ) T (beta dst d) i.val)
    (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ)) :
    K * p ≤ Fintype.card (Oracle p T dst d) ∧ Fintype.card (Oracle p T dst d) < (K + 1) * p := by
  have hc := exactOracleCard p T dst d hK hd hpad
  constructor
  · have hh : ((K * p : ℕ) : ℤ) ≤ (Fintype.card (Oracle p T dst d) : ℤ) := by omega
    exact_mod_cast hh
  · have hh : (Fintype.card (Oracle p T dst d) : ℤ) < (((K + 1) * p : ℕ) : ℤ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
        (show (Fintype.card (Oracle p T dst d) : ℤ) < (K : ℤ) * p + p by omega)
    exact_mod_cast hh

/-! ### The normalized moment reduces -/

/-- With `n` the number of labels of the oracle poset and `n! = p ^ K * u` (`u` a unit modulo
`p`), `K! * n!` times the ordered moment of the oracle polynomial reduces to `u` times the signed
number of conserving subsets.  (By Stanley's identity `n!` times the ordered moment over the
product of the item sizes is the number of linear extensions, so this is the one-query residue
of the written reduction.) -/
theorem normalizedMoment_reduces (src : E → Fin K) (dst : E → Option (Fin K))
    (d : E → ℕ) (T : ℤ) (p : ℕ) [Fact p.Prime] (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e) : ℤ) < (p : ℤ)) (hd : ∀ e, 0 < d e)
    (hfwd : Cut.Forward src dst) (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ)) :
    ∃ u : ℕ, (Fintype.card (Oracle p T dst d)).factorial = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      Reduces p ((K.factorial : ℚ) *
          (((Fintype.card (Oracle p T dst d)).factorial : ℕ) : ℚ) *
          orderedMoment
            (oraclePoly ℚ src dst d (fun i => Fintype.card (dummyLeaves p T dst d i))))
        ((u : ZMod p) * signedCount src dst d T) := by
  classical
  have hpad := pad_nonneg_of_prime_bound p T dst d hpT hp
  have hD := dummyLeaves_pad p T dst d hpT hp
  have hM := orderedMoment_oraclePoly src dst d T p _ hD hfwd
  obtain ⟨h₁, h₂⟩ := oracleCard_band p T dst d hK hd hpad hlo hhi
  obtain ⟨u, hu, hz⟩ := factorialUnit h₁ h₂ hKp
  refine ⟨u, hu, hz, ?_⟩
  have key : ((K.factorial : ℕ) : ℚ) *
      (((Fintype.card (Oracle p T dst d)).factorial : ℕ) : ℚ) *
      orderedMoment (oraclePoly ℚ src dst d (fun i => Fintype.card (dummyLeaves p T dst d i)))
      = ((u : ℤ) : ℚ) *
          (((K.factorial : ℕ) : ℚ) * ((p : ℕ) : ℚ) ^ K * signedSum src dst d T p) := by
    rw [hM, hu]
    push_cast
    ring
  show Reduces p _ _
  rw [key]
  have hred := reducesMul (reducesInt (p := p) (u : ℤ))
    (signedSum_reduces src dst d T hpT hKp hp)
  simpa only [Int.cast_natCast] using hred

omit [DecidableEq E] in
/-- The ordered moment over the product of the item sizes is the iterated integral of the
oracle polynomial over the ordered anchor simplex, over the same product. -/
theorem volume_eq_iterIntegral (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ)
    (D : Fin K → ℕ) :
    (orderedMoment (oraclePoly ℚ src dst d D) / (∏ e, ((d e : ℕ) : ℚ)) : ℝ) =
      (iterIntegral K (fun x => MvPolynomial.eval x
          (MvPolynomial.map (algebraMap ℚ ℝ) (oraclePoly ℚ src dst d D))) 1)
        / (∏ e, ((d e : ℕ) : ℝ)) := by
  rw [iterIntegral_eval_cast, Rat.cast_prod Finset.univ (fun e => ((d e : ℕ) : ℚ))]
  simp only [Rat.cast_natCast]

/-! ### The volume of the order polytope, and the number of linear extensions -/

variable (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ)

/-- The polynomial of the oracle poset's own padding. -/
noncomputable def oracleMoment : ℚ :=
  orderedMoment (oraclePoly ℚ src dst d (fun i => Fintype.card (dummyLeaves p T dst d i)))

/-- The number of linear extensions of the oracle poset. -/
noncomputable def extensionCount : ℕ :=
  Nat.card (LinearExtensions (Oracle p T dst d) (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)))

/-- The product of the item sizes. -/
noncomputable def sizeProduct (d : E → ℕ) : ℚ := ∏ e, ((d e : ℕ) : ℚ)

/-- The volume of the order polytope of the oracle poset, as a rational: the ordered moment of
the oracle polynomial over the product of the item sizes. -/
noncomputable def oracleVolume : ℚ := oracleMoment src dst d T p / sizeProduct d

variable [Fact p.Prime]

/-- The volume identity: the volume `V` of the order polytope of the oracle poset times the
product of the item sizes is the ordered moment of the oracle polynomial (`OraclePolytope`). -/
def VolumeIdentity (V : ℚ) : Prop :=
  V * sizeProduct d = oracleMoment src dst d T p

/-- Stanley's identity for the oracle poset: the number of linear extensions is `n!` times the
order-polytope volume.  Not formalized here. -/
def StanleyIdentity (V : ℚ) : Prop :=
  ((extensionCount src dst d T p : ℕ) : ℚ)
    = (((Fintype.card (Oracle p T dst d)).factorial : ℕ) : ℚ) * V

omit [DecidableEq E] [Fact p.Prime] in
/-- The volume identity follows from the Fubini evaluation of the order-polytope volume as the
iterated integral of the oracle polynomial over the ordered anchor simplex. -/
theorem volumeIdentity_of_iterIntegral (V : ℚ)
    (h : ((V * (sizeProduct d) : ℚ) : ℝ)
      = iterIntegral K (fun x => MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ ℝ)
          (oraclePoly ℚ src dst d (fun i => Fintype.card (dummyLeaves p T dst d i))))) 1) :
    VolumeIdentity src dst d T p V := by
  have hi := iterIntegral_eval_cast
    (oraclePoly ℚ src dst d (fun i => Fintype.card (dummyLeaves p T dst d i)))
  rw [← h] at hi
  exact Rat.cast_injective hi

omit [DecidableEq E] [Fact p.Prime] in
/-- The volume identity is the ordered moment over the product of the item sizes. -/
theorem volumeIdentity (hd : ∀ e, 0 < d e) :
    VolumeIdentity src dst d T p (oracleVolume src dst d T p) := by
  have hne : sizeProduct d ≠ 0 := by
    unfold sizeProduct
    exact Finset.prod_ne_zero_iff.2 fun e _ => by
      exact_mod_cast (ne_of_gt (hd e))
  unfold VolumeIdentity oracleVolume
  exact div_mul_cancel₀ _ hne

omit [DecidableEq E] [Fact p.Prime] in
/-- **The volume of the order polytope of the oracle poset is `oracleVolume`.**  The Fubini
evaluation of `OraclePolytope.integral_indicator_oraclePolytope`: the padding labels, the private
predecessors and the roots are integrated out, and the anchors carry the ordered moment of the
oracle polynomial. -/
theorem volume_oraclePolytope (hd : ∀ e, 0 < d e) (hfwd : Cut.Forward src dst) :
    (volume (orderPolytope (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)))).toReal
      = (oracleVolume src dst d T p : ℝ) := by
  classical
  have hnonneg : 0 ≤ (∫ q, Set.indicator
      (orderPolytope (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)))
      (fun _ => (1 : ℝ)) q ∂volume) :=
    MeasureTheory.integral_nonneg (f := fun q => Set.indicator
      (orderPolytope (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d))) (fun _ => (1 : ℝ)) q)
      (fun q => Set.indicator_nonneg (fun a _ => zero_le_one) q)
  have hV := volume_orderPolytope (X := Node K E (starLeaves d) (dummyLeaves p T dst d))
    (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d))
  have hI : (∫ q, Set.indicator
      (orderPolytope (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)))
      (fun _ => (1 : ℝ)) q ∂volume)
      = (∏ e, ((d e : ℕ) : ℝ))⁻¹ * OrderedIntegral.iterIntegral K
          (fun x => MvPolynomial.eval x
            (oraclePoly ℝ src dst d (fun i => Fintype.card (dummyLeaves p T dst d i)))) 1 :=
    integral_indicator_oraclePolytope src dst d (dummyLeaves p T dst d) hd hfwd
  rw [hV, ENNReal.toReal_ofReal hnonneg, hI]
  have hmap : MvPolynomial.map (algebraMap ℚ ℝ)
      (oraclePoly ℚ src dst d (fun i => Fintype.card (dummyLeaves p T dst d i)))
      = oraclePoly ℝ src dst d (fun i => Fintype.card (dummyLeaves p T dst d i)) :=
    oraclePoly_map (algebraMap ℚ ℝ) src dst d _
  rw [← hmap, iterIntegral_eval_cast]
  unfold oracleVolume oracleMoment sizeProduct
  rw [Rat.cast_div, Rat.cast_prod Finset.univ (fun e => ((d e : ℕ) : ℚ)), div_eq_mul_inv]
  simp only [Rat.cast_natCast]
  ring

/-- The one-query oracle statement: given Stanley's identity for the oracle poset, `K!` times
the product of the item sizes times the number of linear extensions reduces modulo `p` to `u`
times the signed number of conserving subsets, where `n! = p ^ K * u`. -/
theorem extensionCount_residue_of_stanley (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e) : ℤ) < (p : ℤ)) (hd : ∀ e, 0 < d e)
    (hfwd : Cut.Forward src dst) (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ))
    (hstanley : StanleyIdentity src dst d T p (oracleVolume src dst d T p)) :
    ∃ u : ℕ, (Fintype.card (Oracle p T dst d)).factorial = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      Reduces p ((K.factorial : ℚ) * (sizeProduct d) *
          ((extensionCount src dst d T p : ℕ) : ℚ))
        ((u : ZMod p) * signedCount src dst d T) := by
  have hV : VolumeIdentity src dst d T p (oracleVolume src dst d T p) :=
    volumeIdentity src dst d T p hd
  classical
  have hpad := pad_nonneg_of_prime_bound p T dst d hpT hp
  have hD := dummyLeaves_pad p T dst d hpT hp
  have hM := orderedMoment_oraclePoly src dst d T p _ hD hfwd
  obtain ⟨h₁, h₂⟩ := oracleCard_band p T dst d hK hd hpad hlo hhi
  obtain ⟨u, hu, hz⟩ := factorialUnit h₁ h₂ hKp
  refine ⟨u, hu, hz, ?_⟩
  have hVM : oracleVolume src dst d T p * sizeProduct d = signedSum src dst d T p := by
    rw [hV]
    exact hM
  have hs : ((extensionCount src dst d T p : ℕ) : ℚ)
      = (((Fintype.card (Oracle p T dst d)).factorial : ℕ) : ℚ) * oracleVolume src dst d T p := hstanley
  have huQ : (((Fintype.card (Oracle p T dst d)).factorial : ℕ) : ℚ)
      = ((p : ℕ) : ℚ) ^ K * ((u : ℕ) : ℚ) := by
    rw [hu, Nat.cast_mul, Nat.cast_pow]
  have key : ((K.factorial : ℕ) : ℚ) * (sizeProduct d) *
      ((extensionCount src dst d T p : ℕ) : ℚ)
      = ((u : ℤ) : ℚ) *
          (((K.factorial : ℕ) : ℚ) * ((p : ℕ) : ℚ) ^ K * signedSum src dst d T p) := by
    rw [hs, huQ]
    linear_combination ((u : ℕ) : ℚ) * ((K.factorial : ℕ) : ℚ) * ((p : ℕ) : ℚ) ^ K * hVM
  show Reduces p _ _
  rw [key]
  have hred := reducesMul (reducesInt (p := p) (u : ℤ))
    (signedSum_reduces src dst d T hpT hKp hp)
  simpa only [Int.cast_natCast] using hred

omit [DecidableEq E] in
/-- Reading the residue: the number of linear extensions modulo `p` is the signed count times
the units `(K! · ∏ d)⁻¹` and `u`. -/
theorem extensionCount_zmod_of_stanley (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e) : ℤ) < (p : ℤ)) (hd : ∀ e, 0 < d e)
    (hfwd : Cut.Forward src dst) (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ))
    (hstanley : StanleyIdentity src dst d T p (oracleVolume src dst d T p)) :
    ∃ u : ℕ, (Fintype.card (Oracle p T dst d)).factorial = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      ((extensionCount src dst d T p : ℕ) : ZMod p)
        = (((K.factorial * (∏ e, d e) : ℕ) : ZMod p))⁻¹ * (u : ZMod p) *
            (signedCount src dst d T : ZMod p) := by
  classical
  obtain ⟨u, hu, hz, hred⟩ :=
    extensionCount_residue_of_stanley src dst d T p hpT hKp hK hp hd hfwd hlo hhi hstanley
  refine ⟨u, hu, hz, ?_⟩
  have hcast : Reduces p
      (((K.factorial * (∏ e, d e) * extensionCount src dst d T p : ℕ) : ℚ))
      ((u : ZMod p) * signedCount src dst d T) := by
    convert hred using 1
    unfold sizeProduct
    push_cast
    ring
  have hdlt : ∀ e, d e < p := by
    intro e
    have hle : (d e : ℕ) ≤ ∑ e' ∈ Finset.univ, d e' :=
      Finset.single_le_sum (f := fun e => (d e : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    have hle' : ((d e : ℕ) : ℤ) ≤ ∑ e' ∈ Finset.univ, ((d e' : ℕ) : ℤ) := by exact_mod_cast hle
    omega
  have hunit : ((K.factorial * (∏ e, d e) : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_mul, ne_eq, mul_eq_zero]
    rintro (h0 | h0)
    · exact (not_le_of_gt hKp)
        (((Fact.out : p.Prime).dvd_factorial).mp
          ((ZMod.natCast_eq_zero_iff K.factorial p).mp h0))
    · have hc : ((∏ e, d e : ℕ) : ℤ) = ∏ e, ((d e : ℕ) : ℤ) := Nat.cast_prod _ _
      have hdvd := (ZMod.natCast_eq_zero_iff (∏ e, d e) p).mp h0
      have key : ∀ (s : Finset E), p ∣ ∏ e ∈ s, d e → ∃ e ∈ s, p ∣ d e := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [(Fact.out : p.Prime).ne_one]
        | insert e s he ih =>
            intro h
            rw [Finset.prod_insert he] at h
            rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).1 h with h1 | h1
            · exact ⟨e, Finset.mem_insert_self e s, h1⟩
            · obtain ⟨e', he', h2⟩ := ih h1
              exact ⟨e', Finset.mem_insert_of_mem he', h2⟩
      obtain ⟨e, _, hdvd'⟩ := key Finset.univ hdvd
      exact (not_le_of_gt (hdlt e)) (Nat.le_of_dvd (hd e) hdvd')
  have hz'' := reducesUnique
    (reducesInt ((K.factorial * (∏ e, d e) * extensionCount src dst d T p : ℕ) : ℤ)) hcast
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at hz''
  rw [← Nat.cast_mul] at hz''
  have hmul := congrArg
    (fun z : ZMod p => ((K.factorial * (∏ e, d e) : ℕ) : ZMod p)⁻¹ * z) hz''
  rw [← mul_assoc, inv_mul_cancel₀ hunit, one_mul] at hmul
  rw [hmul, mul_assoc]

end HasseStarForest.OracleResidue
