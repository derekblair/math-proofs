import Lean.Util.CollectAxioms
import MathProofs.HasseStarForest.OracleResidue
import MathProofs.HasseStarForest.StanleyIdentity
import MathProofs.HasseStarForest.OrderedStarVolume
import MathProofs.HasseStarForest.SelectableFlowMoments
import MathProofs.HasseStarForest.SerialFlowConservation
import MathProofs.HasseStarForest.IntervalFactorClique
import MathProofs.HasseStarForest.FiniteFieldQuadrature
import MathProofs.HasseStarForest.PartiteClique
import MathProofs.HasseStarForest.CliqueNetwork
import MathProofs.HasseStarForest.CliqueNetworkBijection
import MathProofs.HasseStarForest.CliqueNetworkResidue

/-! Check the assembled analytic step of PR #194 with every predicate expanded, instantiate it on
the smallest fixture of the dossier's replay (including the volume of its order polytope and the
number of its linear extensions), instantiate the combinatorial half (conserving subsets of an
injector network versus multicolored cliques, and the signed count) on the smallest network of
the record, then inspect every declaration of every imported project module, including private
ones. -/

open scoped BigOperators ENNReal
open HasseStarForest
open MeasureTheory

namespace HasseStarForestAudit

open Cut IntervalStarConstruction IntervalPrimeFilter IntervalStarHasse IntervalStarOracleSize
  SignedFilter OrderedIntegral ItemPolynomial OracleResidue StanleyIdentity
open PartiteClique CliqueNetwork

/-! ### The assembled statements, instantiated on the smallest fixture of the replay -/

/-- The fixture: one anchor, one unit item ending at the cap, supply `1`, prime `5`. -/
local notation "fxSrc" => (fun _ : Fin 1 => (0 : Fin 1))
local notation "fxDst" => (fun _ : Fin 1 => (none : Option (Fin 1)))
local notation "fxD" => (fun _ : Fin 1 => 1)
local notation "fxDum" => (fun _ : Fin 1 => (3 : ℕ))

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem fixture_pad (i : Fin 1) : ((fxDum i : ℕ) : ℤ) = pad ((5 : ℕ) : ℤ) 1 (beta fxDst fxD) i.val := by
  simp [beta, pad]

theorem fixture_forward : Cut.Forward fxSrc fxDst := Cut.Forward.of_lt (fun e j h => by simp at h)

/-- The signed prime-normalized volume of the fixture is `1/4 - 1/5`. -/
theorem fixture_signedSum : signedSum fxSrc fxDst fxD 1 5 = 1 / 20 := by
  have hp : (Finset.univ : Finset (Fin 1)).powerset = {∅, {0}} := by
    ext x
    simp [Finset.mem_powerset]
  simp only [signedSum, cutError, cutLoad, Cut.dstNode, denominator, hp]
  norm_num

/-- Exactly one subset, the item itself, carries the supply across the single cut, with the
negative sign. -/
theorem fixture_signedCount : signedCount fxSrc fxDst fxD 1 = -1 := by
  simp only [signedCount, cutError, cutLoad, Cut.dstNode]
  decide

/-- The oracle poset of the fixture has five labels: the anchor, three dummies, the item root. -/
theorem fixture_card : Fintype.card (Oracle 5 1 fxDst fxD) = 5 := by
  have h := exactOracleCard (p := 5) (T := 1) fxDst fxD (by decide) (fun e => by decide)
    (pad_nonneg_of_prime_bound 5 1 fxDst fxD (by decide) (by norm_num))
  have hs : sinkMass fxDst fxD = 1 := by
    simp only [sinkMass, Finset.univ_unique, Finset.sum_singleton]
    norm_num
  rw [hs] at h
  norm_num at h
  exact_mod_cast h

/-- The ordered moment of the fixture's oracle polynomial is the signed sum. -/
theorem fixture_moment :
    orderedMoment (oraclePoly ℚ fxSrc fxDst fxD fxDum) = signedSum fxSrc fxDst fxD 1 5 :=
  orderedMoment_oraclePoly _ _ _ _ _ _ fixture_pad fixture_forward

/-- The expanded normalized residue on the fixture: `n! = 120 = 5 * 24`, the ordered moment is
`1/20`, so `K! * n! * moment = 6`, and it reduces to `24` times the signed count `-1`. -/
theorem fixture_normalized :
    ∃ u : ℕ, 120 = 5 ^ 1 * u ∧ (u : ZMod 5) ≠ 0 ∧
      Reduces 5 (((Nat.factorial 1 : ℕ) : ℚ) * (120 : ℚ) * (1 / 20))
        ((u : ZMod 5) * ((-1 : ℤ) : ZMod 5)) := by
  obtain ⟨u, hu, hz, hred⟩ :=
    normalizedMoment_reduces fxSrc fxDst fxD 1 5 (by decide) (by decide) (by decide)
      (by norm_num) (fun e => by decide) fixture_forward
      (by simp [sinkMass]) (by simp [sinkMass])
  have hd : (fun i => Fintype.card (dummyLeaves 5 1 fxDst fxD i)) = fxDum := by
    funext i
    rw [dummyLeaves_card, ← fixture_pad i]
    rfl
  refine ⟨u, ?_, hz, ?_⟩
  · rw [fixture_card] at hu
    norm_num at hu
    exact hu
  · rw [hd, fixture_moment, fixture_signedSum, fixture_signedCount, Nat.factorial_one] at hred
    exact hred

/-- The order polytope of the fixture has volume `1/20`: the ordered moment `1/20` over the
product `1` of the item sizes, by Fubini's theorem. -/
theorem fixture_volume :
    (volume (OrderPolytope.orderPolytope
      (oracleLe fxSrc fxDst (starLeaves fxD) (dummyLeaves 5 1 fxDst fxD)))).toReal = 1 / 20 := by
  rw [OracleResidue.volume_oraclePolytope fxSrc fxDst fxD 1 5 (fun e => by decide)
    fixture_forward]
  have hd : (fun i => Fintype.card (dummyLeaves 5 1 fxDst fxD i)) = fxDum := by
    funext i
    rw [dummyLeaves_card, ← fixture_pad i]
    rfl
  have hs : OracleResidue.sizeProduct fxD = 1 := by simp [OracleResidue.sizeProduct]
  have hm : OracleResidue.oracleMoment fxSrc fxDst fxD 1 5 = 1 / 20 := by
    unfold OracleResidue.oracleMoment
    rw [hd, fixture_moment, fixture_signedSum]
  unfold OracleResidue.oracleVolume
  rw [hm, hs]
  norm_num

/-- By Stanley's identity the fixture poset has $3! = 6$ linear extensions: its five labels
satisfy `padding < anchor < root`, and the audit did not enumerate them. -/
theorem fixture_extensionCount : OracleResidue.extensionCount fxSrc fxDst fxD 1 5 = 6 := by
  have h := oracle_stanleyIdentity fxSrc fxDst fxD 1 5 (fun e => by decide) fixture_forward
  have hv := volume_oraclePolytope fxSrc fxDst fxD 1 5 (fun e => by decide) fixture_forward
  have hv' : OracleResidue.oracleVolume fxSrc fxDst fxD 1 5 = 1 / 20 :=
    Rat.cast_injective (α := ℝ) (by rw [← hv]; simpa using fixture_volume)
  unfold OracleResidue.StanleyIdentity at h
  rw [hv'] at h
  norm_num [fixture_card] at h
  exact_mod_cast h

/-- The residue reads back: `6 ≡ 24 * (-1) ≡ 1 (mod 5)`. -/
example : ((6 : ℕ) : ZMod 5) * ((Nat.factorial 1 * 1 : ℕ) : ZMod 5)
    = (24 : ZMod 5) * ((-1 : ℤ) : ZMod 5) := by
  decide

/-- The signed filter on the fixture, by hand: `K! * p ^ K` times the signed sum reduces to the
signed count. -/
example : Reduces 5 (((Nat.factorial 1 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) ^ 1 * (1 / 20))
    ((-1 : ℤ) : ZMod 5) := by
  rw [← fixture_signedSum]
  have h := signedSum_reduces (K := 1) (p := 5) fxSrc fxDst fxD 1 (by decide) (by decide)
    (by norm_num)
  rw [fixture_signedCount] at h
  exact h

/-! ### The combinatorial half on the smallest network of the record -/

/-- The fixture graph: two colors with one vertex each, of code `1`, joined by one edge.  Only
`edgeSet i j` with `i < j` is read, so the edge set is the one pair for every `i, j`. -/
def fxG : PartiteGraph 2 where
  V := fun _ => Fin 1
  Vfin := fun _ => inferInstance
  Vdec := fun _ => inferInstance
  code := fun _ _ => 1
  code_pos := by decide
  code_inj := fun _ => by decide
  N := 1
  code_le := by decide
  edgeSet := fun _ _ => {(0, 0)}

/-- The one vertex of each color class of the fixture. -/
def fxV (i : Fin 2) : fxG.V i := (0 : Fin 1)

/-- The one color pair `(0, 1)`, served by the one injector. -/
def fxPair : Fin 1 → Pair 2 := fun _ => ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩

/-- The injector `0` serves the color pair `(0, 1)`. -/
def fxOrd : Fin 1 ≃ Pair 2 :=
  ⟨fxPair, fun _ => 0, fun a => Fin.ext (by have := a.isLt; omega), fun p => by
    rcases p with ⟨⟨i, j⟩, hij⟩
    have hij' : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> simp_all [fxPair]⟩

/-- The smallest network of the record for the fixture graph: `B = 3`, `C = 9`, `U = 40`,
`H = 5`, `W = 1000`; every inequality of the record is decided. -/
def fxNet : Network 2 fxG where
  m := 1
  ord := fxOrd
  U := 40
  hk := by decide
  B := 3
  C := 9
  H := 5
  W := 1000
  hB := by decide
  hC := by decide
  hU := by decide
  hHm := by decide
  hHe := by decide
  hW := by decide

theorem fixture_V_eq (f : ∀ i, fxG.V i) : f = fxV :=
  funext fun i => Fin.ext (by have := (f i).isLt; have := (fxV i).isLt; omega)

/-- The one tuple is the one multicolored clique of the fixture. -/
theorem fixture_clique : IsMClique fxG fxV := by
  intro i j hij
  have he : fxG.edgeSet i j = {(fxV i, fxV j)} := rfl
  rw [he, Finset.mem_singleton]

theorem fixture_mcliqueCount : mcliqueCount fxG = 1 := by
  classical
  have hs : mcliques fxG = {fxV} := by
    ext f
    simp only [mcliques, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [fixture_V_eq f]
    exact ⟨fun _ => rfl, fun _ => fixture_clique⟩
  rw [← mcliqueCount_card, hs]
  rfl

theorem fixture_m : fxNet.m = 1 := rfl

/-- The clique selects seven items of the network: `4m + k + 1`. -/
example : (subsetOf fxNet fxV fixture_clique).card = 7 := by
  rw [card_subsetOf fxNet, fixture_m]

/-- **The signed count of the network fixture is `-1`.**  The audit did not enumerate the
`2 ^ 47` subsets of its items: this is the bijection with the one multicolored clique, of size
`7`, applied to a concrete network. -/
theorem fixture_network_signedCount : signedCount fxNet.src fxNet.dst fxNet.d fxNet.T = -1 := by
  rw [signedCount_eq fxNet, fixture_mcliqueCount, fixture_m]
  norm_num

/-- The supply plus one plus the total size of the items of the fixture, decided. -/
theorem fixture_network_sizes :
    fxNet.T + 1 + ∑ e ∈ Finset.univ, ((fxNet.d e : ℕ) : ℤ) = 226021 := by
  decide

theorem fixture_network_K : 1 + 2 * fxNet.m + 2 = 5 := by rw [fixture_m]

/-- The prime `1000003` exceeds the prime bound of the fixture. -/
theorem fixture_prime : Nat.Prime 1000003 := by decide

/-- Theorem E on the network fixture: for `p = 1000003`, the number of linear extensions of
the oracle poset of its `47` items is, modulo `p`, `(4! ∏ d)⁻¹ u` times `-1` times the number
of multicolored cliques. -/
example : ∃ u : ℕ,
    (Fintype.card (Oracle 1000003 fxNet.T fxNet.dst fxNet.d)).factorial
      = 1000003 ^ (1 + 2 * fxNet.m + 2) * u ∧
    ((u : ℕ) : ZMod 1000003) ≠ 0 ∧
    ((OracleResidue.extensionCount fxNet.src fxNet.dst fxNet.d fxNet.T 1000003 : ℕ) : ZMod 1000003)
      = (((Nat.factorial (1 + 2 * fxNet.m + 2) * (∏ e, fxNet.d e) : ℕ) : ZMod 1000003))⁻¹ *
          ((u : ℕ) : ZMod 1000003) *
          ((((-1 : ℤ) ^ (4 * fxNet.m + 2 + 1) * (mcliqueCount fxG : ℤ) : ℤ) : ZMod 1000003)) := by
  haveI : Fact (Nat.Prime 1000003) := ⟨fixture_prime⟩
  exact extensionCount_residue_zmod fxNet (by decide) (by rw [fixture_network_K]; norm_num)
    (by rw [fixture_network_sizes]; norm_num)

/-! ### The statements printed in the preprint README and the proof map, verbatim -/


example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]
    (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ)
    (D : Fin K → ℕ)
    (hD : ∀ i, (D i : ℤ) =
      IntervalStarConstruction.pad (p : ℤ) T (IntervalStarOracleSize.beta dst d) i.val)
    (hfwd : HasseStarForest.Cut.Forward src dst) :
    HasseStarForest.OrderedIntegral.orderedMoment
        (HasseStarForest.ItemPolynomial.oraclePoly ℚ src dst d D)
      = HasseStarForest.SignedFilter.signedSum src dst d T p :=
  HasseStarForest.ItemPolynomial.orderedMoment_oraclePoly src dst d T p D hD hfwd

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]
    (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ)
    (hd : ∀ e, 0 < d e) (hfwd : HasseStarForest.Cut.Forward src dst) :
    (volume (HasseStarForest.OrderPolytope.orderPolytope
        (HasseStarForest.OracleResidue.oracleLe src dst (IntervalStarOracleSize.starLeaves d)
          (IntervalStarOracleSize.dummyLeaves p T dst d)))).toReal
      = ((HasseStarForest.OracleResidue.oracleVolume src dst d T p : ℚ) : ℝ) :=
  HasseStarForest.OracleResidue.volume_oraclePolytope src dst d T p hd hfwd

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E] (src : E → Fin K)
    (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ) (hd : ∀ e, 0 < d e) :
    HasseStarForest.OracleResidue.VolumeIdentity src dst d T p
      (HasseStarForest.OracleResidue.oracleVolume src dst d T p) :=
  HasseStarForest.OracleResidue.volumeIdentity src dst d T p hd

example {X : Type*} [DecidableEq X] [Fintype X] [PartialOrder X] :
    (volume (HasseStarForest.OrderPolytope.orderPolytope (X := X) (· ≤ ·))).toReal
      = ((Nat.card (OracleResidue.LinearExtensions X (· ≤ ·)) : ℕ) : ℝ)
        / ((Fintype.card X).factorial : ℝ) :=
  HasseStarForest.StanleyIdentity.volume_orderPolytope_eq

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]
    (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ)
    (hd : ∀ e, 0 < d e) (hfwd : HasseStarForest.Cut.Forward src dst) :
    HasseStarForest.OracleResidue.StanleyIdentity src dst d T p
      (HasseStarForest.OracleResidue.oracleVolume src dst d T p) :=
  HasseStarForest.StanleyIdentity.oracle_stanleyIdentity src dst d T p hd hfwd

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E] (src : E → Fin K)
    (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e : ℕ) : ℤ) < (p : ℤ)) (hd : ∀ e, 0 < d e)
    (hfwd : HasseStarForest.Cut.Forward src dst)
    (hlo : T ≤ IntervalStarOracleSize.sinkMass dst d)
    (hhi : IntervalStarOracleSize.sinkMass dst d < T + (p : ℤ)) :
    ∃ u : ℕ, (Fintype.card (IntervalStarOracleSize.Oracle p T dst d)).factorial = p ^ K * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      ((HasseStarForest.OracleResidue.extensionCount src dst d T p : ℕ) : ZMod p) =
        (((K.factorial * (∏ e, d e) : ℕ) : ZMod p))⁻¹ * ((u : ℕ) : ZMod p) *
          (HasseStarForest.SignedFilter.signedCount src dst d T : ZMod p) :=
  HasseStarForest.StanleyIdentity.oracleResidue_zmod src dst d T p hpT hKp hK hp hd hfwd
    hlo hhi

example {k : ℕ} {G : PartiteGraph k} (net : Network k G) :
    HasseStarForest.SignedFilter.signedCount net.src net.dst net.d net.T
      = (-1 : ℤ) ^ (4 * net.m + k + 1) * (HasseStarForest.PartiteClique.mcliqueCount G : ℤ) :=
  HasseStarForest.CliqueNetwork.signedCount_eq net

example {k : ℕ} {G : PartiteGraph k} (net : Network k G) {S : Finset (net.Item)} :
    HasseStarForest.CliqueNetwork.Conserves net S ↔
      ∃ (v : ∀ i, G.V i) (hv : IsMClique G v), subsetOf net v hv = S :=
  HasseStarForest.CliqueNetwork.conserves_iff net

example {k : ℕ} {G : PartiteGraph k} (net : Network k G) {S : Finset (net.Item)}
    (h : HasseStarForest.CliqueNetwork.Conserves net S) : S.card = 4 * net.m + k + 1 :=
  HasseStarForest.CliqueNetwork.card_conserves net h

example {k : ℕ} {G : PartiteGraph k} (net : Network k G) {p : ℕ} [Fact p.Prime]
    (hU : 1 ≤ net.U) (hKp : 1 + 2 * net.m + k < p)
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    ∃ u : ℕ,
      (Fintype.card (IntervalStarOracleSize.Oracle p net.T net.dst net.d)).factorial
        = p ^ (1 + 2 * net.m + k) * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      ((HasseStarForest.OracleResidue.extensionCount net.src net.dst net.d net.T p : ℕ) : ZMod p)
        = (((Nat.factorial (1 + 2 * net.m + k) * (∏ e, net.d e) : ℕ) : ZMod p))⁻¹ *
            ((u : ℕ) : ZMod p) *
            ((((-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G : ℤ) : ℤ) : ZMod p)) :=
  HasseStarForest.CliqueNetwork.extensionCount_residue_zmod net hU hKp hp

/-! ### Axioms of the assembled statements -/

#print axioms PartiteClique.card_pair
#print axioms PartiteClique.mcliqueCount_card
#print axioms CliqueNetwork.forward
#print axioms CliqueNetwork.sum_leave_inj
#print axioms CliqueNetwork.sum_enter_pair
#print axioms CliqueNetwork.sum_leave_col
#print axioms CliqueNetwork.sum_enter_col
#print axioms CliqueNetwork.outflow_eq
#print axioms CliqueNetwork.inflow_eq
#print axioms CliqueNetwork.Qsum_succ
#print axioms CliqueNetwork.injector_nf
#print axioms CliqueNetwork.pair_nf
#print axioms CliqueNetwork.color_nf
#print axioms CliqueNetwork.conserves_eq_subsetOf
#print axioms CliqueNetwork.card_subsetOf
#print axioms CliqueNetwork.subsetOf_conserves
#print axioms CliqueNetwork.subsetOf_injective
#print axioms CliqueNetwork.conserves_iff
#print axioms CliqueNetwork.card_conserves
#print axioms CliqueNetwork.signedCount_eq
#print axioms CliqueNetwork.d_pos
#print axioms CliqueNetwork.T_le_sinkMass
#print axioms CliqueNetwork.sinkMass_lt
#print axioms CliqueNetwork.extensionCount_residue
#print axioms CliqueNetwork.extensionCount_residue_zmod
#print axioms fixture_network_signedCount
#print axioms fixture_mcliqueCount
#print axioms Cut.exact_load_iff
#print axioms SignedFilter.signedSum_reduces
#print axioms OrderedIntegral.iterIntegral_eval
#print axioms OrderedIntegral.iterIntegral_eval_cast
#print axioms OrderedIntegral.iterIntegral_one
#print axioms OrderedIntegral.orderedMoment_add
#print axioms OrderedIntegral.orderedMoment_sum
#print axioms OrderedIntegral.orderedMoment_const_mul
#print axioms OrderedIntegral.orderedMoment_mono
#print axioms ItemPolynomial.prod_sub_expand
#print axioms ItemPolynomial.prod_pieces
#print axioms ItemPolynomial.oraclePoly_expand
#print axioms ItemPolynomial.sum_Iic_eq_sum_range
#print axioms ItemPolynomial.sum_indExp
#print axioms ItemPolynomial.prefixSum_termExp
#print axioms ItemPolynomial.cast_prefix_padded
#print axioms ItemPolynomial.monoDen_padded
#print axioms ItemPolynomial.orderedMoment_oraclePoly
#print axioms ItemPolynomial.orderedMoment_reduces
#print axioms OracleResidue.oracleLe_partialOrder
#print axioms OracleResidue.dummyLeaves_card
#print axioms OracleResidue.dummyLeaves_pad
#print axioms OracleResidue.oracleCard_band
#print axioms OracleResidue.normalizedMoment_reduces
#print axioms OracleResidue.volume_eq_iterIntegral
#print axioms OracleResidue.volumeIdentity_of_iterIntegral
#print axioms OracleResidue.volumeIdentity
#print axioms OracleResidue.volume_oraclePolytope
#print axioms OracleResidue.extensionCount_residue_of_stanley
#print axioms OracleResidue.extensionCount_zmod_of_stanley
#print axioms StanleyIdentity.volume_hyperplane
#print axioms StanleyIdentity.eq_id_of_monotone
#print axioms StanleyIdentity.volume_chamber
#print axioms StanleyIdentity.chamber_subset_orderPolytope
#print axioms StanleyIdentity.exists_chamber_mem
#print axioms StanleyIdentity.orderPolytope_eq_iUnion_biUnion
#print axioms StanleyIdentity.chamber_inter_subset
#print axioms StanleyIdentity.measure_biUnion_finset_of_pairwise_null
#print axioms StanleyIdentity.volume_orderPolytope_eq
#print axioms StanleyIdentity.oracle_stanleyIdentity
#print axioms StanleyIdentity.oracleResidue
#print axioms StanleyIdentity.oracleResidue_zmod
#print axioms FiberedIntegral.volume_eq_ofReal_integral_indicator
#print axioms FiberedIntegral.volume_orderedSimplex
#print axioms FiberedIntegral.integral_prod_pi
#print axioms FiberedIntegral.integrable_prod_pi
#print axioms FiberedIntegral.integral_indicator_Icc_mul_pow
#print axioms FiberedIntegral.integral_orderedSimplex
#print axioms FiberedIntegral.indicator_fibProd
#print axioms FiberedIntegral.integral_fibProd_fiber
#print axioms OrderPolytope.isCompact_orderPolytope
#print axioms OrderPolytope.volume_orderPolytope
#print axioms OraclePolytope.measurePreserving_oracleSplit
#print axioms OraclePolytope.anchor_chain
#print axioms OraclePolytope.mem_orderPolytope_iff
#print axioms OraclePolytope.oracleSplit_image
#print axioms OraclePolytope.integral_pad
#print axioms OraclePolytope.integral_pred
#print axioms OraclePolytope.integral_root
#print axioms OraclePolytope.afterRoot_eq
#print axioms OraclePolytope.integral_indicator_oraclePolytope
#print axioms ItemPolynomial.capOf_of_some
#print axioms ItemPolynomial.eval_oraclePoly
#print axioms ItemPolynomial.oraclePoly_map
#print axioms OrderedIntegral.iterIntegral_succ
#print axioms IntervalStarHasse.deletedHasse_exact
#print axioms IntervalStarConstruction.prefix_pad
#print axioms IntervalStarConstruction.pad_nonneg
#print axioms IntervalPrimeFilter.normalizedWeightedRange
#print axioms IntervalStarOracleSize.exactOracleCard
#print axioms IntervalStarOracleSize.factorialUnit
#print axioms OrderedStarVolume.one_star
#print axioms OrderedStarVolume.exact_prefix_integral
#print axioms SerialFlowConservation.injector_normal_form
#print axioms SerialFlowConservation.residual_exists_unique
#print axioms SerialFlowConservation.pair_role_one_of_pointwise
#print axioms SerialFlowConservation.color_selector_one
#print axioms SerialFlowConservation.color_roles_extract
#print axioms SelectableFlowMoments.encoded_moments_constant
#print axioms IntervalFactorClique.weighted_count
#print axioms FiniteFieldQuadrature.finiteFieldQuadrature
#print axioms FiniteFieldQuadrature.tensorQuadrature
#print axioms FiniteFieldQuadrature.mvPolynomialQuadrature

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut decls := 0
  let mut thms := 0
  let mut mods := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.HasseStarForest).isPrefixOf name then
      mods := mods + 1
      let before := thms
      for n in data.constNames do
        decls := decls + 1
        if (← getConstInfo n).isTheorem then thms := thms + 1
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n}"
        for a in (← collectAxioms n) do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n}"
          unless seen.contains a do seen := seen.push a
      IO.println s!"checked {name} {data.constNames.size} {thms - before}"
  if mods != 22 || decls == 0 then throwError "Expected 22 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
