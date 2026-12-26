import MathProofs.HasseStarForest.IntervalGrouping
import MathProofs.HasseStarForest.CoefficientTable
import MathProofs.HasseStarForest.AnchorPartition
import MathProofs.HasseStarForest.WindowOracle
import MathProofs.HasseStarForest.FactorResidues
import MathProofs.HasseStarForest.BoundedChain
import MathProofs.HasseStarForest.ResidualMatching
import MathProofs.HasseStarForest.IntervalResidue
import MathProofs.HasseStarForest.IntervalRecovery
import MathProofs.HasseStarForest.ChainFactors
import MathProofs.HasseStarForest.FactorGraph
import MathProofs.HasseStarForest.IntervalSchedule
import MathProofs.HasseStarForest.IntervalGraph
import MathProofs.HasseStarForest.PrimeWindow
import MathProofs.HasseStarForest.IntervalCRT
import MathProofs.HasseStarForest.QueryDepth
import MathProofs.HasseStarForest.QueryBags
import MathProofs.HasseStarForest.RatioGrid
import MathProofs.HasseStarForest.BucketOrder
import MathProofs.HasseStarForest.GapPartition
import MathProofs.HasseStarForest.GapOracle
import MathProofs.HasseStarForest.TrialSearch
import MathProofs.HasseStarForest.BlockShuffle
import MathProofs.HasseStarForest.AnchorSkeleton
import MathProofs.HasseStarForest.ChainCode
import MathProofs.HasseStarForest.FactorEnumeration
import MathProofs.HasseStarForest.ScanLift
import MathProofs.HasseStarForest.ScanRecovery
import MathProofs.HasseStarForest.RatioRecovery
import MathProofs.HasseStarForest.ForestPieces
import MathProofs.HasseStarForest.ForestField
import MathProofs.HasseStarForest.ForestMoment
import MathProofs.HasseStarForest.GridWitness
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
import MathProofs.HasseStarForest.PrimeSearch
import MathProofs.HasseStarForest.ChineseRemainder
import MathProofs.HasseStarForest.PartiteCard
import MathProofs.HasseStarForest.McliqueReconstruction
import MathProofs.HasseStarForest.CliqueNetworkReconstruction
import MathProofs.HasseStarForest.CliqueNetworkFamilies
import MathProofs.HasseStarForest.CliqueNetworkRadix
import MathProofs.HasseStarForest.CliqueNetworkScale
import MathProofs.HasseStarForest.McliqueOfCliques
import MathProofs.HasseStarForest.CliqueCountReduction
import MathProofs.HasseStarForest.CliqueNetworkQuerySize

/-! Check the assembled analytic step of PR #194 with every predicate expanded, instantiate it on
the smallest fixture of the dossier's replay (including the volume of its order polytope and the
number of its linear extensions), instantiate the combinatorial half (conserving subsets of an
injector network versus multicolored cliques, and the signed count) on the smallest network of
the record, instantiate the reconstruction (the prime search, the Chinese remainder lift, the
decoder and the explicit network with its parameter bounds) on the same fixtures, then inspect
every declaration of every imported project module, including private ones. -/

open scoped BigOperators ENNReal
open HasseStarForest
open MeasureTheory

namespace HasseStarForestAudit

open Cut IntervalStarConstruction IntervalPrimeFilter IntervalStarHasse IntervalStarOracleSize
  SignedFilter OrderedIntegral ItemPolynomial OracleResidue StanleyIdentity
open PartiteClique CliqueNetwork PrimeSearch ChineseRemainder McliqueReconstruction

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
theorem fixture_prime : Nat.Prime 1000003 := by norm_num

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
  exact @extensionCount_residue_zmod 2 fxG fxNet 1000003 ⟨fixture_prime⟩ (by decide)
    (by rw [fixture_network_K]; norm_num) (by rw [fixture_network_sizes]; norm_num)

/-! ### The prime search, the reconstruction and the explicit network on the fixtures -/

/-- Bertrand's search from `100` returns `101`, the least prime above `100`: `101` is a prime
in the doubling interval, so the least one is at most `101`, and it is above `100`. -/
theorem fixture_bertrandPrime : bertrandPrime 100 = 101 := by
  refine Nat.le_antisymm ?_ (lt_bertrandPrime 100)
  unfold bertrandPrime
  exact Nat.find_min' (exists_double 100) ⟨by norm_num, by norm_num, by norm_num⟩

/-- The prime search above `100`: two distinct primes, each at most `2 ^ 2` times the
threshold. -/
example : ∃ p : Fin 2 → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧ (∀ i, 100 < p i) ∧
    (∀ i, p i ≤ 2 ^ 2 * 100) :=
  exists_primes 100 (by norm_num) 2

/-- The Chinese remainder lift of the residues `2` and `1` modulo the primes `3` and `5` is
`11`, the only number below `15` with these residues. -/
example : crtLift ![3, 5] ![2, 1] (by decide) (by decide) = 11 :=
  (eq_crtLift ![3, 5] ![2, 1] (by decide) (by decide) (by simp) (by decide)).symm

/-- A color class of the fixture has at most `N = 1` vertices, and there is at most one
multicolored clique. -/
example : Fintype.card (fxG.V 0) ≤ fxG.N ∧ mcliqueCount fxG ≤ fxG.N ^ 2 :=
  ⟨card_V_le fxG 0, mcliqueCount_le fxG⟩

/-- The explicit radices for the fixture graph: `B = 3` and `C = 9` as in `fxNet`; `U = 161`,
`H = 19`, `Q = 663`, `P = 241`, `W = 159784`. -/
example : radixB 2 fxG.N = 3 := rfl
example : radixC 2 fxG.N = 9 := rfl
example : radixU 2 fxG.N = 161 := rfl
example : radixH 2 fxG.N = 19 := rfl
example : radixQ 2 fxG.N = 663 := rfl
example : radixP 2 fxG.N = 241 := rfl
example : radixW 2 fxG.N = 159784 := rfl

/-- The explicit network of the fixture is a network of the record: every inequality holds by
the general construction, not by deciding. -/
noncomputable example : Network 2 fxG := mkNetwork fxG (by decide)

/-- Its number of items is at most `Q`. -/
example : Fintype.card (mkNetwork fxG (by decide)).Item ≤ radixQ 2 fxG.N :=
  mkNetwork_card_le fxG (by decide)

/-- **The parameter bounds on the fixture**, instances of the general bounds: `168` items and
sizes below `2 ^ 38 · 3 ^ 38 · 2 ^ 76`. -/
example : Fintype.card (mkNetwork fxG (by decide)).Item ≤ 2 ^ 16 * (2 + 1) ^ 16 * (fxG.N + 1) ^ 32 :=
  mkNetwork_card_le_poly fxG (by decide)
example (e : (mkNetwork fxG (by decide)).Item) :
    (mkNetwork fxG (by decide)).d e ≤ 2 ^ 38 * (2 + 1) ^ 38 * (fxG.N + 1) ^ 76 :=
  mkNetwork_d_le_poly fxG (by decide) e
example : (∑ e : (mkNetwork fxG (by decide)).Item, (mkNetwork fxG (by decide)).d e) ≤
    2 ^ 54 * (2 + 1) ^ 54 * (fxG.N + 1) ^ 108 :=
  mkNetwork_sum_d_le_poly fxG (by decide)

/-- The prime bound of the smallest network of the record, decided. -/
example : primeBound fxNet = 226029 := by decide

/-- **Reading the oracle on the smallest network.**  The residue of the number of multicolored
cliques read off the number of linear extensions of its query poset at `p = 1000003` is `1`,
with `u = n! / p ^ K` the unit of Theorem I. -/
theorem fixture_decoder :
    @decoder 2 fxG fxNet 1000003 ⟨fixture_prime⟩
      (OracleResidue.extensionCount fxNet.src fxNet.dst fxNet.d fxNet.T 1000003) = 1 :=
  (@decoder_eq 2 fxG fxNet (by decide) 1000003 ⟨fixture_prime⟩
      (by rw [fixture_network_K]; norm_num) (by rw [fixture_network_sizes]; norm_num)).trans
    (by simp [fixture_mcliqueCount])

/-- **The reduction on the fixture**: two distinct primes above the prime bound of its explicit
network, each at most four times it, determine the number of multicolored cliques from the
numbers of linear extensions of the two query posets. -/
theorem fixture_reduction :
    ∃ (p : Fin 2 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, p i ≤ 2 ^ 2 * primeBound (mkNetwork fxG (by decide))) ∧
      crtLift p (fun i => @decoder 2 fxG (mkNetwork fxG (by decide)) (p i) ⟨hp i⟩
        (OracleResidue.extensionCount (mkNetwork fxG (by decide)).src
          (mkNetwork fxG (by decide)).dst (mkNetwork fxG (by decide)).d
          (mkNetwork fxG (by decide)).T (p i))) hp hinj = mcliqueCount fxG :=
  CliqueNetwork.mcliqueCount_eq_crtLift fxG (by decide)

/-! ### The passage from `k`-cliques, on a two-vertex graph -/

/-- The one-edge graph on two vertices. -/
def fxH : SimpleGraph (Fin 1 ⊕ Fin 1) where
  Adj a b := a ≠ b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel fxH.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b))

/-- It has one `2`-clique, decided, and its `2`-partite graph has `2 = 2!` multicolored
cliques, the edge ordered both ways: the passage from the record, not an enumeration. -/
theorem fixture_cliqueFinset : (fxH.cliqueFinset 2).card = 1 := by
  decide

theorem fixture_kcliqueCount : kcliqueCount fxH 2 = 1 := by
  rw [kcliqueCount_eq fxH 2]
  exact fixture_cliqueFinset

theorem fixture_mcliqueCount_ofSimpleGraph : mcliqueCount (ofSimpleGraph fxH 2) = 2 := by
  rw [mcliqueCount_ofSimpleGraph fxH 2, fixture_kcliqueCount]
  norm_num

/-- **The reduction from `2`-cliques on the fixture**: two distinct primes above the prime
bound of the explicit network of the `2`-partite graph determine `2` times the number of
`2`-cliques from the numbers of linear extensions of the two query posets. -/
theorem fixture_cliqueCount_eq_of_oracle :
    ∃ (p : Fin 2 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, p i ≤ 2 ^ 2 * primeBound (mkNetwork (ofSimpleGraph fxH 2) (by decide))) ∧
      Nat.factorial 2 * kcliqueCount fxH 2 =
        crtLift p (fun i => @decoder 2 (ofSimpleGraph fxH 2) (mkNetwork (ofSimpleGraph fxH 2) (by decide)) (p i) ⟨hp i⟩
          (OracleResidue.extensionCount (mkNetwork (ofSimpleGraph fxH 2) (by decide)).src
            (mkNetwork (ofSimpleGraph fxH 2) (by decide)).dst
            (mkNetwork (ofSimpleGraph fxH 2) (by decide)).d
            (mkNetwork (ofSimpleGraph fxH 2) (by decide)).T (p i))) hp hinj :=
  cliqueCount_eq_of_oracle fxH (by decide)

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
/-! The statements printed in the preprint README for the reconstruction, verbatim (without
its import line). -/
example {k : ℕ} (t : ℕ) (ht : 1 ≤ t) :
    ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧ (∀ i, t < p i) ∧
      (∀ i, p i ≤ 2 ^ k * t) :=
  HasseStarForest.PrimeSearch.exists_primes t ht k

example {k : ℕ} (G : HasseStarForest.PartiteClique.PartiteGraph k) (hk : 0 < k)
    (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hN : ∀ i, G.N < p i) :
    HasseStarForest.ChineseRemainder.crtLift p
      (fun i => HasseStarForest.PartiteClique.mcliqueCount G % p i) hp hinj =
      HasseStarForest.PartiteClique.mcliqueCount G :=
  HasseStarForest.McliqueReconstruction.mcliqueCount_eq_crtLift G hk p hp hinj hN

example {k : ℕ} {G : HasseStarForest.PartiteClique.PartiteGraph k}
    (net : HasseStarForest.CliqueNetwork.Network k G) (hk : 0 < k) (hU : 1 ≤ net.U)
    (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hb : ∀ i, HasseStarForest.CliqueNetwork.primeBound net < p i) :
    HasseStarForest.ChineseRemainder.crtLift p (fun i =>
      @HasseStarForest.CliqueNetwork.decoder k G net (p i) ⟨hp i⟩
        (HasseStarForest.OracleResidue.extensionCount net.src net.dst net.d net.T (p i)))
      hp hinj = HasseStarForest.PartiteClique.mcliqueCount G :=
  HasseStarForest.CliqueNetwork.mcliqueCount_eq_crtLift_of_decoder net hk hU p hp hinj hb

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (hk : 2 ≤ k) :
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, p i ≤ 2 ^ k * HasseStarForest.CliqueNetwork.primeBound
        (HasseStarForest.CliqueNetwork.mkNetwork
          (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk)) ∧
      k.factorial * HasseStarForest.PartiteClique.kcliqueCount H k =
        HasseStarForest.ChineseRemainder.crtLift p (fun i =>
          @HasseStarForest.CliqueNetwork.decoder k (HasseStarForest.PartiteClique.ofSimpleGraph H k)
            (HasseStarForest.CliqueNetwork.mkNetwork
              (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk) (p i) ⟨hp i⟩
            (HasseStarForest.OracleResidue.extensionCount
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).src
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).dst
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).d
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).T (p i))) hp hinj :=
  HasseStarForest.CliqueNetwork.cliqueCount_eq_of_oracle H hk

example {k : ℕ} (G : HasseStarForest.PartiteClique.PartiteGraph k) (hk : 2 ≤ k) :
    Fintype.card (HasseStarForest.CliqueNetwork.mkNetwork G hk).Item ≤
      2 ^ 16 * (k + 1) ^ 16 * (G.N + 1) ^ 32 :=
  HasseStarForest.CliqueNetwork.mkNetwork_card_le_poly G hk

/-- **The reduction with the sizes of its queries**, as printed in the preprint README. -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, HasseStarForest.CliqueNetwork.primeBound
        (HasseStarForest.CliqueNetwork.mkNetwork
          (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk) < p i) ∧
      (∀ i, p i ≤ 2 ^ k * (HasseStarForest.CliqueNetwork.scale k (Fintype.card V)) ^ 56) ∧
      1 + 2 * (HasseStarForest.CliqueNetwork.mkNetwork
        (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).m + k = k ^ 2 + 1 ∧
      (∀ i, HasseStarForest.CliqueNetwork.oracleSize
        (HasseStarForest.CliqueNetwork.mkNetwork
          (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk) (p i) <
        2 ^ k * (HasseStarForest.CliqueNetwork.scale k (Fintype.card V)) ^ 59) ∧
      k.factorial * HasseStarForest.PartiteClique.kcliqueCount H k =
        HasseStarForest.ChineseRemainder.crtLift p (fun i =>
          @HasseStarForest.CliqueNetwork.decoder k (HasseStarForest.PartiteClique.ofSimpleGraph H k)
            (HasseStarForest.CliqueNetwork.mkNetwork
              (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk) (p i) ⟨hp i⟩
            (HasseStarForest.OracleResidue.extensionCount
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).src
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).dst
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).d
              (HasseStarForest.CliqueNetwork.mkNetwork
                (HasseStarForest.PartiteClique.ofSimpleGraph H k) hk).T (p i))) hp hinj :=
  HasseStarForest.CliqueNetwork.cliqueCount_reduction H hk

/-- The reduction instantiated on the one-edge graph: two queries with `5` anchors each. -/
example : ∃ (p : Fin 2 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, primeBound (mkNetwork (ofSimpleGraph fxH 2) (by decide)) < p i) ∧
      (∀ i, p i ≤ 2 ^ 2 * (scale 2 2) ^ 56) ∧
      1 + 2 * (mkNetwork (ofSimpleGraph fxH 2) (by decide)).m + 2 = 2 ^ 2 + 1 ∧
      (∀ i, oracleSize (mkNetwork (ofSimpleGraph fxH 2) (by decide)) (p i) <
        2 ^ 2 * (scale 2 2) ^ 59) ∧
      Nat.factorial 2 * kcliqueCount fxH 2 =
        crtLift p (fun i => @decoder 2 (ofSimpleGraph fxH 2)
          (mkNetwork (ofSimpleGraph fxH 2) (by decide)) (p i) ⟨hp i⟩
          (OracleResidue.extensionCount (mkNetwork (ofSimpleGraph fxH 2) (by decide)).src
            (mkNetwork (ofSimpleGraph fxH 2) (by decide)).dst
            (mkNetwork (ofSimpleGraph fxH 2) (by decide)).d
            (mkNetwork (ofSimpleGraph fxH 2) (by decide)).T (p i))) hp hinj :=
  cliqueCount_reduction fxH (by decide)

/-! ### Axioms of the assembled statements -/

#print axioms CliqueNetwork.oracleSize_lt
#print axioms CliqueNetwork.anchorCount_mkNetwork
#print axioms CliqueNetwork.primeBound_mkNetwork_le
#print axioms CliqueNetwork.oracleSize_mkNetwork_lt
#print axioms CliqueNetwork.cliqueCount_reduction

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
#print axioms PrimeSearch.exists_primes
#print axioms ChineseRemainder.crtLift_mod
#print axioms ChineseRemainder.crtLift_lt
#print axioms ChineseRemainder.eq_of_modEq_of_lt_prod
#print axioms ChineseRemainder.eq_crtLift
#print axioms PartiteClique.card_V_le
#print axioms PartiteClique.mcliqueCount_le
#print axioms McliqueReconstruction.mcliqueCount_lt_prod
#print axioms McliqueReconstruction.mcliqueCount_eq_of_mod
#print axioms McliqueReconstruction.mcliqueCount_eq_crtLift
#print axioms McliqueReconstruction.exists_primes_eq_crtLift
#print axioms CliqueNetwork.factorial_ne_zero
#print axioms CliqueNetwork.prod_d_ne_zero
#print axioms CliqueNetwork.decode_of_eq
#print axioms CliqueNetwork.oracleUnit_spec
#print axioms CliqueNetwork.decoder_eq
#print axioms CliqueNetwork.lt_of_primeBound_lt
#print axioms CliqueNetwork.mcliqueCount_eq_crtLift_of_decoder
#print axioms CliqueNetwork.exists_primes_eq_crtLift
#print axioms CliqueNetwork.sum_item
#print axioms CliqueNetwork.card_item
#print axioms CliqueNetwork.m_le_sq
#print axioms CliqueNetwork.card_le
#print axioms CliqueNetwork.payload_le
#print axioms CliqueNetwork.sum_payload_le
#print axioms CliqueNetwork.d_le
#print axioms CliqueNetwork.sum_d_le
#print axioms CliqueNetwork.Amax_radix
#print axioms CliqueNetwork.mkNetwork_U_pos
#print axioms CliqueNetwork.mkNetwork_card_le
#print axioms CliqueNetwork.mkNetwork_d_le
#print axioms CliqueNetwork.mkNetwork_sum_d_le
#print axioms CliqueNetwork.mcliqueCount_eq_crtLift
#print axioms CliqueNetwork.radixB_le
#print axioms CliqueNetwork.radixA_le
#print axioms CliqueNetwork.radixC_le
#print axioms CliqueNetwork.radixU_le
#print axioms CliqueNetwork.radixP_le
#print axioms CliqueNetwork.radixQ_le
#print axioms CliqueNetwork.radixW_le
#print axioms CliqueNetwork.radixH_le
#print axioms CliqueNetwork.radixH_add_le
#print axioms CliqueNetwork.mkNetwork_card_le_scale
#print axioms CliqueNetwork.mkNetwork_sizeBound_le
#print axioms CliqueNetwork.mkNetwork_d_le_scale
#print axioms CliqueNetwork.mkNetwork_sum_d_le_scale
#print axioms CliqueNetwork.mkNetwork_card_le_poly
#print axioms CliqueNetwork.mkNetwork_d_le_poly
#print axioms CliqueNetwork.mkNetwork_sum_d_le_poly
#print axioms fixture_bertrandPrime
#print axioms fixture_decoder
#print axioms fixture_reduction
#print axioms PartiteClique.isMClique_ofSimpleGraph_iff
#print axioms PartiteClique.isNClique_image
#print axioms PartiteClique.fiberEquiv
#print axioms PartiteClique.card_fiber
#print axioms PartiteClique.mcliqueCount_ofSimpleGraph
#print axioms PartiteClique.kcliqueCount_eq
#print axioms CliqueNetwork.cliqueCount_eq_of_oracle
#print axioms fixture_cliqueFinset
#print axioms fixture_kcliqueCount
#print axioms fixture_mcliqueCount_ofSimpleGraph
#print axioms fixture_cliqueCount_eq_of_oracle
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

#print axioms HasseStarForest.IntervalGrouping.groupedMoment
#print axioms HasseStarForest.IntervalGrouping.signedCoeff_insert
#print axioms HasseStarForest.IntervalGrouping.table_spec
#print axioms HasseStarForest.IntervalGrouping.table_bound
#print axioms HasseStarForest.IntervalGrouping.writes
#print axioms HasseStarForest.IntervalGrouping.tableMoment
#print axioms FiniteFieldQuadrature.witness_count
#print axioms FiniteFieldQuadrature.hamming
#print axioms FiniteFieldQuadrature.bits_injective
#print axioms HasseStarForest.AnchorPartition.compress_eq
#print axioms HasseStarForest.AnchorPartition.count_split
#print axioms HasseStarForest.AnchorPartition.branch_iff
#print axioms HasseStarForest.AnchorPartition.count_windows
#print axioms HasseStarForest.AnchorPartition.feedback_windows
#print axioms HasseStarForest.WindowOracle.size
#print axioms HasseStarForest.WindowOracle.respects
#print axioms HasseStarForest.WindowOracle.valid_of_windows
#print axioms HasseStarForest.WindowOracle.count_branch
#print axioms HasseStarForest.WindowOracle.count_oracles
#print axioms IntervalFactorClique.residue_count
#print axioms IntervalFactorClique.vertex_bound
#print axioms HasseStarForest.BoundedChain.spec
#print axioms HasseStarForest.BoundedChain.unique_iff

#print axioms HasseStarForest.WindowOracle.matching_cover
#print axioms HasseStarForest.WindowOracle.matching_oracles
#print axioms HasseStarForest.IntervalGrouping.total_mass
#print axioms HasseStarForest.IntervalGrouping.exponent_bound
#print axioms HasseStarForest.IntervalGrouping.denominator_bound
#print axioms HasseStarForest.IntervalGrouping.moment_residue
#print axioms HasseStarForest.IntervalGrouping.count_moment
#print axioms HasseStarForest.IntervalGrouping.count_residue
#print axioms HasseStarForest.ChainFactors.covers
#print axioms HasseStarForest.ChainFactors.arity
#print axioms HasseStarForest.ChainFactors.size
#print axioms HasseStarForest.ChainFactors.product
#print axioms HasseStarForest.ChainFactors.evaluate
#print axioms IntervalFactorClique.graph_count
#print axioms HasseStarForest.IntervalGrouping.row_sum
#print axioms HasseStarForest.IntervalGrouping.factor_count
#print axioms HasseStarForest.IntervalGrouping.block_sum
#print axioms HasseStarForest.IntervalGrouping.prefix_blocks
#print axioms HasseStarForest.IntervalGrouping.registers
#print axioms HasseStarForest.IntervalGrouping.register_value
#print axioms HasseStarForest.IntervalGrouping.graph_residue
#print axioms HasseStarForest.PrimeSearch.many_primes
#print axioms HasseStarForest.PrimeSearch.window
#print axioms HasseStarForest.IntervalGrouping.extension_bound
#print axioms HasseStarForest.IntervalGrouping.recover
#print axioms HasseStarForest.QueryDepth.depth
#print axioms HasseStarForest.QueryDepth.bag_size
#print axioms HasseStarForest.QueryDepth.decomposition
#print axioms HasseStarForest.QueryDepth.query_bags
#print axioms HasseStarForest.OrderedIntegral.ratio_product
#print axioms HasseStarForest.OrderedIntegral.ratio_degree
#print axioms HasseStarForest.OrderedIntegral.ratio_grid
#print axioms HasseStarForest.BucketOrder.count
#print axioms HasseStarForest.GapPartition.profile_eq
#print axioms HasseStarForest.GapPartition.count
#print axioms HasseStarForest.GapPartition.covered
#print axioms HasseStarForest.GapPartition.normalization
#print axioms HasseStarForest.GapPartition.weighted
#print axioms HasseStarForest.PrimeSearch.trial_spec
#print axioms HasseStarForest.PrimeSearch.scan_spec
#print axioms HasseStarForest.PrimeSearch.search_spec
#print axioms HasseStarForest.PrimeSearch.selected_spec
#print axioms HasseStarForest.BlockShuffle.shuffle
#print axioms HasseStarForest.BlockShuffle.count
#print axioms HasseStarForest.AnchorSkeleton.classes_le
#print axioms HasseStarForest.AnchorSkeleton.covered
#print axioms HasseStarForest.AnchorSkeleton.uniform
#print axioms HasseStarForest.AnchorSkeleton.count
#print axioms HasseStarForest.ChainFactors.encode_inj
#print axioms HasseStarForest.ChainFactors.coded_count
#print axioms IntervalFactorClique.matches_iff
#print axioms IntervalFactorClique.edges_eq
#print axioms IntervalFactorClique.candidate_pairs
#print axioms HasseStarForest.PrimeSearch.lift_eq
#print axioms HasseStarForest.PrimeSearch.lift_bits
#print axioms HasseStarForest.IntervalGrouping.bounded_recovery
#print axioms HasseStarForest.IntervalGrouping.recover_scan
#print axioms HasseStarForest.CliqueNetwork.clique_scan
#print axioms HasseStarForest.CliqueNetwork.scan_bounds
#print axioms HasseStarForest.OrderedIntegral.ticket_count
#print axioms HasseStarForest.OrderedIntegral.bits_card
#print axioms HasseStarForest.OrderedIntegral.bits_inj
#print axioms HasseStarForest.OrderedIntegral.recover_tickets
#print axioms HasseStarForest.ForestPieces.expand_good
#print axioms HasseStarForest.ForestPieces.coefficient
#print axioms HasseStarForest.ForestPieces.field_degree
#print axioms HasseStarForest.ForestPieces.field_support
#print axioms HasseStarForest.ForestPieces.forest_tickets
#print axioms HasseStarForest.ForestPieces.closed_power
#print axioms HasseStarForest.ForestPieces.closed_coeff
#print axioms HasseStarForest.ForestPieces.rational_coeff
#print axioms HasseStarForest.ForestPieces.rational_support
#print axioms HasseStarForest.ForestPieces.moment_tickets
#print axioms HasseStarForest.ForestPieces.recover_integrals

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
  if mods != 66 || decls == 0 then throwError "Expected 66 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
