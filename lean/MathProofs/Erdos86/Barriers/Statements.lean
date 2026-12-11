import MathProofs.Erdos86.Barriers.Seeds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Formal statements of the headline claims of PR #293 (Erdős #86 construction barriers)

Every headline claim of `research/erdos86-affine-seed-stability/PROOF.md` (Theorems 1–7, including
the unnumbered "every square-free affine seed" theorem, here `Theorem5`), `SPECTRAL.md` and
`WEIGHT-BLOCKS.md` is stated below as a `Prop`. A statement here is **not** a proof: the
propositions proved in Lean are exactly those inhabited by a `theorem` in the sibling modules
`LayerSeed`, `LayerDensity`, `WeightBlocksExact` and `WeightBlocksDensity`; all others are open
in Lean. See the PR's `VERIFY-293.md` for the list and the build record.

Conventions (see `Cube`, `Seeds`): `G ⊆ cubeEdges n` is a spanning subgraph of `Q_n`;
`SquareFree G` means no coordinate square has all four edges in `G`, which
`C4Free.squareFree_iff_cycleGraph_free` proves equivalent to `C₄`-freeness of the graph
(Mathlib's `(cycleGraph 4).Free (toGraph G)`); `density G = |G| / (n 2^{n-1})`;
`deletionFraction S G = |S \ G| / (n 2^{n-1})` is the notes' `δ`.

Two asymptotic idioms are used. "`O(·)`" claims carry an explicit universal constant `∃ C`.
"`limsup ≤ 1/2`" claims about a sequence of graphs `G t ⊆ Q_{dim t}` with `dim t → ∞` are stated
as `∀ ε > 0, eventually density (G t) ≤ 1/2 + ε`; since densities lie in `[0, 1]`, this is
equivalent to `limsup ≤ 1/2`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset Filter

/-- **PROOF.md, Theorem 1** (stability under deletions and arbitrary additions). For every affine
odd-square seed `S = S(a, b)` (`a` a tournament) and every square-free `G ⊆ Q_n`,
`ρ(G) ≤ 1/2 − δ + 67/n + √(32 δ)` with `δ = |E(S) \ E(G)| / (n 2^{n-1})`. -/
def Theorem1 : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2), 0 < n → IsTournament a →
    ∀ G ⊆ cubeEdges n, SquareFree G →
      density G ≤ 1 / 2 - deletionFraction (affineSeed a b) G + 67 / n +
        Real.sqrt (32 * deletionFraction (affineSeed a b) G)

/-- **PROOF.md, Theorem 2** (exact extension optimum for the transitive seed). For a transitive
tournament, the largest `C₄`-free supergraph of `S(a, b)`, over all affine constants `b`, has
exactly `(n − 1) 2^{n-2} + ⌊2^{n+1}/3⌋` edges (`n ≥ 2`). -/
def Theorem2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ a : Fin n → Fin n → ZMod 2, IsTransitiveTournament a →
    IsGreatest {c : ℕ | ∃ (b : Fin n → ZMod 2) (G : Finset (Fin n × Finset (Fin n))),
        affineSeed a b ⊆ G ∧ G ⊆ cubeEdges n ∧ SquareFree G ∧ G.card = c}
      ((n - 1) * 2 ^ (n - 2) + 2 ^ (n + 1) / 3)

/-- **PROOF.md, §"alternating-layer seed"**: each square has exactly two seed edges ("Each square
uses two successive transitions, one retained and one discarded"), so the seed is square-free. -/
def Theorem3_seedSquareFree : Prop :=
  ∀ n p : ℕ, SquareFree (layerSeed n p)

/-- **PROOF.md, §"alternating-layer seed"**: for `n ≥ 2` exactly half the cube edges are
retained. -/
def Theorem3_half : Prop :=
  ∀ n p : ℕ, 2 ≤ n → 2 * (layerSeed n p).card = (cubeEdges n).card

/-- **PROOF.md, Theorem 3, density bound**: for the alternating-layer seed and every square-free
`G ⊆ Q_n`, `ρ(G) ≤ 1/2 − δ + 1/n + √(2δ)`. -/
def Theorem3_density : Prop :=
  ∀ n p : ℕ, 0 < n → ∀ G ⊆ cubeEdges n, SquareFree G →
    density G ≤ 1 / 2 - deletionFraction (layerSeed n p) G + 1 / n +
      Real.sqrt (2 * deletionFraction (layerSeed n p) G)

/-- **PROOF.md, Theorem 3, exact formula**: without deletions, the maximum number of edges a
square-free supergraph can add to the alternating-layer seed is
`Σ_{k discarded} min (C(n,k), C(n,k+1))`, the sum over the discarded transitions `k → k + 1`
(`0 ≤ k < n`, `k ≢ p mod 2`). -/
def Theorem3_exact : Prop :=
  ∀ n p : ℕ, IsGreatest
    {c : ℕ | ∃ G : Finset (Fin n × Finset (Fin n)),
      layerSeed n p ⊆ G ∧ G ⊆ cubeEdges n ∧ SquareFree G ∧ (G \ layerSeed n p).card = c}
    (∑ k ∈ (range n).filter (fun k => k % 2 ≠ p % 2), min (n.choose k) (n.choose (k + 1)))

/-- **PROOF.md, Theorem 4, no deletions**: every square-free supergraph of a block-affine seed has
density at most `1/2 + 11/n`. -/
def Theorem4_noDeletions : Prop :=
  ∀ (n : ℕ) (S G : Finset (Fin n × Finset (Fin n))), 0 < n → IsBlockAffineSeed S →
    S ⊆ G → G ⊆ cubeEdges n → SquareFree G → density G ≤ 1 / 2 + 11 / n

/-- **PROOF.md, Theorem 4, explicit bound** ("Combining these estimates proves the explicit
bound"): for every integer cutoff `K ≥ 1`,
`ρ(G) ≤ 1/2 − δ + (66K + 1/2)/n + 1/K + √δ + √(32Kδ)`. -/
def Theorem4_explicit : Prop :=
  ∀ (n : ℕ) (S G : Finset (Fin n × Finset (Fin n))), 0 < n → IsBlockAffineSeed S →
    G ⊆ cubeEdges n → SquareFree G → ∀ K : ℕ, 1 ≤ K →
      density G ≤ 1 / 2 - deletionFraction S G + (66 * K + 1 / 2) / n + 1 / K +
        Real.sqrt (deletionFraction S G) + Real.sqrt (32 * K * deletionFraction S G)

/-- **PROOF.md, Theorem 4, rate**: with arbitrary additions and deletions the density is at most
`1/2 + O(δ^{1/3} + n^{-1/2})`, with a universal constant. -/
def Theorem4_rate : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (S G : Finset (Fin n × Finset (Fin n))), 0 < n → IsBlockAffineSeed S →
    G ⊆ cubeEdges n → SquareFree G →
      density G ≤ 1 / 2 + C * (deletionFraction S G ^ (1 / 3 : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)))

/-- **PROOF.md, §"Every square-free affine seed, without deletions"** (unnumbered; here
`Theorem5`): for any square-free affine seed `S` with `k₀` identically zero directions, every
square-free supergraph obeys `ρ(G) ≤ 1/2 + k₀/(2n) + (4 log₂ n + 11)/n`. -/
def Theorem5 : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (G : Finset (Fin n × Finset (Fin n))),
    0 < n → SquareFree (affineSeed a b) → affineSeed a b ⊆ G → G ⊆ cubeEdges n → SquareFree G →
      density G ≤ 1 / 2 + (emptyDirections (affineSeed a b)).card / (2 * n) +
        (4 * Real.logb 2 n + 11) / n

/-- **PROOF.md, Theorem 6**, first bound: for any square-free affine seed with `k₀` identically
empty directions, any square-free `G ⊆ Q_n` and any integer `K ≥ 1`,
`ρ(G) ≤ 1/2 + (k₀+1)/(2n) − δ + √δ + (2K+1)/n + 4(1 + δ(n−1))/K`. -/
def Theorem6 : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (G : Finset (Fin n × Finset (Fin n))),
    0 < n → SquareFree (affineSeed a b) → G ⊆ cubeEdges n → SquareFree G → ∀ K : ℕ, 1 ≤ K →
      density G ≤ 1 / 2 + ((emptyDirections (affineSeed a b)).card + 1) / (2 * n) -
        deletionFraction (affineSeed a b) G + Real.sqrt (deletionFraction (affineSeed a b) G) +
        (2 * K + 1) / n + 4 * (1 + deletionFraction (affineSeed a b) G * (n - 1)) / K

/-- **PROOF.md, Theorem 6**, second bound ("In particular `K = ⌈√(n + δn²)⌉` gives"):
`ρ(G) ≤ 1/2 + k₀/(2n) − δ + 7√(δ + 1/n) + 4/n`. -/
def Theorem6_particular : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (G : Finset (Fin n × Finset (Fin n))),
    0 < n → SquareFree (affineSeed a b) → G ⊆ cubeEdges n → SquareFree G →
      density G ≤ 1 / 2 + (emptyDirections (affineSeed a b)).card / (2 * n) -
        deletionFraction (affineSeed a b) G +
        7 * Real.sqrt (deletionFraction (affineSeed a b) G + 1 / n) + 4 / n

/-- **PROOF.md, Theorem 7**, bounded linear forms: if every direction of a square-free subgraph of
`Q_n` retains edges by a Boolean function of at most `r` linear forms of the vertex bits, its
density is at most `1/2 + C_r/n`, with `C_r` independent of `n`. -/
def Theorem7_linearForms : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))), 0 < n → G ⊆ cubeEdges n →
    SquareFree G → (∀ i, DirFunOfLinearForms G r i) → density G ≤ 1 / 2 + C / n

/-- **PROOF.md, Theorem 7**, quadratic predicates: a sequence of square-free graphs defined by
quadratic Boolean predicates in each direction has `limsup` density at most `1/2`. -/
def Theorem7_quadratic : Prop :=
  ∀ (dim : ℕ → ℕ) (G : ∀ t, Finset (Fin (dim t) × Finset (Fin (dim t)))),
    Tendsto dim atTop atTop →
    (∀ t, G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t) ∧ ∀ i, DirQuadratic (G t) i) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, density (G t) ≤ 1 / 2 + ε

/-- **PROOF.md, §"Quantitative and approximate versions"**: `C_r ≤ 2^{O(r 2^{4r})}`. -/
def Theorem7_constantGrowth : Prop :=
  ∃ c : ℝ, ∀ r : ℕ, 1 ≤ r → ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))), 0 < n →
    G ⊆ cubeEdges n → SquareFree G → (∀ i, DirFunOfLinearForms G r i) →
      density G ≤ 1 / 2 + (2 : ℝ) ^ (c * r * 2 ^ (4 * r)) / n

/-- **PROOF.md, §"Quantitative and approximate versions"**: the quadratic bound is
`1/2 + O((log n)^{-1/10})`. -/
def Theorem7_quadraticRate : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))), 2 ≤ n → G ⊆ cubeEdges n →
    SquareFree G → (∀ i, DirQuadratic G i) →
      density G ≤ 1 / 2 + C * Real.log n ^ (-(1 / 10 : ℝ))

/-- **PROOF.md, §"Quantitative and approximate versions"**, approximate statement: a square-free
sequence that differs by `o(n 2^{n-1})` edges from a sequence described by quadratic Boolean
predicates has `limsup` density at most `1/2`. -/
def Theorem7_approximate : Prop :=
  ∀ (dim : ℕ → ℕ) (G H : ∀ t, Finset (Fin (dim t) × Finset (Fin (dim t)))),
    Tendsto dim atTop atTop →
    (∀ t, G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t) ∧ H t ⊆ cubeEdges (dim t) ∧
      ∀ i, DirQuadratic (H t) i) →
    Tendsto (fun t => (((G t \ H t) ∪ (H t \ G t)).card : ℝ) / ((dim t : ℝ) * 2 ^ (dim t - 1)))
      atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, density (G t) ≤ 1 / 2 + ε

/-- **SPECTRAL.md, Theorem**, first assertion: for fixed `M` and `η > 0`, in any square-free cube
subgraph at most `C(M, η)` directions both retain at least `1/2 + η` of their edges and have
Fourier algebra norm at most `M`. -/
def Spectral_main : Prop :=
  ∀ (M η : ℝ), 0 < η → ∃ C : ℕ, ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))),
    G ⊆ cubeEdges n → SquareFree G →
      (univ.filter (fun i : Fin n => (1 / 2 + η) * 2 ^ (n - 1) ≤ (dirCount G i : ℝ) ∧
        algebraNorm G i ≤ M)).card ≤ C

/-- **SPECTRAL.md, Theorem**, "In particular": if all direction predicates in a sequence have
uniformly bounded Fourier algebra norm, the `limsup` edge density is at most one half. -/
def Spectral_bounded : Prop :=
  ∀ (dim : ℕ → ℕ) (G : ∀ t, Finset (Fin (dim t) × Finset (Fin (dim t)))) (M : ℝ),
    Tendsto dim atTop atTop →
    (∀ t, G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t) ∧ ∀ i, algebraNorm (G t) i ≤ M) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, density (G t) ≤ 1 / 2 + ε

/-- **SPECTRAL.md, Theorem**, "More explicitly": for fixed `M` and `0 < ε < 1/2`, every
sufficiently large square-free cube subgraph of density at least `1/2 + ε` has at least
`(ε/2) n` directions of algebra norm exceeding `M`. -/
def Spectral_linear : Prop :=
  ∀ (M ε : ℝ), 0 < ε → ε < 1 / 2 → ∃ N : ℕ, ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))),
    N ≤ n → G ⊆ cubeEdges n → SquareFree G → 1 / 2 + ε ≤ density G →
      ε / 2 * n ≤ ((univ.filter (fun i : Fin n => M < algebraNorm G i)).card : ℝ)

open scoped Classical in
/-- **SPECTRAL.md**, "In fact the first assertion holds with the more general assumption that each
counted direction predicate is a Boolean function of membership in at most `k` affine cosets,
with no bound on the codimensions". -/
def Spectral_cosets : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℕ, ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))),
    G ⊆ cubeEdges n → SquareFree G →
      (univ.filter (fun i : Fin n => (1 / 2 + η) * 2 ^ (n - 1) ≤ (dirCount G i : ℝ) ∧
        DirFunOfCosets G k i)).card ≤ C

/-- **WEIGHT-BLOCKS.md, Theorem**: for a block Hamming-weight description `H` with `b` nonempty
blocks and any square-free `G ⊆ Q_n`, `ρ(H) ≤ 1/2 + b/(2n) + √δ`, where
`δ = |E(H) \ E(G)| / (n 2^{n-1})`. -/
def WeightBlocks_density : Prop :=
  ∀ (n b : ℕ) (blk : Fin n → Fin b) (H G : Finset (Fin n × Finset (Fin n))), 0 < n →
    Function.Surjective blk → IsBlockWeightDescription blk H → G ⊆ cubeEdges n → SquareFree G →
      density H ≤ 1 / 2 + b / (2 * n) + Real.sqrt (deletionFraction H G)

/-- **WEIGHT-BLOCKS.md, Theorem**, "In particular": no sequence with a vanishing fraction of blocks
and a vanishing edit distance to a block Hamming-weight description can give a constant surplus
above half ("The approximate statement follows by also bounding `|E(G) \ E(H)|`"). Here the
square-free graphs `G t ⊆ Q_{dim t}` satisfy `b t / dim t → 0` and
`|E(G t) Δ E(H t)| / (n 2^{n-1}) → 0`; no separate hypothesis `dim t → ∞` is imposed. -/
def WeightBlocks_approximate : Prop :=
  ∀ (dim b : ℕ → ℕ) (blk : ∀ t, Fin (dim t) → Fin (b t))
    (H G : ∀ t, Finset (Fin (dim t) × Finset (Fin (dim t)))),
    Tendsto (fun t => (b t : ℝ) / dim t) atTop (nhds 0) →
    (∀ t, Function.Surjective (blk t) ∧ IsBlockWeightDescription (blk t) (H t) ∧
      G t ⊆ cubeEdges (dim t) ∧ SquareFree (G t)) →
    Tendsto (fun t => (((G t \ H t) ∪ (H t \ G t)).card : ℝ) / ((dim t : ℝ) * 2 ^ (dim t - 1)))
      atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, density (G t) ≤ 1 / 2 + ε

/-- **WEIGHT-BLOCKS.md, Theorem**, last sentence: with a single block, the exact maximum edge
count of a square-free description is `(n + 1) 2^{n-2}` for `n ≥ 2`. -/
def WeightBlocks_singleBlockExact : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsGreatest {c : ℕ | ∃ H : Finset (Fin n × Finset (Fin n)),
        IsBlockWeightDescription (fun _ : Fin n => (0 : Fin 1)) H ∧ SquareFree H ∧ H.card = c}
      ((n + 1) * 2 ^ (n - 2))

end MathProofs.Erdos86.Barriers
