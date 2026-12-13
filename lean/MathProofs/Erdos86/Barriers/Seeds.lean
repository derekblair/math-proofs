import MathProofs.Erdos86.Barriers.Cube
import Mathlib.Data.ZMod.Basic

/-!
# Seed families and edge-rule classes in the Erdős #86 barrier notes

Definitions used by `MathProofs.Erdos86.Barriers.Statements`, following
`research/erdos86-affine-seed-stability/{PROOF,SPECTRAL,WEIGHT-BLOCKS}.md` of PR #293.
Edges are encoded as in `MathProofs.Erdos86.Barriers.Cube`: `(i, x)` is the edge in direction
`i` at the lower endpoint `x ∌ i`. Every edge rule below is evaluated at the lower endpoint,
which is the notes' convention ("evaluate only at the representative with bit `i` zero").
-/

namespace MathProofs.Erdos86.Barriers

open Finset

variable {n : ℕ}

/-- The `F₂`-linear form with coefficient vector `c`, evaluated at the bit set `x`:
`Σ_j c_j x_j = Σ_{j ∈ x} c_j`. -/
def linForm (c : Fin n → ZMod 2) (x : Finset (Fin n)) : ZMod 2 :=
  ∑ j ∈ x, c j

/-- The affine seed `S(a, b)`: the edge in direction `i` at the lower endpoint `x` is retained iff
`f_i(x) = b_i + Σ_{j ≠ i} a_{ij} x_j = 1` in `F₂`. At a lower endpoint `x_i = 0`, so the sum
runs over `j ≠ i`; this is the notes' convention `a_{ii} = 0`. -/
def affineSeed (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) :
    Finset (Fin n × Finset (Fin n)) :=
  (cubeEdges n).filter (fun e => b e.1 + linForm (a e.1) e.2 = 1)

/-- `a` is a tournament matrix over `F₂`: `a_{ii} = 0` and `a_{ij} + a_{ji} = 1` for `i ≠ j`.
(The notes show this is equivalent to every square containing an odd number of seed edges.) -/
def IsTournament {m : ℕ} (a : Fin m → Fin m → ZMod 2) : Prop :=
  (∀ i, a i i = 0) ∧ ∀ i j, i ≠ j → a i j + a j i = 1

/-- A transitive tournament: `a_{ij} = 1` exactly when `σ i < σ j`, for an ordering `σ`. -/
def IsTransitiveTournament (a : Fin n → Fin n → ZMod 2) : Prop :=
  ∃ σ : Fin n ≃ Fin n, ∀ i j, a i j = if σ i < σ j then 1 else 0

/-- The notes' `δ = R/(nm)` with `R = |E(S) \ E(G)|` deleted seed edges and `m = 2^{n-1}`. -/
noncomputable def deletionFraction (S G : Finset (Fin n × Finset (Fin n))) : ℝ :=
  ((S \ G).card : ℝ) / ((n : ℝ) * 2 ^ (n - 1))

/-- The alternating-layer seed: retain every edge from Hamming level `k` to `k + 1` with
`k ≡ p (mod 2)`. -/
def layerSeed (n p : ℕ) : Finset (Fin n × Finset (Fin n)) :=
  (cubeEdges n).filter (fun e => e.2.card % 2 = p % 2)

/-- The coefficient matrix of a block-affine seed: directions are partitioned into the blocks
`blk⁻¹(β)`; inside a block `a_{ij} = 1` for `i ≠ j`, and between blocks `a_{ij} = T(blk i, blk j)`
for a tournament `T` on the blocks. -/
def blockAffineMatrix {B : ℕ} (blk : Fin n → Fin B) (T : Fin B → Fin B → ZMod 2) :
    Fin n → Fin n → ZMod 2 :=
  fun i j => if i = j then 0 else if blk i = blk j then 1 else T (blk i) (blk j)

/-- `S` is a block-affine seed: a partition of the directions into nonempty blocks, a tournament
on the blocks, and arbitrary affine constants `b`. -/
def IsBlockAffineSeed (S : Finset (Fin n × Finset (Fin n))) : Prop :=
  ∃ (B : ℕ) (blk : Fin n → Fin B) (T : Fin B → Fin B → ZMod 2) (b : Fin n → ZMod 2),
    Function.Surjective blk ∧ IsTournament T ∧ S = affineSeed (blockAffineMatrix blk T) b

/-- The identically empty directions of an edge set (the notes' `k₀` counts them). -/
def emptyDirections (S : Finset (Fin n × Finset (Fin n))) : Finset (Fin n) :=
  univ.filter (fun i => ∀ x : Finset (Fin n), (i, x) ∉ S)

/-- The number of edges of `G` in direction `i`. -/
def dirCount (G : Finset (Fin n × Finset (Fin n))) (i : Fin n) : ℕ :=
  (univ.filter (fun x : Finset (Fin n) => (i, x) ∈ G)).card

/-- The vector of block Hamming weights of `x` for the block partition `blk`. -/
def blockWeights {b : ℕ} (blk : Fin n → Fin b) (x : Finset (Fin n)) : Fin b → ℕ :=
  fun β => (x.filter (fun j => blk j = β)).card

/-- A block Hamming-weight description (WEIGHT-BLOCKS.md): the presence of a direction-`i` edge
is an arbitrary function of the vector of block Hamming weights, with bit `i` excluded from its
own block (automatic at the lower endpoint `x ∌ i`); different directions may use different
functions. -/
def IsBlockWeightDescription {b : ℕ} (blk : Fin n → Fin b) (H : Finset (Fin n × Finset (Fin n))) :
    Prop :=
  H ⊆ cubeEdges n ∧ ∀ i : Fin n, ∃ g : (Fin b → ℕ) → Prop,
    ∀ x : Finset (Fin n), i ∉ x → ((i, x) ∈ H ↔ g (blockWeights blk x))

/-- Direction `i` of `G` retains edges by a Boolean function of at most `r` linear forms of the
vertex bits (PROOF.md, Theorem 7). -/
def DirFunOfLinearForms (G : Finset (Fin n × Finset (Fin n))) (r : ℕ) (i : Fin n) : Prop :=
  ∃ s ≤ r, ∃ L : Fin s → Fin n → ZMod 2, ∃ g : (Fin s → ZMod 2) → Prop,
    ∀ x : Finset (Fin n), i ∉ x → ((i, x) ∈ G ↔ g (fun t => linForm (L t) x))

/-- A quadratic Boolean function of the vertex bits over `F₂`:
`q(x) = c₀ + Σ_j c_j x_j + Σ_{j < k} Q_{jk} x_j x_k`. -/
def quadForm (c₀ : ZMod 2) (c : Fin n → ZMod 2) (Q : Fin n → Fin n → ZMod 2)
    (x : Finset (Fin n)) : ZMod 2 :=
  c₀ + ∑ j ∈ x, c j + ∑ j ∈ x, ∑ k ∈ x, if j < k then Q j k else 0

/-- Direction `i` of `G` is defined by a quadratic Boolean predicate (degree at most two over
`F₂`, PROOF.md, Theorem 7). -/
def DirQuadratic (G : Finset (Fin n × Finset (Fin n))) (i : Fin n) : Prop :=
  ∃ (c₀ : ZMod 2) (c : Fin n → ZMod 2) (Q : Fin n → Fin n → ZMod 2),
    ∀ x : Finset (Fin n), i ∉ x → ((i, x) ∈ G ↔ quadForm c₀ c Q x = 1)

/-- Direction `i` of `G` is a Boolean function of membership in at most `k` affine cosets of the
vertex-bit space, of arbitrary codimension (SPECTRAL.md). The `t`-th coset is the solution set of
the `F₂`-affine system `linForm (L t u) x = v t u` for `u < c t`. -/
def DirFunOfCosets (G : Finset (Fin n × Finset (Fin n))) (k : ℕ) (i : Fin n) : Prop :=
  ∃ m ≤ k, ∃ (c : Fin m → ℕ) (L : ∀ t : Fin m, Fin (c t) → Fin n → ZMod 2)
    (v : ∀ t : Fin m, Fin (c t) → ZMod 2) (g : (Fin m → Prop) → Prop),
    ∀ x : Finset (Fin n), i ∉ x →
      ((i, x) ∈ G ↔ g (fun t => ∀ u : Fin (c t), linForm (L t u) x = v t u))

/-- The normalized Fourier coefficient at `S` of the direction-`i` edge predicate of `G`, as a
function on the vertex bits other than bit `i`:
`2^{-(n-1)} Σ_{x ⊆ [n] \ {i}} 1[(i, x) ∈ G] (-1)^{|S ∩ x|}`. -/
noncomputable def fourierCoeff (G : Finset (Fin n × Finset (Fin n))) (i : Fin n)
    (S : Finset (Fin n)) : ℝ :=
  (∑ x ∈ (univ.erase i).powerset, (if (i, x) ∈ G then (1 : ℝ) else 0) * (-1) ^ (S ∩ x).card) /
    2 ^ (n - 1)

/-- The Fourier algebra norm (normalized Fourier `ℓ¹` norm) of the direction-`i` predicate. -/
noncomputable def algebraNorm (G : Finset (Fin n × Finset (Fin n))) (i : Fin n) : ℝ :=
  ∑ S ∈ (univ.erase i).powerset, |fourierCoeff G i S|

end MathProofs.Erdos86.Barriers
