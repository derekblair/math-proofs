import Mathlib

/-!
# Two-atom barrier: the objects in the headline statement

Statement-level definitions for `paper.tex` in this dossier
(math-proofs PR #343, "A Two-Atom Barrier to Uniform Weight Retuning at
Degree Sixteen"). Section numbers refer to that paper.

* Section 3: the graph `G = C ∪ H` on `{0, …, 383}`. Here `C = C₃₈₄` is the
  red Hamilton cycle and `H` is the green graph, built block by block.
* Section 2: for a root `ρ`, these objects in turn:
  - the path `P = C - ρ` and its bipartition `A ⊔ B`;
  - the closures `D_v = N_H[v]` and the atom family `ℬ_ρ`;
  - the weights `μ`, the probabilities `Pr_p` and the loads `Λ₀, Λ₁`;
  - the products `Φ` and criterion (2.3) of Liu–Liu–Ning.

The headline theorem `TwoAtom.two_atom_barrier` in `TwoAtomBarrier.lean` is
stated with these definitions only. Nothing here is computed: the
certificates are in `TwoAtomCert.lean` and the real analysis is in
`TwoAtomAnalytic.lean`.
-/

namespace TwoAtom

open Finset

/-! ## The graph (paper, Section 3) -/

/-- The vertex set `V(C) = {0, …, 383}`, labelled in cyclic order along `C`. -/
def V : Finset ℕ := range 384

/-- Red edges: the edges `{x, x + 1 mod 384}` of the Hamilton cycle `C = C₃₈₄`. -/
def red (x y : ℕ) : Prop := (x + 1) % 384 = y ∨ (y + 1) % 384 = x

instance (x y : ℕ) : Decidable (red x y) := by unfold red; infer_instance

/-- `|a - b|` for natural numbers. -/
def adist (a b : ℕ) : ℕ := max a b - min a b

/-- Distance between `a, b < m` along the cycle `0, 1, …, m - 1`. -/
def cdist (m a b : ℕ) : ℕ := min (adist a b) (m - adist a b)

/-- Green edges between two vertices of `B_j`, given by their positions
`i, i' < 48` in the increasing enumeration of `B_j`; `U_s` is the set of
positions `16 s, …, 16 s + 15`.

1. On `U₀`: `K₁₆` minus the perfect matching pairing positions `k` and `k + 8`.
2. On `U_{s+1}`: `K₁₆` minus the 14-cycle on `X_s` (offsets `0, …, 13` in
   increasing cyclic order) and minus the edge `Y_s` (offsets `14, 15`). -/
def greenBB (i i' : ℕ) : Bool :=
  i != i' && i / 16 == i' / 16 &&
    (if i / 16 == 0 then adist i i' != 8
     else
       let k := i % 16
       let k' := i' % 16
       !(k < 14 && k' < 14 && cdist 14 k k' == 1) && !(14 ≤ k && 14 ≤ k'))

/-- The edges from `x_s` (position `s ∈ {0, 1}` of `A_j`, so `x₀ = b_j - 1` and
`x₁ = b_j + 1`) to `X_s` (the first 14 vertices of `U_{s+1}`). The arguments
are a position `a` in `A_j` and a position `i` in `B_j`. -/
def greenAB (a i : ℕ) : Bool := a < 2 && i / 16 == a + 1 && i % 16 < 14

/-- 3. On the filler (positions `2, …, 47` of `A_j`): the seventh power of
the 46-cycle in increasing order. -/
def greenAA (a a' : ℕ) : Bool :=
  2 ≤ a && 2 ≤ a' && a != a' && cdist 46 (a - 2) (a' - 2) ≤ 7

/-- Green edges inside one block with target parity `t`, between local labels
`ℓ, ℓ' < 96`. A label of parity `t` lies in `B_j`, any other label lies in
`A_j`. In both cases its position in the increasing enumeration of its side
is `ℓ / 2`. -/
def greenLocal (t ℓ ℓ' : ℕ) : Bool :=
  match ℓ % 2 == t, ℓ' % 2 == t with
  | true, true => greenBB (ℓ / 2) (ℓ' / 2)
  | true, false => greenAB (ℓ' / 2) (ℓ / 2)
  | false, true => greenAB (ℓ / 2) (ℓ' / 2)
  | false, false => greenAA (ℓ / 2) (ℓ' / 2)

/-- The green graph `H = G - E(C)`. Block `j = ⌊x / 96⌋` has target parity
`t_j = j mod 2` and local labels `x mod 96`. No green edge joins different
blocks. -/
def green (x y : ℕ) : Bool :=
  x < 384 && y < 384 && x / 96 == y / 96 && greenLocal (x / 96 % 2) (x % 96) (y % 96)

/-- The closed green neighbourhood `D_v = N_H[v]`. -/
def closedNbhd (v : ℕ) : Finset ℕ := V.filter fun u => u = v ∨ green v u = true

/-! ## The criterion (paper, Section 2) -/

/-- Position of a vertex `x ≠ ρ` along the path `P = C - ρ`. The path visits
`ρ + 1, ρ + 2, …, ρ - 1` (mod 384) in this order. -/
def pathPos (ρ x : ℕ) : ℕ := (x + 383 - ρ) % 384

/-- The class `B` of the bipartition `V(P) = A ⊔ B` that has at most one
endpoint of `P` in `A`. The path has 383 vertices, an odd number, so its
endpoints (positions `0` and `382`) are both in `B`. -/
def Bside (ρ : ℕ) : Finset ℕ := V.filter fun x => x ≠ ρ ∧ pathPos ρ x % 2 = 0

/-- The other class `A` of the bipartition of `V(P)`. -/
def Aside (ρ : ℕ) : Finset ℕ := V.filter fun x => x ≠ ρ ∧ pathPos ρ x % 2 = 1

/-- `N_P(a)`: the neighbours of `a` on the path `P = C - ρ`. -/
def pathNbrs (ρ a : ℕ) : Finset ℕ := V.filter fun x => x ≠ ρ ∧ red a x

/-- `Z_D = D ∩ B`. -/
def zeroSet (ρ : ℕ) (D : Finset ℕ) : Finset ℕ := D ∩ Bside ρ

/-- `ℱ_D = {N_P(a) : a ∈ D ∩ A}`. -/
def constraints (ρ : ℕ) (D : Finset ℕ) : Finset (Finset ℕ) := (D ∩ Aside ρ).image (pathNbrs ρ)

/-- `R` is a transversal of the set family `F`: it meets every member. -/
def IsTransversal (F : Finset (Finset ℕ)) (R : Finset ℕ) : Prop := ∀ f ∈ F, (f ∩ R).Nonempty

instance (F : Finset (Finset ℕ)) (R : Finset ℕ) : Decidable (IsTransversal F R) := by
  unfold IsTransversal; infer_instance

/-- `ℛ_D`: the inclusion-minimal transversals of `ℱ_D` that are disjoint
from `Z_D`. Transversals are vertex sets, that is, subsets of `V`. -/
def minTransversals (ρ : ℕ) (D : Finset ℕ) : Finset (Finset ℕ) :=
  V.powerset.filter fun R =>
    IsTransversal (constraints ρ D) R ∧
      (∀ S ∈ R.ssubsets, ¬ IsTransversal (constraints ρ D) S) ∧ Disjoint R (zeroSet ρ D)

/-- An atom is identified with its specification `(Z_E, R_E)`. -/
abbrev Atom := Finset ℕ × Finset ℕ

/-- The bad-event family `ℬ_ρ`: the distinct specifications `(Z_D, R)` with
`ρ ∉ D` and `R ∈ ℛ_D`, where `D` ranges over the closures `D_v`. -/
def family (ρ : ℕ) : Finset Atom :=
  (V.filter fun v => ρ ∉ closedNbhd v).biUnion fun v =>
    (minTransversals ρ (closedNbhd v)).image fun R => (zeroSet ρ (closedNbhd v), R)

/-- The weight `μ(E) = α ^ |Z_E| * β ^ |R_E|`. -/
def weight (α β : ℝ) (E : Atom) : ℝ := α ^ E.1.card * β ^ E.2.card

/-- The probability `Pr_p(E) = (1 - p) ^ |Z_E| * p ^ |R_E|`. -/
def prob (p : ℝ) (E : Atom) : ℝ := (1 - p) ^ E.1.card * p ^ E.2.card

/-- The coordinate load `Λ₀(i) = Σ_{E ∈ ℬ_ρ, i ∈ Z_E} μ(E)`. -/
def load0 (ρ : ℕ) (α β : ℝ) (i : ℕ) : ℝ :=
  ∑ E ∈ (family ρ).filter (fun E => i ∈ E.1), weight α β E

/-- The coordinate load `Λ₁(i) = Σ_{E ∈ ℬ_ρ, i ∈ R_E} μ(E)`. -/
def load1 (ρ : ℕ) (α β : ℝ) (i : ℕ) : ℝ :=
  ∑ E ∈ (family ρ).filter (fun E => i ∈ E.2), weight α β E

/-- `Φ(E) = ∏_{i ∈ Z_E} (1 + Λ₁(i)) * ∏_{i ∈ R_E} (1 + Λ₀(i))`. -/
def Phi (ρ : ℕ) (α β : ℝ) (E : Atom) : ℝ :=
  (∏ i ∈ E.1, (1 + load1 ρ α β i)) * ∏ i ∈ E.2, (1 + load0 ρ α β i)

/-- Criterion (2.3) of Liu–Liu–Ning for the root `ρ`:
`Pr_p(E) (μ(E) + Φ(E)) ≤ μ(E)` for every `E ∈ ℬ_ρ`. -/
def Criterion (ρ : ℕ) (α β p : ℝ) : Prop :=
  ∀ E ∈ family ρ, prob p E * (weight α β E + Phi ρ α β E) ≤ weight α β E

end TwoAtom
