import MathProofs.ErdosGyarfas.DiameterFour.Basic

/-!
# The statements of PR #140

Exact Lean statements, as propositions, of

* the three degree profiles of `research/eg-diameter-four-hubs/README.md`
  (`SingleHubTheorem`, `TwoDegreeFourTheorem`, `MixedHubTheorem`);
* the external input the dossier invokes: Ducoffe–Dumitru, *Towards a more structured search for
  Erdős–Gyárfás counter-examples*, arXiv:2609.28594v1, Theorem 5.1 parts (1) and (3)
  (`DucoffeDumitruOrder40`, `DucoffeDumitruCubic48`), a SAT-modulo-symmetries computation that
  is used here only as a hypothesis;
* the finite-order cases that the dossier settles by written proofs and exact C++17
  enumeration, and that are not formalized (`SingleHubGap`, `TwoDegreeFourGap`, `MixedHubGap`).

Graphs are finite simple graphs (`SimpleGraph V` with `Fintype V`); triangles are allowed.
"Diameter at most four" is `DiamLE G 4` (connected, all distances at most four), which for a
nonempty vertex type is Mathlib's `G.ediam ≤ 4` (`diamLE_iff_ediam_le`).

`Reduction` proves each headline theorem from Theorem 5.1 and the corresponding gap
proposition; the radius-three theorem, the order bounds, the parity constraints and the
adjacent-hub reduction are proved there and in `RadiusThree` and `Layers`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

universe u

/-! ### The headline theorems -/

/-- **Single hub** (`single-hub/README.md`). A finite connected simple graph of diameter at most
four with one vertex of degree greater than three and all other vertices cubic contains a dyadic
cycle; if its order exceeds `40`, it contains a `C₄` or a `C₈`. -/
def SingleHubTheorem : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : V),
    DiamLE G 4 → 3 < G.degree h → (∀ v, v ≠ h → G.degree v = 3) →
      HasDyadicCycle G ∧ (40 < Fintype.card V → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8)

/-- **Two degree-four hubs** (`two-degree-four/README.md`). A finite connected simple graph of
diameter at most four with exactly two vertices of degree four and all other vertices cubic
contains a dyadic cycle. -/
def TwoDegreeFourTheorem : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V),
    DiamLE G 4 → h ≠ k → G.degree h = 4 → G.degree k = 4 →
      (∀ v, v ≠ h → v ≠ k → G.degree v = 3) → HasDyadicCycle G

/-- **Mixed hubs** (`mixed-hubs/PROOF.md`). A finite connected simple graph of diameter at most
four with one vertex of degree four, one of degree five and all other vertices cubic contains a
dyadic cycle; if its order exceeds `40`, it contains a `C₄` or a `C₈`. -/
def MixedHubTheorem : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V),
    DiamLE G 4 → G.degree h = 4 → G.degree k = 5 → (∀ v, v ≠ h → v ≠ k → G.degree v = 3) →
      HasDyadicCycle G ∧ (40 < Fintype.card V → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8)

/-! ### The external computation -/

/-- **Ducoffe–Dumitru, Theorem 5.1(1)** (arXiv:2609.28594v1, `thm:verification`): a graph of
order `n ≤ 40` and minimum degree at least three contains a cycle whose length is a power of two.
The graph is nonempty, as the theorem's "graph of order `n`" with a minimum degree presupposes.
External computer verification; never proved here. -/
def DucoffeDumitruOrder40 : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) → Fintype.card V ≤ 40 → HasDyadicCycle G

/-- **Ducoffe–Dumitru, Theorem 5.1(3)**: a cubic graph of order `n ≤ 48` contains a cycle whose
length is a power of two. External computer verification; never proved here. -/
def DucoffeDumitruCubic48 : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → Fintype.card V ≤ 48 → HasDyadicCycle G

/-! ### The cases not formalized

Each proposition below is exactly what the reduction still needs after the proved steps: the
dossier settles these cases by written proofs and by exact C++17 enumeration (replayed, not
formalized). -/

/-- **Single hub, eccentricity four, orders 41–46** (`single-hub/PROOF.md`): written proofs at
orders 45 and 46, and an exact C++ enumeration of 4,904 rooted chart cases at orders 41–44. -/
def SingleHubGap : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : V),
    DiamLE G 4 → 3 < G.degree h → (∀ v, v ≠ h → G.degree v = 3) → (∃ x, G.dist h x = 4) →
      41 ≤ Fintype.card V → Fintype.card V ≤ 46 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8

/-- **Two nonadjacent degree-four hubs, orders 42, 44, 46, 48** (`two-degree-four/`): written
proofs at orders 46 and 48 (`N46-PROOF.md`), exact C++ enumeration at orders 42 and 44
(`N42-N44-PROOF.md`). -/
def TwoDegreeFourGap : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V),
    DiamLE G 4 → h ≠ k → G.degree h = 4 → G.degree k = 4 →
      (∀ v, v ≠ h → v ≠ k → G.degree v = 3) → ¬G.Adj h k →
      (Fintype.card V = 42 ∨ Fintype.card V = 44 ∨ Fintype.card V = 46 ∨ Fintype.card V = 48) →
      HasDyadicCycle G

/-- **Mixed hubs, orders 41, 43, 45, 47, 49** (`mixed-hubs/`): written proofs at orders 47 and
49 (`PROOF.md`), exact C++ enumeration at orders 45 (`PROOF.md`), 43 (`N43-PROOF.md`) and 41
(`N41-ENUMERATION.md`). -/
def MixedHubGap : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V),
    DiamLE G 4 → G.degree h = 4 → G.degree k = 5 → (∀ v, v ≠ h → v ≠ k → G.degree v = 3) →
      (Fintype.card V = 41 ∨ Fintype.card V = 43 ∨ Fintype.card V = 45 ∨
        Fintype.card V = 47 ∨ Fintype.card V = 49) →
      HasCycleOfLength G 4 ∨ HasCycleOfLength G 8

end MathProofs.ErdosGyarfas.DiameterFour
