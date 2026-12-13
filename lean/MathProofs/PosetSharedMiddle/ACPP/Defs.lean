import MathProofs.PosetSharedMiddle.ACPP.Expect
import MathProofs.PosetSharedMiddle.ACPP.Packed
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Cover

/-!
# ACPP v2, §§2–4: definitions and statements

This file states, in Lean, the objects and results of §§2–4 of Aires–Chan–Pak–Panova,
*Breaking the infinite barrier in the 1/3–2/3 conjecture*, arXiv:2609.30888v2 (ACPP v2),
read verbatim from the arXiv PDF (SHA-256 `0ef795da…0890332`). It contains only definitions.
Each definition's docstring gives the place in ACPP v2 it transcribes.

Positions: ACPP's random linear extension `f` numbers positions from `1`; `L.1 x` numbers
them from `0`, so `f(x) = L.1 x + 1`, and differences `f(y) - f(x)` are `L.1 y - L.1 x`.
Enumerations `v : Fin n ≃ α` are numbered from `0`, so `v ⟨i, _⟩` is ACPP's `v_{i+1}`.

## The hypotheses of the formal proof

ACPP v2 cites three results from the literature without proof (`CitedInputs`), and proves
Lemma 2.3 in its Appendix A by reproducing [BFT95, §6]. These four statements are stated as
`Prop`s, with the wording ACPP uses; `acppParametric_of_cited` (`Theorem13.lean`) derives
Theorem 1.3 from them:

* `KahnLinial` — Lemma 2.1 ([KL91, p. 365], [AK25a, Cor. 5.1(b)]).
* `BFTCasesAB` — Cases A and B, [BFT95, Thms. 4.1 and 4.2].
* `BFTCaseDIneq` — the inequalities (2.1)–(2.2), from [BFT95, (5.2), (5.5), (5.7)–(5.8)],
  except the first inequality of (2.1), `2a₁ + a₂ ≤ S`, which is proved here as `R ≥ 0`
  (`bftR_nonneg` in `CaseD.lean`).
* `ACPPLemma23` — Lemma 2.3, Case C of [BFT95, §6]; ACPP's Appendix A reproduces the
  proof of BFT to make the constant `67/242` explicit.

The last three are proved here from `KahnLinial` and three results that [BFT95] and ACPP's
Appendix A cite inside their proofs (`headline_of_bft`, `Main.lean`):

* `KSPacking` — the packing lemma of Kahn and Saks ([BFT95, Lems. 2.1–2.2]) in the form of
  ACPP (A.5). With `KahnLinial` it gives `ACPPLemma23` (`acppLemma23_of_packing`).
* `BFTCaseB` — Case B, [BFT95, Thm. 4.2]. With Case A, proved here (`bftCaseA`), it gives
  `BFTCasesAB` (`bftCasesAB_of_caseB`).
* `BFTCrossProduct` — [BFT95, Thm. 3.2], proved in `CrossProduct.lean` (`bftCrossProduct`).
  It gives (5.5), and with (5.7)–(5.8), proved here, `BFTCaseDIneq`
  (`bftCaseDIneq_of_crossProduct`).

`KSPacking` and `BFTCaseB` are in turn proved from a result that the proofs in [BFT95] cite
for their sequences, (2.6), and so is `KahnLinial`:

* `KSLogConcave` — the Kahn–Saks inequality ([KS84]), as [FT93, Thm. 2.4] states it: the
  sequences `P[f(y) - f(x) = i]` and `P[f(x) - f(y) = i]` are log-concave from `i = 1` on.
  It gives `KSPacking` (`ksPacking_of_logConcave`, `Packing.lean`), with (2.5), which is
  [FT93, Lemma 2.3], proved outright (`pairSeq_succ_le_add`, `Lemma23.lean`); it gives
  `BFTCaseB` (`bftCaseB_of_logConcave`, `CaseB.lean`); and it gives `KahnLinial`
  (`kahnLinial_of_logConcave`, `KahnLinial.lean`), through a bound for log-concave
  sequences (`sum_le_one_sub_exp_mul`, `KahnLinialSeq.lean`).

`KSLogConcave` is a published theorem, proved in [KS84] by the Alexandrov–Fenchel
inequality. That proof is formalized here as [vHYZ, §3.1] recalls it
(`ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`, `KahnSaks.lean`; [KS84] itself was not
consulted), from:

* `AlexandrovFenchelStronglyIsomorphic` (`StronglyIsomorphic.lean`) — the Alexandrov–Fenchel
  inequality for two strongly isomorphic polytopes with nonempty interior ([CP22, Thm. 6.2]
  for such polytopes). It is not in Mathlib. It follows from `AlexandrovFenchelTwoBodies`
  (`AlexandrovFenchel.lean`), Minkowski's theorem on mixed volumes and the Alexandrov–Fenchel
  inequality, for two convex bodies, as [CP22, Thms. 6.1, 6.2] state them
  (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`). Its inequalities for the first and last
  indices are Minkowski's quadratic inequality, proved from the Brunn–Minkowski inequality
  (`MinkowskiQuadratic.lean`), so it is equivalent to `AlexandrovFenchelStronglyIsomorphicInner`,
  its inequalities for the other indices.

This is the one remaining hypothesis, in the form `AlexandrovFenchelStronglyIsomorphicInner`
(`headline_of_alexandrovFenchelStronglyIsomorphicInner`, `Main.lean`). Minkowski's theorem for
two polytopes is proved (`MixedVolume.lean`), so it is equivalently the Alexandrov–Fenchel
inequality for the mixed volumes of two strongly isomorphic polytopes with nonempty interior,
for the inner indices (`AlexandrovFenchelMixedVolumeInner`,
`headline_of_alexandrovFenchelMixedVolumeInner`). [KL91] proves Lemma 2.1
by the Brunn–Minkowski inequality; the proof of `KahnLinial` here does not follow it, and [KL91]
was not consulted.

## ACPP's own results, stated exactly

`ACPPCorollary22`, `ACPPLemma24`, `ACPPLemma31`, `ACPPLemma32`, `ACPPLemma41`,
`ACPPLemma42` and `ACPPTheorem13` transcribe Corollary 2.2, Lemmas 2.4, 3.1, 3.2, 4.1, 4.2
and Theorem 1.3. `ACPPParametricConnected` is `ACPPParametric` (`Statement.lean`) for posets
whose incomparability graph is connected, the reduction made at the start of ACPP v2, §4.
-/

namespace PosetSharedMiddle

universe u

section Defs

/-- ACPP v2, §3: the incomparability graph `G(P)`, whose edges join incomparable elements. -/
def incompGraph (α : Type u) [PartialOrder α] : SimpleGraph α where
  Adj x y := Incomp x y
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.1 le_rfl⟩

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- ACPP v2, §2.1: "We call a triple `(x, y, z)` of distinct elements of `P` a *BFT triple*
if these elements do not form a chain and `h(x) ≤ h(y) ≤ h(z) ≤ h(x) + 2`." Three distinct
elements form a chain when every two of them are comparable. -/
def IsBFTTriple (x y z : α) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ (¬ Incomp x y ∧ ¬ Incomp x z ∧ ¬ Incomp y z) ∧
    height x ≤ height y ∧ height y ≤ height z ∧ height z ≤ height x + 2

/-- ACPP v2, §2.1, Case A: `x ≺ z`, `y ≺ z`, and `x ∥ y`. -/
def CaseA (x y z : α) : Prop :=
  x < z ∧ y < z ∧ Incomp x y

/-- ACPP v2, §2.1, Case B: `y ≺ z`, `x ∥ y`, and `x ∥ z`. -/
def CaseB (x y z : α) : Prop :=
  y < z ∧ Incomp x y ∧ Incomp x z

/-- ACPP v2, §2.1, Case C: `x, y, z` are pairwise incomparable. -/
def CaseC (x y z : α) : Prop :=
  Incomp x y ∧ Incomp x z ∧ Incomp y z

/-- ACPP v2, §2.1, Case D: `x ≺ z`, `x ∥ y`, and `y ∥ z`. -/
def CaseD (x y z : α) : Prop :=
  x < z ∧ Incomp x y ∧ Incomp y z

/-- ACPP v2, §2.2: `p(i, j) := P[f(y) - f(x) = i, f(z) - f(y) = j]`. -/
noncomputable def bftP (x y z : α) (i j : ℤ) : ℝ :=
  prob fun L : LinExt α =>
    ((L.1 y : ℕ) : ℤ) - (L.1 x : ℕ) = i ∧ ((L.1 z : ℕ) : ℤ) - (L.1 y : ℕ) = j

/-- ACPP v2, §2.2: `a₁ := p(1, 1)`. -/
noncomputable def bftA1 (x y z : α) : ℝ :=
  bftP x y z 1 1

/-- ACPP v2, §2.2: `a₂ := p(1, 2) + p(2, 1)`. -/
noncomputable def bftA2 (x y z : α) : ℝ :=
  bftP x y z 1 2 + bftP x y z 2 1

/-- ACPP v2, §2.2: `a₃ := p(2, 2)`. -/
noncomputable def bftA3 (x y z : α) : ℝ :=
  bftP x y z 2 2

/-- ACPP v2, §2.2: `S := p + p'`, where `p := P[f(y) < f(x)]` and `p' := P[f(z) < f(y)]`. -/
noncomputable def bftS (x y z : α) : ℝ :=
  (prob fun L : LinExt α => L.Before y x) + prob fun L : LinExt α => L.Before z y

/-- ACPP v2, (2.3): `R := S - 2a₁ - a₂`. -/
noncomputable def bftR (x y z : α) : ℝ :=
  bftS x y z - 2 * bftA1 x y z - bftA2 x y z

/-- ACPP v2, §3: an event `E` is *`S`-dependent* if it is specified by a fixed collection of
comparisons among elements of `S`, that is, `E = ⋂_{i=1}^k {f(uᵢ) < f(vᵢ)}` with
`uᵢ, vᵢ ∈ S`. -/
def SDependent (S : Finset α) (E : LinExt α → Prop) : Prop :=
  ∃ cs : List (α × α), (∀ c ∈ cs, c.1 ∈ S ∧ c.2 ∈ S) ∧
    ∀ L : LinExt α, E L ↔ ∀ c ∈ cs, L.Before c.1 c.2

/-- ACPP v2, §4.1: for an enumeration `v` of the elements, the displacement
`dᵢ := h(vᵢ) - i`. The index `i : Fin n` is numbered from `0`, so this is ACPP's `d_{i+1}`. -/
noncomputable def disp (v : Fin (Fintype.card α) ≃ α) (i : Fin (Fintype.card α)) : ℝ :=
  height (v i) - ((i : ℕ) + 1)

/-- ACPP v2, §4.1: the maximal absolute displacement `M := max_i |dᵢ|`. -/
noncomputable def maxDisp (v : Fin (Fintype.card α) ≃ α) : ℝ :=
  ⨆ i, |disp v i|

end Defs

/-- ACPP v2, §3: `q₀ := 1` and `q_m := (D+1)^{-m(D+1)}` for `m ≥ 1`. The formula gives `1` at
`m = 0` as well. -/
noncomputable def qm (D m : ℕ) : ℝ :=
  (((D : ℝ) + 1) ^ (m * (D + 1)))⁻¹

/-- ACPP v2, Theorem 1.3: `η_D := (D+1)^{-3(D+1)}/12`, which is `q₃/12` by (3.1). -/
noncomputable def etaD (D : ℕ) : ℝ :=
  qm D 3 / 12

/-! ### Results cited by ACPP v2 -/

/-- ACPP v2, Lemma 2.1 ([KL91, p. 365], [AK25a, Cor. 5.1(b)]): "Let `x, y` be distinct
elements satisfying `h(x) ≤ h(y)`. Then `P[f(y) < f(x)] ≤ 1 - e⁻¹`." Cited, not proved, in
ACPP v2. It is proved here from `KSLogConcave` (`kahnLinial_of_logConcave`, `KahnLinial.lean`). -/
def KahnLinial : Prop :=
  ∀ (β : Type) [PartialOrder β] [Fintype β] (x y : β), x ≠ y → height x ≤ height y →
    (prob fun L : LinExt β => L.Before y x) ≤ 1 - Real.exp (-1)

/-- ACPP v2, §2.1: "Cases A and B were treated in [BFT95, Thms. 4.1 and 4.2], where it was
shown that `P[f(y) < f(x)] ≥ 1/3`." Cited, not proved, in ACPP v2. The dual cases are
derived here from this statement applied to the dual poset (`Dual.lean`). -/
def BFTCasesAB : Prop :=
  ∀ (β : Type) [PartialOrder β] [Fintype β] (x y z : β), IsBFTTriple x y z →
    CaseA x y z ∨ CaseB x y z → 1 / 3 ≤ prob fun L : LinExt β => L.Before y x

/-- ACPP v2, (2.1)–(2.2): "The inequalities in [BFT95, (5.2), (5.5), (5.7)–(5.8)] give
`2a₁ + a₂ ≤ S`, `2a₂ + 2a₃ ≤ S`, `4a₁a₃ ≤ a₂²`, `7 ≤ 9S + 7a₁ + 3a₂ + 3a₃`", for a BFT triple
in Case D. Cited, not proved, in ACPP v2. The first inequality, `2a₁ + a₂ ≤ S`, is proved
here as `R ≥ 0` (`bftR_nonneg`) and is left out of this hypothesis. -/
def BFTCaseDIneq : Prop :=
  ∀ (β : Type) [PartialOrder β] [Fintype β] (x y z : β), IsBFTTriple x y z → CaseD x y z →
    2 * bftA2 x y z + 2 * bftA3 x y z ≤ bftS x y z ∧
      4 * bftA1 x y z * bftA3 x y z ≤ bftA2 x y z ^ 2 ∧
      7 ≤ 9 * bftS x y z + 7 * bftA1 x y z + 3 * bftA2 x y z + 3 * bftA3 x y z

/-- ACPP v2, Lemma 2.3 (Case C of BFT [BFT95, §6]): "Let `(x, y, z)` be a BFT triple whose
elements are pairwise incomparable. Then `max{δ(P; x, y), δ(P; y, z)} > 67/242`." ACPP v2
attributes it to BFT and reproduces BFT's proof in Appendix A, from [BFT95, Lems. 2.2, 2.3,
6.2, (2.9)–(2.10)], [KS84, §3] and Lemma 2.1. Proved here from Lemma 2.1 and the packing
lemma (`acppLemma23_of_packing`, `CaseC.lean`). -/
def ACPPLemma23 : Prop :=
  ∀ (β : Type) [PartialOrder β] [Fintype β] (x y z : β), IsBFTTriple x y z → CaseC x y z →
    67 / 242 < max (pairBalance x y) (pairBalance y z)

/-- The three results that ACPP v2 cites from the literature for the proof of Theorem 1.3 and
does not prove: Lemma 2.1, [BFT95, Thms. 4.1, 4.2] and the Case D inequalities (2.1)–(2.2).
Lemma 2.3 (`ACPPLemma23`), proved in ACPP v2's Appendix A, is a separate hypothesis. -/
def CitedInputs : Prop :=
  KahnLinial ∧ BFTCasesAB ∧ BFTCaseDIneq

/-! ### Results cited inside the proofs of the cited results

`BFTCasesAB`, `BFTCaseDIneq` and `ACPPLemma23` are proved here (`CaseA.lean`,
`CaseDIneq.lean`, `CaseC.lean`) from the following statements of [BFT95], [KS84] and [FT93],
together with `KahnLinial`. `KSPacking` and `BFTCaseB` are proved from `KSLogConcave`
(`Packing.lean`, `CaseB.lean`), and `BFTCrossProduct` outright (`CrossProduct.lean`).
`KahnLinial` is proved from `KSLogConcave` as well (`KahnLinial.lean`). -/

/-- The packing lemma of Kahn and Saks ([KS84, §3]; [BFT95, Lemmas 2.1–2.2]), in the form
ACPP v2 uses in Appendix A, (A.5): "The packing lemma [BFT95, Lem. 2.2] gives
`h(z) - h(x) ≥ H(p, t) + H(p', t')`", where `p = P[f(y) < f(x)]`,
`t = P[f(x) = f(y) + 1]/p` and `H(q, u)` is the height of the packed pair with parameters
`(q, u)` (`IsPacked`, `seqHeight`).

[BFT95, Lemma 2.1] says that for incomparable `x, y` the sequences
`a_i = P[f(y) - f(x) = i]`, `b_i = P[f(x) - f(y) = i]` satisfy (2.1)–(2.6), and their height
`∑ i (a_i - b_i)` is `h(y) - h(x)`; [BFT95, Lemma 2.2] says that a sequence satisfying
(2.1)–(2.6) with `∑ b_i = B` and `b_1/B = θ` has height at least that of a packed sequence
with parameters `B, θ`. We state the composite for posets, as ACPP uses it, rather than
Lemma 2.2 for sequences: read literally, with (2.5)–(2.6) only for `i ≥ 2` as printed, the
sequence statement is false (`VERIFY-318.md`, Part III, gives a sequence with `B = 1/4`,
`b₁/B = 1/2` and height `0 < H(1/4, 1/2) = 47/32`); for the sequences of a poset, (2.6) also
holds at `i = 1` ([KS84]; [FT93, Thm. 2.4]), which excludes that sequence. Stated for
`B ≤ 67/242`, the range of ACPP v2, Appendix A ([BFT95] allows `B ≤ 1/3`). It is proved here
from `KSLogConcave` (`ksPacking_of_logConcave`, `Packing.lean`), through the comparison of
heights in Lemma 2.2, for sequences with (2.5) and (2.6) from `i = 1`
(`IsPacked.seqHeight_le_of_isLCSeq`, `PackingSeq.lean`). -/
def KSPacking : Prop :=
  ∀ (β : Type) [PartialOrder β] [Fintype β] (x y : β), Incomp x y →
    (prob fun L : LinExt β => L.Before y x) ≤ 67 / 242 →
    ∃ a b : ℕ → ℝ,
      IsPacked (prob fun L : LinExt β => L.Before y x)
        ((prob fun L : LinExt β => (L.1 x : ℕ) = L.1 y + 1) /
          prob fun L : LinExt β => L.Before y x) a b ∧
      seqHeight a b ≤ height y - height x

/-- The log-concavity inequality of Kahn and Saks ([KS84]), as [FT93, §2] states it:
"When `(x, y) ∈ P × P` is a fixed ordered pair of incomparable points, then for each
positive integer `i`, we let `a_i` denote the probability that `h_L(y) - h_L(x) = i`, and we
let `b_i` denote the probability that `h_L(x) - h_L(y) = i`." "**Theorem 2.4.** The
sequences `{a_i : i ≥ 1}` and `{b_i : i ≥ 1}` are log-concave, i.e., for each `i ≥ 1`,
`a²_{i+1} ≥ a_i a_{i+2}` and `b²_{i+1} ≥ b_i b_{i+2}`." [FT93] attributes it to Kahn and
Saks: "Kahn and Saks also derive in [7] the following nonlinear inequality" ([7] = [KS84]).
[BFT95, (2.6)] prints it for `i ≥ 2` only. Here `h_L` numbers positions from `1` and
`L.1` from `0`; differences agree. It is a hypothesis of `bftCaseB_of_logConcave`
(`CaseB.lean`), `ksPacking_of_logConcave` (`Packing.lean`) and `kahnLinial_of_logConcave`
(`KahnLinial.lean`), which prove `BFTCaseB`, `KSPacking` and `KahnLinial` from it. It is
proved here from `AlexandrovFenchelStronglyIsomorphic`
(`ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`, `KahnSaks.lean`), and so from
`AlexandrovFenchelTwoBodies` (`ksLogConcave_of_alexandrovFenchel`). -/
def KSLogConcave : Prop :=
  ∀ (β : Type) [PartialOrder β] [Fintype β] (x y : β), Incomp x y → ∀ i : ℕ, 1 ≤ i →
    (prob fun L : LinExt β => (L.1 y : ℕ) = L.1 x + i) *
          (prob fun L : LinExt β => (L.1 y : ℕ) = L.1 x + (i + 2)) ≤
        (prob fun L : LinExt β => (L.1 y : ℕ) = L.1 x + (i + 1)) ^ 2 ∧
      (prob fun L : LinExt β => (L.1 x : ℕ) = L.1 y + i) *
          (prob fun L : LinExt β => (L.1 x : ℕ) = L.1 y + (i + 2)) ≤
        (prob fun L : LinExt β => (L.1 x : ℕ) = L.1 y + (i + 1)) ^ 2

/-- [BFT95, Theorem 4.2]: "If Case B holds, then `Prob(x < y) ≤ 2/3`", i.e.
`P[f(y) < f(x)] ≥ 1/3`. This is the Case B half of `BFTCasesAB`; Case A
([BFT95, Theorem 4.1]) is proved here (`bftCaseA`, `CaseA.lean`). It is proved here from
`KSLogConcave` (`bftCaseB_of_logConcave`, `CaseB.lean`). -/
def BFTCaseB : Prop :=
  ∀ (β : Type) [PartialOrder β] [Fintype β] (x y z : β), IsBFTTriple x y z →
    CaseB x y z → 1 / 3 ≤ prob fun L : LinExt β => L.Before y x

/-- [BFT95, Theorem 3.2], the case `i = j = 1` of the Cross Product Conjecture: "For any
finite poset `P`, `L(1,1) L(2,2) ≤ L(1,2) L(2,1)`, and therefore
`p(1,1) p(2,2) ≤ p(1,2) p(2,1)`", for distinct `x, y, z` and
`p(i, j) = P[f(y) - f(x) = i, f(z) - f(y) = j]` (`bftP`). [BFT95] derive (5.5),
`4a₁a₃ ≤ a₂²`, from it. It is proved here (`bftCrossProduct`, `CrossProduct.lean`). -/
def BFTCrossProduct : Prop :=
  ∀ (β : Type) [PartialOrder β] [Fintype β] (x y z : β), x ≠ y → x ≠ z → y ≠ z →
    bftP x y z 1 1 * bftP x y z 2 2 ≤ bftP x y z 1 2 * bftP x y z 2 1

/-! ### ACPP's own results -/

/-- ACPP v2, Corollary 2.2: "Suppose that `δ(P) < e⁻¹`. Then, for all distinct `x, y ∈ X`
satisfying `h(x) ≤ h(y)`, `δ(P; x, y) = P[f(y) < f(x)]`." -/
def ACPPCorollary22 : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α], balance α < Real.exp (-1) →
    ∀ x y : α, x ≠ y → height x ≤ height y →
      pairBalance x y = prob fun L : LinExt α => L.Before y x

/-- ACPP v2, Lemma 2.4 (Case D of BFT): "Let `(x, y, z)` be a BFT triple satisfying Case D.
Then (2.5) `max{δ(P; x, y), δ(P; y, z)} ≥ C_BFT + R/(5 + 3√5)`, where `R` is as defined in
(2.3). Moreover, (2.6) `R ≥ P[f(x) - f(y) ≥ 2] + P[f(y) - f(z) ≥ 2]`." -/
def ACPPLemma24 : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α] (x y z : α), IsBFTTriple x y z → CaseD x y z →
    c0 + bftR x y z / (5 + 3 * Real.sqrt 5) ≤ max (pairBalance x y) (pairBalance y z) ∧
      (prob fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ (L.1 x : ℕ)) +
          (prob fun L : LinExt α => (L.1 z : ℕ) + 2 ≤ (L.1 y : ℕ)) ≤ bftR x y z

/-- ACPP v2, Lemma 3.1 (with "`D ≥ 2` throughout this section"): "Let `P` be a finite poset
satisfying `π(P) ≤ D`, and let `S ⊆ X`. Let `E` be an `S`-dependent event with `P[E] > 0`.
Then `P[E] ≥ q_m`, where `m := |S|`." -/
def ACPPLemma31 : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∀ (α : Type) [PartialOrder α] [Fintype α], IsThin α D →
    ∀ (S : Finset α) (E : LinExt α → Prop), SDependent S E → 0 < prob E → qm D S.card ≤ prob E

/-- ACPP v2, Lemma 3.2 (Structure of BFT triples): "Let `P` be a finite poset satisfying
`π(P) ≤ D` and `δ(P) ≤ C_BFT + η_D`, and let `(x, y, z)` be a BFT triple. Then
(i) the triple `(x, y, z)` is in Case D; (ii) `z` covers `x`; (iii) `y` is incomparable only
with `x` and `z`; (iv) the edges `xy` and `yz` are bridges of `G(P)`; (v) writing
`L := {w : w ≺ y}`, `U := {w : y ≺ w}`, we have the partition (3.5) `X = L ⊔ {x, y, z} ⊔ U`
and (3.6) `L ∪ {x} ≺ U ∪ {z}`." The parts `L`, `{x, y, z}`, `U` of (3.5) are disjoint
whatever the triple, since `x ∥ y` and `y ∥ z` in Case D, so (3.5) is stated as a cover. -/
def ACPPLemma32 : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∀ (α : Type) [PartialOrder α] [Fintype α], IsThin α D →
    balance α ≤ c0 + etaD D → ∀ x y z : α, IsBFTTriple x y z →
      CaseD x y z ∧ x ⋖ z ∧ (∀ w, Incomp y w → w = x ∨ w = z) ∧
        ((incompGraph α).Adj x y ∧ (incompGraph α).IsBridge s(x, y)) ∧
        ((incompGraph α).Adj y z ∧ (incompGraph α).IsBridge s(y, z)) ∧
        (∀ w, w < y ∨ w = x ∨ w = y ∨ w = z ∨ y < w) ∧
        (∀ w w', (w < y ∨ w = x) → (y < w' ∨ w' = z) → w < w')

/-- ACPP v2, Lemma 4.1 (Choosing a BFT triple): "Suppose that `G(P)` is connected and
`n ≥ 3`. Then there exists `k ∈ [n - 2]` such that `(v_k, v_{k+1}, v_{k+2})` is a BFT triple
and `max{|d_k|, |d_{k+2}|} = M`", for elements listed as `v₁, …, vₙ` in nondecreasing order
of height, ties broken arbitrarily. Here `k` is numbered from `0`. -/
def ACPPLemma41 : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α], (incompGraph α).Connected →
    3 ≤ Fintype.card α → ∀ v : Fin (Fintype.card α) ≃ α, Monotone (fun i => height (v i)) →
      ∃ (k : ℕ) (hk : k + 2 < Fintype.card α),
        IsBFTTriple (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩) (v ⟨k + 2, hk⟩) ∧
          max |disp v ⟨k, by omega⟩| |disp v ⟨k + 2, hk⟩| = maxDisp v

/-- ACPP v2, Lemma 4.2: "Let `P` be a finite poset satisfying `π(P) ≤ D` and
`δ(P) ≤ C_BFT + η_D`, and let `(x, y, z)` be a BFT triple chosen as in Lemma 4.1. Then
(4.1) `max{δ(P; x, y), δ(P; y, z)} ≥ C_BFT + M/6`." "Chosen as in Lemma 4.1" means
`(x, y, z) = (v_k, v_{k+1}, v_{k+2})` with `max{|d_k|, |d_{k+2}|} = M`. -/
def ACPPLemma42 : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∀ (α : Type) [PartialOrder α] [Fintype α], IsThin α D →
    balance α ≤ c0 + etaD D → ∀ v : Fin (Fintype.card α) ≃ α,
      Monotone (fun i => height (v i)) → ∀ (k : ℕ) (hk : k + 2 < Fintype.card α),
        IsBFTTriple (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩) (v ⟨k + 2, hk⟩) →
        max |disp v ⟨k, by omega⟩| |disp v ⟨k + 2, hk⟩| = maxDisp v →
        c0 + maxDisp v / 6 ≤
          max (pairBalance (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩))
            (pairBalance (v ⟨k + 1, by omega⟩) (v ⟨k + 2, hk⟩))

/-- ACPP v2, Theorem 1.3 (The case of small range): "For an integer `D ≥ 2`, let `P` be a
finite poset that is not a chain, such that `π(P) ≤ D`. Then `δ(P) > (5 - √5)/10 + η_D`." -/
def ACPPTheorem13 : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∀ (α : Type) [PartialOrder α] [Fintype α],
    (∃ x y : α, Incomp x y) → IsThin α D → c0 + etaD D < balance α

/-- `ACPPParametric` (`Statement.lean`) for posets whose incomparability graph is connected.
ACPP v2, §4: "We may assume without loss of generality that the incomparability graph `G(P)`
is connected." `acppParametric_of_connected` (`Component.lean`) proves that this suffices. -/
def ACPPParametricConnected : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∀ q m η : ℝ,
    (∀ (β : Type) [PartialOrder β] [Fintype β], IsThin β D → ∀ a b c : β,
        (∃ L : LinExt β, L.Before a b ∧ L.Before b c) →
        q ≤ prob fun L : LinExt β => L.Before a b ∧ L.Before b c) →
    (∀ (β : Type) [PartialOrder β] [Fintype β], IsThin β D → ∀ v : β,
        (∀ w : β, expBefore v ≤ expBefore w) → (∃ u : β, Incomp v u) → m ≤ expBefore v) →
    0 < η → c0 + η < 67 / 242 → (5 + 3 * Real.sqrt 5) * η < q → η < m / 6 →
    ∀ (α : Type) [PartialOrder α] [Fintype α], (incompGraph α).Connected →
      (∃ x y : α, Incomp x y) → IsThin α D → c0 + η < balance α

end PosetSharedMiddle
