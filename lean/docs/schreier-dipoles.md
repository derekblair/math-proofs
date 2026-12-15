# Schreier dipoles

[Paper](../../preprints/schreier-dipoles/paper.pdf) · [Source](../../preprints/schreier-dipoles/paper.tex) · [Lean modules](../MathProofs/SchreierDipole/) · [Verification](../../VERIFY-155.md) · [Research statement](../../research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/THEOREM-METABELIAN-SCHREIER.md)

Import `MathProofs.SchreierDipole.Main`. The names below are in `SchreierDipole`. The [umbrella](../Mathproofs.lean) imports this entry point.

## Statement and status

**Proved.** `Headline` quantifies over groups $G=\langle x,y\rangle$ whose derived subgroup $A$ is abelian, with any subgroup $H$ of finite index. Each edge from the left coset vertex $Hg$ goes to the right copy of $Hg$, $Hgx$ or $Hgy$. `Proper` requires three distinct neighbors at every left vertex. The conclusion is `Dyadic (Edge H x y)`.

[Grid](../MathProofs/SchreierDipole/Grid.lean) defines `Walk` by recording the source of each step. `Simple E n` asks for a closed walk with a duplicate-free list of length $n$. `Dyadic` requires $n=2^k$ for $k\ge2$. [Cosets](../MathProofs/SchreierDipole/Cosets.lean) uses the right coset equivalence $Ha=Hb$ iff $ba^{-1}\in H$. The ambient group may be infinite, and the stabilizer need not be normal.

[Main](../MathProofs/SchreierDipole/Main.lean) proves **`headline : Headline`**. For an application use `dyadic_of_metabelian H x y gen proper`. The Lean proposition and the named proof have different capitalization.

The intermediate theorem `headline_iff : Headline ↔ Residual` reduces the problem to three strips and seven small markings of finite groups with odd derived group, nontrivial derived action and no smaller arm contraction. The theorem `residual` proves the original restricted assertion directly. Its proof covers all ten cases without using the exclusion of contractions. The unconditional proof takes the reverse implication of the equivalence.

## Markings

A period $(i,j)$ means $\bar y^j\bar x^i=1$ in $G/(HG')$. The long model $(k,d,w)$ has $(-k,d)$ as a period and excludes $(0,j)$ for $0<j<d$ and $(i,j)$ for $1\le i\le w$, $0\le j<d$. A small marking $(a,b,d)$ means that the coset of $(i,j)$ in the period lattice quotient is specified exactly by $((i-b\lfloor j/d\rfloor)\bmod a,j\bmod d)$. Cases can overlap under changes of labels.

| Model or marking | Where the case closes |
| --- | --- |
| Long $(0,3,4)$ and $(3,1,9)$ | `Strip.three_rows` and `Strip.slope_three` via the ribbon bound |
| Long $(0,1,2)$ | `Affine.Line` at three levels |
| Long $(2,1,7)$ and small $(5,1,1)$ | `Affine.Rise` at five levels per shore, changing the identity matching for order five |
| Long $(0,2,3)$ and small $(2,0,3)$ | `Affine.Band` at six sites, exchanging the two marks for order six |
| $(1,0,1)$ | `One.one_site` with `One.Data.solved` |
| $(2,0,2)$ and $(2,1,2)$ | `Rail.klein` and `Rail.cyclic` with `Rail.n0` |
| $(7,2,1)$ | `Double.seven` |
| $(1,0,2)$ | `Slit.order_two` with `Slit.solved` |

## Proof map

| Step | Results and modules |
| --- | --- |
| Local coordinates | [Cosets](../MathProofs/SchreierDipole/Cosets.lean) constructs `grid` on the actual cosets with fiber $A/(H\cap A)$ and representative $y^jx^i$. The vertical increment can vary with the site. |
| Checking a word | [Balance](../MathProofs/SchreierDipole/Balance.lean) and [Tape](../MathProofs/SchreierDipole/Tape.lean) turn permutations of signed lists into identities for abelian-group sums. `Tape.sound` verifies the endpoint and all pairs of emitted vertices. |
| Local bound | [Catalogue](../MathProofs/SchreierDipole/Catalogue.lean) checks thirteen concrete words by kernel computation. [Forcing](../MathProofs/SchreierDipole/Forcing.lean) rules out simultaneous failure of all their translates. [Wide](../MathProofs/SchreierDipole/Wide.lean) gives `clear_short` and `unwrapped`. Excluding radius at most three plus $(3,1),(2,2)$ up to sign suffices for a simple 16- or 32-cycle, even at infinite index. Excluding all nonzero periods of $\ell^1$ norm at most six implies this hypothesis. There is no specified-root assertion. |
| Abelian action | [Flat](../MathProofs/SchreierDipole/Flat.lean) and [Abelian](../MathProofs/SchreierDipole/Abelian.lean) prove `Flat.bound`. The shortest period gives a checked word on shell two or three. If both shells are clear then a contour gives a simple 16-cycle. |
| Transfer | [Transfer](../MathProofs/SchreierDipole/Transfer/) adapts the dossier's group and lap arguments to the repository pin. Central orbits and affine averaging give a point with power-of-two period. [Readout](../MathProofs/SchreierDipole/Transfer/Readout.lean) joins this to `Edge` and `Simple`. `lift_normal_two` also covers coincident projected labels by a two-step walk. [Two](../MathProofs/SchreierDipole/Two.lean) gives `two_by_abelian` and `derived_two` for proper finite-index actions. The former assumes $G'\le HN$ with $N$ a normal 2-subgroup. |
| Quotients | [Projection](../MathProofs/SchreierDipole/Projection.lean) transports cycles through a surjection whose kernel is in the stabilizer. [Odd](../MathProofs/SchreierDipole/Odd.lean) removes the 2-primary part of $A$. [Main](../MathProofs/SchreierDipole/Main.lean) takes the finite permutation image and inducts on the number of cosets. |
| Expansion | [Subdivision](../MathProofs/SchreierDipole/Subdivision.lean), [Arms](../MathProofs/SchreierDipole/Arms.lean) and [Theta](../MathProofs/SchreierDipole/Theta.lean) prove `compress`. A parallel pair gives a cycle directly. In a proper contracted graph every edge of a simple dyadic cycle can be replaced by its path. |
| Finding a contraction | [Projected](../MathProofs/SchreierDipole/Projected.lean) and [Lifting](../MathProofs/SchreierDipole/Lifting.lean) prove `Projected.paths_contract` for a projection $H\le B$. [Patterns](../MathProofs/SchreierDipole/Patterns.lean) and [Roster](../MathProofs/SchreierDipole/Roster.lean) give `Projected.roster_contracts` with $G'\le B$ and a coset equality test in one of 27 explicit markings. |
| Removing radius four | [Radius](../MathProofs/SchreierDipole/Radius.lean) proves `Radius.dichotomy`. Changing the identity matching gives a second local test. If both fail and radius three is clear, the lattice has basis $(6,0),(2,2)$ and one of the 27 contractions applies. |
| Changing labels | [Palette](../MathProofs/SchreierDipole/Palette.lean) proves `Palette.reduce`. The six choices of matching labels preserve the group and the graph up to isomorphism. They reduce the 18 short directions up to sign to the five strip directions. |
| First returns and small quotients | [Strip](../MathProofs/SchreierDipole/Strip.lean) proves `Strip.split`. [Markings](../MathProofs/SchreierDipole/Markings.lean) checks all 36 first-return parameters, using the first eight entries of the roster. [Cases](../MathProofs/SchreierDipole/Cases.lean) proves `Strip.classify` on the marked action. This avoids assuming the correctness of the larger census in the dossier. |
| Fourteen exclusions | [Ribbon](../MathProofs/SchreierDipole/Ribbon.lean) proves a contradiction from seven face values. [Three](../MathProofs/SchreierDipole/Three.lean) checks the three horizontal words and nine further words with $|i|, |i+j| \le 3$ and $|j| \le 2$. [Band](../MathProofs/SchreierDipole/Band.lean) gives the stronger local bound `Strip.fourteen` and its two consequences `Strip.three_rows` and `Strip.slope_three` for arbitrary stabilizers, including at infinite index. |

## Certificate proofs

[Digits](../MathProofs/SchreierDipole/Digits.lean) checks equality of signed lists using base $2^{20}$ and a proved no-carry bound. [Polynomials](../MathProofs/SchreierDipole/Polynomials.lean) checks integer combinations of translates and their images modulo $(T-I)F$. [Window](../MathProofs/SchreierDipole/Window.lean) and [Collision](../MathProofs/SchreierDipole/Collision.lean) verify graph edges, returns, length and all candidate coincidences. Negative exponents are cleared by a common shift. The finite computations use kernel reduction.

* [StripRoots](../MathProofs/SchreierDipole/StripRoots.lean) collects the three univariate certificates. [Fixed](../MathProofs/SchreierDipole/Fixed.lean) supplies the square and octagon tests. [Widths](../MathProofs/SchreierDipole/Widths.lean) embeds each window and handles the label changes.
* [OneSite](../MathProofs/SchreierDipole/OneSite.lean) and [Spectrum](../MathProofs/SchreierDipole/Spectrum.lean) give the simultaneous coordinates in [Axes](../MathProofs/SchreierDipole/Axes.lean). [Orbit](../MathProofs/SchreierDipole/Orbit.lean) proves the full return for two words. [Trials](../MathProofs/SchreierDipole/Trials.lean), [Selection](../MathProofs/SchreierDipole/Selection.lean) and [OneRoot](../MathProofs/SchreierDipole/OneRoot.lean) exclude simultaneous collisions at 14 starts.
* [Corners](../MathProofs/SchreierDipole/Corners.lean) and [FaceSpan](../MathProofs/SchreierDipole/FaceSpan.lean) express the normal generation of the derived group in fiber coordinates. [RailRoot](../MathProofs/SchreierDipole/RailRoot.lean) forces opposite face values to agree. [Klein](../MathProofs/SchreierDipole/Klein.lean) swaps the marks and [Cyclic](../MathProofs/SchreierDipole/Cyclic.lean) uses the return from the second row.
* [DoubleChart](../MathProofs/SchreierDipole/DoubleChart.lean) uses two commuting automorphisms. [Hexagons](../MathProofs/SchreierDipole/Hexagons.lean) and [Flags](../MathProofs/SchreierDipole/Flags.lean) identify the support on the actual cosets and prove the rotation rule. [Supports](../MathProofs/SchreierDipole/Supports.lean) eliminates all 19 nonempty cases for [Seven](../MathProofs/SchreierDipole/Seven.lean).
* [SlitRoot](../MathProofs/SchreierDipole/SlitRoot.lean) proves $(T-I)(b-a)=0$ from 31 walks using one retained bridge. [SlitEffect](../MathProofs/SchreierDipole/SlitEffect.lean) gives the four forbidden classes. [TwoRows](../MathProofs/SchreierDipole/TwoRows.lean) applies the calculation at every base to obtain $T=I$. [Translations](../MathProofs/SchreierDipole/Translations.lean), [Generated](../MathProofs/SchreierDipole/Generated.lean) and [OrderTwo](../MathProofs/SchreierDipole/OrderTwo.lean) show the offsets generate a cyclic fiber and finish using the other bridge.

## Checking

With the pinned dependencies available, run `lake build MathProofs.SchreierDipole.Main` from `lean/`. The [verification record](../../VERIFY-155.md) describes the fresh warning-as-error build, replay and independent mathematical checks. None of the dossier's auxiliary programs is a build input.
