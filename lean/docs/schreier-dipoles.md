# Schreier dipoles

[Paper](../../preprints/schreier-dipoles/paper.pdf) · [Source](../../preprints/schreier-dipoles/paper.tex) · [Lean modules](../MathProofs/SchreierDipole/) · [Verification](../../VERIFY-155.md) · [Research statement](../../research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/THEOREM-METABELIAN-SCHREIER.md)

Import `MathProofs.SchreierDipole.Main`. The names below are in `SchreierDipole`. The [umbrella](../Mathproofs.lean) imports this entry point.

## Statement and status

**Partial.** `Headline` quantifies over groups $G=\langle x,y\rangle$ whose derived subgroup $A$ is abelian, with any subgroup $H$ of finite index. Each edge from the left coset vertex $Hg$ goes to the right copy of $Hg$, $Hgx$ or $Hgy$. `Proper` requires three distinct neighbors at every left vertex. The result sought is `Dyadic (Edge H x y)`.

[Grid](../MathProofs/SchreierDipole/Grid.lean) defines `Walk` by recording the source of each step. `Simple E n` asks for a closed walk with a duplicate-free list of length $n$. `Dyadic` requires $n=2^k$ for $k\ge2$. [Cosets](../MathProofs/SchreierDipole/Cosets.lean) uses the right coset equivalence $Ha=Hb$ iff $ba^{-1}\in H$. The ambient group may be infinite, and the stabilizer need not be normal.

[Main](../MathProofs/SchreierDipole/Main.lean) proves **`headline_iff : Headline ↔ Residual`**. The missing proposition `Residual` retains the same graph, generating pair and properness requirement, and imposes all the following conditions.

* $G$ is finite, $|A|$ is odd and $A$ is not contained in $H$.
* The period lattice $L$ of the marking satisfies `Strip.Remaining` or `Strip.Small`, described below. A period $(i,j)$ means $\bar y^j\bar x^i=1$ in $G/(HA)$.
* There is no `Contractible` witness. A witness embeds a subdivision of a smaller marked subgroup action with three paths of the same positive power-of-two length at every source, as in Section 6 of the paper. Its input consists of paths and disjointness facts.

Neither side of the equivalence has an unconditional proof here.

## Remaining implications

For a **long model** $(k,d,w)$, the lattice contains $(-k,d)$, contains no $(0,j)$ for $0<j<d$, and contains no $(i,j)$ for $1\le i\le w$ and $0\le j<d$. The three models still required are $(0,1,2)$, $(2,1,7)$ and $(0,2,3)$. These are the cyclic strips of slopes zero and two and the band with two rows. The three-row and slope-three models are proved. [Separate certificates](../../preprints/schreier-dipoles/strips.md) settle the other three long models outside Lean.

A **small marking** $(a,b,d)$ requires that two sites represent the same point modulo $L$ exactly when their codes agree. The code of $(i,j)$ is $((i-b\lfloor j/d\rfloor)\bmod a,j\bmod d)$. The seven possibilities are $(1,0,1)$, $(1,0,2)$, $(2,0,2)$, $(2,1,2)$, $(5,1,1)$, $(2,0,3)$ and $(7,2,1)$. They have orders 1, 2, 4, 4, 5, 6 and 7.

These conditions can overlap after relabelling. The split proves coverage. No least counterexample can lie outside these families in every labelling. The existence of a cycle within each family still requires proof.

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

## Checking

With the pinned dependencies available, run `lake build MathProofs.SchreierDipole.Main` from `lean/`. The [verification record](../../VERIFY-155.md) describes the fresh warning-as-error build, replay and independent mathematical checks. None of the dossier's auxiliary programs is a build input.
