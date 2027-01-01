# Exact linear-extension counting is FPT by Hasse vertex-cover number

[Paper](../../../preprints/hasse-vertex-cover-fpt/paper.pdf) · [Proof map](../../../lean/docs/hasse-vertex-cover-fpt.md) · [Verification and remaining obligations](../../../VERIFY-187.md)

**Verified in Lean.** Two deterministic binary-stack machines count
the linear extensions of an $n$-element poset within $C(k)(L+1)^4$
transitions. Here $L=n^2+n+1$ is the input length, $C$ is primitive
recursive and $k$ bounds the minimum number of vertices meeting all
**cover relations**. The machine reads the comparison matrix with a
unary header. It receives neither a cover nor $k$. A vertex cover of
the comparability graph also covers the Hasse graph.

[Eiben, Ganian, Kangas and Ordyniak, ESA 2016 §5](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2016.39)
explicitly asked about both parameters. Their negative result for the
treewidth of the Hasse graph is consistent with this stronger promise.
The proof below uses exact coefficient recurrences from
[Casale's Class-Oriented Method of Moments](https://www.doc.ic.ac.uk/~gcasale/content/comom-WM-CS-2008-04.pdf)
and establishes the generic nonsingularity needed to turn them into
an unconditional algorithm by interpolation. A second proof uses
hypergeometric contiguity. The [machine proof](#formalization-status)
uses the coefficient recurrence. We make no priority claim.

## 1. Fix a Hasse vertex cover and its order

Let H be a vertex cover of size h≤2k, found by taking endpoints of a
maximal matching of the Hasse graph. Constructing the transitive
reduction/matching takes polynomial time. Enumerate each linear
extension of the induced order on H (at most h!). Fix one of these
orders. There are M=h+1 gaps in and around the core sequence; for
each outside label v the possible gaps form the interval after its
last H predecessor and before its first H successor, with natural
endpoint conventions.

The outside labels need not form an antichain in the full poset.
If a<b are both outside H, the first covering step on a saturated
chain from a to b goes to some c∈H, and c<b since b is outside.
Hence every allowed gap for a is strictly earlier than every allowed
gap for b. Thus the individually allowed intervals already enforce
all outside-to-outside comparisons. In particular any order of
labels within each assigned gap is valid.

Group labels with the same allowed interval into R≤M(M+1)/2 types,
with counts N_r and total N≤n. Let D_{ir} be the 0/1 indicator of
whether gap i accepts type r. The generating function for ordered
words of types in all M gaps is

    F_D(z) = ∏_{i=1}^M (1−Σ_r D_{ir} z_r)^(-1).

The extensions with the fixed core order are [z^N] F_D(z) multiplied
by ∏_r N_r!: the coefficient counts type words, and then each type
occurrence receives a bijection from the distinct labels of that
type. Summing over core orders counts every extension once.

## 2. Exact coefficient recurrence

More generally set

    G(m,N) = [z^N] ∏_i (1−D_i·z)^(-m_i)

for positive integer multiplicities m_i. Coefficients with a negative
population coordinate are zero. Multiplying one replicated factor by
(1−D_i·z), and differentiating the original product, respectively give

    G(m+e_i,N) = G(m,N)+Σ_r D_ir G(m+e_i,N−e_r),          (CE)
    N_r G(m,N) = Σ_i m_i D_ir G(m+e_i,N−e_r).            (PC)

These identities also hold under the zero convention on negative
populations. Work with the last class R active. Hold the first R−1
populations fixed at their target values. At each active value v,
retain unreplicated and singly replicated coefficients at offsets
a∈N^{R−1}, |a|≤M, in the inactive populations. When v>0, PC for R
computes every unreplicated coefficient from the previous active
level by division by v. The remaining unknowns g_{i,a} at this
level are solved by CE for all i and |a|≤M−1 and PC for all inactive
classes and |a|≤M−1, placing every known coefficient on the right.
Their counts agree:

    M·binom(M+R−1,R−1) = (M+R−1)·binom(M+R−2,R−1).

To initialize at v=0, evaluate the finitely many offset coefficients
recursively using R−1 classes, for multiplicities m and m+e_i as
needed. Multiplicities increase by at most R over the recursion;
they do not introduce any duplicate rows or increase the number
of station classes. Negative offsets are simply zero. With no
classes the coefficient is 1. The only issue is to establish
invertibility for a parameter-controlled family of matrices.

## 3. Generic nonsingularity via projective star configurations

Say that D is generic if (i) every square submatrix on a set T
of j columns and j rows is nonsingular, and (ii) every (j+1)×(j+1)
submatrix on j such columns, another column of ones, and j+1 rows
is nonsingular. Only feasible minors are required.

Work in the homogeneous kernel of the CE/PC system after all
unreplicated moments and previous active levels are set to zero.
Write a in inactive coordinates. CE implies that every g_{i,a}
is a linear combination of coefficients at offsets of total size
M, obtained by iterating

    g_{i,a} = Σ_r D_ir g_{i,a+e_r}.

It suffices to show that all terminal coefficients (|a|=M) vanish.
Induct downward on the support T of such a terminal offset, with
j=|T| and p=M−j. Assume terminal coefficients of any larger
support already vanish. For any gamma with support T and total
M−q, and r∈T, take PC at a=gamma−e_r. The resulting homogeneous
equation involves g_{i,gamma}; CE expands it into terminal offsets
gamma+beta with |beta|=q. All these contain T, and terms with
larger support vanish by induction.

Using factorial-normalized monomial coefficients after subtracting
one from each coordinate of T, define the degree-p homogeneous
forms H_i in j variables by the terminal coefficients on T,
absorbing the nonzero factor m_i. As gamma and q vary, the last
equations are exactly all coefficients of the j polynomial identities

    Σ_i D_ir H_i(X+tD_i) = 0,  r∈T.

Here D_i is restricted to T. To see the matching, the coefficient of
t^q X^(gamma−1_T), multiplied by the appropriate factorials,
is the sum of the CE multinomial contractions with |beta|=q.
This linear map is square, because
M binom(M−1,j−1)=j binom(M,j).

Use the dual map in factorial-normalized monomial pairings. Its
kernel consists of j homogeneous degree-p forms F_r(Z,tau)
with

    D_i·F(Z, D_i·Z) = 0  for all i.

Indeed substitution X+tD_i is dual to restricting (Z,tau) to
tau=D_i·Z, which follows by expanding a monomial. Equivalently,
D_i·F vanishes on each hyperplane L_i=tau−D_i·Z=0. For any
j-subset I of the rows, their L_i meet in one projective point v_I,
because their rows D_i are independent. The equations imply F(v_I)=0
by that same independence. The degree-p forms
B_I=∏_{i not in I} L_i give a diagonal evaluation matrix at the
points v_J: B_I(v_J)=0 for J≠I, and B_I(v_I)≠0 by augmented
genericity. There are binom(M,j) such forms, exactly the dimension
of all degree-p homogeneous forms in j+1 variables. Thus these
evaluations are unisolvent, and every F_r is zero. The dual map and
the original square map are invertible. All terminal coefficients
on T therefore vanish. This proves generic invertibility, including
when some of the coefficient offsets happen to represent zero
populations. The case R=1 has no inactive support and CE directly
determines the replicated moments.

## 4. Deterministic interpolation and bit complexity

Let B_ir=i^r, using positive distinct integer row indices and
positive column exponents. Every required minor of B is nonzero:
a nontrivial linear combination of j positive monomials has at
most j−1 positive roots by Descartes' rule of signs; add exponent
zero for augmented minors. For a possibly degenerate 0/1 matrix D,
put D(t)=D+tB. Each required minor is a nonzero polynomial of
degree bounded in h (its highest-degree coefficient is the
corresponding nonzero minor of B). Thus at most f(h) positive
integers are bad altogether. Check the minors and use N+1 good
positive integer evaluations t≤N+1+f(h). G(1,N) is a polynomial in
t of degree at most N, directly from its defining coefficient
extraction. Exact interpolation at t=0 recovers the desired count.

Each recurrence evaluation uses a number of rational operations
bounded by f(h)n^O(1). There are O(n) active levels per recursive
call; initialization has bounded branching in h, and recursion
depth at most R, also bounded in h. The matrix orders are bounded
in h and their entries have f(h)polylog(n) bits at the sample points.
All true coefficient values have bit length bounded by
f(h)·poly(n): expand the positive integer factors, or count weighted
words from a fixed parameter-dependent number of factors with at
most n occurrences and entries at most f(h)poly(n).
Linear-system solves can use exact Gaussian elimination; their
determinants have parameter-bounded size times input bit length.
The interpolation products and sums also have parameter-bounded
polynomial bit length. Enumerating at most h! core orders preserves
the same f(k)n^O(1) form because h≤2k. This is an FPT bound, not an
XP bound with a parameter in the exponent of n.

Lexicographic ranking, unranking and exact uniform sampling can
invoke the same counter on polynomially many suffixes obtained by
deleting minimal labels. This suffices because such deletions do
not create new Hasse edges among remaining vertices, so the
restricted cover is valid. The counter alone does not imply anything about the unrestricted
worst-case exponential bound. The separate [jump-profile reduction](JUMP-PROFILE.md)
derives exact jump distributions and rank/sampling, signed optimal-score
counting, and a hardness barrier for exact arbitrary binary scores.

## Verification and limits

The exact Python replay includes independently computed coefficients
via direct truncated formal multiplication and independently
computed linear-extension counts via subset DP. It tests genuinely
degenerate matrices, multiplicities, zero and negative population
offsets, and Hasse-only covers with comparable outside vertices.
Lean connects the original comparison matrix to the full interpolated count.
The stage and integer bounds below describe its algebraic evaluation.
The independent analytic proof/replay is included as a cross-check,
not a dependency of this elementary recurrence proof.

The [adaptive machine](HasseCoreDispatch.lean) and its
[transition bound](HasseDispatchTime.lean) answer the parameterized
counting question. The result assumes a bound on the Hasse vertex-cover
number. It leaves bounded Hasse treewidth alone untreated.

## Formalization status

**Machine theorem VERIFIED. Physical replay PARTIAL.** The
[tranche 96 checks](../../../VERIFY-187.md#all-input-machine-checks)
cover three overlapping sets of imports.

| Scope | What Lean checks |
| --- | --- |
| 265 modules, 12 target types | [The common bound](HasseCommonTime.lean) and the original and finite-alphabet counting statements for binary stacks. |
| 322 modules, 742 named proofs | [The paired trace](HasseDispatchPaired.lean) with its actual imports, including the all-input solver, the two controllers and the exact empty-input execution. |
| 283 modules, 685 named proofs | [The difference in halt times](HasseProperClock.lean) and [sharpness of degree four](HasseMachineDegree.lean) for each fixed machine. |

The [empty-input proof](#the-empty-input-from-header-to-halt) joins
the header, all 49 sample calls, reconstruction and readout. The paired
program returns one after exactly 54,806,021,878,359,603,266,699,481,585,837,885
steps. The [probe check](../../../VERIFY-187.md#scoped-lean-checks)
also verifies the trace with arbitrary unused branch code.

Native checks cover **233,710,875,891,522,653** distinct positions on empty input.
The **72,870** [remaining gaps](#individual-coverage-in-tranche-115)
include 39 later sample interiors, 9,896 product interiors and 17 gaps
in the final division.
The [joint audit](../../../VERIFY-187.md#auditing-all-824-modules-before-the-batch-checks)
covers 825 modules and 4,577 named reports. It combines 337 fresh
builds and 488 matched dependencies.
These include the [degree-six subtotal](#the-degree-six-job-in-batch-252),
[initial zero words](#the-first-gap-outside-division) and the
[three-label budget](#literal-replay-budgets).

For one edge on three through six labels, Lean verifies the
[doubling thresholds](HasseEdgeReplay.lean) and
[both full grid calculations](../../../VERIFY-187.md#both-grids-and-a-46-bit-test).
The actual halt times have exactly the predicted differences.
Matching the [low 46 bits](../../../VERIFY-187.md#both-grids-and-a-46-bit-test)
of any one clock is equivalent to all eight predictions. The match
remains open.

[Group 15](../../../VERIFY-187.md#certificate-group-15) adds
237,597,514,929 positive set bits across batches 60 to 63.
Together with the [previous seven groups](../../../VERIFY-187.md#seven-groups-and-the-remaining-clock-tests)
this accounts for **578,533,053,370** positive set bits. Lean
[checks both tables](HasseEdgeSparseRows.lean) on the 32 batches.
The [inspection calculation](../../../VERIFY-187.md#eight-groups-and-the-four-grids)
gives **1,381,072,007,314** signed inspections at 321 bits and
the corresponding contributions to the full-width grids. The combined
calculation uses seven previously verified spans as hypotheses.
Separately, [group 30](../../../VERIFY-187.md#certificate-group-30)
adds 245,546,362,834 positive set bits. The nine groups cover
**824,079,416,204** positive set bits.
The [paper](../../../preprints/hasse-vertex-cover-fpt/paper.pdf)
was rebuilt on bakkie.

The [audit plan](check_clock_lean.py) has 4,650 named requests in
the first 836 modules and 4,723 across all 902. These include every
public proof identified by the source scan. The [declaration check](check-machine.py)
also identifies 8,948 named declarations, including 1,142 private
proofs. It compares the module, theorem status and axiom dependencies
of each against the compiled audit log when available. Each smaller
driver now uses the public proof count of its actual imports.
With `--milestones` the
[serial queue](check_clock_queue.py) also checks typed group totals
and the joined positive sum before the final clock module.
The [complete drivers](../../../VERIFY-187.md#matching-source-declarations-to-modules)
remain **UNVERIFIED** in Lean. The queue passed restart tests with
synthetic objects and logs.

The [source comparison](../../../VERIFY-187.md#matching-the-earlier-audit-to-current-sources)
reproduced the three fingerprints of the 488-module audit and matched
all 259 local axiom requests to their source declarations. The default order
accepts earlier audits with `--prefix 265 --prefix 621 --prefix 724`.
Module 621 finishes the shortest build prefix that includes the
previous 488 modules. It adds 133 modules and 392 public proofs outside
that set. The 12 GiB limit on nibbles prevented a fresh Lean build at `-M24576`.
On bakkie the [scoped builds](../../../VERIFY-187.md#tranche-113-on-bakkie)
used `-M49152` in a 48 GiB user scope. The [tranche 114 audit](../../../VERIFY-187.md#seven-groups-and-the-remaining-clock-tests)
covers 510 modules under the same limit. The two scopes together
cover 520 distinct modules. The [joint audit](../../../VERIFY-187.md#auditing-all-824-modules-before-the-batch-checks)
includes all 824 modules of the first deferred stage and group 15.
With the seven earlier groups, group 30 and the [visit and tail audits](../../../VERIFY-187.md#all-256-visit-batches)
the total is **844 distinct modules**.

To [check the bit total earlier](../../../VERIFY-187.md#separating-the-positive-sum-from-the-grid-checks),
start a new serial queue with `--counts-first --milestones`. The
prerequisites end at module 363. Optional prefixes must end earlier.
The [first three drivers](../../../VERIFY-187.md#batches-248-through-255)
passed at 363, 364 and 365 modules in tranche 113.
The positive sum comes at 428 and the exact clocks at 497. The final
driver retains all 902 modules and all 4,723 named requests. The
ordering and restart tests passed with simulated compiler output.

To check [selected groups](../../../VERIFY-187.md#from-positive-bits-to-signed-inspections),
use `check_clock_lean.py --sparse 15 31 47 55 59 61 62 63 --order`, then use `--driver` and
`--check LOG` with the same selection. The accepted group numbers are
15, 31, 47, 55, 59, 61, 62 and 63. The driver checks a decomposition of
the full positive sum into the selected groups and the exact remaining
intervals. It also checks the [actual contribution](HasseEdgeGridShares.lean)
to each full-width grid and translates the four tests of
`GridResidues` to the unselected sums. A smaller selection works
with the same options.

To [audit before each batch reduction](../../../VERIFY-187.md#audits-before-visits-and-before-tails),
use `--defer-batches --prefix 265 --prefix 594 --milestones`. This
keeps the first 594 files in default order and schedules 824 modules
before the visit check. The visit branch adds seven modules and
allows 29 typed examples before the tail check. Five more modules
restore the 836-module scope. The final 66 include all 64 certificate groups, the
positive sum and the exact clocks. Each order needs its own directory.

To [check the largest scope before each grid reduction](../../../VERIFY-187.md#running-both-grid-reductions-last),
use `--grid-last --prefix 265 --prefix 594 --milestones`. The first
824 modules are the same as in the deferred order. The next 65
provide the positive sum, giving 889 modules before the visit check
and 896 before the tail check. The 889-module driver checks eight
prerequisite examples, all 64 group statements and the joint sum.
The [ownership check](../../../VERIFY-187.md#checking-the-recursive-exclusions)
also requires both names of each recursive exclusion to occur as
non-theorems in the same module of the log. See the [updated driver
hashes](../../../VERIFY-187.md#tranche-114-static-checks) for the
residue tests before either batch calculation and after each one.

The [exact one-edge clocks](HasseEdgeExact.lean) still require large
kernel reductions for the [positive bit sum](#positive-bit-counts).
The [slice check](check_edge_low256.py) compared each of the 16 counts
per job for [degrees two and six](../../../VERIFY-187.md#counting-at-individual-slice-boundaries)
and [degrees three through five](../../../VERIFY-187.md#backward-counts-for-the-middle-degrees).
Across all 159,520 distinct slices the [backward scan](check_edge_low256.c)
matched both the proposed counts and an independent sum of the polynomial
values. With repetitions this gives 37,278,589,560,845 set bits.
The [packed initializer check](check_edge_packed.py) compared ordinary
and alternating sums on the same slices. It checked the short initial
block, all starting values of the difference table and the sum across
whole blocks [modulo both radix neighbors](../../../VERIFY-187.md#two-projections-of-every-packed-slice).
These sums test field placement independently of the bit counts.
The [terminal slice](../../../VERIFY-187.md#exact-packing-in-the-last-slice-of-every-job)
of each job was also recomputed at its exact field width. Its
9,917 short blocks and 2,302,925 whole blocks account for
2,427,272,906,691 of the set bits with repetitions. A [continuous
difference table](check_edge_sweep.py) across the first fifteen slices
of each job gave 34,851,316,654,154 more bits. The [GMP loop](check_edge_sweep.c)
passes each addition's carry to the next tile and checks the complete
final row against a fresh initialization. The [two runs together](../../../VERIFY-187.md#exact-packing-across-all-slices)
match every proposed slice count at the exact field widths. The
[signed comparison](check_edge_join.py) matched all 26,025 ordered
minors by expanding along the last column and decoding a first-row
expansion. Using the submitted amounts in all five degrees reproduced
the [eight one-edge predictions](../../../VERIFY-187.md#signed-batches-and-the-one-edge-predictions).
The [cancellation proof](HasseEdgeCancellation.lean) searches
only for a nonpositive code's opposite. The [ordered comparison](../../../VERIFY-187.md#signed-representatives-in-mask-order)
checked the two lists in every batch and matched the clipped
valuation sum on all 7,776 negative representatives. The
[combined audit](../../../VERIFY-187.md#certificate-group-63) verifies the
cancellation rule. The full batch totals still need Lean checks. The one-edge lower bound used for
sharpness avoids those reductions.
Historical tranche notes describe verification at the time of each run.

- `HasseGapReconstruction.lean` proves that assembled allowed gap lists are
  full linear extensions, the block recovery and prefix-slot reconstruction
  identities, and the product of factorials for the independent label orders.
- `VertexCoverMoments.lean` proves the CE and PC coefficient recurrences for
  multivariate formal power series, including multiplicities, zero
  initialization and negative-population conventions.
- `LeonStarUnisolvence.lean` verifies the diagonal basis and evaluation
  injection, invertible layer equations, and dual-surjectivity step under
  the stated finite-dimensional geometric hypotheses.
- `VertexCoverFPTTarget.lean` pins an explicit machine-level FPT proposition
  for Boolean input relations and exact binary output. It **defines, but
  does not prove**, that proposition.

All audited Lean statements above passed with only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`. This earlier audit covers
the target definition. The [machine proof](HassePairedEntry.lean) came later.

The next verification bundle additionally covers the converse gap extraction,
the actual fixed-type-word fiber labeling equivalence, concrete homogeneous
polynomial dimension and the star evaluation points constructed from the
generic minors, positive generalized Vandermonde nonvanishing, factorial
dual matrix identities, conditional support descent, the exact rational
adjugate iteration, and the deterministic interpolation/sample count.
The later bundles below establish the support-layer link. Run the historical report checks as
`bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh`
from the repository root. The report checks are separate from the default
Lean package CI. The full machine check requires `check.sh --full NEW_DIR`
on a build host. See the [standalone verification instructions](../../../VERIFY-187.md#tranche-40-search-cutoffs-and-literal-clocks).

The latest verification bundle checks the actual polynomial restriction
coefficients and concrete station dual kernel, multinomial CE contraction,
support filtering and reindexing into every valid shift-matrix row, finite
sector dimension and index reindexing, single-gap word coefficients,
and preservation of a cover under suffix restriction. The subsequent bundle below connects the full-index and local matrices.

In addition, `CoMoMLocalSupport.lean` connects each ambient shift row to
its genuine local coordinates by extension by zero. The concrete dual
coefficient matrix is injective and the primal matrix is bijective under
the stated nonzero-minor and positive-size hypotheses, as proved in
`CoMoMDualMatrixKernel.lean`. `GapTupleCoefficients.lean` proves that
the full product coefficient counts ordered tuples of allowed gap words.
The next checked chain proves the full homogeneous truncated CE/PC
kernel is zero under the stated local minors and nonzero station
weights (`CoMoMGlobalKernel`, `CoMoMIndexAdapter`); the actual square
coefficient matrix is nonsingular and its rational inverse solves any
right-hand side (`CoMoMSquareSystem`). `CoMoMGenericMinors` supplies a
concrete integer matrix with all required minors and proves that bad
perturbations are exactly the roots of one nonzero rational polynomial.
The complete machine and its end-to-end bound are outside this bundle.
No research priority is asserted.

Run the separate jump and exact-reward replays with
`bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check-jump.sh`.
The standard report check also kernel-checks the jump moment identity,
cover-slot bound and digit arithmetic used by the hardness proof.

The required minor-product degree is bounded solely by the dimensions;
`CoMoMParameterDegree` verifies at least N+1 good samples on an explicit
positive grid and exact interpolation. `HasseFixedCoreCount` checks the
actual labelled fixed-core/gap equivalence. The companion
[modular-width report](MODULAR-WIDTH.md) uses two extremal markers per
core type to extend the same algorithm to weighted prime quotients,
with supporting Lean and a separate exact replay.

`CoMoMCoefficientGrowth` checks the actual degree bound of the perturbed
formal coefficient and recovery at the certified sample points.
`CoMoMActualStep` connects the actual signed CE/PC coefficients to the
rational square solve at a positive successor, including signed overshoots
and the non-division convention at zero. The separate `CoMoMActualLoop` checks the complete one-coordinate loop
and its zero-active base as the true coefficient on the smaller alphabet.
`CoMoMRecursiveEvaluator` replaces that smaller coefficient by a genuine
recursive call on a shrinking alphabet and proves the exact value across
all its recursive initializations under the stated minor hypotheses. Its
formal evaluator uses noncomputable finite algebra operations. The
executing machine and its bit-time theorem remain outside this check.

`CoMoMRecursiveGeneric` certifies one nonzero minor-product polynomial
for every restricted alphabet in the recursion. It proves that exact
interpolation of the **actual recursive evaluator** on certified positive
integer points returns the unperturbed coefficient, without assuming
the input matrix has generic minors. This is correctness of the algebraic
evaluator, not its executable time complexity or the entire poset algorithm.

## From the input to the count

[HasseCount](HasseCount.lean) proves `answer_exact` for the original
`Input`. [HasseGreedy](HasseGreedy.lean) computes a Hasse cover from
the matrix and bounds its size by twice that of any witness.
[HasseOrders](HasseOrders.lean) partitions the extensions by their
core order. The implementation of the coefficient formula uses
`2h+2` slots, including an empty slot and fixed core labels. It uses
`h+(h+1)^2` types including unused endpoint pairs. This padded version
of §1 gives each label a unique slot in the reconstructed lists and
keeps both dimensions bounded in terms of the parameter.

[HasseCost](HasseCost.lean) proves `counting_stages` for the same
count. [HasseStored](HasseStored.lean) bounds normalized coefficients
through recursive calls and array updates. [HasseCramer](HasseCramer.lean)
identifies each update with the quotient of two size-bounded determinants.
[HasseReconstructionSize](HasseReconstructionSize.lean)
bounds unreduced fractions through interpolation, labeling and summation.
[HasseRecovery](HasseRecovery.lean) proves exact integer division and
the output length bound in addition to the count and stage bound.

## Executable evaluation and transition counts

[HasseDecode](HasseDecode.lean) proves `Exec.countBits_exact` on every
valid encoded input. [HasseEnumeration](HasseEnumeration.lean) filters
core permutations and degree-bounded offsets. [HasseNumbering](HasseNumbering.lean)
indexes the type alphabet. [HasseExecutableLoop](HasseExecutableLoop.lean)
materializes tables and computes the next array by Cramer's rule.
[HasseExecutableGrid](HasseExecutableGrid.lean) tests minors on the grid
and interpolates at zero. [HasseExecutableCount](HasseExecutableCount.lean)
computes the census and factorials and sums over core orders.

[HasseStackCode](HasseStackCode.lean) compiles finite Boolean stack
programs to TM2. There are timed routines for [addition](HasseAddTrace.lean),
[multiplication](HasseTimesTrace.lean), [division](HasseDivideTrace.lean)
and [matrix access](HasseMatrixAccess.lean). [HasseReadoutTrace](HasseReadoutTrace.lean)
divides the magnitudes of a prepared integral fraction with a
[uniform bound](HasseReadoutTime.lean) for this phase.
[HasseMount](HasseMount.lean) lets one controller run routines with
their own labels, exits and stacks under injective renaming, with the
same transition counts. On top of [word routines](HasseWordRoutines.lean)
it provides [two's complement words](HasseTwos.lean), a
[register file](HasseALU.lean) for addition, subtraction, negation,
sign tests and multiplication, [exact signed division](HasseSignedDivide.lean),
a [table of fixed-width records](HasseRecords.lean) read and overwritten
by unary index and [counted loops](HasseLoops.lean) that charge index
generation. Every trace is exact and leaves its scratch stacks empty.
[HasseFlow](HasseFlow.lean) composes such code into structured flows
with a frame rule. Flows enumerate the core orders and offset vectors,
take the [census of types](HasseCensusFlow.lean), run the
[greedy cover](HasseCoverFlow.lean) and the [order stage](HasseOrderLoop.lean),
and call the arithmetic unit and the record table
([HasseWordFlow](HasseWordFlow.lean), [HasseTableFlow](HasseTableFlow.lean)).
They evaluate [determinants](HasseDeterminant.lean), run every
[minor test](HasseMinorSweep.lean) of an integer table and the
[grid filter](HasseGridFilter.lean). [HasseMinorRounds](HasseMinorRounds.lean)
proves that, under a named width bound, the sweep decides the executable
minor test on every restricted alphabet. [HasseGridTables](HasseGridTables.lean)
gives the zero-one and power tables of a core order explicitly and proves that,
at a sufficient word width, the filter's bits on them are the grid of that
order's term. [HasseGridLayout](HasseGridLayout.lean) lays both tables down on
stacks from the core length and runs the filter on them.
[HasseGridSize](HasseGridSize.lean) lays down the number of grid points and a
width that it proves sufficient, from the core length and the number of labels.
From those two numbers the grid stage leaves the grid of each core order's term
on a stack. [HasseOrderLoop](HasseOrderLoop.lean) runs the order stage from the
encoded input and folds a consumer over the core orders.
[HasseController](HasseController.lean) runs the order stage and the big-endian
readout for any consumer with a proved uniform bound. [HasseStage](HasseStage.lean)
and [HasseConsumer](HasseConsumer.lean) construct the consumer from a stage that
computes each core order's term on stacks, itself the interpolation value times
the factorial factor of the census. [HassePoints](HassePoints.lean) runs the grid stage
inside the store of a round from the order stage's own stacks, bounds it by a
primitive-recursive factor times the cube of the input length, and reduces the
interpolation stage to a points stage, the flow from the grid store to the word of
the interpolation value, which gives the headline. [HassePairs](HassePairs.lean)
computes with unreduced pairs of words over the register file, with exact costs.
[HasseLagrange](HasseLagrange.lean) runs the Lagrange stage on stacks: from the
point values as integer pairs over a common denominator to the word of the
interpolation value, by one exact division, within its cost, which
[HasseLagrangeTime](HasseLagrangeTime.lean) bounds by `2^12 (k+1)^3 (Wp+1)^2`.
[HasseEvaluation](HasseEvaluation.lean) reduces the points stage to an
evaluation stage, the flow from the grid store to those pairs, and a bounded
evaluation stage gives the headline. Its count, pair width and cost are bounded by
a primitive-recursive factor of the cover bound times a power of the input length
and one; a bound by the cover bound alone is impossible, because the pair width
grows with the number of labels (`pwidth_unbounded`). [HassePointReader](HassePointReader.lean)
reads the grid's membership bits in a round and leaves the retained grid points and
their number on stacks; they are distinct, positive and enumerate the evaluator's
grid, and their number and the reader's cost are bounded. The
point evaluation includes the [recursive solver](HasseLocalLevels.lean)
and [array solves](HasseOperandPlan.lean).
[HasseUniform](HasseUniform.lean)
supplies input and output handling. [HasseBitAddress](HasseBitAddress.lean)
states the body specification `Stack.Computes` and proves it suffices
for the original machine theorem with a primitive-recursive multiplier.
The stack implementation and its transition bound passed the
[headline checks](../../../VERIFY-187.md#all-input-machine-checks).

### Positive frames in the stack implementation

The [paired traversal](HasseRecordBuild.lean)
counts the system order and visits each entry. The two Cramer tables
share the same [column order](HasseColumnIndex.lean) and [row order](HasseRowIndex.lean).
The [index readers](HasseReadIndices.lean) recover offsets, slots and row
tags from the two unary counters. The [column test](HasseMarkColumn.lean)
selects the requested cell. The [record writer](HasseEmitPair.lean) copies
the ordinary entry to both tables except in that column, where it uses
the scaled right side for the second table. The [determinant passes](HasseSystemOperands.lean)
supply the operands for exact division.

[HassePairedEntry](HassePairedEntry.lean) supplies the two flows requested
by [IndexedPrograms](HasseIndexedSolver.lean). [ordinaryWord](HasseOrdinaryRow.lean)
tests the slot, compares copied digit lists and checks single-coordinate
increments. [scaledWord](HasseScaledRow.lean) starts with the [population
sum](HasseRowDot.lean) over the previous level. A convolution row adds
the level-scaled contribution of one [old cell](HasseCellOperand.lean).
A population row multiplies by the [signed target difference](HassePopulationWord.lean).
The [traces](HasseIndexedCell.lean) return one word and restore
the parked frame. Both [ordinary](HasseOrdinaryTime.lean) and
[right-side](HasseScaledTime.lean) budgets are quadratic in word width
with a parameter-dependent factor.

[HassePairedRun](HassePairedRun.lean) gives the following bounds for
$n$ labels. Each row allows its own primitive-recursive factor in the cover
bound $k$.

| Declaration | Starting state and result | Power of $n+1$ |
| --- | --- | ---: |
| `pairedFlow_runs` | A reachable frame supplies both integer columns. Write both entries and preserve the partial tables. | 6 |
| `pairedFinish_runs` | From a filled level-zero bank, return the final quotient and restore the caller's banks. | 7 |
| `pairedSample_runs` | Compute one retained numerator, including recursive calls and empty-core dispatch. | 7 |
| `pairedSweep_runs` | Read the mask and return the ordered records and denominator for interpolation. | 8 |
| `pairedInterpolation_runs` | Start with the census and output width. Build the grid and pair width, evaluate the samples and leave the interpolated word on the output stack. | 8 |

The [two-slot recurrence](HasseEmptyTime.lean) takes $n$ steps on words
of width $W\le C(k)(n+1)^3$. Charging $4096W^2(n+1)$ covers this branch
at the same degree as the recursive one. There are at most $C(k)(n+1)$
retained records. With $a$ records, one inner pass of [interpolation](HasseLagrangeTime.lean)
scans $O(aW)$ bits and does $O(W^2)$ arithmetic work. The total
is at most $2^{12}(a+1)^2(W+1)(W+a+1)$.

[HasseSweepStage](HasseSweepStage.lean) adds the sweep and interpolation
costs in label count. The proof `countingTime_four` converts
this sum to input length before passing it to a generic controller.

### From the header to halt

In `HasseCounting.Stack.SampleSweep`,
[pairedMachine](HassePairedController.lean) fixes the controller, grid
builder, paired solver and interpolation. The program takes only the
encoded comparison matrix with its header. It weights each surviving
core order by the census factorials, sums the contributions, clears the
work stacks and returns the binary count.

[pairedTrace_bounds](HassePairedTime.lean) gives a direct proof
in label count for the full run. The cover scan and factorials each cost
at most $C(k)(n+1)^5$. The number of order trials is at most $(2k)^{2k}$
with $0^0=1$. The budget outside the order loop, including [header,
readout and halt](HasseFramedTime.lean), is $9n^2+9n+27$.
Thus the full budget fits $C(k)(n+1)^8$ after increasing the factor.

At $L=n^2+n+1$ input bits, $(n+1)^8\le 4L^4$ gives `pairedMachine_raw`.
Using $(n+1)^8\le 2(L+1)^4$ instead gives `pairedCountingTime : BooleanTime 4`
for the same machine. The [verification record](../../../VERIFY-187.md#all-input-machine-checks)
lists the three build scopes and the checks used for each.

### When the core determines the coefficient

The original grid controller
allocates $8\cdot 66283^3$ unary width cells even for the one-bit
input encoding the empty poset. The [adaptiveMachine](HasseCoreDispatch.lean)
uses the core length $h$ from the greedy scan and the label count $n$
from the input header. Neither a cover nor its size is supplied.

* If $h=0$, every permutation is an extension. A strict comparison
  would start a saturated chain with a Hasse edge missed by the
  [empty cover](HasseEmptyOrder.lean). The sole word has coefficient
  one and the census $[n]$ contributes $n!$. This test runs first,
  including at $n=0$.
* If $h=n>0$, restricting an extension to the core keeps the whole
  list. Each [valid order](HasseFullOrder.lean) therefore has exactly
  one extension. Its coefficient and the product of its census
  factorials are natural numbers with product one, so both equal one.
* If $0<h<n$, the program runs the original paired interpolation.
  The [comparison](HasseCoreProbe.lean) restores both unary counters
  and consumes its flag. The two tests together cost $3h+5$ transitions.

Both shortcuts write one at width $n^2+2$. All three paths share the
factorials, addition, cleanup and binary output. Put $L=n^2+n+1$.
The budgets through halt are $285(n+1)L^2$ for an empty core
and [$(51+238(2k)^{2k})L^3$ for a full core](HasseFullTime.lean).
In the second estimate $n=h\le 2k$ pays for all $n^n$ trials, including
those rejected by the order filter. The [uniform estimate](HasseDispatchTime.lean)
still allows $11(n+1)^2$ extra transitions per round. It gives
`adaptiveCountingTime` at exponent four and `adaptiveCountingFPT` for the
original target.

### Checking the interpolation path

For a fixed order, the [convolution evaluator](HasseConvolutionReplay.lean)
either ends the current slot or places one letter and decrements its
population. It needs no division by a determinant. This makes it possible
to evaluate even the points that the recursive solver must skip. The
proofs compare both evaluators on every retained point and
recover the same constant term from any $n+1$ of those points. The
[stack comparison](HasseInterpolationReplay.lean) covers the sample
numerators, their order on the record stack and the interpolation word.
The FPT time bound applies to the production code.

The [Python interpreter](check_flow.py) checks all 243 labelled posets
through four labels with the [record tests](check-system-records.py).
It reaches halt on 5 empty cores and 102 nonempty full cores. On the
other 136 inputs the [algebraic model](check_interpolation.py) summarizes
the interpolation call using the actual grid size, mask and coefficient
polynomial. Both controllers then run through the factorials, addition,
cleanup and halt. The answers match independent subset counts. There is
no measured transition count for the summarized call.

The [clock audit](HasseInputClock.lean) distinguishes $n$ from the header
and $L$ from the whole word. It uses $4L-3(n+1)^2=(n-1)^2$ and
$8(L+1)-7(n+1)^2=(n-3)^2$. The [replay cutoff](HasseReplayCutoff.lean)
proposes a single halt time for each program on each encoded input,
independent of the cover bound and the fuel used to observe it.

### What the controller checks establish

A [compiled location](HasseFlowSite.lean) supplies a label reader and
the continuation for an embedded flow. In both [production programs](HasseInterpolationSite.lean)
it identifies the first test of the grid builder. The [segment checker](HasseSegmentReplay.lean)
runs the ordinary code from the encoded input. For each proposed call
it checks the entry label, tuple validity and every stack, including
the census and the current accumulator. A [natural-number recurrence](HasseSparseReplay.lean)
skips forbidden slot letters and computes the constant coefficient.
The checker changes only the output stack and resumes at the compiled
continuation. The final segment must halt on its last transition with
every other stack empty.

The [segment comparison](HasseSegmentClock.lean) assumes two successful
checks. It infers the difference in the two first accepting budgets from
the number of cuts. The checker never measures a skipped duration.

### Comparing the full runs without a schedule

For $0<h<n$, the [comparison](HasseProperClock.lean) starts from
the input alone. Let $q$ be the number of compatible permutations of the
greedy core. For every word $y$ and fuel supply $b$, the original machine
accepts exactly when $y$ is the binary count and $b\ge t$. The adaptive
machine accepts exactly when $y$ is the same count and $b\ge t+q(3h+5)$.
Both times include all original interpolation calls and the halt.

1. [Count the visits](HasseOrderVisits.lean) by ranking the $h^h$ index
   tuples in sweep order. The valid ones biject with compatible core
   orders. Inserting each label before its first strict successor gives
   at least one order, also for the empty core.
2. [Compare the two flows](HasseFlowComparison.lean) between common stores.
   A fresh exit label followed by halt makes the final store unique.
   This lets both runs reuse the same suffix once two calls have agreed
   on every stack. The loop adds the actual durations pass by pass.
3. The [order sweep](HasseOrderComparison.lean) adds no difference on a
   rejection. On success the [controller](HasseControllerComparison.lean)
   takes the empty test, compares two counters and consumes the flag.
   With $h<n$ these operations take $1+(3h+3)+1$ steps. The same
   interpolation, factorials and addition then run on the same stores.
4. [Reflection of compiled steps](HasseMachineCutoff.lean) excludes earlier
   TM2 outputs. Since $3h+5$ is positive, any successful pair of segment
   checks must therefore contain exactly $q$ cuts. The [uncut runs](HasseLiveReplay.lean)
   are still live after spending the entire ordinary budget, including
   cleanup. This conclusion uses neither a guessed solver duration nor a
   shortened grid.

For $a$ retained nodes, the [exact reconstruction clock](HasseLagrange.lean)
counts the record reads at their actual indices, the diagonal drops,
the sign passes in the division and the cleanup. There are $a(a-1)$
weight multiplications and $a$ more pair multiplications for the terms.
At width $W=8(\mathrm{scale}(h)(n+1))^3$ each takes at least $4W^2$
transitions. Since $a\ge n+1$ and $L\le(n+1)^2$, the
[lower bound](HasseInputClock.lean) for each full call is
$256\,\mathrm{scale}(h)^6 L^4$. It applies to this implementation.
The [cost audit](check-time-bounds.py) follows the seven local factors
to the controller before converting label count to input bits.

Thus $t>q\cdot256\,\mathrm{scale}(h)^6 L^4\ge(L+1)^4$. Consider one
edge and $m+1$ isolated labels. The minimum cover has size one, and the
greedy cover is nonempty with at most two labels out of $m+3$. For any
proposed factor $f$, take $m=f(1)$. Then $f(1)\le L+1$, so all natural
exponents $d\le3$ give $f(1)(L+1)^d\le(L+1)^4$. The [proofs](HasseMachineDegree.lean)
give a sufficient and necessary condition $d\ge4$ separately for each
named machine, with the input and output maps of the original target.
A faster algorithm for the counting problem remains possible.

### Reconstructing a replay schedule

The [proposed existence proof](HasseSegmentComplete.lean) gives a
single schedule for both controllers on every input with $0<h<n$.
It lists each valid tuple index $j$ in sweep order. At that index the
accumulator is the sum of the full contributions of valid trials
strictly before $j$. A cut also records the ordinary transitions from
the start or previous return, excluding the adaptive test. One final
distance runs from the last return through halt.

The proof works backwards from the empty list of remaining cuts.
[Ordinary steps](HasseSegmentHistory.lean) lengthen the next segment.
At a [successful trial](HasseOrderHistory.lean), the proof matches the
whole store with the one expected by the checker. The adaptive machine
takes $3h+5$ steps to reach the same call. The argument then prepends
a cut with ordinary distance zero. The [flow rules](HasseFlowHistory.lean)
propagate the resulting history through the tests and loops in both
programs, including all rejected trials.

The [canonical checker](HasseSegmentUnique.lean) independently computes
the subtotals by multiplying each sparse coefficient by its census
factorials. The exact natural values matter. Adding any positive
multiple of $2^{n^2+2}$ gives the same [stack word](HasseSegmentValues.lean)
and passes the earlier pair of checks. Once the indices and subtotals
are fixed, the entry stores agree. Two different times to the same
entry would give two different halt times after appending the same
terminating suffix. This gives uniqueness of the entire record.

### Finding the schedule without a clock

The [search](HasseSegmentSearch.lean) computes the next tuple's
expected subtotal once, then looks for both the entry label and its
complete store. It records the actual distance and reads back the
accumulator. Even with no fuel left, it tests the current configuration
before taking a step. An earlier match would revisit exactly the same
configuration on a terminating run. Appending the same suffix to both
visits would give two different halt times. This is the main step in
the [proof for one cut](HasseSegmentSeek.lean).

Let $s$ be the sum of the recorded distances and the last segment
through halt. The [proposed proof for the entire search](HasseSearchCutoff.lean)
gives the same unique schedule at every budget of at least $s$ for the
original controller or $s+q(3h+5)$ for the adaptive one. Smaller
budgets give a timeout. The first search checks its result in both
programs. The fuel counts ordinary transitions in the indicated program.
It excludes validation, retries and the convolution replacing each call.

The [automatic observer](HasseAutomaticReplay.lean) tries powers of
two from one. For a proper nonempty core it uses the original search.
Otherwise it runs the adaptive program without cuts. The proposed
`automatic_spec` identifies its output on every input with the binary
count and gives the least successful exponent. For example, one edge
and an isolated label take 4,810 ordinary steps in the original
controller and 4,821 in the adaptive one. The first successful power
of two is 8,192. These are [Python predictions](check_segments.py).

### Cost of literal replay

The [width factor](HasseFrameWidth.lean) includes
$2^{16(2h+1)^2}$. The greedy cover always adds two fresh endpoints.
Thus $0<h<n$ implies $h\ge2$, $n\ge3$ and $L\ge13$. The proposed
[per-call floor](HasseReplayBarrier.lean) is at least
$2^{2408}L^4\ge2^{2422}$. Even without a proper core the original
program always interpolates and remains live at $2^{104}$ steps.
The cuts avoid measuring these durations.

The [literal observers](HasseReplayTimes.lean) use the same doubling
procedure on unmodified code. The [flow clock](HasseFlowReplay.lean)
gives the original interpolation a fresh halt label and discounts
exactly that step. The [call observer](HasseCallClock.lean) constructs
the nine entry stacks from the input, tuple and accumulator. It gets the
return store from the flow. If $c_i$ is its duration on cut $i$, the
proposed literal clocks are $s+\sum_i c_i$ and $s+\sum_i c_i+q(3h+5)$.
Neither the search nor the Python checks computed the $c_i$.

### Resuming interpolation

The proposed [checkpoint observer](HasseCallCheckpoint.lean) takes a
controller site, an input, a zero-based visit index, a local elapsed time
and a continuation budget. It uses the automatic schedule to recover
the tuple and the **incoming** subtotal, even for a later call. It runs
the original interpolation locally up to the chosen time. The
[relocation proof](HasseFlowCheckpoint.lean) maps each live local label
to its address in the controller and the standalone exit to the caller's
next instruction. The private halt invalidates the checkpoint. At any
time through $2^{2422}$ the proposed observer succeeds precisely on a
proper nonempty core and an index below the number of compatible orders.

For the timing formula, number the calls from **one** through $q$.
Write $d_i$ for the ordinary distance to call $i$ from the start or
the preceding return, $c_i$ for its literal duration and $b$ for the
final distance through halt. At elapsed time $0\le u\le c_i$ the
original controller has

$$
(c_i-u)+\sum_{j>i}(d_j+c_j)+b
$$

steps left. The adaptive controller adds $(q-i)(3h+5)$. The current
test is already paid. The proposed [halt theorem](HasseResumeHalt.lean)
also fixes the unused fuel and the entire final store. At the last
return the two thresholds are both $b$. For one edge and an isolated
label, the Python model gives $b=2656$.

The [Python model](check_segments.py) checked 19 visits in seven
examples. It resumed each call at step 255, ran 769 more steps and
compared the control label and every stack with standalone replay.
It then reconstructed each return **separately** by convolution.
Twelve returns led to another entry and seven to halt. These checks
leave the intervening interpolation unobserved.

### Reconstruction time after the last sample

The proposed [record clock](HasseRecordClock.lean) splits each call
at the first instruction of Lagrange reconstruction. Let $p_i$ be the
time spent building the grid, preparing the width and running the
original recursive solver through the last sample of call $i$.
Write $J$ for the rest of that call. The proposed identity
$c_i=p_i+J$ uses the **same** $J$ for every compatible order.

* [Insert each missing label](HasseOrderVisits.lean) before its first
  strict successor, or at the end if there is none. This preserves the
  original subsequence. Each compatible order therefore has an extension.
  Its [contribution and coefficient](HasseOrderPositive.lean) are both
  positive, and $q$ is at most the number of full extensions.
* The samples have denominator one. In the product of the unreduced
  weight denominators, nodes $t_i,t_j$ contribute
  $(t_i-t_j)(t_j-t_i)=-(t_i-t_j)^2$. With $a$ distinct nodes,
  [both division operands](HasseLagrangeSigns.lean) are negative
  exactly when $a(a-1)/2$ is odd. This argument allows signed samples
  and arbitrary node order.
* [Summing the loops](HasseLagrangeFormula.lean) now needs only $a$,
  the pair width $W$ and the output width $w=n^2+2$. All three are
  [functions of $h,n$](HasseReconstructionTime.lean). The formula takes
  a fixed number of integer operations once those dimensions are known.
  Computing $a$ by the original grid tests can still be very expensive.

With $s$ ordinary steps through halt, the proposed paired time is
$s+\sum_i p_i+qJ$. The adaptive controller adds $q(3h+5)$.
[At the last call's reconstruction entry](HasseRecordResume.lean)
both need exactly $J+b$ more steps. For one edge and one isolated
label, the [Python calculation](check_lagrange.py) gives $a=60\,555\,267$
and a 745-digit $J$. Here $b=2656$. The time $p_1$ remains unmeasured.

### Record production before reconstruction

For a grid of size $G$, let $S$ be the sum of the $a$ retained
points. The [reader](HassePointReader.lean) visits $G$ bits, copies
the current unary point on each success and deposits one count cell.
It takes $3G+1+2S+4a$ transitions. The [complete sweep](HasseSweepTime.lean)
also reverses the list, converts each point, writes two words per
record and writes the common denominator. Outside the point calls
the proposed exact charge is

$$
B=(9W+16)S+(11W+23)a+3G+3W+7.
$$

The [point observer](HassePointClock.lean) takes retained points in
decreasing order. It passes the remaining list and the words already
emitted to each invocation. Each returned numerator becomes part of
the next input. The [width clock](HasseScale.lean) sums the powers
actually present on successive passes. Let $D$ be layout cleanup
plus width construction plus $B$. The proposed [time for the records](HasseProductionTime.lean)
is $p_i=g_i+D+\sum_t m_{it}$, where $g_i$ measures the original grid
and $m_{it}$ measures the whole point call.

When $h>0$, [starting with the packed target](HasseRootClock.lean)
isolates the recursive computation, including the routing of the
active coordinate. Let its time be $r_{it}$ and put $R=h+(h+1)^2$.
In each point call the setup includes a fresh scan of $n$ unary cells
and $R$ separators. Release drains that point's $t$ cells. Thus

$$
F=(9n+10R)W+20n+27R+20h+36,\qquad m_{it}=r_{it}+F+t.
$$

For $0<h<n$, put $x=n+1$ and $W=8(d_hx)^3$. The grid has size
$x+O_k(1)$ and retains at least $x$ points. The bounds
$a(a+1)\le2S\le G(G+1)$ give $2S=x^2+O_k(x)$.
The [proposed growth estimates](HasseProductionGrowth.lean) are

* $p_i-\sum_t m_{it}=36d_h^3x^5+O_k(x^4)$ from point conversion,
* $p_i-\sum_t r_{it}=108d_h^3x^5+O_k(x^4)$ including census packing.

Both errors are nonnegative with primitive-recursive bounds in $k$.
The second difference exceeds $2^{1216}$ transitions. This is a
lower bound before reconstruction. It leaves the recursive time open.

For one edge and one isolated label the [Python calculation](check_production.py)
gives $S=1\,833\,470\,271\,553\,545$ and $F=137W+433$.
The grid budget has 44 digits. Adding anything from zero through
that budget to $D+aF+S$ leaves 336 common leading digits out of 381.
The [width](check_width.py), [sweep](check_production.py) and
[root](check_root.py) checks exercise the arithmetic on small stacks.
The latter two supply return words where a solve would run.

### Timing the grid once and grouping orders by census

The [stack check](HasseFlowSupport.lean) visits both branches of each
test, all three outcomes of each read and every routine entry and
continuation. For a register it excludes, the frame rule allows a
change of contents at no cost to the run. The proposed
[grid clock](HasseGridClock.lean) starts with just $h,n$ and restores
seven caller registers by this rule. Its time $g(h,n)$ is common to
all orders.

The [recursive clock](HasseIndependentRoots.lean) drops the remaining
nodes, completed records and sample count from the starting store.
It keeps the original word width, point and packed target. For fixed
$h,n$ let $r(c,t)$ denote its duration at census $c$ and retained
point $t$. The proposed equality includes the returned numerator,
so it also holds when the earlier records have different values.

Let $s$ count transitions outside interpolation, $q$ count compatible
orders and $u_c$ count those with census $c$. On $0<h<n$, the proposed
[original time](HasseCensusClock.lean) is

$$
s+q\bigl(g(h,n)+D+aF+S+J\bigr)+\sum_c u_c\sum_t r(c,t).
$$

The observer caches the inner sum. For two disjoint three-label
chains the two multiplicities are 2 and 4. Each of the six orders
still incurs the grid, setup, recursive and reconstruction costs.
The adaptive program adds $q(3h+5)$ transitions.

For one edge and one isolated label, the [grid model](check_grid.py)
counts 26,025 determinant visits per point. The cost of draining the
one bits of a signed result depends on the orientation of the minor.
For a nonzero magnitude $z$ and $b$-bit words, the two signs together
have $b+1-v_2(z)$ one bits. Pairing signs leaves only positive
unpaired values beyond a finite initial range. Bounding their one
bits gives 18 common leading digits of the 33-digit grid prediction,
and 366 of 381 digits in $D+aF+S+g(2,3)$. Tranche 48 below resolves the interval in the Python model.

### Adding a label and timing a census with no repetitions

The [size builders](HasseGridSize.lean) use $2R+5$ more transitions
when $n$ increases by one at fixed $h$. The [grid split](HasseGridVisits.lean)
separates the tables from [one sweep per point](HasseGridFilter.lean).
Each sweep starts with the two dimensions, width and point table.
It returns its time and the number of failures to drain. For an old
point, [widening](HasseGridDrains.lean) adds $R$ set bits per negative
visit and preserves every zero test. This identifies the change in
the part of the time that depends on the determinant values.

At $h=2$ the [Python calculation](check_grid_growth.py) finds exactly
$7926G+1075$ negative visits among all $G$ old points. Together with
the new endpoint and the change in the fixed costs, this predicts
$35\,182\,631\,851\,768\,785\,451\,964\,120$ extra grid steps from
$n=3$ to $4$. This increment by itself leaves an additive constant.

If every count is at most one, subtraction of an offset preserves
this upper bound. At each positive target, [the proposed finish](HasseUnitTargets.lean)
therefore needs $25W+28$ steps after the bank is filled, plus the
closing run. This includes the test that skips the successor loop.
The close still evaluates a dot product, divides and releases the bank.

For one edge with one isolated label, the [Python recurrence](check_unit_clock.py)
prices the entire recursive run at any retained point at

$$
m(W)=5688W^2+206049W+839536.
$$

A [stack interpreter](check_unit_replay.py) matched the predicted
18,182,296 steps at each of four points at $W=40$ and the expected
numerators and final stacks. It uses a formula for division by one.
At the original width the predicted paired time is
$4810+g(2,3)+D+aF+S+a\,m(W)+J$. The adaptive time adds 11.
The earlier grid interval fixed 730 of 745 leading digits of both predictions.

### Repeated targets and signed division

For active target $\ell+1$ there are $\ell$ successor levels. The proposed
[positive frame clock](HasseFinishClock.lean) starts with the scalar and the
initial bank already stored. It reconstructs each visit using the current
level, remaining counter, offset and slot. It originally timed the table
builder and determinant code at each cell and the final dot product
once. It computes the [sweep](HasseBankSweep.lean), [loop](HasseLevelLoop.lean),
division and [release](HasseCloseLevel.lean) costs from the lengths and signs.
The earlier bounds follow by majorizing each local duration.

For a fixed ordering, let $d$ denote the ordinary determinant. Each cell's
divisor is $(i+1)d$ at step $i$. The numerator equals that divisor times
the nonnegative new value. A negative $d$ therefore makes every divisor
negative, but only nonzero cells have negative numerators. Across $u$
cells, $s$ nonzero, the proposed [sign charge](HasseSampleDivide.lean)
above the all-nonnegative cost is $2(W+1)(u+s)$ when $d<0$, zero otherwise.

On one edge and $n-2$ isolated labels the only repeated target for $n>3$
requires $n-3$ successor levels of 168 cells each. The [Python model](check_successor_clock.py)
prices each table traversal and finds $s=24$. The ordinary determinant
is positive at retained points 2 and 4 and negative at every other retained
point. The model sums these two durations with their actual multiplicities.
For $n=4$ the earlier interval fixed 1,029 of 1,044 leading digits of each predicted halt
time, up from 290 with the earlier [bounds](check_bank_profile.py).
The uncertainty in that interval is common to $n=3,4,5,6$, so it cancels
from the predicted differences between consecutive sizes.

A [small stack interpreter](check_successor_replay.py) matched six positive
frame predictions, using separate formulas for determinant and division time.
The [Lean driver](../../../lean/HasseCoverChecks.lean) is set to compare
the three one-slot clocks with direct execution.

### Recursive timing through the root

Tranche 47 starts with a packed census, before the first descent.
The proposed [root theorem](HasseRootRecurrence.lean) gives the answer,
the restored stacks and the transition count for every retained point
of a valid nonempty order, with arbitrary pending points and old records.
The [recurrence](HasseRecursiveClock.lean) uses the number of remaining
types as its induction parameter. It distinguishes the search at the
root from a [suspended call](HasseDescentClock.lean) inside the return loop.
With word width $W=w+1$ the outer wrapper costs $16W+14$ steps. The
root itself pays one delimiter, its search and two exit tests.

A negative coordinate stops the descent. A zero coordinate continues
in the same loop. A positive coordinate first calls the scalar child.
It then [scans the offsets](HasseFillClock.lean), charging the test
and decrement even on rejection. For every accepted offset $a$ it
[visits all slots](HasseSlotClock.lean) in descending order. Slot $i$
calls the smaller problem with target $A-a$ and multiplicity $m+e_i$.
The child pays through deposit. The parent restores its multiplicities
and dispatches the next slot. This counts each call once, including
calls that immediately encounter a negative coordinate.

The clock obtains the stored values from the rational evaluator. In
tranche 47 its only local runs were the successor assembler including both determinants
and the final dot product of each positive frame. A [trial](HasseRecursiveTrial.lean)
uses the same limit $b$ for each of these runs. A timeout contributes
$b+1$. All charges are nonnegative, so the [cutoff proof](HasseClockCutoff.lean)
propagates agreement up to $b$ through the entire sum. The proposed
trial returns the duration exactly when it fits. Doubling from one
therefore gives an executable term for both proper-core halt formulas.
The extra attempts belong to the observer.

The [Python comparison](check_recursive_clock.py) matched eight calls
and three wrapped roots, including a negative determinant and nested
repeated targets. It uses formulas for determinant and division time.
The direct Lean comparisons at zero, one step short and the exact
duration await bakkie.

### Arithmetic grid and root clocks

**Tranche 48 is PARTIAL, UNVERIFIED.** The proposed
[grid formula](HasseGridFormula.lean) separates a fixed charge from
the word inspections. The fixed charge includes the [table writes](HasseGridLayout.lean)
and the cost of the [binary selection sweep](HasseMinorSweep.lean)
multiplied by the number of points. Each square selection pays for its
nonempty raw minor and for one augmentation per free row. The
[determinant](HasseDeterminant.lean) tests all tuples. Only a permutation
runs the product and the sign correction.

For each visited determinant $z$, add the number of set bits of its
encoded word and two steps if the word is zero. These account for
pushing the failure flag and draining it. Thus increasing $n$ by one
changes the time by the change of the fixed charge, $R$ times the
number of negative visits at the old points, and the inspections at
the new point. No grid flow needs to run to evaluate the formula.

The [closing dot product](HasseDotLoop.lean) now has a slot sum.
The tranche 48 clock observes only the producer of the two tables at a successor cell.
The [table clock](HasseTableClock.lean) recovers the operand signs from
the actual records. Re-encoding their unsigned readings preserves all
bits, even for a wrapped entry. The [unit census recurrence](HasseUnitClock.lean)
uses no point or store. For such an order the observer computes one
root time and multiplies it by the number of retained points.
`Segment.mixed_times` combines these choices in both halt formulas.

For $h=2,n=3$ the [packed sum](check_grid_absolute.py) completes
the earlier interval. The predicted grid time is **710,165,170,465,262,000,532,056,530,098,754** transitions.
The [decimal predictions](clock-predictions.json) give the grid and both
halt times for one edge with one through four isolated labels. The
adaptive controller adds 11 steps in each case. See the
[reproduction instructions](../../../VERIFY-187.md#tranche-48-arithmetic-grid-and-root-clocks).

### Arithmetic timing for repeated types

**Tranche 49 is PARTIAL, UNVERIFIED.** For a fixed core size, label
count, ordered census and retained point, [`Segment.arithmeticRoot`](HasseArithmeticClock.lean)
gives a proposed duration for the complete recursive call. It takes no
machine store, trial budget or solved coefficient. [`Segment.arithmetic_times`](HasseArithmeticClock.lean)
sums the calls and the shared charges on any nonempty proper core.
The [outer schedule](HasseAutomaticReplay.lean) still supplies the cuts
and the transitions between interpolation calls.

* [`SystemTables.writer_exact`](HasseWriterClock.lean) accounts for
  measuring the matrix order and traversing a square of records in
  descending column and row order. Each record writes an ordinary entry.
  The selected column also computes the scaled right side. Other columns
  copy their ordinary words. Earlier records remain on the stacks.
  The timing uses the indices, dimensions, width, level and multiplicities.
  Changing the sample or coefficient values leaves it unchanged.
* At a retained point every letter has positive weight at every slot.
  The [convolution proof](HasseCellSupport.lean) consumes one letter in
  a distinguished replica. Induction gives strict positivity whenever
  every inactive offset fits its target. An overshoot gives zero.
  This applies to shifted calls with negative targets as well.
* The [successor time](HasseArithmeticCell.lean) needs only the ordinary
  determinant sign. At word width $W$ a negative sign costs an extra
  $2(W+1)(u+s)$ transitions for $u$ cells of which $s$ are nonzero.
  [Forward differences](HasseSignClock.lean) give a finite sufficient
  condition for using one sign at every point from a threshold onward.
  The previous [unit census shortcut](HasseUnitClock.lean) and the
  general case now use the same [descent and return recurrence](HassePriceRecurrence.lean).
* For a grid word of width $b+1$ the [combined inspection](HasseGridPairs.lean)
  of $x$ and $-x$ costs $b+2-v_2(x)$ for $0<x\le 2^b$.
  [`Packing.inspections_eq`](HasseGridPacking.lean) counts the remaining
  positive copies by packing polynomial values in disjoint fields and
  advancing the packed integer by forward differences. Its assumptions
  include the sign and width bounds for every counted value.

The [verification record](../../../VERIFY-187.md#tranche-49-arithmetic-timing-for-repeated-types)
lists the Python comparisons, the remaining checks for the concrete
grid jobs and the bakkie procedure. A literal interpolation run through
halt remains open. At the start of tranche 50, the **VERIFIED PARTIAL**
receipt covered the default 40 modules at tranche 47. Checks of
tranches 48 and 49 were still queued.

### Time outside interpolation

**Tranche 50 is PARTIAL, UNVERIFIED.** Let $J$ be the indices of the
accepted tuples among the $h^h$ trials of the greedy core. The
[order clock](HasseOrderClock.lean) charges every trial for scanning its
digit pairs, draining the violations and decrementing the tuple. Even
rejected trials vary in cost with the table addresses, unary prefixes,
violation counts and number of borrows.

The [cover scan](HasseCoverFlow.lean) uses the counts before each
candidate edge. The [census](HasseCensusFlow.lean) uses the previous hit
in each pass and the partial tally before adding the next label. In
contrast, [weighting and addition](HasseWeightClock.lean) have the same
cost on every accepted tuple. With $w=n^2+2$, $R=h+(h+1)^2$ and $M(w)$
the time for one word multiplication, that cost is

$$
3(n+R)+8(w-1)+20+n(16w+20+M(w))+R(4w+8)+8w+8.
$$

Indeed the factorial loop cost is affine in each population, and the
$R$ populations sum to $n$. Add these costs and census cleanup at
each $j\in J$, the cover scan, order setup and cleanup, loop tests,
and $9n^2+9n+27$ transitions for the surrounding controller. Write
$O$ for the [resulting total](HasseOutsideClock.lean), including all
the trial costs above. No replay, fuel, subtotal or proposed cuts are
inputs to this calculation.

* The [paired clock](HasseHaltClock.lean) gives
  $O+\sum_{j\in J}P_j$ with the full interpolation time $P_j$.
  For $h=0$ the [two-slot kernel](HasseEmptyClock.lean) still assembles
  operands and divides at each retained point.
* The [adaptive clock](HasseAdaptiveClock.lean) adds $3h+5$ per call
  for $0<h<n$. For $h=0$ substitute $3(n^2+1)+8$ for each $P_j$.
  For $h=n>0$ substitute $3(n^2+1)+8+3n+4$. The empty test runs first.
* On [one comparison and any positive number of isolated labels](HasseEdgeClock.lean)
  the core is $[0,1]$ and only tuple index 1 passes. With one through
  four isolated labels the [Python calculation](check_outside_clock.py)
  gives $O=4810,9323,18074,34024$, respectively. The adaptive time adds
  11 transitions in each case.

The independent Python calculation agreed with all trial boundaries
and each distance to the next interpolation or halt on 24 proper-core
examples. Eight further inputs matched literal adaptive halts and
one-tick-short failures. The [verification record](../../../VERIFY-187.md#tranche-50-time-outside-interpolation)
separates these results from the pending Lean checks and from the
unobserved full interpolation runs.

### Antichain times

**Tranche 51 is PARTIAL, UNVERIFIED.** With an empty greedy core, all
comparisons fail. The [descending scan](HasseZeroCover.lean) still
queries all $n^2$ addresses. The sole tuple has census $[n]$.
Including weighting, addition and the TM2 protocol, the [outside time](HasseZeroOutside.lean)
satisfies

$$2O=4n^5+5n^4+67n^3+84n^2+274n+314.$$

The adaptive controller adds $3(n^2+1)+8$ transitions. The original
controller constructs $G=n+49$ points and uses pair width
$W=8(66283(n+1))^3$. With zero inactive columns, just one of four
[row masks](HasseZeroGrid.lean) reaches the tests. Both ways of
appending a row give the unit determinant, so all points survive.
The [grid time](HasseZeroGridCost.lean) is $4n^3+688n^2+39572n+758147$.
At point $t$ the [two-slot solve](HasseZeroSolver.lean) costs

$$4W^2+76W+89+n(16W^2+166W+154)+(9W+15)t.$$

Both operands of that division are nonnegative. Summing needs only
$G$ and $G(G+1)/2$. The final reconstruction divides two negative
integers precisely when $\binom G2$ is odd. This accounts for the
only periodic term in the [expanded time](HasseAntichainPolynomial.lean).
For $C=8\cdot66283^3$, the paired time has leading term $20C^2n^8$
and a surcharge of $4(W+1)$ at residues 1 and 2 modulo 4. The
adaptive time has leading term $2n^5$.

The [proposed TM2 theorem](HasseAntichainClock.lean) specifies both
the least fuel and the output encoding of $n!$. The [six cases](HasseAntichainNumbers.lean)
from zero through five labels have no numerical hypotheses. The
[Python comparison](check_empty_clock.py) checks the polynomial
coefficients, the original-width arithmetic and short-width assemblies.
Only the adaptive runs reach literal halt in that comparison.

### One edge and isolated labels

**PARTIAL, UNVERIFIED.** For a two-label core $G=n+60555265$.
The [sign test](HasseMinorSigns.lean) keeps each appended row last.
For an order-$d$ minor $f$, the row consists of $f(21)\ne0$ and
$f(21)\Delta^j f(21)\ge0$ for $0\le j\le d$. The entries are affine
in the point, so the next difference vanishes identically.

The [Python calculation](check_grid_signs.py) checked 26,025 visits at
each point from 1 to 28. Six rows fail at 20 and every row passes at
21. There are 159,595 negative visits through 20 and 7,926 at 21.
For grid widening, the [proposed sign proof](HasseEdgeSigns.lean)
uses these two counts to give $7926G+1075$ negative visits.
Each negative determinant gains eleven set bits per added label.
The later [batch checks](HasseEdgeVisitChecks.lean) supply both
counts in source. They still await kernel verification.

At point 1, rows 2 and 3 (numbered from zero) both give 4 in column
zero. Appending the column of ones gives a [singular minor](HasseEdgeReject.lean)
at every word width. At points $t\ge2$, the [small determinant check](HasseEdgeMinors.lean)
uses the values at 2, 3 and 4 and a signed difference row at 5.
There are [56 selections](HasseEdgeSelections.lean) of up to two
columns and 64 row masks for each. The empty selection accounts for
six visits, the ten singletons for $10\cdot6\cdot6=360$ and the 45
pairs for $45\cdot15\cdot5=3375$. Thus 3,741 visits per point
are covered by this calculation.

For the other 22,284 visits, [expand the determinant](HasseEdgeLaplace.lean)
along the first row until three rows remain. The [check](HasseEdgeCurves.lean)
starts at 2. At each point $a$ it tests $f(a)\ne0$ and looks for
a signed row of differences through the determinant order.
If the signs disagree, it moves on by one. A successful row propagates
to every later point, in particular to 21.

For $d=3,4,5,6$ the [column masks](HasseEdgeMasks.lean) number
120, 210, 252 and 210 respectively. For each, check all $d$-row
sets and all $(d+1)$-row sets, the latter with a column of ones.
This gives 7,272 raw and 3,312 augmented determinants. In the actual
sweep each augmented set occurs $d+1$ times. [Restoring the extra
row](HasseEdgeOrientations.lean) to the end multiplies both factors
of $f(a)\Delta^j f(a)$ by the same permutation sign. The bit count
of the signed value can change, so the inspection sum still uses
every orientation.

The [Python comparison](check_edge_masks.py) matched all 22,284
visits at each point from 2 through 28. A row at 2 sufficed for
20,636 visits. Six first passed at 21. The proposed Lean proof
now supplies `EdgePass` and the full sign rows. The [node list](HasseEdgeNodes.lean)
$2,\ldots,G$, its length and sum, and the [shared charge](HasseEdgeShared.lean)
no longer take a retention hypothesis.

Write $m=n-3\ge0$ and $W$ for the pair width. The [controller](HasseEdgeController.lean)
accepts one of four trial words. Its census is $(1,1,m+1,0,\ldots,0)$
with eight trailing zeros. Removing them [leaves a positive target](HasseEdgeRoute.lean)
with inactive counts $(1,1)$. Subtracting offsets [keeps both counts at
most one](HasseEdgeChildren.lean), even on branches that stop at a
negative count. Only the parent needs the $m$ advances.

At $n=3$ the [unit calculation](HasseEdgeUnit.lean) gives the whole
recursive time $U(W)=5688W^2+206049W+839536$ for any retained point.
The same source calculates the unit part at the three larger widths.
For $3\le n\le6$ the [root price](HasseEdgeRecurrence.lean) is

$$
U(W)+A(W-1,m)+384m(W+1)\,\mathbf{1}_{D(t)<0}.
$$

Here $D(t)$ is the ordinary system determinant in machine order.
The unsigned charge $A(w,m)$ is `edgeWork w m`. It includes the
writers, both determinant evaluations and divisions at each level,
adds $m(11w+25)$ for the counters and removes the single loop exit
already included in $U$. Of 49 offset candidates, [28 pass](HasseEdgeSurcharge.lean).
Six slots per offset give 168 divisors. Only the four offsets in the
unit square give nonzero numerators, 24 in all. Each negative operand
costs $2(W+1)$, accounting for the sign term.

The [writer proof](HasseEdgeWriter.lean) counts $6\cdot21=126$
convolution rows. Only the substituted column changes cost from
one level to the next. Each convolution row there converts one more
unary cell, costing $9W+11$. Preparing the divisor adds one more
conversion. Across the 168 cells the increment is
$168\cdot127(9W+11)=192024W+234696$. For $w=W-1$ the
[level sum](HasseEdgeLevels.lean) is

$$A(w,m)=mB(w)+\binom{m}{2}(192024W+234696).$$

The [first advance](HasseEdgeBankPrice.lean) costs
$B(w)=F(w)+336T(w)+1008W^2+9493019W+40937$.
Here $F$ sums 168 first-level writers and $T$ is one determinant
duration of order 168. The 3,623 fixed sweep steps include rejected
tuples. Direct expansion of $T$ visits $168^{168}$ tuples.
The [Python calculation](check_edge_parts.py) uses a counting formula
for $T$ and compares levels 0 through 2 at six widths.

### System signs in machine order

**Tranche 55 is PARTIAL, UNVERIFIED.** The [two-column test](HasseEdgeNonsingular.lean)
gives nonsingularity at every integer $t\ge2$ in source. To recover
the sign as well, write the [machine equations](HasseEdgeEquations.lean)
as sparse rows in powers of $z=t-5$. The 126 convolution rows each
have three entries. The 42 population rows each have six. The
[reorderings](HasseEdgePivotData.lean) of these rows and the 168
columns both have even sign.

Let $A$ be this reordered matrix. The [stored combinations](HasseEdgeWeights.lean)
form a lower triangular matrix $L$. The [checker](HasseEdgeSparse.lean)
multiplies the sparse rows to obtain an upper triangular $U=LA$.
Consequently

$$\prod_i L_{ii}U_{ii}=\det(L)^2D(t).$$

Check each factor at $z=-3,-2,-1$. For $z\ge0$ check the constant
term is strictly signed and every coefficient has the same weak
sign. There are [42, 41, 42 and 43 negative pairs](HasseEdgePivots.lean)
respectively. Thus $D(t)>0$ exactly at 2 and 4 among the retained
points. The predicted sign surcharge per order is
$384m(W+1)(G-3)$.

A second [polynomial comparison](HasseEdgeFactors.lean) gives $D(t)$
as minus the product of 77 factors. Its unsigned product has nonnegative
coefficients in $z$, giving the original [forward-difference row](HasseEdgeDifferenceRow.lean)
at 5 as well. The [generator](check_edge_pivots.py) reproduces both
data modules and checks every row and the polynomial identity.
The [elimination comparison](check_sign_clock.py) uses the machine
matrix directly at 169 consecutive points.

### First advance costs

**Tranche 56 is PARTIAL, UNVERIFIED.** At signed width $W=w+1$,
[split each writer](HasseEdgeWriteSplit.lean) into a part depending
on the selected column and a part common to all 168 columns. The
first part includes finding and marking that column. Its sum is
[6,306,236,496](HasseEdgeWriteDecode.lean). The common part includes
the ordinary table and one column of right sides. The [width identity](HasseEdgeWriteWidth.lean)
makes its cost quadratic. Evaluate [28 blocks of six columns](HasseEdgeWriteEntries.lean)
at each of $W=1,2,3$. Including address decoding and right sides gives
$16716W^2+673827W+1163848833$ per writer. Thus the [full writer sum](HasseEdgeWritePrice.lean) is

$$F(w)=2808288W^2+113202936W+201832840440.$$

The [determinant clock](HasseDetFormula.lean) works at any positive
order $d$. The [filter](HasseDetWords.lean) charges all $d^d$ words.
For $d\ge2$, fixing the digits at two given positions leaves $d^{d-2}$
words. The [sign scan](HasseDetPermutations.lean) charges only $d!$
permutations. Swapping the two positions preserves the total over
permutations, so we can sum both orientations and divide by two.
Only distinct digits occur here. The [product time](HasseDetCharges.lean)
is constant on permutations because record reads are affine in
the row and column indices. The total number of borrowed digits,
including the wrap, is $\sum_{i=0}^{d-1}d^i$.

At $d=168$, put $H=\sum_{i=0}^{167}168^i$. The [specialization](HasseEdgeAdvance.lean) is

$$
\begin{aligned}
T(w)={}&168!\,(336W^2+7156811W+25307246) \\
       &+100556\cdot168^{168}+304473194928\cdot168^{166}+340H+3W+85859,\\
B(w)={}&336T(w)+2809296W^2+122695955W+201832881377.
\end{aligned}
$$

The [Python comparison](check_edge_advance.py) checks all 49 address
searches and 84 ordinary block samples, then compares $T$ and $B$ at
nine widths. The [symbolic thresholds](HasseEdgePredictions.lean) cover
all $m\ge0$. The numerical results for $n=3,4,5,6$ now each require
only an absolute grid cost. The adaptive time adds eleven transitions.
The [verification record](../../../VERIFY-187.md#tranche-56-first-advance-costs)
lists the pending checks. A literal interpolation through halt remains open.

### Nonlinear inspection costs

At the 60,555,267 common
retained points $t=2,\ldots,60555268$, let $S$ count the inspections
of the 321-bit words. The [affine calculation](HasseEdgeLines.lean)
covers 366 visits per point and gives $S=2961841881949+R$.
For the other 25,659 visits [cancel opposite codes](HasseEdgeCancellation.lean)
within each batch. This gives 7,776 pairs and 10,107 singles.

* For a [pair](HasseEdgePairCodes.lean) with values $\pm x$, the
  two charges sum to $322-v_2(x)$ when $x\ne0$. Clipping the valuation
  at 318 also gives the correct cost of four at zero. The
  [parity recursion](HasseEdgeValuations.lean) removes a common factor
  of two for the entire interval, or substitutes $2u$ and $2u+1$.
  A child with odd constant term then contributes zero. The verified
  valuation total is 1,999,517,823,491, giving 149,623,119,670,333
  transitions for the pairs.
* For a [single](HasseEdgePositive.lean), divide out a common power
  of two and find a point where the normalized polynomial is positive
  and every Horner suffix is nonnegative. The same conditions persist
  to the right. Check the endpoint for overflow and count the
  exceptional prefix separately. Across the 256 [batches](HasseEdgeTailChecks.lean)
  there are 2,074 exceptional visits costing 203,649 steps.
* The [reduction](HasseEdgeRemainder.lean) is $R=149623119873982+Q$.
  Here $Q$ counts set bits on 612,032,081,495 positive values with
  multiplicity. The [packed computation](HasseEdgeSingleCosts.lean)
  uses fields of 52 to 218 bits and advances them by differences.
  [Five parallel additions](HasseGridBitCount.lean) give the bit
  counts in 32-bit fields. Reduction modulo $2^{32}-1$ adds these
  counts when the whole sum fits.

### Positive bit counts

For a polynomial $f$ and $q=2^w$, write $P(f)=\sum_{i=0}^{B-1}q^if(i)$.
The [initializer](HasseGridGeometric.lean) telescopes the shifted sum to get

$$(q-1)P(f)=q^B f(B)-f(0)-qP(\Delta f).$$

The degree drops at every step until the difference vanishes.
This initializes a block of 16,384 fields from endpoints. A second
difference table advances whole blocks. The [interval proof](HasseEdgeSlices.lean)
also handles a short first block and an empty interval. The count
splits into 16 slices per job, starting a fresh table at each boundary.

Each [certificate](HasseEdgeCertificates.lean) contains the polynomial,
first point and 16 proposed counts. For each ordinary row, `certify`
compares the ordered job list with the uncancelled codes and checks
that each polynomial fits its code and field width. These local tests
let the positive sum stand independently of the visit and tail tables.
The verified [remainder identity](HasseEdgeRemainder.lean) uses both.
Groups 0 through 62 compare
each full natural count with its 29-bit entry by kernel decision.
The [smallest group](HasseEdgeProof63.lean) has one job and three empty
batches. It reuses the [degree-six subtotal](#the-degree-six-job-in-batch-252).
The [total](HasseEdgePositiveTotal.lean) combines all 256 batches.
The [Python check](check_edge_certificates.py) can reuse equal jobs.
It has 9,970 distinct ranges for 10,107 occurrences. The [direct numerical check](../../../VERIFY-187.md#direct-signed-inspection-count)
gives $Q=37278589560845$, $R=186901709434827$ and $S=189863551316776$.
The complete Lean reduction remains open. Independently, the
[field widths](HasseEdgeTailBounds.lean) give
$152584961755931\le S\le230547687755321$.

#### Recovering all four grids before the batch calculations

The [proof](HasseEdgeWindows.lean) counts the 26,025 visits
per point from the column and row masks. With 321 bits per signed
word, each short inspection contributes between one and 321. All
wider words add the same number of bits per negative result. The
negative count is constant from point 21 onward. Comparing the grids
on three and six labels determines this count from the two outer
residues. The two middle residues then determine the intermediate
totals. This [calculation](../../../VERIFY-187.md#four-inspection-sums-from-133-bits)
requires 49, 22, 22 and 40 low bits of the four inspection sums.

The [decoder](check_edge_windows.py) recovered all eight predictions
numerically. The [allocation check](check_edge_allocations.py) found
a second feasible tuple for every one of the 400,995 ways to distribute
132 bits. Thus 133 is [sharp for the stated inequalities](../../../VERIFY-187.md#testing-every-distribution-of-132-bits).
Of the [34 sufficient splits](../../../VERIFY-187.md#all-minimum-width-allocations)
of 133 bits, only the stated split and its reversal use at most
49 bits per observation.
Those inequalities allow hypothetical counts. They give no lower
bound for a different algorithm or for a test with stronger information.
The [Lean audit](../../../VERIFY-187.md#audit-of-the-reading-test) verified
the implications. The actual residues remain open.

#### Recovering a clock from its low bits

For any of the eight predictions $p$, the corresponding time is
$p+S-189863551316776$. Each [visit bound](HasseEdgePrefixes.lean)
puts the prediction less than $2^{49}$ steps from the endpoints.
The [field widths](HasseEdgeTailBounds.lean) reduce both distances
below $2^{46}$. Even though the interval contains more than $2^{46}$
integers, the predicted residue occurs exactly once. Both neighbors
at distance $2^{45}$ are still inside. Knowing the low 46 bits of
any one clock would therefore suffice to test all eight predictions.

The [residue calculation](check_edge_windows.py) checked three bounds
per clock using the proposed counts. The [24 results](../../../VERIFY-187.md#one-clock-residue-for-all-eight-predictions)
agree. Lean verifies `edge_residues_49`, the [order refinement](../../../VERIFY-187.md#counting-by-determinant-order)
`edge_residues_48` and the [width refinement](../../../VERIFY-187.md#both-grids-and-a-46-bit-test)
`edge_residues_46`. The clock residue itself remains open.

#### Pairing digits in eight progressions

The [visit calculation](HasseEdgePrefixes.lean) also links the
four earlier grid tests. After the visit table, the residue of
the first inspection sum modulo $2^{49}$ identifies $S$. Thus
the first test implies the other three. Their conjunction is
equivalent to $R=186901709434827$. The [full certificate route](HasseEdgeExact.lean)
would give all four from the exact positive sum.

For a [stronger bound](HasseEdgeBalance.lean), take a positive job
with polynomial $p$ and first argument $t$. Put $a=t+r$ for
$r=0,\ldots,7$. Integer coefficients give

$$p(a+8(i+u))-p(a+8i)=8u\bigl(p'(a)+8m\bigr)$$

for some integer $m$. Write $d$ for the exponent of two in $p'(a)$,
capped at three and set to three for zero. The bottom $3+d$ bits
are fixed. If $d<3$, a shift by $u=2^h$ flips bit $3+d+h$ and
preserves all lower bits. For $0\le h<20$, pair the two halves
of every block of $2^{h+1}$ consecutive arguments in the progression.
In $2^{20}$ terms, each of the twenty bits is set exactly half
the time. For $d=3$ use only the six fixed bits.

Seven full blocks on each progression cover the first 58,720,256
values of every job. The [table](check_edge_balance.py) and an
[independent scan](check_edge_balance.c) give **5,725,672,701,952**
ones and **6,195,669,630,976** zeros with repetitions. This leaves
66,041,383,666,462 possible positions for the other bits. The
[proposed identity](../../../VERIFY-187.md#a-45-bit-test-from-balanced-digits)
splits $Q$ at these bits. To obtain the four grid predictions, the
higher bits of these values and all bits of the remaining suffixes
must contribute exactly **31,552,916,858,893** ones.

The [suffix scan](check_edge_suffix.py) counted 1,177,739,139,766
set bits after the seven blocks. The high parts account for
30,375,177,719,127 using the earlier slice entries. A
[direct check](../../../VERIFY-187.md#splitting-the-last-slice)
matched both numbers job by job on a subset of 417 distinct jobs
including all 210 degree-six jobs.

The resulting interval for $S$ is $[158310634457883,224352018124345]$.
It fixes 1,030 of the 1,044 leading digits for each four-label
prediction. Matching the low **45 bits** of any one clock would now
suffice for all eight. This test and the proposed split need both
grid reductions but none of the 64 certificate groups. They are
**UNVERIFIED** in Lean. The [numerical checks](../../../VERIFY-187.md#checking-the-selected-bits)
do not give an observed clock through halt.

#### Direct count of signed words

The [scalar check](check_edge_scalar.py) interpolates every oriented
determinant from its first seven values, starting at zero. There are
16,682 distinct signed polynomials among 26,025 visits. It evaluates
each distinct polynomial at all 60,555,267 common retained points,
without cancelling opposite signs. The [native loop](check_edge_scalar.c)
advances by forward differences and counts one value at a time.
For a signed value in $b$ bits, add $321-b$ to the popcount if negative.
Zero costs two. Exact endpoint checks compare every difference.

This gave **189,863,551,316,776** inspections with multiplicities.
The positive tails matched all 159,520 distinct certificate slices
and all 161,712 occurrences. The [grid calculation](../../../VERIFY-187.md#four-grid-prices-from-the-signed-count)
also matched the four predictions for three through six labels.
These are numerical checks. The [joining proof](HasseEdgePositiveTotal.lean)
still requires the full certificate build.

#### The degree-six job in batch 252

The [block computation](HasseEdgeBlock252.lean) starts at $t=2$
and ends at $t=60{,}555{,}268$ inclusive. Its polynomial is

$$t^3(-1606078125+247898272500000t-96383658412800000t^2+208971104256000000t^3).$$

Substitution of $2+i$ gives seven positive coefficients. Thus the
maximum occurs at the last point and every value fits in 213 bits.
The [field proof](HasseEdgeValue252.lean) identifies the sums of
whole slices with the sum of the set-bit counts of these values.
The [sixteen kernel comparisons](HasseEdgeRange252.lean) give
**6,150,368,727** in total. In the namespace
`HasseCounting.Stack.Minor.Tails.Block252`, the proof term
`(sum_eq 16).symm.trans total` combines these two statements.

The [source check](check_verify_phases.py) matches the coefficients
and every slice with group 63 and checks that batches 253 through
255 are empty. The new [row for batch 252](HasseEdgeProof63.lean)
checks the singleton input and the packed total, then applies the
block result to `Job.count`. This avoids repeating sixteen reductions.
The [group audit](../../../VERIFY-187.md#certificate-group-63)
verifies this join. The next [ten jobs](HasseEdgeProof62.lean)
use eight certificates in batch 248 and one each in 249 and 250.
Batch 251 is empty. All 160 new slice equalities passed. Applying
`Span.join` to the two groups gives [`Span 248 8 61650599653`](../../../VERIFY-187.md#batches-248-through-255).
[Groups 31, 47, 55, 59 and 61](../../../VERIFY-187.md#five-new-certificate-groups)
add 800 slice checks. [Group 15](HasseEdgeProof15.lean) adds 816
across batches 60 through 63. [Group 30](HasseEdgeProof30.lean) adds
816 more across batches 120 to 123. This leaves 55 positive groups,
9,944 jobs and 159,104 slices. Lean has checked every batch of both
grids. The next group by source size is [46](HasseEdgeProof46.lean).

### Literal replay budgets

For three labels, the [budget proof](HasseEdgeThree.lean) gives the
first successful power of two for both machines directly. The
[retained nodes](HasseEdgeNodes.lean), [shared costs](HasseEdgeShared.lean),
[controller](HasseEdgeController.lean) and [unit recurrence](HasseEdgeUnit.lean)
supply the inputs to the [root sum](HasseEdgeReduction.lean). Only
the grid inspection sum remains symbolic. Each mask visits at most
one ordinary word and six augmented words, so even charging every
word its full length and two extra ticks puts the adaptive cost at
most $2^{2472}$. The paired cost already exceeds $2^{2471}$ without
those inspections. The [366-module audit](../../../VERIFY-187.md#three-label-threshold)
covers this argument.

In the [uncut replay theorem](HasseEdgeReplay.lean), both
programs remain live through $2^{k-1}$ transitions. Every budget at
least $2^k$ returns the [encoded count](HasseEdgeOutputs.lean), the
same duration for that program and an empty cut list. Replay also
checks the halted store. Its [390-module scope](../../../VERIFY-187.md#tranche-110-static-checks)
now excludes both long grid reductions and every positive group.
For four to six labels the proof uses the unit price, the first
advance and the sum of the later increments. The fixed paired cost
exceeds the smaller budget. Even charging seven words per mask and
11 extra transitions for the adaptive branch fits the larger one.
The [numerical check](../../../VERIFY-187.md#doubling-budgets-before-grid-reductions)
found all four exponents without reading the stored predictions.
The [first audit in tranche 113](../../../VERIFY-187.md#first-audit-on-bakkie-in-tranche-113)
verifies all four thresholds. Counting exactly 26,025 visits per
point bounds the inspection term on both sides. The
[reading audit](../../../VERIFY-187.md#audit-of-the-reading-test)
verifies the fourth column without either grid calculation.
The last column uses [both grids](../../../VERIFY-187.md#both-grids-and-a-46-bit-test).

| Labels | Count | First successful exponent $k$ | Before either calculation | After both calculations |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 3 | 2,472 | 723 of 745 | 730 of 745 |
| 4 | 12 | 3,468 | 1,022 of 1,044 | 1,029 of 1,044 |
| 5 | 60 | 3,470 | 1,023 of 1,045 | 1,030 of 1,045 |
| 6 | 360 | 3,472 | 1,024 of 1,046 | 1,030 of 1,046 |

The [133-bit test](../../../VERIFY-187.md#low-bits-of-the-actual-halt-times)
uses one halt time per row. Subtract the controller offset and
fixed cost modulo the chosen power of two. The residues left over
test the four inspection sums, whose predicted values determine
both machines' exact cutoffs. Conversely those cutoffs imply all
four matches for every choice of controller.

The [split reading](HasseEdgeReadings.lean) keeps the first three
low words. Replace the top 16 bits of the fourth word by twelve
positions on the three-label clock. These are bits 50 through 57,
59, 63, 66 and 68, numbered from zero. The
[proof](HasseEdgeWindows.lean) recovers the first inspection sum
and bounds each successive increment. The resulting 129 bits
suffice even before either grid reduction. The [minimality search](../../../VERIFY-187.md#testing-every-distribution-of-132-bits)
for 133 bits required a single low word at each size.

A separate
[numerical check](check_edge_bounds.py) improves the four-label
prefix to **1,030 of 1,044** digits for both times. It counts the
low byte over one period, bounds the remaining bits by the extreme
popcounts between the endpoint quotients and recomputes all other
clock charges. The resulting [interval](../../../VERIFY-187.md#bounds-before-reading-the-slice-counts)
holds independently of the proposed slice counts.

The [24-bit calculation](check_edge_residues.py) groups arguments by
residue modulo 4,096. Each group has constant low 12 bits and a
cyclic arithmetic progression in the next 12. Their combined
contribution is **7,049,336,067,779** set bits. Bounding the higher
bits separately gives [tighter numerical bounds](../../../VERIFY-187.md#counting-the-low-24-bits)
on the positive tails, with the same four-label prefix length.

The [30-bit calculation](check_edge_orbits.c) slides a window along
each progression modulo 32,768. The low and next 15 bits together
contribute **8,885,065,035,311** ones. For the higher bits the
[curvature bounds](check_edge_curvature.py) use first and second
differences of the job polynomials. They put the total positive
tail count between **19,448,841,429,688** and **55,156,878,225,793**
without using the proposed totals. This fixes **731 of 745** leading
digits for each three-label prediction, one more than before.
The four-label prefix still has 1,030 digits. See the
[derivation and numerical checks](../../../VERIFY-187.md#bounding-the-remaining-bits-by-curvature).

The [backward scan](check_edge_low128.c) counts **33,825,839,405,707**
ones in the low 128 bits. The [checker](check_edge_low128.py) uses
the sum of bits 96 through 127 as 32-bit words to recover the exact
fractional correction. The [resulting interval](../../../VERIFY-187.md#recovering-the-low-128-bits-and-their-sum)
for the full positive count is **36,548,148,714,541** through
**38,063,565,394,790**. Its endpoints fix 732, 1,031, 1,032 and
1,033 leading digits for three, four, five and six labels respectively
on both machines. Each prediction has 13 digits left undetermined by
these numerical bounds. The full Lean bit count remains open.

The proposed [literal cutoffs](HasseEdgeLiteral.lean) specify the result
at every budget. Write $p$ for the [paired time](clock-predictions.json).
The adaptive time is $p+11$. The standalone call returns after $p-o$
steps, discounting its private halt. For three through six labels,
$o$ is 4,810, 9,323, 18,074 and 34,024 respectively. Interpolation
returns 3, 6, 10 and 15 before multiplication by the factorial of the
number of isolates. These are deductions from traces. The
[verification record](../../../VERIFY-187.md#tranche-59-positive-bit-counts-and-literal-cutoffs)
distinguishes them from a run observed through halt.

### Replay from inside interpolation

A call ends by draining a unary stack that initially held the number
$k$ of retained points. The proposed [trace](HasseFinalDrain.lean)
locates the loop test with any $r\le k$ marks left. At that point the
output is already on its stack. If the call takes $c$ steps, the trace
to this label has length $c-(r+1)$. Each mark costs one pop and the
empty test costs one more step. The [standalone program](HasseDrainReplay.lean)
then takes a separate halt step, discounted by the observer.

The [executable replay](HasseDrainHalt.lean) reconstructs the caller
stacks from the input, tuple index and subtotal. It obtains the word
by convolution and starts at the actual nested label of the last loop.
Write $b$ for the final distance in the automatic schedule. On a proper
nonempty core, the proposed local criterion for either controller to
halt with $s$ unused steps and only the output word $y$ is

$$F=r+1+b+s,\qquad y=\mathrm{encodeCount}(\mathrm{count}(I)).$$

Here $F$ is the fuel given to the suffix. This statement uses no
absolute clock. With a known full duration $t$, the proposed replay
charges $t-(r+1+b)$ before resuming. The [one-edge theorem](HasseEdgeDrain.lean)
relates both controller trials and the standalone trial to their
unmodified counterparts for every budget and $0\le r\le n+60555264$.

The proposed [paired schedule](HassePairedSchedule.lean) covers all
inputs, including those where the adaptive program takes the shortcut.
The search from the header succeeds exactly at and above the ordinary
time outside calls. On an [empty core](HasseAntichainDrain.lean) the
paired replay uses $r=n+49$ to cover the entire last loop. Its comparison
with the literal trial requires no prior segment check.

The [Python checks](check_drain.py) covered six antichains, two full
cores and both controllers on one edge with one through four isolates.
Starting with
4,096 marks on those one-edge inputs, the suffixes used 6,753, 9,994,
16,747 and 29,658 steps. On two disjoint edges the last of six calls
started with subtotal 5. Its suffix from one remaining mark gave 6 after
62,233 steps. The [verification record](../../../VERIFY-187.md#tranche-60-replay-from-inside-interpolation)
lists the reconstructed words, outputs and boundaries. The skipped time
comes from the predicted clocks. No complete literal execution from
entry through halt was observed.

### From the first grid test through halt

On a checked visit, [entry replay](HasseEntryHalt.lean) starts the
unmodified program with the tuple, subtotal and census on their
incoming stacks. It takes just the local fuel and follows the same
program through later calls and halt. Only later visits pay any
additional dispatch time. The proposed equality with replay from
the header includes the live counter, every stack and unused fuel.

On an empty core the original program makes exactly one call. The
[approach](HasseEntryDistance.lean) traces the header, width setup,
greedy cover, two empty list tests, the loop and validity tests and
the census. The proposed number of steps to the first grid test is

$$D(n)=(5n^4+5n^3+36n^2+106n+126)/2.$$

Write $P(n)$ for the paired time from the header. The proposed
[TM2 criterion](HasseEntryLiteral.lean) says that starting at the
grid test, exactly $P(n)-D(n)$ iterations of the compiled transition
reach a halt with all stacks empty except the output bits of $n!$.
This statement requires no schedule or measured time. With $s$
steps left over, the corresponding local fuel is $P(n)-D(n)+s$.

The [accelerated replay](HasseEntryReplay.lean) runs the original
[grid, cleanup and scale builder](HasseEntryScale.lean) from entry.
It reads the mask and both unary sizes from the resulting store.
At each retained point it computes the [two-slot numerator](HasseEntrySamples.lean)
and divides by $n!$. It restores record order, forms the signed
Lagrange pair and uses its actual signs in the time formula.
The [middle trace](HasseEntryJump.lean) accounts for the work from
width construction up to the final loop. The replay resumes with all
$n+49$ marks and the computed quotient. The [proposed result](HasseEntryResult.lean)
agrees with the literal trial at every budget, including one step
short. The adaptive program skips the call on these inputs.

For $0\le n\le5$ the [Python model](check_entry.py) followed the
mask reader and all 15,931 index comparisons on stacks, computed
309 samples and reached counts 1, 1, 2, 6, 24 and 120. It represented
wide words by integers and used formulas for their scan times.
The [verification record](../../../VERIFY-187.md#tranche-61-from-the-first-grid-test-through-halt)
separates these checks from full literal execution and the pending
Lean checks on bakkie.

### Observing individual transitions

The [first visit](HasseFirstVisit.lean) uses the head of the increasing
list of valid trials. At least one order survives. Every earlier trial
failed, so the subtotal is zero even if the head index is positive.
The proposed trace identifies all incoming cells with the store reached
from the input header. It includes all later calls, including on cores
where the adaptive program would take a shortcut.

[walkEntry](HasseEntryWalk.lean) starts there. At each live label the
[loop](HasseStepWalk.lean) issues its instruction tree once and gives
the observer the two adjacent configurations. An erased termination
proof permits the loop to stop by inspecting the label alone. The
[counter](HasseStepMeter.lean) includes the step that enters halt.
[walkPaired and walkAdaptive](HasseHeaderWalk.lean) start instead at
the header of the actual input.

For any observer and initial value, let $T$ be the number of events
returned by the loop. The [proposed index laws](HasseEntryIndex.lean)
identify observations $i,i+1$ with one compiled TM2 step for every
$i<T$. Two different indices through $T$ cannot have both the same
label and the same stacks, since the remaining lengths would disagree.
[Resumption](HasseStepPause.lean) at any of those indices preserves the
observer value and the sparse cells in their original order. A bounded
scan agrees with the final result exactly at budgets at least $T$.

For an empty core put $x=66283(n+1)$. The width builder forms $x$,
copies it and begins to square it. Each [square row](HasseSquareRows.lean)
takes $2x+3$ steps. After $i$ rows the four stacks for the remaining
counter, saved counter, second factor and partial product have lengths
$x-i,i,x,ix$. The [mounted trace](HasseEntrySquare.lean) applies through
$i=x$, just before the final empty test. The first two rows each empty
the second factor after $x+1$ steps and then restore it.

The [Python model](check_steps.py) followed all unary instructions in
those two rows and their setup on antichains of sizes zero through five.
It checked the two depletion events and the complete store at the third
test. All six paired runs were live. The adaptive controller halted on
all six inputs. The [verification record](../../../VERIFY-187.md#tranche-62-observing-individual-transitions)
separates this evidence from the pending Lean checks and the unexecuted
full paired pass.

### From header to halt

A [local check](HasseStepLog.lean) on a list of transitions starts at
the encoded input. Each source must equal the preceding destination
and each destination must result from one Mathlib TM2 step. The
[proposed uniqueness theorem](HassePairedLog.lean) identifies any
such list ending at halt with the actual chronological output of
`walkPaired`. It also fixes the final contents of every stack.
[Folding the log](HasseStepTranscript.lean) must give the same answer
as observing the steps online.

Let $T$ be the paired duration and let $j$ count transitions from
the header. The [online observer](HasseStepSelect.lean) retains only
pair $j$ and continues to halt. The [query](HassePairedObservation.lean)
stops at $j$ or halt, whichever comes first. Its [return value](HassePairedCursor.lean)
should give the same pair for $j<T$ and no pair for $j\ge T$.
The [path statement](HassePairedPath.lean) relates the states of two
independent queries at $j$ and $j+1$, even across a change of starting
point. [Splitting at any two indices](HassePairedSlice.lean) should
recover the whole log by concatenation.

The proposed [minimum of $T$](HassePairedMinimum.lean) is
54,806,021,878,359,603,266,699,481,585,837,885, attained precisely
at zero labels. An empty core gives a polynomial with positive
coefficients and a nonnegative correction. For a nonempty core,
even one call would cost at least $2^{872}$ transitions.

For empty cores, a query can restart at the [first reconstruction
instruction](HasseRecordBoundary.lean) or at the final drain.
The [packed table](HassePackedRecords.lean) holds all $G=n+49$ pairs
at the original width $W=8(66283(n+1))^3$. Each point occupies two
words. The [representation](HassePackedStack.lean) stores the high
zero padding as one block. An [instruction](HassePackedStep.lean)
can pop one bit from that block without expanding it.

After $i$ successful [width forks](HasseForkWindow.lean), for
$0\le i\le W$, the source, temporary and destination hold $W-i,i,i$
marks. The next test at $i=W$ finds the source empty. The restoration
loop then moves the temporary marks back to the source. The
[Python model](check_packed.py) checked the beginning, midpoint and
change of loop on six antichains. It computed the starting indices
arithmetically. Other queries can still require a literal scan across
a very long interval, including from the header for nonempty cores.
The [verification record](../../../VERIFY-187.md#tranche-63-from-header-to-halt)
lists the observed windows and the checks pending on bakkie.

### Caller stacks and the first width copy

An [observer](HassePairedEvent.lean) reads both configurations of
a compiled instruction. It determines the phase from the source
label. Outside interpolation it saves the entire pair. During
interpolation it saves the phase and both copies of the comparison
matrix, loop registers, accumulator, spare, value and output. It
omits the size port and the working registers of the call.

The proposed [frame rule](HasseSiteFrame.lean) applies at any
compiled label, even in the middle of a mounted routine. Together
with the [placement argument](HasseSiteProjection.lean) this lets
one store the same observed event once with its multiplicity.
[Three consecutive blocks](HasseCallProjection.lean) cover grid
construction, record production and Lagrange reconstruction.
The [duration calculation](HasseProjectionTimes.lean) uses scalar
arithmetic on antichains. Nonempty cores may still require very
large computations.

Starting with the input alone, the [replay](HasseProjectionReplay.lean)
uses the controller schedule and resumes at each return with the
coefficient from convolution. If there are $s$ caller transitions
and $q$ calls, [paired_blocks](HassePairedProjection.lean) proposes
$s+3q$ entries. Repeating each entry according to its length would
recover the observations in order, including the halt transition.
An indexed lookup skips whole blocks. A [sum over a caller
stack](HassePortObservation.lean) can charge a function of its two
endpoint words once per block and multiply by the block length.
For example, charging the length before the step counts bit-steps.
The [Python model](check_projection.py) gives 160 entries for the
empty poset, 157 of them individual caller instructions.

There is more information inside the first copy of the width.
Let $B$ be its starting index. At $B+W+1+i$, for $0\le i\le W$,
the [restore loop](HasseRestoreWindow.lean) has $i,W,W-i$ marks
on the source, destination and temporary stacks. The two formulas
give [direct access](HasseCopyCursor.lean) to both complete
configurations at any of the $2W+2$ instructions. Count the bits
on these three stacks before every instruction in this interval.
The [proposed totals](HasseCopyObservation.lean) are $D,3D/2,D$,
where $D=W(W+1)$. Each failed pop contributes one observation.

The [Python check](check_packed.py) tested the affine formulas for
the parsed loops and issued four short windows per antichain. The
last window includes eight restores, the empty test and the first
drop after the copy. The [verification record](../../../VERIFY-187.md#tranche-64-observing-caller-stacks-at-every-step)
distinguishes these 258 selected instructions from the steps priced
by formulas. The private computations elsewhere in the calls remain
outside the compressed observation.

## Recovering the complete step log

The first event includes the header configuration. From there a
[streaming decoder](HassePairedStream.lean) takes each saved edge
as given and uses the fixed program for every missing edge. It
keeps each most recent stack write in an [overlay](HasseStepOverlay.lean)
on the last saved store. A write of the empty word still counts.
The proposed `stream_blocks` applies to any observer of both
complete configurations, even one that records private stacks in
order. With a list accumulator, `restore_log` would return the
entire chronological log. This claim concerns blocks generated
by the program. It gives no test of an arbitrary block's validity.

A [lookup](HassePairedRestore.lean) skips earlier calls and only
executes pending instructions after the most recent saved edge.
A saved hit or a miss needs no such execution. To see why an
original step has a [unique address](HassePairedRoundTrip.lean),
suppose its source recurs. The two suffixes then start in the
same configuration and run to halt. Determinism makes their
lengths equal, so their starting indices coincide.

On antichains, [width_edge](HasseWidthCursor.lean) would also
obtain either configuration directly throughout `finishWidth`.
For multiplication of $a$ by $b$, divide the local index by
$2b+3$. In each of the $a$ [rows](HasseProductRoute.lean),
remainder zero tests the counter. The next $b+1$ steps copy the
factor and $b+1$ restore it, including both failed tests.
A final failed counter test and $a+1$ restoration steps follow.
Composing the [fourteen operations](HasseWidthRoute.lean)
gives $37x^3+7x^2+10x+5m+3n+32$ steps for $m=66283$ and $x=m(n+1)$.
The grid and scale prefix still supplies the parked words.
[Later queries](HasseWidthResume.lean) can resume at the last
empty test and continue into the reader.

The [independent Python check](check_width_route.py) uses the
parsed unary instructions. It checks constant changes in stack
lengths and uniform branches at the corners of each range of loop
indices. It also runs the mask reader, transfers the points and
starts the first word. The [verification record](../../../VERIFY-187.md#tranche-65-recovering-the-complete-step-log)
lists the windows checked. Neither the full restoration nor the
single-step run through halt has been executed.

## Checking a supplied execution

The [decoder](#recovering-the-complete-step-log) assumes the saved
edges came from the machine. The new [checker](HasseWitnessCheck.lean)
starts with the input bits and accepts two kinds of evidence.

* For a single instruction start with 1 and append one base-five
  digit per stack operation. The digits 0, 1 and 2 mean a failed
  pop, a false bit and a true bit read respectively. The digits
  3 and 4 mean a false and a true bit written. Given the instruction
  tree, the [digits](HasseStepActions.lean) determine the stack names
  in order and the next label. The checker issues the instruction
  and compares its digits, even when two operations cancel.
* An interpolation record gives the tuple index, natural subtotal
  and three durations. The checker tests the entry label, tuple and
  every input stack of the call. Checking the natural subtotal also
  excludes aliases at the working bit width. The three lengths must
  agree separately with the grid, production and reconstruction
  clocks. The program supplies the continuation. Convolution
  supplies the result word.

The proposed [equivalence](HasseWitnessExact.lean) compares acceptance
with a description of the original chronological list. Every adjacent
pair inside a reported visit must take one compiled step. The list of
phases and saved caller words must match the three supplied runs.
Changing a phase boundary changes the [number of occurrences](HasseWitnessPhases.lean)
of that phase, even if the total length stays fixed.

With only individual instructions, the [unique accepted list](HasseWitnessLiteral.lean)
would contain a word for every label through halt. The [window check](HasseWitnessWindow.lean)
compares a contiguous part of that list from a packed cursor. Supplying
[all the pieces in order](HasseWitnessChunks.lean) would give the
same test as a single pass. Arbitrary windows can still need long
scans to reach their starting points.

For the first reconstruction copy on an antichain, let
$W=8(66283(n+1))^3$. A fork reads a mark and pushes two, giving
the word 199. A restore reads a mark and pushes one, giving 39.
The [entire sequence](HasseCopyWitness.lean) would be $W$ copies of
199, one 5, $W$ copies of 39 and one 5. Each 5 tests an empty stack.
The [Python model](check_step_witness.py) checked the four runs on
affine stack heights at six original widths and by direct expansion
at widths 1 through 128. The [verification record](../../../VERIFY-187.md#tranche-66-checking-supplied-instructions)
separates these checks from the pending Lean runs and the unobserved
full paired pass.

## Running the paired code in groups

Tranche 67 starts with the encoded matrix on the source stack and
the original program at the header. The [interpreter](HasseAffineRun.lean)
gets no call schedule, sample records, arithmetic result or duration.
Its depth parameter limits the search for a repeated loop. The
only stopping test in `runToHalt` is the halt label.

* At one label, [issue](HasseAffineIssue.lean) follows the code tree
  and records each stack operation. Repeating an instruction requires
  a return to the same label and distinct stacks for its operations.
  A failed pop has its own digit. An instruction that touches the
  same stack twice can still run once.
* Across loop iterations the [search](HasseAffineSearch.lean) guesses
  a constant change in the length of each run of equal bits. If a
  run has length $a+bi$ in iteration $i$, testing both endpoints
  suffices to decide whether it stays positive or vanishes throughout.
  The [check](HasseAffineRows.lean) issues the body for this family,
  requires the same return label and compares the entire resulting
  store to the proposed store for iteration $i+1$.
* The [fallback](HasseAffineProgress.lean) issues a single instruction
  if compression fails. Each advance would therefore remove a
  nonempty prefix of the remaining log. The [termination argument](HasseAffineDrive.lean)
  uses the length of that log only in the proof.

The proposed `run_actions` equates the expansion of `recordAll`
with the words observed by `walkPaired`, in order. The [streaming
counter](HasseAffineLength.lean) can instead sum the lengths of the
runs by arithmetic progression without storing the transcript.
Neither statement bounds the work required to find these groups.

The [Python model](check_affine.py) compares compressed and literal
arithmetic at eight small widths. At $W=8\cdot66283^3$ the negative
factor in $(-1)\cdot 1$ makes the low run of ones grow on each
iteration. The model used 675 instruction groups across 69 blocks
of rows for $W(2W+3)+1$ transitions. This example begins at the
factor test and ends just after its failed read.

The [pending Lean checks](../../../lean/HasseCoverChecks.lean)
would run from the empty poset's header through all 49 sample
records and then two reconstruction terms. The [verification
record](../../../VERIFY-187.md#tranche-67-running-the-paired-code-in-groups)
gives the expected values and the optional continuation through
halt. The arithmetic tests alone cannot establish either checkpoint.

## Paired action counts through halt

The empty poset has a single linear extension. Even here the original
paired program builds words of width $W=8\cdot66283^3$ and visits all
49 points. Tranche 68 follows that program in a [Python model](check_paired_full.py).
The [front end](check_paired_front.py) starts with the false delimiter.
It saves the paused caller and carries the constructed grid, mask
and unary width into the [sample loop](check_paired_samples.py).
Reconstruction reads the resulting records, uses each point in turn
and restores the table between terms. After division and cleanup the
caller resumes. The model reached halt with only the output bit one.

Each instruction contributes one word. Start with 1 and append one
base-five digit per action. Digit 0 marks a failed read, 1 and 2 read
zero and one, and 3 and 4 write zero and one. For example, word 29
records a failed read followed by a push of one. It occurred 50 times.
The [verification record](../../../VERIFY-187.md#tranche-68-paired-action-counts-through-halt)
gives the cumulative totals at the two stops and at halt, including
the check against the actual populations of zeros and ones.

The proposed Lean [tally](HasseActionTally.lean) sums each band's
lengths over the rows that repeat it. The [invariant](HasseActionResume.lean)
retains the exact suffix at a stop. In particular the second pass can
change its search depth without restarting or counting an instruction
twice. At halt, [continue_exact](HasseActionRun.lean) would identify
each count with the length of the corresponding filtered single-step
list. This does not recover the order from the counts.

For the arithmetic loops the [forward scan](HasseColumnActions.lean)
uses one bit from each of the operand, old accumulator and new
accumulator. The return scan reads the saved bits in reverse order.
The proposed [product](HasseMultiplyActions.lean) and
[division](HasseDivideActions.lean) proofs retain this order. The
[mask calculation](HasseColumnMasks.lean) counts a word by intersecting
three bit masks. Python also [groups long sign extensions](check_paired_columns.py).
That additional grouping still needs a Lean proof. The paired Lean
driver continues to use the [affine interpreter](HasseAffineRun.lean).

## Literal windows and quotient bits

A window starts at a zero-based transition number. For example,
on the empty input the last 13 instructions start at
54,806,021,878,359,603,266,699,481,585,837,872. Their action words
in the [Python run](check_paired_focus.py) were

```text
5 5 7 7 5 5 5 39 33 5 6 39 5
```

Swapping the last two words preserves the duration, every frequency
and both bit balances. The new [receipt check](check-machine.py)
rejects the swap. It compares the position and the ordered words
of each window.

The [seek operation](HasseAffineSeek.lean) charges original instructions.
If a proposed group would cross the cut, the interpreter [rechecks a
shorter group](HasseAffineLimit.lean) or issues one instruction. At the
cut the [remaining log](HasseAffineSuffix.lean) starts with the live
label and every live stack. A [literal step](HasseAffineStep.lean)
records the source, destination and each addressed push or pop.
The [window](HasseAffineWindow.lean) stops at the requested length or
at halt. Between windows the same compressed stacks and cumulative
counts continue. A [suffix run](HassePairedDirect.lean) dispenses with
the length and stops on the first absent label.

Each sample divides one by one. The last division uses two equal
8,414-bit positive integers. Each of these divisions emits action
word 29 once, when the comparison reads an empty operand and pushes
one. The [rank argument](HasseActionRank.lean) uses the number of
earlier occurrences to identify the instruction. If a group hid
one hit, the next rank or the final count would disagree. Python
calculates the positions from the live operands and scan lengths.
The proposed Lean [driver](../../../lean/HasseCoverChecks.lean) looks
for the action on the actual instruction tree.

The [verification record](../../../VERIFY-187.md#tranche-69-literal-windows-and-quotient-bits)
lists the checks for the two-term prefix and the optional continuation.
Even a successful grouped run leaves the full individual traversal
unobserved.

## Observing every occurrence of selected words

Tranche 70 addresses a limitation of polling at group boundaries.
For example, a division row starts by reading a factor bit. Its
quotient write occurs only after the comparison scan. Testing just
the first word of a group of rows could miss every such write.

The new [test](HasseActionEvents.lean) looks at the word of every
band in the proposed group. The lengths may change from row to row.
The words do not. A group passes only if all its bands fail the
selection predicate. Otherwise the [observer](HasseEventScan.lean)
discards the proposal, executes one instruction on the original
stacks and tests the word of that instruction. It records each hit
with its zero-based position. This also works at [stops chosen by
the live label](HasseEventStop.lean).

The [invariant](HasseEventJournal.lean) concatenates the events so
far with the selection from the remaining list of compiled steps.
This gives the same list as selecting from the entire single-step
run. [Recorder.observe](HassePairedEvents.lean) can interleave
literal ranges without losing hits or recording one twice.
[Recorder.finish](HasseEventHalt.lean) issues each remaining
instruction through the first halt. The proposed equality covers
arbitrary inputs and predicates. It assumes no expected positions,
counts or output bits.

The [Python run](check_paired_events.py) selected the eleven words
occurring fewer than 100,000 times each in the previous full tally.
It issued all 76,949 occurrences individually. In each division
the proper dividend prefixes are smaller than the divisor. Python
groups those rows, then executes the last row on the remaining
dividend bit and current remainder. It recorded the failed operand
read and the push of one together, at all 50 predicted positions.

| Literal range on the empty input | Instructions |
| --- | ---: |
| Header through the scale builder | 1,092,163 |
| Mask reader through the first zero digit | 5,494 |
| Reconstruction setup and 50 outer tests, 19 steps each | 969 |
| Return to the caller through halt | 94 |

The ranges include 1,845 selected events. The union therefore has
$1{,}098{,}720+76{,}949-1{,}845=1{,}173{,}824$ distinct positions.
The 13-step suffix from tranche 69 lies inside the last range.
Most of the 54,806,021,878,359,603,266,699,481,585,837,885 steps
remain grouped. The [verification record](../../../VERIFY-187.md#tranche-70-observing-every-occurrence-of-selected-words)
specifies the ordered comparisons and pending bakkie checks.

## Indexing the full paired run

The continuation of tranche 70 asks for the action word at any
absolute position, even if it occurs many times in the same scan.
The [Lean source](HasseTileIndex.lean) bisects on the number of
instructions before a row. If that number equals the requested
position, the search moves right. This skips empty rows. Once the
row is known, a search through its runs recovers the word. The
formula for each run sums an arithmetic progression when both
lengths at the endpoints are nonnegative.

[Queries](HasseTileQueries.lean) records how many steps to skip
before each answer. It carries unfinished requests into the next
group. The [proposed correspondence](HassePairedQueries.lean)
identifies its final answers and unserved requests with those of
a callback on every instruction from header to halt. A single
request agrees with the word obtained by issuing the instruction
at that position. Asking for consecutive positions through halt
would require storage for the entire output.

The [Python index](check_paired_index.py) keeps short stretches
literally, alternates grouped loop tests and bodies, and retains
the width builder's own index. A [column query](check_column_index.py)
uses the live operands. It obtains the current row from the factor
prefix and counts backward on a rewind. The index matched all
1,173,824 positions of the earlier check.

For the empty input, let $W=2{,}329{,}680{,}994{,}297{,}496$. The
[scan check](check_paired_scans.py) takes the positions

$$
\left\lfloor W^2/3\right\rfloor+\left\lfloor W/5\right\rfloor+jW^2
$$

from the header until halt. Python checked the following coverage
against the recorded first dispatch of each pass. A pass includes
$W$ rows. Probes of different scans can lie on different rows.

| Wide arithmetic after the width builder | Calls | Probes per call | Positions issued individually |
| --- | ---: | ---: | ---: |
| Sample division | 49 | 4 | 3,528 |
| Reconstruction product | 4,949 | 2 | 178,164 |
| Final division | 1 | 4 | 72 |

At each probe the [replay](check_scan_replay.py) starts from
a calculated row. It issues one instruction inside the scan and
17 around its failed read. These 181,764 positions are disjoint
from the earlier ranges and selected events. All match the index.
The combined coverage is 1,355,588 individual instructions.

The [Lean driver](../../../lean/HasseCoverChecks.lean) uses the
live checkpoint throughout. It [compares](HasseRecorderIndex.lean)
a lookup 4,096 steps inside a proposed group with a literal issue,
then uses the tape height to position the [17-step window](HasseScanWindow.lean).
At phase changes it [moves the arithmetic registers](HasseRecorderFile.lean)
to the front of the file to shorten repeated lookups. The
[verification record](../../../VERIFY-187.md#tranche-70-continuation-indexing-the-paired-run)
describes the checks still pending on bakkie. Even a successful
run would leave most individual positions unobserved.

## Compiled steps and final arithmetic rows

At a given control label the action word specifies a path of
addressed stack operations. Read the [path backwards](HasseStepFront.lean)
to obtain the initial bits it needs. A successful read prepends
its bit to the required list for its stack. A push takes the tail
of that list, since the next read of this bit obtains it locally.
An empty test adds no bit. For example, a push and two successful
pops from one stack expose just one initial bit.

The proposed [suffix lemma](HasseStepSuffix.lean) starts with a
path observed on the full stacks. Trimming the stacks anywhere
below the required bits preserves the actions and exit label.
The removed suffixes must be reattached to the same stacks after
the instruction. A failed read on a trimmed stack alone would be
insufficient evidence that the original stack was empty.

For [individual steps](HasseAffineStep.lean) the program uses the
packed traversal to discover the path. The [compiled step](HasseFrontStep.lean)
then supplies both the next label and the new bits above each
[unchanged suffix](HasseFrontWrite.lean). For a [repeated instruction](HasseFrontIssue.lean)
the label and path are the same across the band. One compiled
transition supplies the return label. The packed operations still
check the reads and apply the writes with their full multiplicities.
[inspect_compiled](HassePairedFront.lean) proposes the pointwise
correspondence from the header through the transition into halt.

The [last-row observer](HasseConstantSpan.lean) begins at the
last successful factor test. For a product it reads a forward
scan and a rewind. Division first compares and rewinds, then
subtracts and rewinds. The observer includes the final failed
factor test. Each [recorded passage](HasseStepPassage.lean) gives
the words in order at every position, including the interiors of
two constant runs per scan pair.

At width $W$, find the first run longer than $W/2$ in the operand
and the accumulator. Let $b$ be four plus the larger number of bits
before those runs. In both directions the driver issues the low
$b$ columns and the four highest columns individually. Each middle
of length $W-b-4$ must pass a separate check for one repeated
instruction returning to its own label. The group cannot contain
any selected event.

[Python](check_last_rows.py) starts each final row with the
indexed operands and a calculated accumulator. For signed factors
$x,y$ the low part comes from $d=\lfloor x/2\rfloor y$.
A negative $x$ contributes another $2^{W-1}y$ in the unsigned
prefix product, changing the highest bit precisely for odd $y$.
For the divisions, $x=y>0$ and every proper prefix is smaller
than $y$. The initial remainder is $\lfloor x/2\rfloor$ and
all earlier quotient bits are zero.

| Empty input | Final rows | Individual instructions | Previously seen | Distinct total including tranche 70 |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 251 | 45,194 | 49 | 1,157,417 |
| Halt | 4,999 | 2,246,780 | 50 | 3,602,318 |

The overlaps are exactly the quotient-one writes. The full set
of final rows also contains 23,525,118,680,413,887,924 instructions
in constant runs. These are excluded from the individual totals.
The [Lean driver](../../../lean/HasseCoverChecks.lean) would reach
each final row on the live stacks after the earlier scan probes.
The [verification record](../../../VERIFY-187.md#tranche-71-compiled-steps-and-final-arithmetic-rows)
lists the pending bakkie checks.

## Replaying words on independent stacks

Suppose an instruction reads the same stack twice and its first read
gets a one. For the second read to fail, the stack must contain exactly
that one bit. Cutting a longer stack to one bit would make the second
read fail spuriously. In contrast, if both reads succeed, the rest of
the stack can be arbitrary.

The proposed [guard](HasseStepGuard.lean) works for any mixture of
pushes and reads, including several on the same stack. At the current
label the [decoder](HasseWordPath.lean) uses the digits of a proposed
word to recover the stack addresses. It requires that re-encoding the
path yields the original word and that the instruction actually takes
that path on its minimal prefixes. The [live check](HassePackedGuard.lean)
then compares the prefixes against the compressed stacks. Every stack
with a failed read must end at its prefix. All other tails are preserved.

[Reissue](HasseWordReplay.lean) applies the compiled step on those
prefixes and installs its result above the untouched tails. The
proposed [acceptance theorem](HassePairedSupply.lean) says that a
sequence takes the machine from a reached checkpoint to its first halt
exactly when it is the whole remaining sequence of action words.
It applies at the input header as well.

The [streaming version](HasseTileReplay.lean) walks the bands of each
row with two counters. It checks each copy separately, even inside a
constant run. The [two executions](HassePairedTileReplay.lean) start
from the same input. Only the compressed words pass from one to the
other. The second interpreter obtains no stack, label, subtotal or
clock from the first. The proposed conclusion includes both halts,
equality of the full terminal stores, the count, elapsed steps, word
frequencies and the result of counting runs one transition at a time.
The second interpreter avoids storing the full log. The number of
instructions it must issue remains prohibitive even on zero labels.

### Counting changes of word

The sequences `6 6 7 7 6` and `6 7 6 7 6` have equal lengths,
endpoints and frequencies but have three and five runs respectively.
The [counter](HasseWordRuns.lean) starts a run at the first word and
at each change thereafter. In an [affine tile](HasseTileRuns.lean)
whose bands have positive lengths throughout, one copy of each band
word suffices to count changes inside a row. For the first row the
incoming word is the previous tile’s last word. For every further row
it is the last word of this row pattern. The [tally](HassePairedWordRuns.lean)
carries that information through literal steps, grouped steps and pauses.

[Python](check_word_runs.py) instead compares neighboring bits of the
operand, old accumulator and new accumulator. A change of any of the
three bits changes the forward word. On a rewind only the operand and
new accumulator matter. A split in a negative product requires a
separate comparison across the split. The final failed dispatch and
the last failed rewind both give 5 and belong to one run.

| Empty-input stop | Maximal runs | First word | Last word | Additional individual positions | Distinct positions |
| --- | ---: | ---: | ---: | ---: | ---: |
| All 49 records | 4,000,062,289,176,847,217 | 6 | 9 | — | — |
| Two terms | 13,908,195,557,925,668,380 | 6 | 5 | 153,600 | 1,311,017 |
| First halt | 625,957,327,019,178,971,757 | 6 | 5 | 2,585,088 | 6,187,406 |

The [new ranges](check_paired_scans.py) start 256 steps before each
of the earlier interior scan probes and end just before the probe.
Python starts from calculated row states, issues the instructions
individually and compares all six tapes and the label with a grouped
seek. The [Lean driver](../../../lean/HasseCoverChecks.lean) would
start from the live file, check each predicted word and resume from
the resulting stacks. It exercises a complete streamed replay only
on small arithmetic examples. The [verification record](../../../VERIFY-187.md#tranche-72-replaying-words-on-independent-stacks)
lists the pending checks. A run count alone cannot identify the
entire ordered sequence.

## Checking whole rows on separate stacks

A single action word can describe a million consecutive instructions
at one label. If the label changes after the first instruction,
repeating that instruction would be unsound. The proposed [band
reader](HasseGuidedBand.lean) checks the return label and requires
distinct stack addresses for a repeated instruction. It decodes the
word against the current stacks. The packed handler has to produce
the same path for every copy, including failed reads.

Suppose a band has length $a+di$ on row $i$ for $0\le i\le m$.
Checking positivity at both endpoints ensures that the band occurs
on every row. A successful pop of a whole band has to exhaust the
leading run throughout the family or leave a positive remainder
throughout. A change from one case to the other requires a different
grouping. The [row check](HasseGuidedRow.lean) applies these tests in
order. It checks that the complete resulting file is the proposed
initial file with every length shifted from $i$ to $i+1$.

The [producer](HasseGuidedOffer.lean) supplies the tile and a tag
distinguishing a single fallback instruction, a flat band and a loop.
The loop tag includes a search depth for finding the first return.
The [receiver](HasseGuidedTile.lean) computes that return on its own
stacks and uses the differences to propose the slopes. It checks the
initial file at zero and the shift on every stack. Only then does it
resume at row $m+1$. A rejection persists through all later packets.

The proposed [streaming computation](HassePairedPackets.lean) starts
both executions at the input header. Its [agreement theorem](HassePacketRecord.lean)
retains the original recorder’s tile boundaries. All accepted bands
have positive endpoint lengths, so the [tally](HasseGuidedStream.lean)
can use the arithmetic sum and the row pattern even on an enormous
family. For any complete accepted stream, [single-step replay](HasseGuidedWatch.lean)
would deliver both configurations to every callback in precisely
the order of the original walk. The [paired statement](HassePairedGuided.lean)
includes halt and the exact encoded output. Executing the grouped
checker does not itself issue all those callbacks.

### First rows on the empty input

[Python](check_first_rows.py) takes each wide arithmetic pass from
the positional index and starts with its two operands, a zero
accumulator and empty scratch. On the first row a negative factor
copies the operand into the accumulator. A nonnegative factor leaves
zero. The divisions start with a zero dividend bit and write a zero
quotient bit. The [six-tape reader](check_guided.py) checks every
proposed action word, the return label and all six resulting tapes.

Let $b$ count the bits below the sign extension of the second operand.
In each scan direction the reader issues the lowest
$1024\lceil(b+4)/1024\rceil$ columns, the highest four and the
failed read separately. It issues the initial factor test once.
The two long interiors per scan pair use constant bands. Their
positions are excluded from the individual totals.

| Stop | First rows | Added individual positions | Grouped positions in first rows | Distinct individual positions to date |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 251 | 617,651 | 1,397,808,596,577,880,800 | 1,928,668 |
| First halt | 4,999 | 10,782,913 | 23,525,118,680,405,346,792 | 16,970,319 |

The coverage check excludes the earlier literal windows, selected
events, scan probes with their approaches and final rows. The [Lean
driver](../../../lean/HasseCoverChecks.lean) would recover the first
dispatch from a probe and reach it from the preceding live checkpoint.
The [verification record](../../../VERIFY-187.md#tranche-73-checking-whole-rows-on-separate-stacks)
lists the pending bakkie checks.

## Direct access to both configurations

The earlier index gives the action word at a requested position.
To inspect the private stacks as well, the new [row collector](HasseRowView.lean)
saves the current label and the affine stack file at the start of
each band. A single file describes every row of the family. The
[proposed proof](HasseTileView.lean) checks the links from one band
to the next and across rows. Removing these additional fields
recovers the original recorder's tile boundaries and words.

Suppose a band has $a+di$ copies on row $i$. Its first $r$ rows
contain $r(2a+(r-1)d)/2$ instructions. Summing over the bands gives
the cost before row $r$. The [lookup](HasseViewIndex.lean) skips
whole tiles by their lengths, bisects the row range using these sums
and subtracts band sizes to locate the column $j$ within one band.
Positive endpoint lengths justify the formula at every bisection cut.

The [packed computation](HassePackedPower.lean) evaluates the saved
file at row $i$. Each pop in a repeated instruction removes $j$
bits from its tape, with an empty tape remaining empty. Each push adds
a block of $j$ copies. The [path proof](HassePathPower.lean) uses
distinct addresses to commute these edits across copies. When a
single instruction touches a key twice, its only valid column is
zero. The [query](HasseBandView.lean) now issues the instruction at
the reconstructed source and returns both files and the action path.

The [proposed paired theorem](HassePairedViews.lean) gives one index
for all positions. It also permits consumers to [process a tile at a
time](HasseViewDrive.lean). A [local query](HasseRecorderView.lean)
after a pause agrees with the full index at the corresponding absolute
position, even when the two searches choose different groupings.
There is no measured bound on the storage for retaining every file.

### Checking the approach to each scan probe

For a probe at $p$ the [Python interpreter](check_scan_replay.py)
starts at a calculated arithmetic row and reaches $p-4096$ in groups.
It issues every instruction from there to $p-257$ individually.
The earlier check covered $p-256$ through $p$ and a window around
the next failed read. The [coverage test](check_paired_scans.py)
places the new intervals strictly inside intermediate rows and
excludes the older windows and selected events.

| Stop | Probes | Additional positions | Distinct individual positions to date |
| --- | ---: | ---: | ---: |
| Two terms | 600 | 2,304,000 | 4,232,668 |
| First halt | 10,098 | 38,776,320 | 55,746,639 |

In [separate tests](check_band_states.py) both configurations matched
at all 627,794 instructions of 2,004 small arithmetic examples. At
the original width four arithmetic passes gave 40 matching hits and
four correct misses. These tests add no positions to the table.

The [Lean driver](../../../lean/HasseCoverChecks.lean) would resume
from each observed first row, compare its live stacks with the
speculative seek and check the indexed configurations at $p-257$
and $p$. In full mode it would also read the 94 caller steps in
reverse order. The [verification record](../../../VERIFY-187.md#tranche-74-direct-access-to-both-configurations)
lists pending checks. A pointwise specification alone gives no
execution receipt for issuing every instruction individually.

## Selecting stack operations by rank

An action word records which bits a step reads and writes. It omits
the stack names. A forward column and a rewind can have identical
words. To tell them apart, [pair each word with its control label](HasseViewTags.lean)
and follow the branches of the instruction tree. This recovers the
ordered addresses, including keys on which a read failed. The
[proposed observer](HassePairedTags.lean) assigns a natural number
to each label and addressed path. It preserves the affine lengths
of the bands and counts even the steps to which it assigns zero.

Suppose we want occurrence $j$ of a particular tag, numbered from
zero. Filter the bands by that tag. The [vertical search](HasseTileSelect.lean)
bisects the row range using the areas of the filtered bands.
Within the row, the [horizontal search](HasseRowSelect.lean) skips
every band that fails the test and subtracts matching lengths from
the remaining rank. To obtain the original step number it adds the
lengths of **all** preceding bands and rows. A missing tag has no
occurrence even at rank zero.

The proposed [correspondence](HassePairedSelect.lean) gives a unique
rank for every matching absolute position and identifies the compiled
transition there. A [streaming survey](HasseTagSurvey.lean) keeps
one tally and one search state per request. It uses the increase
in each tag count to skip whole tiles. Only a hit needs a row search.
A zero count for a violation tag would exclude that violation at
every step of the single-step log.

The [transfer check](HasseColumnTags.lean) distinguishes the sample
unit and the Lagrange unit. Each uses one set of four stack addresses
in the forward direction and the reverse transfer on rewind. The
operand bit must survive both directions. The rewind must also copy
the result bit. The [Python predictions](check_address_tags.py)
use the recorded wiring and dispatch positions. At width
$W=2{,}329{,}680{,}994{,}297{,}496$, the 49 sample divisions give
$98W^2$ columns in each direction. The 4,949 products and one final
division give $4951W^2$ per direction. Failed reads separate successive
scans, so the predicted number of runs of equal tags, including the
other steps, is $1+2\cdot10098W$. The Lean execution of this check
is pending.

### Joining the last two arithmetic rows

For a negative factor $x$, after consuming all but two bits, the
unsigned prefix is $2^{W-2}+\lfloor x/4\rfloor$. Multiplying by
$y$ changes only the two highest bits relative to
$\lfloor x/4\rfloor y$ modulo $2^W$. The [Python replay](check_penultimate_rows.py)
starts with this calculated accumulator. In a division of $x$ by
itself the prefix is still smaller than the divisor, so the quotient
stack contains $W-2$ zeros. The reader issues the significant low
columns, the four high columns and the boundary tests individually.
It checks the constant interiors in groups. On return, all six tapes
must equal the calculated last-row inputs.

| Stop | Penultimate rows | New individual positions | Distinct individual positions to date |
| --- | ---: | ---: | ---: |
| Two terms | 251 | 44,575 | 4,277,243 |
| First halt | 4,999 | 2,232,497 | 57,979,136 |

The [Lean driver](../../../lean/HasseCoverChecks.lean) would reach
the penultimate dispatch on the live stacks and continue into the
last row. The [verification record](../../../VERIFY-187.md#tranche-75-selecting-stack-operations-by-rank)
distinguishes these pending checks from the Python replays.

### Checking transfer order

The four transfer classes distinguish sample and Lagrange scans in
each direction. Let $z$ be 1 for the sample unit and 3 for the
Lagrange unit. Write $a^m$ for $m$ copies of tag $a$. After the
initial dispatch tagged 0, a row contains the sequence
$z^W,0,(z+1)^W,0$ once for multiplication and twice for division.
The zeros after scans are failed reads. Each pass has $W$ rows.
The failed dispatch at its end begins the gap before the next pass.

The [matcher](HasseTagMatch.lean) can consume part of a run or
several copies of a complete row. The length of a run of equal
bits can change between rows even though the transfer always uses
the same stacks. [Adding lengths](HasseTagPattern.lean) of adjacent
bands with the same tag can cancel these changes. A mixed row must
then have constant lengths and match the schedule exactly. An
unsupported grouping fails the check. On success the proposed
[correspondence](HasseOrderedSurvey.lean) identifies every tag with
the class of the compiled step at that position. It leaves the
digits and unexamined stack suffixes unspecified within each class.

In full mode the [driver](../../../lean/HasseCoverChecks.lean)
derives the pass boundaries and directions from the first probe of
each pass. A [fresh producer](HasseGuidedViews.lean) supplies both
the independent packet reader and the survey from the header.
[Python](check_tag_pattern.py) predicts the 4,999 passes and final
gap from the dispatch clocks and register wiring. The paired match
still awaits execution on bakkie.

### Individual coverage at scan boundaries

The [Python replay](check_scan_replay.py) issues 4,096 instructions
on each side of a sampled failed read and the read itself. It
checks each action by position and compares the control and six
tapes at the end with a separate grouped execution. Some starting
states are calculated. The [Lean observer](HasseScanBoundary.lean)
would reach each window from the live stacks. The earlier 17 central
positions count only once, leaving 8,176 new positions per window.

| Stop | Windows | New positions | Distinct individual total | Gaps |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 600 | 4,905,600 | 9,182,843 | 7,037 |
| First halt | 10,098 | 82,561,248 | 140,540,384 | 113,347 |

The second row includes the first. The [proposed counter](HasseIssuedRanges.lean)
sorts the observed intervals and selected single steps by starting
position. It adds only the part of each interval beyond the largest
previous endpoint. The [coverage criterion](HassePairedCoverage.lean)
relates equality with the halt time to membership of every compiled
step in this union. It assumes the observer supplies the actual
intervals. A [separate Python sweep](check_issued_ranges.py) counts
the gaps by tracking the number of active intervals. The first gap
starts at position 1,092,163, counting from zero. The
[verification record](../../../VERIFY-187.md#tranche-76-transfer-order-and-individual-coverage)
lists the remaining checks.

## Replaying missing intervals

Two adjacent windows can be merged. An empty window inside a gap
must leave that gap intact. The proposed [complement](HasseMissingRanges.lean)
sorts the intervals, ignores empty ones and emits the maximal uncovered
intervals in order. The [selection rule](HasseGapSelection.lean)
can keep any subset. A [fresh cursor](HasseGapReplay.lean) starts
at the header, travels in groups between selected intervals and
issues each instruction within them separately. The recorded starts
and lengths determine the intervals it actually visited.

The [prefix check](HassePairedGaps.lean) uses only the events recorded
by the stop. It describes which positions remain outside the supplied
windows, selected events and newly issued intervals. A supplied window
alone gives no evidence that an instruction was executed. To check the
windows themselves, [another pass](HasseWindowLedger.lean) issues every
instruction between gaps. The proposed [split_complete](HasseSplitObservation.lean)
first obtains the time by running to halt, then divides complete pairs of
equal-length blocks between two passes. The first pass also takes any
trailing partial pair. The statement requires both runs to halt with
the count and assigns the word of each compiled step to exactly one
pass. Storing all those words would take space linear in the run length.
The [driver](../../../lean/HasseCoverChecks.lean) uses this division on
a finite prefix only.

On the empty input [Python](check_gap_replay.py) filled every gap of
length at most 1,024 and checked the words against the indexed path.
The first such gap contained two reads with code 5. The following
code 9 was already covered. The [width interpreter](check_width_ledger.py)
checked those three steps again as part of the 530,271-step setup.
It then issued 128 square rows of 132,569 steps each, comparing every
action word and checking ten register heights at all 129 row boundaries.
This extended the continuous prefix from 1,092,166 to 18,591,266 steps.

| Stop | Short gaps filled | Steps in short gaps | Further width steps | Distinct individual total | Gaps left |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two terms | 200 | 434 | 17,499,100 | 26,682,377 | 6,837 |
| First halt | 40,311 | 105,668 | 17,499,100 | 158,145,152 | 73,036 |

The second row includes the first. These are unions of individually
checked positions, including earlier windows from calculated states.
After tranche 77 the first gap was $[18591266,10774805354764982)$, counting
from zero. The [verification record](../../../VERIFY-187.md#tranche-77-replaying-missing-intervals)
gives the full residual counts and pending Lean checks.

## Streaming individual observations

[Two live cursors](HasseTandem.lean) start at the header. One issues
the instructions in the next block individually and the other advances
in groups. At the boundary they swap roles and pass on one accumulator.
The proposed [continuation](HasseTandemHalt.lean) allows the observer
to choose the next block size from earlier results. It stops at the
first halt, even inside a block. Its specification includes callbacks
that depend on both configurations and the entire order of the steps.

For a proposed word at each position, the [comparison](HasseFirstMismatch.lean)
keeps a counter and a flag. On the first discrepancy the counter freezes
at that address. Both executions still advance. The proposed [acceptance
criterion](HasseTandemCheck.lean) requires the correct stopping time and
the exact word of every compiled transition. For the unary width builder
on antichains, [an independent index](HasseTandemWidth.lean) supplies
predictions for any subinterval.

A [tile](HasseTandemTile.lean) describes a sequence of rows whose run
lengths are affine functions of the row index. The proposed [online
check](HasseTandemRun.lean) takes each tile from a separate grouped
execution. One cursor issues the instructions in the tile and checks
their words by position. The other executes across the same distance.
The proposed theorem says that all three executions halt with the count.
The check needs no stored log or advance knowledge of the halt time.
It still takes at least one individual dispatch per transition.
The [Lean driver](../../../lean/HasseCoverChecks.lean) exercises short
sections only. All these Lean claims await verification.

### Empty-input width instructions

[Python](check_width_stream.py) reads the unary program and passes its
label table to [Node](check_width_stream.js). The interpreter follows
the current label and the ten register heights. It compares each word
as it executes and checks the heights at every product row boundary.
Python checks the returned counts, control labels and heights against
the [width index](check_width_route.py). With $m=66283$ the square
has $m$ rows and the cube has $m^2$ rows. Each row costs $2m+3$ steps.

| Section | First position | Exclusive end | Individual steps |
| --- | ---: | ---: | ---: |
| Setup, square, restoration and first $m$ cube rows | 1,092,163 | 17,575,830,773 | 17,574,738,610 |
| Last $m$ cube rows and restoration | 582,433,430,571,360 | 582,446,611,078,478 | 13,180,507,118 |
| Five final drains | 10,774,800,961,130,038 | 10,774,805,354,764,982 | 4,393,634,944 |

The first section uses the state reached after scale preparation.
The other two use calculated states. The earlier checks overlap the
first section by 17,499,103 positions. The union gains 35,131,381,569
distinct positions. Two gaps replace the previous first gap, covering
the middle cube rows and the three doublings. Every later gap is unchanged.

| Stop | Distinct individual total | First missing position | Gaps left |
| --- | ---: | ---: | ---: |
| Two terms | 35,158,063,946 | 17,575,830,773 | 6,838 |
| First halt | 35,289,526,721 | 17,575,830,773 | 73,037 |

The second row includes the first. The [verification record](../../../VERIFY-187.md#tranche-78-streaming-individual-observations)
separates the standalone width observations from the smaller Lean driver
checks and lists the remaining obligations.

## Grouped execution and individual checks

The [standalone Lean driver](../../../lean/HasseCoverHalt.lean) starts
the paired program at the empty input delimiter. It supplies no clock,
samples or observation positions. The proposed [projection](HasseSoloRun.lean)
identifies the final control label, packed file and full tally with those
of the producer in the two-execution check. Only the proof needs the
second file. In full mode the verification script records this result
separately before it begins the much longer window checks.

Earlier [packet completeness](HassePacketRecord.lean) allowed choosing
an encoding for a given word sequence. A particular encoding could still
fail because its guide did not describe a loop the reader recognized.
The new [reader](HassePacketFallback.lean) tries the guide on the live
file. If it fails, the reader retries that tile from the same state,
issuing the supplied words individually. Rejection of an individual
word persists. For example, a span of sizes 0 and 1 contributes just
one word even though the strict reader requires positive sizes.

The proposed [acceptance criterion](HassePacketExact.lean) applies to
each fixed submission. At every cut it specifies the exact unconsumed
suffix. The [comparison with the two cursors](HassePacketTandem.lean)
also identifies the program counter, every stack and the number of runs
of identical words. The [recorder's own packets](HasseSoloObservation.lean)
would pass the strict test at every cut. They need no retry. These
results would establish what the individual checker returns. The
grouped execution itself skips individual dispatches.

### The twelve width packets

For $m=66283$ the empty input uses three unary products with row counts
$m,m,m^2$ and row widths $1,m,m$. Each row starts by moving a mark to
the saved counter. It copies the second factor and restores it, with
a failed read after each transfer. The first row opens the saved
counter and result tapes. The last empties the loop counter. The
[submission](HasseWidthPackets.lean) isolates these two rows and checks
the interior as one family. The last packet of each product includes
restoration. Three other packets cover setup, the copy between the
first two products, and all three doublings and five drains.

In [Python](check_width_packets.py) the first and last rows of a family
take the same branches on the parsed instructions. A successful transfer
of $b$ marks needs source height at least $b$. A failed read needs
height zero. Both tests persist between the two endpoints because the
heights are affine in the row index. Every packet starts on the preceding
one's actual output. This grouped check covered all 10,774,805,353,672,819
width steps in 101 bands. The proposed [Lean test](HasseWidthPacketCheck.lean)
would compare any such window with the independent packed route.

### Individual coverage

The [Node interpreter](check_width_stream.js) kept the active heights
in local variables during each transfer. It tested the source and
checked the action word after each unit change. One window starting at
1,092,163 continued through 1,060,528 cube rows without a restart.
The [union calculation](check_width_stream.py) retains both later
windows from calculated states. The grouped checks add no positions
to this total.

| Stop | Additional individual positions | Distinct total | First missing position | Gaps left |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 131,806,065,405 | 166,964,129,351 | 149,381,896,178 | 6,838 |
| First halt | 131,806,065,405 | 167,095,592,126 | 149,381,896,178 | 73,037 |

The [verification record](../../../VERIFY-187.md#tranche-79-grouped-execution-and-individual-checks)
gives the remaining intervals and coordinator checks. All new Lean
results and the updated paper source await verification on bakkie.

## Indexed execution and width coverage

**Tranche 80 is PARTIAL, UNVERIFIED.** Consider the original controller
when the greedy core is empty. Put $m=66283$ and $x=m(n+1)$.
The [submission](HasseWidthSubmission.lean) uses only $n$. It copies
$n$ marks, pushes one and builds $x$, $x^2$ and $x^3$. The three
products have $m,x,x^2$ rows of widths $n+1,x,x$. Three doublings
give the final width $8x^3$. Five drains clear the scratch registers.
At $n=0$ the first copy consists of two failed reads and the submission
reduces to the previous twelve packets.

### From the packed route to a word

The proposed [local proof](HasseRouteWords.lean) tracks the action
word at each instruction under renaming, changes of jump address and
sequential composition. The [row calculation](HasseRowWords.lean)
uses division by the row duration to locate the test or body step.
Each [product](HasseProductWords.lean) includes the last failed test
and restoration of the counter. The [embedding](HasseWidthWords.lean)
keeps the live caller's other stacks. Comparing this list with the
packet expansion would discharge the word equality left in
[plan_iff](HasseWidthPacketCheck.lean).

The proposed [checked_width](HasseWidthAcceptance.lean) starts two
cursors at the header and seeks the width boundary. Both the reader
with retries and the individual checker would accept the prescribed
packets and reach the same configuration, time and run count. A
single word request skips whole packets and locates a row by bisection.
It needs no live file. Strict acceptance without retries for every
input size is still open.

### An index for a submitted interval

On strict success the [reader](HassePacketViews.lean) saves the inputs
of the submitted bands. A [lookup](HassePacketLookup.lean) recovers a
compiled step using these inputs. If a guide fails, the [fallback](HasseWindowIndex.lean)
checks the entire submission with retries before releasing an index.
A request on this path can require a new search from the interval entry.
A bad continuation invalidates the entire index, including earlier
offsets. An accepted empty submission misses everywhere.

The proposed [indexed_halt_iff](HasseIndexedHalt.lean) characterizes
the submissions that yield an index through the first halt. Their
expanded words must equal the ordered actions of the original execution.
The result includes the count, all bin frequencies, the number of runs,
the clock and the compiled step at every valid offset. This statement
does not assert that anyone issued all those instructions individually.

### Checks on the original width program

[Python](check_width_packets.py) checked the twelve packets in groups
for $0\le n\le5$ at the original scale. It compared 405 word lookups
with instructions at calculated states. The [Lean driver](../../../lean/HasseCoverChecks.lean)
would also compare the saved index at 74 positions on the empty input,
including both sides and the interior of each remaining width gap.
Neither grouped checks nor isolated probes enter the coverage table.

[Node](check_width_stream.js) issued 289,973,940,447 instructions from
width entry at 1,092,163 through the first 2,121,056 cube rows. It
saved the two earlier stopping states in the same execution.
[Python](check_width_stream.py) compared their labels, clocks and
all ten heights, then counted the union with the earlier intervals.
Only the first gap shrank.

| Stop | Added since tranche 79 | Distinct individual positions | First missing position | Gaps left |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 140,593,136,432 | 307,557,265,783 | 289,975,032,610 | 6,838 |
| First halt | 140,593,136,432 | 307,688,728,558 | 289,975,032,610 | 73,037 |

The [verification record](../../../VERIFY-187.md#tranche-80-indexed-execution-and-width-coverage)
gives the exact missing intervals in this stage and the outstanding
Lean and PDF checks on bakkie.

## Strict slices and cube coverage

**Tranche 81 is PARTIAL, UNVERIFIED.** A packet specifies an action
sequence, together with a guide for the reader. The previous index
could fall back to seeking from the start of the interval when the
strict reader could not follow a guide. The new [producer](HasseBoundedOffer.lean)
chooses a packet that fits the remaining instruction budget before it
sends the guide. If the usual jump crosses the cut, it tries fewer
whole rows, a shorter band and finally one instruction.

### Checking an interval without a retry

The proposed [strict slice](HasseStrictSlice.lean) stops after the
requested number of steps or at first halt. Its proof applies at an
arbitrary live file. [Repacking](HasseStrictRepack.lean) uses the
duration of a submission and this file. An exact comparison of the
new and old words would succeed precisely when the previous reader
with retries accepts. This comparison can still take one lookup per
position. The [new index](HasseStrictIndex.lean) would recover every
compiled step using the saved bands of the regenerated packets.

For an [empty greedy core](HasseStrictWidth.lean) the new packets
would give exactly the words of the twelve packets fixed by $n$.
The [Python calculation](check_width_polynomials.py) checks the local
unary guards of those original packets at $n=0$, $n=1$ and $n=2+t$
for arbitrary natural $t$. Within each cycle each register height is
affine in the row index. At the first and last rows each tested height
must be identically zero or have nonnegative coefficients in $t$ and
a positive constant term. The support must agree after each band.
All three cycles returned to their own labels after five bands.
The duration polynomial matched the parsed width cost.

The full program skips some labels when testing for a return. The
proposed [label proof](HasseWidthMatch.lean) shows why this would
miss no return inside width construction. The width code contains
no routine call. The comparison recognizes every local label, and
placing the code inside the controller preserves that comparison.
For any two positions the proposed strict index would give the same
return test as the local route. Strict acceptance of all twelve
unchanged guides on the live Lean files remains open.

### Independent intervals

The proposed [streaming checker](HasseStreamWindows.lean) starts at
the header for each window. It counts a position once in the union
even if multiple windows check it. [Checking the complement](HasseStreamGaps.lean)
would reject a wrong prediction anywhere before the stop.
[observeRanges](HasseStrictObservation.lean) obtains the stop and the
predictions from grouped runs, then compares each individual action
in the union and in each gap. This can require a large packet index.
The proof concerns what the checker would return. Individual observation
through halt remains open.

### Closing the first gap

On the empty input the two earlier cube windows left rows
$2{,}121{,}056$ through $4{,}393{,}369{,}805$ unchecked. Each row
starts with a transfer from the counter. It copies 66,283 true bits
and restores them, with a failed read at the end of each loop. Thus
the 4,391,248,750 rows contain 582,143,455,538,750 instructions.

[Python](check_cube_rows.py) divided that interval into 256 adjacent
slices. It gave the [C interpreter](check_cube_rows.c) three parsed
instructions and the entry label and heights for each slice. One bit
of an AVX2 register represents one row. The interpreter checks the
counter by height. For every copy and restore it reads and checks
a bit per live row, then writes it to the other stack. It checks all
ten heights at the entry and exit of every row. Only live rows count
in a short final group. These observations start from calculated
states. The earlier Node execution ran from width entry at 1,092,163
to position 289,975,032,610.

The [proposed interval proof](HasseAdjacentChecks.lean) gives the
unique slice at each covered position. [Cube.checked](HasseCubeCoverage.lean)
specializes Lean's individual comparison to the same boundaries.
It does not verify the native program. The only gap left in the width
stage comprises the three doublings, from 582,446,611,078,478 up to
but excluding 10,774,800,961,130,038.

| Stop | New positions | Distinct positions | First missing position | Gaps left |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 582,143,455,538,750 | 582,451,012,804,533 | 582,446,611,078,478 | 6,837 |
| First halt | 582,143,455,538,750 | 582,451,144,267,308 | 582,446,611,078,478 | 73,036 |

The second row includes the first. The [verification record](../../../VERIFY-187.md#tranche-81-strict-slices-and-cube-coverage)
describes the tests, the outstanding Lean run and the pending PDF rebuild.

## Unchanged guides and doubling coverage

**Tranche 82 is PARTIAL, UNVERIFIED.** An empty tape can be absent
or already have a key. The affine predictor zips two ordered lists
of tapes. Even when the interpreted stacks agree, a missing key can
change which tapes it pairs. [Seeking from the header](HasseFrozenReach.lean)
would give unique keys, constant positive spans and alternating
blocks on the work tapes. A nonempty unary work tape must then
consist of a single block.

The [product proof](HasseGuideProduct.lean) first installs all
five keys in the order determined by the actual writes. With
counter height $m+3$ and row width $w>0$, this leaves heights
$(m+2,1,w)$ on the counter, saved stack and destination. Each
[return in five bands](HasseGuideTurn.lean) changes these by
$(-1,1,w)$. At row $0\le i\le m$ the residual counter still has
$m+1-i>0$ marks. The [cycle check](HasseGuideCycle.lean) verifies
the seed and the shift of the entire ordered file and specializes
it at $m+1$. The last row and restoration are flat. This includes
$w=1$ and a middle cycle of length one.

For any empty greedy core, [unchanged](HasseGuideAcceptance.lean)
would check the twelve submitted guides at the actual paired labels,
with no retry or regrouping. Its index would recover the compiled
step and expected word at each offset and miss at the exact end.
[withWidth](HasseGuideStream.lean) would put the same packets
between a strict prefix and a strict suffix at the two known cuts.
The suffix resumes on the reader's returned stacks. The expected
result at first halt is the encoding of $n!$.

An [ordered observer](HasseObserveGaps.lean) would handle overlapping
or repeated requests by indexing each position in their union once
and executing the gaps directly. Its accumulator passes from one
method to the next. For a valid schedule [configurations](HasseGuideObservation.lean)
would recover the result of observing both complete configurations
of every step, in order. A reversed or out-of-bounds range would
reject the schedule.

[Python](check_guide_files.py) checked 784 ordered files, including
all 512 initial subsets of the nine potentially absent keys at
scale three and zero labels. It checked 2,352 cycles and rejected
eight faults. The model uses the local width code. It does not test
the two embeddings in the paired controller or earn any coverage.

For the empty input let $x=66283^3$. Each of the three doublings
at level $d=0,1,2$ has five loops of length $2^d x+1$ including
the failed read. Each loop is divided into $10\cdot 2^d$ slices.
The proposed [union calculation](HasseDoubleUnion.lean) would give
one shrinking gap up to the width exit, empty after slice 350.
[Each live offset](HasseDoubleLanes.lean) corresponds to a unique
bit of a vector in a page. The failed read has no bit.

The [doubling replay](check_double_steps.py) checked
**10,192,354,350,051,560** positions in 350 adjacent slices.
[AVX2](check_double_steps.c) tests one bit per successful pop,
including on reuse of a uniform page. The fifteen failed reads
are separate. Each slice shares control checks and updates to the
heights. Python checks its PC and all ten heights at both ends
against the calculated route. This accounts for the last hole
before the width exit under the bit-parallel convention.

[Python](check_zero_prefix.py) then replayed the previous mask
window of 5,494 instructions. The [scalar interpreter](check_zero_prefix.c)
continued with **137,438,953,472** new instructions of the first
zero word. It dispatched and checked each transfer and push
separately. The predicted words alternate between 39 and 8.
This interval starts at the first gap after width construction
and ends at position **10,774,942,793,723,948**, excluded.

| Stop | Earlier checks plus scalar run | Including bit-parallel doublings | Gaps with both |
| --- | ---: | ---: | ---: |
| Two terms | 582,588,451,758,005 | 10,774,942,801,809,565 | 6,836 |
| First halt | 582,588,583,220,780 | 10,774,942,933,272,340 | 73,035 |

The second row includes the first. The [receipt check](check_double_lanes.py)
counts each position once. A slice can start from calculated states.
There was no single execution of the entire prefix. The
[verification record](../../../VERIFY-187.md#tranche-82-unchanged-guides-and-doubling-coverage)
gives the outstanding Lean checks and the pending PDF rebuild.

## Sample division gaps

**Tranche 83 is PARTIAL, UNVERIFIED.** Let $W=8\cdot66283^3$. At zero
labels each sample divides one by one. The high zero digits leave the
remainder zero. In a comparison the only set bit of the divisor is
read first. In the last rewind it is read last. The proposed
[local calculation](HasseUnitDivision.lean) therefore gives action
word 793 at every interior column of both scans on every leading
zero row. This word encodes two zero reads followed by two zero writes.

For sample index $0\le k<49$, the [schedule](HasseDivisionSchedule.lean)
uses the probe at $\lfloor W^2/3\rfloor+\lfloor W/5\rfloor+4kW^2$.
The missing interval starts just after the probe and stops 4,096
instructions before the failed read. The [live test](HasseDivisionGap.lean)
requires one constant span of the exact length starting at the actual
clock. On success, every position would agree with a compiled edge
and the local calculation. [Each address](HasseDivisionLanes.lean)
selects one slice, page, vector and bit for the two reads. The
[union argument](HasseDivisionUnion.lean) credits a prefix of this
schedule given acceptance and membership in the old list of gaps.

The [Python harness](check_div_gaps.py) reconstructed the six tapes
and control from the indexed sample inputs. The [AVX2 checker](check_div_gap.c)
read both zero runs in parallel, testing a fresh pair of bits on each
reuse of an 8,192-bit page. The program shares control and stack
height updates across a slice. It ran on the first four intervals,
with 32 slices apiece. The [receipt audit](check_div_receipts.py)
matched all 128 returned states and removed exactly those four gaps.
The other 45 candidate intervals have no new individual coverage.

| Stop | New positions | Distinct positions | Gaps left |
| --- | ---: | ---: | ---: |
| Two terms | 1,630,899,720,571,995 | 12,405,842,522,381,560 | 6,832 |
| First halt | 1,630,899,720,571,995 | 12,405,842,653,844,335 | 73,031 |

The second row includes the first. Neither run extends the continuous
prefix of 10,774,942,793,723,948 positions. The
[verification record](../../../VERIFY-187.md#tranche-83-sample-division-gaps-and-headline-replay)
gives the commands and pending checks. The proposed headline audit
now covers every declaration owned by the 264 dependencies, including
the roots. Kernel replay of these modules would precede compilation
of the remaining 528. The PDF rebuild is pending on bakkie.

## All scan interiors

**Tranche 84 is PARTIAL, UNVERIFIED.** The [bit checker](check_div_gap.c)
ran on the first probe intervals of sample divisions 4 through 7,
numbered from zero. It read two bits per position from calculated
states and shared control and height updates within each slice.
The [combined audit](check_div_receipts.py) checked 256 ordered
slices across eight gaps. The first unobserved position remains
10,774,942,793,723,948.

| Stop | New positions in tranche 84 | Distinct positions | Gaps left |
| --- | ---: | ---: | ---: |
| Two terms | 1,630,899,720,575,159 | 14,036,742,242,956,719 | 6,828 |
| First halt | 1,630,899,720,575,159 | 14,036,742,374,419,494 | 73,027 |

The [grouped replay](check_scan_interiors.py) covered the interiors
between all 10,098 periodic probes and their failed-read windows.
It partitioned signed products and remainders at possible digit
changes. A second calculation ran the column code on six tapes.
The ordered lists agreed on 51,181 runs across 11,978,326,578,675,854,860
positions. Only 8,272 interiors were constant. This comparison
includes the eight bit-tested intervals and adds no individual
positions to the table.

The proposed [Lean reader](HasseScanInterior.lean) checks each
repeated band and the exact ending clock. [Expansion](HasseInteriorRuns.lean)
would recover the word at every compiled step of an accepted
interval. The [sample schedule](HasseDivisionProbes.lean) gives
196 intervals with word 793. The [two-source criterion](HasseZeroPair.lean)
reduces first-probe acceptance to the live branch, clock, selector
and zero runs. The [remaining list](HasseGapRemainder.lean) would
retain the exact order and endpoints of the other gaps.

The [verification record](../../../VERIFY-187.md#tranche-84-scan-interiors-and-replay-exclusions)
lists the open checks. The two named machines and their multipliers
now have explicit checks at the headline checkpoint. The
[declaration audit](../../../lean/HasseCoverAudit.lean) would list
recursive companions skipped by kernel replay. Full Lean verification,
execution through halt and the PDF rebuild await bakkie.

## Complete sample divisions

**Tranche 85 is PARTIAL, UNVERIFIED.** The [bit checker](check_div_gap.c)
read both source bits at each of 1,630,899,720,578,035 new positions
in the first probe intervals of samples 8 through 11. It used calculated
starting states and shared control and height updates within a slice.
The [audit](check_gap_partition.py) checked 384 slices spanning twelve
maximal gaps and classified every remaining gap at each stop.

| Remaining maximal gaps | Two terms | First halt |
| --- | ---: | ---: |
| Padding in the first and last two rows | 1,800 | 30,294 |
| After a probe and before the failed-read window | 588 | 10,086 |
| Between windows in the middle rows | 851 | 15,097 |
| Outside column passes | 3,585 | 17,546 |
| Total | 6,824 | 73,023 |

At the two stops the individual checks reach 15,667,641,963,534,754
and 15,667,642,094,997,529 distinct positions respectively. The first
gap still begins at 10,774,942,793,723,948. Of the remaining gaps,
1,017 lie within the 49 sample divisions at either stop.

The sample operands are both one, padded to width $W=2329680994297496$.
The [packet comparison](check_unit_packets.py) matched the six-tape
calculation from first dispatch through failed dispatch. It uses
one packet for each of the first row, the $W-3$ repeated rows, the
penultimate row, the last row and the failed dispatch. This grouped
check adds no individual positions. The [seven-register trace](HasseUnitPacketRun.lean)
would produce quotient one and remainder zero for every width at
least four. The proposed [strict checks](HasseUnitAcceptance.lean)
specialize to the actual width on the isolated registers. On the
live file the clock and word claims require alignment and successful
packet checks.

The [common bound](HasseCommonTime.lean) uses twice the adaptive
factor times $(L+1)^4$ for both named controllers. The [build driver](check-machine.py)
checks twelve headline types and would recheck the fresh object hashes
at each replay batch. The [verification record](../../../VERIFY-187.md#tranche-85-complete-sample-divisions-and-replay-evidence)
gives the receipts and the pending checks on bakkie.

## Middle rows across all arithmetic passes

**Tranche 86 is PARTIAL, UNVERIFIED.** The [bit checker](check_div_gap.c)
closed the first probe gaps in sample divisions 12 through 15.
It tested both source bits at 1,630,899,720,580,623 new positions
using calculated starting states and shared control within each slice.
The [combined audit](check_gap_partition.py) checked 512 ordered
slices across sixteen gaps. The first remaining gap still starts at
10,774,942,793,723,948. Both stops include the same sample divisions.

| Individual observations on empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions | 17,298,541,684,115,377 | 17,298,541,815,578,152 |
| Remaining maximal gaps | 6,820 | 73,019 |
| Of these, gaps within sample divisions | 1,013 | 1,013 |

The [grouped replay](check_middle_cycles.py) used one cycle per
arithmetic pass, leaving 16,384 rows at either end. This places
both cuts in the sign extension of the factor. Each cycle describes
2,329,680,994,264,728 rows. In 1,199 of the 4,999 passes through
halt, some runs grow or shrink with the row index. The six-tape
check requires a symbolic row to return the file at the next index
with every slope preserved. It compares the first and last rows
with a separate calculation from the operand bits.

The [gap comparison](check_middle_gaps.py) intersected those cycles
with the gaps before the sixteen division bit tests. It matched the
ordered runs inside all 10,098 probe interiors. Of the 15,097 gaps
between probe windows, 5,099 lie entirely inside a cycle. The other
9,998 cross a cycle boundary. Subtracting the sixteen tested gaps
leaves 54,806,021,877,587,574,996,282,928,948,135,008 missing
positions inside the cycles. Grouped replay adds no individual
observations.

The [proposed Lean reader](HasseMiddleCycle.lean) would discover
a cycle of the specified length on the live file and require strict
acceptance. [Clipping](HasseMiddleGaps.lean) would restrict the
comparison to the gaps inside that cycle. [Prefix counts](HasseTileFrequency.lean)
locate the cut by bisection before counting the requested word.
For the [196 sample probes](HasseMiddleProbes.lean), a count of
word 793 equal to the interval length would establish the prediction
at every position. The [driver](../../../lean/HasseCoverChecks.lean)
also compares the exit with a separate seek from the dispatch.
The [verification record](../../../VERIFY-187.md#tranche-86-middle-rows-and-sixteen-division-gaps)
gives the measurements, reproduction commands and pending bakkie checks.

## Word counts in every gap

**Tranche 87 is PARTIAL, UNVERIFIED.** The [native checker](check_div_gap.c)
tested both input bits at 1,630,899,720,582,923 additional positions.
It starts from calculated states and shares control and height updates
within a slice. Sample divisions 16 and 18 use the final rewind,
17 and 19 the comparison. The [combined audit](check_gap_partition.py)
matched 640 slices across twenty first probes. Of the 49 sample
divisions, 29 still lack this individual check. The first missing
interval still starts at 10,774,942,793,723,948.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 18,929,441,404,698,300 | 18,929,441,536,161,075 |
| Maximal gaps remaining | 6,816 | 73,015 |
| Gaps with a single action word | 2,407 | 40,947 |
| Gaps with two or more words | 4,409 | 32,068 |

The [grouped calculation](check_gap_frequencies.py) now includes the
parts of 9,998 gaps beyond the middle cycles. It joins [both strips
of complete rows](check_column_fringes.py) to each cycle, checks the
padding in three boundary rows and restores the probe windows to
compare all 4,999 complete pass totals with the arithmetic masks.
[Outside the passes](check_outside_gaps.py), a fresh traversal counted
the words in each gap and compared the result with slices of the
index. The two methods share the tape interpreter. They account for
alternating tests and bodies even if a cut falls between them.

The [proposed Lean sweep](HasseGapFrequency.lean) takes differences of
[checkpoint counts](HasseCheckpointFrequency.lean) at both ends of each
gap. A [full-length count](HasseGapConstant.lean) would determine every
word in that gap, even if the observer only requested one word. The
[unit packets](HasseSampleFrequency.lean) would imply the frequency
of 793 in all 196 probe interiors given alignment and acceptance.
Grouped counts add no individual observations and do not determine
the order of different words within a gap. The [verification record](../../../VERIFY-187.md#tranche-87-word-counts-in-every-gap)
gives the schedule, hashes and pending bakkie checks.

## Action runs in every gap

**Tranche 88 is PARTIAL, UNVERIFIED.** The [bit checker](check_div_gap.c)
tested both source bits at 1,630,899,720,584,935 new positions on
empty input. It starts with calculated tape states and shares control
and height updates within each slice. The first probes in samples
20 and 22 fall in the final rewind, those in 21 and 23 in the
comparison. The [combined audit](check_gap_partition.py) checked
768 slices. The next of the 25 remaining first probes is sample 24.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 20,560,341,125,283,235 | 20,560,341,256,746,010 |
| Maximal gaps remaining | 6,812 | 73,011 |
| One run | 2,403 | 40,943 |
| Two runs | 6 | 226 |
| Three or more runs | 4,403 | 31,842 |

The [grouped calculation](check_gap_runs.py) counts a run from the
first word of each gap even if the same word occurs just before it.
Inside each arithmetic pass, [bit changes](check_column_runs.py) in
complete rows and digit cuts in partial rows give the result.
The middle rows also agree with the affine cycle. Restoring the
windows recovers the complete pass count. [Outside the passes](check_outside_order.py)
a fresh traversal matched the index in order on all 17,546 gaps,
including cuts between a loop test and its body. Both methods use
the same tape interpreter.

The [proposed Lean sweep](HasseGapRuns.lean) uses [two checkpoints](HasseCheckpointRuns.lean)
per gap. The 226 gaps with [exactly two runs](HasseTwoRuns.lean)
span 267,648,469,093,017,795 positions. The endpoint words and their
frequencies determine the sequence in each such gap. A [unit division](HasseUnitRuns.lean)
would have 13 runs per successful row, including the failed dispatch
in the final run. The [comparison with bit tests](HasseDivisionSurvey.lean)
covers the 32 slices of each first probe. Grouped replay gives no
additional individual observations. See the [verification record](../../../VERIFY-187.md#tranche-88-action-runs-in-every-gap)
for assumptions, measurements and the pending bakkie checks.

## Ordered division slices

**Tranche 89 is PARTIAL, UNVERIFIED.** The [native checks](check_div_gaps.py)
tested two source bits at each of 2,446,349,580,880,545 new positions.
The first probe gaps in sample divisions 24 through 29 are now closed.
These tests use calculated states and share control and height updates.
The [audit](check_gap_partition.py) compared 960 ordered slices against
the scheduled intervals. Sample 30 is the next of 19 open first probes.
The earliest gap in the whole run still starts at 10,774,942,793,723,948.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 23,006,690,706,163,780 | 23,006,690,837,626,555 |
| Maximal gaps remaining | 6,806 | 73,005 |
| One run | 2,397 | 40,937 |
| Two runs | 6 | 226 |
| Three or more runs | 4,403 | 31,842 |

Each sample division had 12 gaps in row padding, four probe interiors
and five gaps between windows before the first probe tests. For the
999 intervals left after those tests, [Python](check_unit_slices.py)
stored 7,320 bands in 1,440 tiles. Repeating rows as directed gives
1,484,006,793,367,503,354 runs summed over those gaps. Both surveys
agreed with the resulting counts. The [proposed Lean reader](HasseUnitCrop.lean)
would identify the ordered words with the interval of the compiled
path given alignment and acceptance at dispatch. The [combined test](HasseDivisionCredit.lean)
relates the prediction on the enlarged set to the prior test and one
full frequency bin per selected first probe.

[Cutting a tile](HasseTileSlice.lean) keeps partial rows at their actual
lengths and shifts the starting lengths of the repeated rows. Across
4,999 passes the [middle-row check](check_middle_slices.py) compared
10,068 probe interiors, 5,099 complete gaps between windows and
9,998 partial gaps. It rechecked 15,097 families on six tapes, including
3,597 with changing lengths. The [overlap comparison](HasseMiddleSlices.lean)
would equate the middle and unit readings on their intersection.
These grouped results overlap and add no individual positions.
See the [verification record](../../../VERIFY-187.md#tranche-89-ordered-division-slices) for
measurements, assumptions and the pending bakkie checks.

## First probes and ordered gap replay

**Tranche 90 is PARTIAL, UNVERIFIED.** The [bit checker](check_div_gap.c)
read both source bits at 7,746,773,672,802,939 new positions in
samples 30 through 48. The tests use calculated entry states and
share control and height updates within each slice. The [audit](check_gap_partition.py)
checked all 1,568 slices. Each first probe filled one maximal gap.
The earliest gap still starts at 10,774,942,793,723,948.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 30,753,464,378,966,719 | 30,753,464,510,429,494 |
| Maximal gaps remaining | 6,787 | 72,986 |
| One run | 2,378 | 40,918 |
| Two runs | 6 | 226 |
| Three or more runs | 4,403 | 31,842 |

The [ordered replay](check_gap_order.py) supplies both ends of
9,998 gaps previously clipped to the middle rows of arithmetic
passes. It uses [digit masks](check_fringe_order.py) for the rows
outside those cycles, tiles for the middle and periodic pieces for
padding and gaps outside arithmetic. Frequencies, endpoint words and
run counts agree with the two surveys. The [decoder](check_order_words.py)
matched 449,913 word lookups through halt. The [unit comparison](check_sample_order.py)
matched all ordered rows in 980 sample gaps. These include 147
later probe interiors, 588 padding gaps and 245 between windows.
The 21 gaps in the final division are separate. No grouped check
adds individual observations.

The proposed [Lean reader](HasseGapPackets.lean) generates packets
at each gap and strictly consumes them before advancing. The
[projections](HassePacketTables.lean) would reproduce both surveys.
[Filtering the receipts](HassePacketRemainder.lean) would preserve
the ordered blocks after the first probes. Given accepted sample
dispatches, actual gaps and a prediction of 793 throughout the
selected probes, the [combined test](HasseDivisionCompletion.lean)
would still require the old predictions to pass. The [verification
record](../../../VERIFY-187.md#tranche-90-first-probes-and-ordered-gap-replay)
gives the schedule, reproduction commands and pending bakkie checks.

## Later division probes

**Tranche 91 is PARTIAL, UNVERIFIED.** The [native checker](check_div_gap.c)
now covers comparison, subtraction and both rewinds. For sample 0 it
read both source bits at 4,717,696,281,874,296 new positions in 168
slices. Each slice starts from a calculated state and shares control
and height updates. All four probe interiors in this sample have
passed. Its 12 padding gaps and five gaps between windows remain.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 35,471,160,660,841,015 | 35,471,160,792,303,790 |
| Maximal gaps remaining | 6,784 | 72,983 |
| Probe interiors remaining | 548 | 10,046 |
| Runs in those interiors | 859 | 51,129 |

The [audit](check_probe_replay.py) validated 1,736 native records
at both stops. It [recovered the surveys](check_order_tables.py)
from the ordered pieces and compared all 10,098 original interiors
with [six-tape replay and arithmetic](check_scan_interiors.py).
Removing the three newly covered intervals preserved every other
line. The [unit packet comparison](check_sample_order.py) matched
all 977 remaining sample gaps. Of these, 144 are later probe
interiors spanning 226,449,421,530,462,756 positions. The remaining
833 are in padding or between windows. The final division is separate.

The proposed [Lean reader](HasseInteriorPackets.lean) would compare
strict packets with live bands. [Canonical runs](HasseCanonicalRuns.lean)
require positive lengths and different neighboring words.
[Probe selection](HassePacketSelection.lean) checks for each whole
interval and its full frequency of word 793. With a valid earlier
ledger and successful selection, [reusing the collection](HasseProbeCompletion.lean)
would preserve the ordered blocks of the remaining gaps and still
require all earlier predictions to pass. The [cut check](HasseProbeCuts.lean)
and [bit lookup](HasseProbeBits.lean) relate a slice to the compiled
path under a successful live read.

The [verification record](../../../VERIFY-187.md#tranche-91-later-division-probes) gives hashes,
reproduction commands and the pending bakkie checks.

## Split division probes

**Tranche 92 is PARTIAL, UNVERIFIED.** Sample probe 5 and the
four probe interiors of the final division accounted for
**6,115,566,390,566,447** new positions on empty input. Only
sample probe 5 lies before the two-term stop.

| Individual checks | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions | 36,461,305,839,558,285 | 41,586,727,182,870,237 |
| Maximal gaps remaining | 6,783 | 72,978 |
| Probe interiors remaining | 547 | 10,041 |
| Runs in those interiors | 858 | 46,828 |

In the [final division](check_final_probes.py) the two operands
are the same 8,414-bit product of squared factorials. The forward
probes lie past the significant digits. On each rewind the scan
reaches those digits before its next window. The [native tests](check_div_gap.c)
start at calculated states and share control within a slice.
For each rewind the checker stops one zero before the first set
bit, then issues the remaining 4,319 instructions individually.
This split preserves the first run across the join.

The [audit](check_probe_replay.py) matched 51,181 original runs
across 10,098 interiors. It removed exactly five lines from the
previous complement. A [separate comparison](check_final_order.py)
reconstructed the final padding, repeated rows and masks directly
from the equal operands. There are still 12 padding gaps and five
gaps between windows in the final division. Among the 976 sample
gaps, 143 are later interiors, starting with probe 6 in sample 1.

The proposed [Lean comparison](HassePacketInterior.lean) requires
the exact endpoints and ordered runs. The [five-gap argument](HasseFiveInteriors.lean)
would let one packet collection check both selections and preserve
every surviving block. Its hypotheses include the previous count,
a reachable stop and successful selection tests. Full Lean
verification, continuous execution to halt and the PDF rebuild
remain open. The [verification record](../../../VERIFY-187.md#tranche-92-split-division-probes)
gives the commands and receipt hashes.

## Resumed sample divisions

**Tranche 93 is PARTIAL, UNVERIFIED.** Probes 6 and 7 closed the
last two probe interiors in sample 1. The [native tests](check_div_gaps.py)
read both sources at **3,727,551,103,157,659** new positions in
112 slices. Each slice starts at a calculated state and shares
control. Samples 0 and 1 and the final division each still have
12 padding gaps and five gaps between windows.

| Individual checks | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions | 40,188,856,942,715,944 | 45,314,278,286,027,896 |
| Maximal gaps remaining | 6,781 | 72,976 |
| Probe interiors remaining | 545 | 10,039 |
| Runs in those interiors | 856 | 46,826 |

The [incremental audit](check_probe_resume.py) checked both previous
digests, reconstructed the six tapes at each cut and removed the
two matching lines in order. The [full audit](check_probe_replay.py)
rebuilt the union from the original intervals and matched all
51,181 ordered runs in 10,098 original interiors. The remaining
streams agreed byte for byte. Of 974 sample gaps, 141 are later
interiors. The next is probe 9 in sample 2.

The proposed [ordered test](HasseSelectionOrder.lean) requires
the exact intervals in order and the right word at every position.
One [accepted division run](HasseProbeDispatch.lean) per affected
sample would supply the word checks. For [sample 1](HasseSampleRestart.lean)
the argument also assumes the previous count and both intervals
as whole gaps. The [inverse formula](HasseProbeInverse.lean) would
identify the slice, page, vector and bit from the absolute clock.
Grouped tests confer no individual credit. The [verification record](../../../VERIFY-187.md#tranche-93-resumed-sample-divisions)
gives the commands and digests for tranche 93.

## Sample 2 and the next restart

**Tranche 94 is PARTIAL.** In sample 2 the three later probes
checked a subtraction, a rewind and a comparison. The reads used
two source tapes at each position, with shared control and calculated
initial states. All 168 slices together added 4,717,696,281,875,550
positions. Each of samples 0, 1 and 2 still has 12 padding gaps
and five gaps between windows.

In sample 3, the second rewind and the subtraction covered a
further 2,562,710,606,009,731 positions. The first rewind is next.
Of the 969 remaining sample gaps, 136 are probe interiors. The
final division has 17 other gaps. The current count includes
three doublings and 64 division scans with shared control.

| Checkpoint | Distinct positions through first halt | Gaps |
| --- | ---: | ---: |
| Tranche 93 | 45,314,278,286,027,896 | 72,976 |
| Probes 9 and 10 on nibbles | 47,876,988,892,037,223 | 72,974 |
| Probe 11 on bakkie | 50,031,974,567,903,446 | 72,973 |
| Probe 13 on bakkie | 51,022,119,746,621,125 | 72,972 |
| Probe 14 on bakkie | 52,594,685,173,913,177 | 72,971 |

The [checkpoint reconstruction](check_probe_checkpoint.py) starts
from the original windows and the ordered complement after the first
49 probes. It validates the historical counts and digests at both
stops before adding the new intervals. The union agrees with
the [incremental audit](check_probe_resume.py). The reconstruction
inherits the earlier observations. Grouped runs add no individual
checks.

### Proof map for the native slices

* [Zero transfers](HasseProbeTransfer.lean) and [return fields](HasseProbeFields.lean)
  keep six actual bit lists, including the two buried ones.
  The [slice proof](HasseProbeReceipt.lean) connects any pair of
  cuts on the calculated file by their exact difference in columns.
  [Sample 2](HasseSampleTwoReceipts.lean) derives all three schedules
  and the page, vector and bit counts for probe 11. The scoped
  bakkie build checked these four modules.
* [Window borders](HasseGapBorders.lean) and the [Boolean test](HasseGapWindowTest.lean)
  identify maximal gaps. The [maximum endpoint](HasseGapFrontier.lean)
  describes the criterion used in the sorted sweep. The [prefix
  calculation](HasseProbePrefix.lean) tracks the untested tail
  after each cut. [Local division words](HasseProbeFile.lean)
  connect the files to the arithmetic trace. The 128-module build
  checked all five modules. The driver matched 9,800 predicted rows
  to the Python calculation for all 196 probes. The 168 predictions
  for probes 11, 13 and 14 also matched the native logs.
* [Prices](HasseProbeProgression.lean), [cutoffs](HasseProbeCutoff.lean),
  [transitions](HasseProbeTransition.lean), [sample windows](HasseSampleWindows.lean)
  and [outstanding probes](HasseProbeResidual.lean) concern the
  global machine replay. The alternative [entry proof](HassePreparedRestart.lean)
  uses [mounted words](HasseMountedWords.lean), a [placed flow](HasseDivisionSite.lean)
  and [unit operands](HasseUnitEntry.lean). It still assumes dispatch
  alignment and live register values. These global proofs remain
  **UNVERIFIED**.

See the [verification record](../../../VERIFY-187.md#bakkie-resume)
for the exact build scope and the distinction between predictions
and native observations. Continuous execution to halt remains open.

## From the caller to the live division files

The [grouped check](check_live_dispatch.py) starts the original paired
controller on empty input. At a sample division it tests both signs,
moves the numerator, copies the denominator, writes the zero word
and restores the denominator. It sends the resulting tapes to the
unsigned interpreter. Each return supplies the next start, including
at changes of probe. It checks the failed read that ends the loop,
returns the quotient to the actual caller, and resumes the program
through reconstruction and first halt. All 49 sets of clocks and
9,800 returned rows agree with the independent predictions.

### Proof map for the compiled instructions

* [Rows](HasseDispatchRows.lean) follows the seven-register program
  from the factor read through every leading row. The proof includes
  the last column, the failed pop and the next first column between
  adjacent scan interiors. At the selected columns two ones remain
  buried under the zero prefixes.
* [Setup](HasseDispatchSetup.lean) executes both sign tests on
  two unit words. At width $W$ the unsigned routine starts after
  $7(W+1)$ transitions and the full call takes
  $11(W+1)+W(4W+5)+1$.
* [The caller](HasseDispatchChain.lean) composes the calls in
  descending point order. [Alignment](HasseDispatchAlignment.lean)
  checks the resulting recurrence against the independent polynomial
  at all 49 indices. `Caller.cut` identifies the absolute time, label
  and full store at every cut. No trace starting at a precomputed
  interior state is required.
* [The transcript](HasseDispatchLog.lean) uses determinism to locate
  both configurations of every probe edge in a run to halt.
  `Caller.read_write` identifies the two physical source stacks and
  two destinations in order. The four actions give word 793. The
  linked transcript includes each commanded transition, even where
  the Python model groups many equal actions.

* [Sparse execution](HasseDispatchRun.lean) compares two calls to
  the actual interpreter with one uninterrupted call. At any offset
  through the right endpoint, the first run has no fuel left. Its
  returned cells represent the predicted file. Starting from that
  exact list for any further number of steps gives the same result
  as using the sum of the two fuel supplies. This equality includes
  list order, control state and unused fuel. It requires no halt
  hypothesis.
* [Sample preparation and writes](HasseDispatchSweep.lean) takes
  the empty-core branch of the compiled test. The pending points
  and accumulated table determine the frame of each call. The code
  converts the next point, assembles both operands, moves the
  returned quotient to the accumulator and pushes both fields of
  the new record.
* [The reader and sweep](HasseDispatchCaller.lean) supply the
  caller from the 49-bit all-true mask. The reader and reversal
  take 2,794 and 2,647 transitions. This construction discharges
  all 48 trace obligations between divisions.
* [Loop exit](HasseDispatchExit.lean) includes the final table write,
  the failed loop test and the common denominator. [Grid exit](HasseDispatchGrid.lean)
  locates this sweep inside the original form of the compiled
  evaluation call, executes cleanup and width construction, and
  connects it to a transcript through first halt.

* [Local positions](HasseDispatchLocal.lean) require only a placement
  of that call and a loaded grid. No header or continuation trace
  is needed. For every offset $j$ in probe $p$, including its right
  endpoint, the elapsed time $n$ satisfies $n+758210=\mathrm{lo}(p)+j$.
  The proof follows the same execution up to the return of all
  49 records in interpolation order.
* [Batch arithmetic](HasseDispatchBatch.lean) checks disjointness and
  the physical counts of the seven additional intervals. The native
  logs supply the observations.

### The empty input from header to halt

The [placed controller](HasseDispatchPlacement.lean) fixes the framed
program except for the code reached by a failed empty-core test. On
the empty input every such test succeeds. This lets us prove a single
trace for **any** unused branch, including the one with recursive
calls. The [paired specialization](HasseDispatchPaired.lean) inserts
the actual branch, including census packing. Both `pairedCode` and
`pairedSite` agree by definition with the program and site used in
the proof.

| Clock from the header | Configuration reached |
| ---: | --- |
| 0 | The source contains the delimiter `[false]`. All other stacks are empty. |
| 63 | The only tuple has passed. The census is `[0]`, the accumulator is zero and the word width is two. |
| 758,210 | The grid contains 49 true mask bits. |
| 10,774,805,354,764,982 | The mask reader starts. |
| 1,063,773,052,897,491,358,313,679,454,236,471 | All 49 unit records and the common denominator are ready. |
| 54,806,021,878,359,603,266,699,481,585,837,791 | Reconstruction returns the two-bit word for one. |
| 54,806,021,878,359,603,266,699,481,585,837,885 | The controller halts with only `[true]` on the output stack. |

* [Entry and readout](HasseDispatchEnds.lean) use the actual compiled
  sites. Entry costs $1+15+19+4+24=63$. At the other end the
  factorial $0!$ leaves the result alone. Addition, cleanup, the
  final tuple tests and output complete the 94-step return.
* [The grid](HasseDispatchFilter.lean) costs $715+33+757399$ steps.
  At each point the two augmented matrices for the empty selection
  are both $[1]$. The other masks skip those tests. The compiled
  minor sweep costs 15,450 transitions per point.
* [Reconstruction](HasseDispatchReconstruct.lean) uses the sum of
  the Lagrange basis at zero. All 49 values are one and the points
  are distinct. The positive-result clock includes the sign passes.
  It costs 53,742,248,825,462,111,908,385,802,131,601,320 steps.
* [The joined trace](HasseDispatchHalt.lean) discharges both trace
  hypotheses of [the grid theorem](HasseDispatchGrid.lean).
  `Sweep.budget` proves the exact acceptance threshold.
  `Sweep.resume` preserves the observer, program counter and ordered
  sparse cells at any pause through halt.
* [The paired proof](HasseDispatchPaired.lean) gives the TM2 output,
  the metered walk for every observer and the linked transcript.
  `EmptyPaired.probe_iff` characterizes each full probe configuration
  by its unique clock, even at the right endpoint. The edge statement
  uses the half-open interval and gives word 793.

The [scoped driver](check_probe_lean.py) checks the general trace.
A [second driver](check_paired_executable.py) selects the executable
definitions and checks the specialization in isolation. Its `--production`
mode imports the complete program and checks the same specialization
alongside the all-input proofs.
See the [verification record](../../../VERIFY-187.md#tranche-96-empty-paired-execution)
for the exact build scope. A formal trace does not add positions to
the native observations below.

### Individual coverage through probe 31

The [native tests](check_div_gaps.py) ran probes 15, 17, 18, 19, 21, 22 and 23.
Each used 56 slices and checked both source tapes at every position,
starting at calculated states and sharing control. The 392 slices
added **11,590,378,239,620,504** positions. The [incremental restarts](check_probe_resume.py)
agreed with [independent reconstruction](check_probe_checkpoint.py)
of the ordered intervals at both stops.

| Through probe | Positions through first halt | Gaps |
| --- | ---: | ---: |
| 15 | 54,749,670,849,779,602 | 72,970 |
| 17 | 55,739,816,028,497,479 | 72,969 |
| 18 | 57,312,381,455,789,729 | 72,968 |
| 19 | 59,467,367,131,656,352 | 72,967 |
| 21 | 60,457,512,310,374,422 | 72,966 |
| 22 | 62,030,077,737,666,865 | 72,965 |
| 23 | 64,185,063,413,533,681 | 72,964 |
| 25 | 65,175,208,592,251,940 | 72,963 |
| 26 | 66,747,774,019,544,572 | 72,962 |
| 27 | 68,902,759,695,411,577 | 72,961 |
| 29 | 69,892,904,874,130,020 | 72,960 |
| 30 | 71,465,470,301,422,836 | 72,959 |
| 31 | 73,620,455,977,290,025 | 72,958 |

In tranche 96 [the next batch](HasseDispatchLater.lean) covers
probes 25, 26, 27, 29, 30 and 31. The 336 native slices added
**9,435,392,563,756,344** positions. Every returned row agreed with both the
grouped replay and the Lean predictions. The two stopping points
agreed byte for byte under incremental and independent reconstruction.

Of 956 sample gaps, 588 cover padding, 245 lie between windows
and 123 are later probe interiors. The final division retains
12 padding gaps and five gaps between windows. The [verification
record](../../../VERIFY-187.md#tranche-96-native-probes) gives
the digests and next restart at probe 33.

### The first gap outside division

The [first sample](HasseDispatchZero.lean) starts with a bank of
49 points. After moving the head point, each successful test transfers
one mark from `pw` to `base`, then the body pushes a zero onto `z`.
At the test for pair $j$, the three heights are $W-j,j,j$. At the push
they are $W-j-1,j+1,j$. The theorem `Zero.consecutive` places action
words 39 and 8 at clocks $10774805354770474+2j$ and the next step in
the compiled transcript. The earlier scalar run stopped on the test
for $j=1+2^{36}$.

The [continuation](HasseDispatchRestore.lean) proves the remaining
cuts and words in the same transcript. Clocks start at zero. Each
interval excludes its right endpoint.

| First clock | Stop | Words |
| ---: | ---: | --- |
| 10774942793723948 | 15434167343365466 | 39, 8 for the remaining pairs |
| 15434167343365466 | 17763848337662964 | 5, then $W$ transfers of 39, then 5 |
| 17763848337662964 | 22423210326257956 | 39, 8 for every pair of the second word |
| 22423210326257956 | 24752891320555454 | 5, then $W$ transfers of 39, then 5 |
| 24752891320555454 | 24752891320555455 | 6, dropping the low bit |

At the next clock word 9 writes the true bit. That clock already
belongs to a checked window. The [pair loop](check_zero_pairs.c)
reads each source mark and checks each emitted zero before reusing
its page. The [restores](check_zero_restore.c) read the marks back
from the unary representation. Both use calculated entry states
and shared control. The [boundary interpreter](check_zero_finish.py)
executes the empty tests and the drop. The [union check](check_zero_union.py)
uses both ordered indices, leaves the probe restart intact and counts
only the intervals covered by its input logs.

### Individual coverage in tranche 97

Probes 33, 34, 35 and 37 added **5,707,841,460,597,786** positions in samples 8 and 9.
The first gap outside division contributed **13,977,948,526,831,507**
more. The two sets are disjoint. The [combined log check](check_zero_union.py)
preserves earlier windows and removes the first gap at both stopping points.

| Stop | Distinct positions | Gaps |
| --- | ---: | ---: |
| Two terms | 88,180,824,621,407,366 | 6,758 |
| First halt | 93,306,245,964,719,318 | 72,953 |

The 952 sample gaps are 588 padding intervals, 245 between windows
and 119 later probe interiors. The final division still has 17 gaps.
A continuous physical run through halt remains open. To continue
the sample jobs use [restart 28](check_probe_resume.py) at probe 38.
The [verification record](../../../VERIFY-187.md#closing-the-first-outside-gap)
explains how to combine the unchanged probe stream with the outside
run without counting its observations twice.

### Individual coverage in tranche 98

[Probe 38](../../../VERIFY-187.md#probe-38) and [probe 39](../../../VERIFY-187.md#probe-39)
checked 3,727,551,103,160,715 positions in sample 9. The [restart](check_probe_resume.py) and
[reconstruction](check_probe_checkpoint.py) gave the same ordered
stream. With both zero words and restores included, the union covers
97,033,797,067,880,033 positions through first halt with 72,951 gaps.
The [interpreter](check_live_dispatch.py) accepts original first-probe
logs keyed by sample and later logs keyed by global probe. It checks
the stable control and each transfer against the six incoming tapes,
then uses the returned lengths to advance. All 2,016 logged returns
from 57 probes led to the same 9,800 rows and halt clock as the
grouped run. The next sample job is probe 41 at restart 30.

### Individual coverage in tranche 99

[Probes 41 through 43](../../../VERIFY-187.md#probes-41-through-43)
added 4,717,696,281,880,026 positions. All four probe interiors in
sample 10 now have native coverage. The [interpreter](check_live_dispatch.py)
started probe 43 from the running caller's control state and six
tapes. It calculated offsets for parallel scans and checked each
returned state against the following start. Reloading the 56 new
returns brought the total to 2,184 saved returns from 60 probes.
All 9,800 rows, the four boundaries of each of 49 calls and the first
halt agreed with the grouped execution.

The [incremental stream](check_probe_resume.py) matched the
[reconstruction](check_probe_checkpoint.py) from the original intervals.
Counting the two historical zero logs once gives 101,751,493,349,760,059
positions through first halt and 72,948 gaps. Shared control and
calculated slice entries still leave continuous physical replay open.

### Individual coverage in tranche 100

[Probe 45](../../../VERIFY-187.md#probe-45) added **990,145,178,719,135**
positions in the last rewind of a division row in sample 11. The
56 slice returns match the grouped interpreter. Through first halt
the union covers **102,741,638,528,479,194** positions with **72,947**
gaps, including 113 later sample interiors. Continuous replay remains open.

The [reverse check](check_probe_history.py) puts retired interiors
back into the ordered gap stream. It recovered [both stops of all
29 published restarts](../../../VERIFY-187.md#checking-all-published-restarts)
and both original orders. Matching the recorded hashes of the
predicted slice rows adds no physical observations. Resume with the
probe-only checkpoint for **job 34, probe 46**.

### Individual coverage in tranche 101

The [first point test](check_point_move.py) and 64 serial transfers
extend the gap-free prefix by **140,737,488,355,329** positions.
The [native loop](check_zero_restore.c) used the preceding return
at each cut. The first unchecked interval is now
$[24893628808910785,36401296292042942)$. In sample 11 the
[56 slices of probe 46](../../../VERIFY-187.md#serial-point-transfers-and-probe-46)
closed a separate gap of **1,572,565,427,293,508** positions.

The [union](check_zero_union.py) covers **104,454,941,444,128,031**
positions with **72,946 gaps** through first halt. The [live caller](check_live_dispatch.py)
checked all 65 point rows and 2,296 division returns inside a grouped
run. Its 9,800 rows agree with the grouped interpreter. The entry
states and shared control still leave continuous replay open.

The [reverse check](check_probe_history.py) matched both stops of all
30 restarts. Continue from [restart 35](../../../VERIFY-187.md#reproducing-restart-35)
at **job 35, probe 47**. Use the probe-only stream for division and
`--point-checkpoint` for the separate serial continuation.

### Individual coverage in tranche 102

The [first moveWord](../../../VERIFY-187.md#both-legs-of-the-first-moveword)
finished both transfers and their empty tests. The [serial runner](check_point_move.py)
carried the returned heights through 2,120 transfer slices, moving
2,329,680,994,297,496 zeros from `z` through `tmp` to `a`. This
extends the observed prefix by **4,518,624,500,239,666** positions.
The next gap begins with word 199 and spans
$[29412253309150451,36401296292042942)$.

[Probe 47](../../../VERIFY-187.md#probe-47-and-restart-36) completed the
four interiors of sample 11. [Probe 49](../../../VERIFY-187.md#serial-probe-49-and-restart-37)
passed the live tapes down all 56 slices of the subtraction in
sample 12. The two probes add **3,145,130,854,587,178** positions.
The [live caller](check_live_dispatch.py) checked all 2,123 point
rows and 2,408 division returns against its instructions and tapes.
The entry states and shared control leave continuous replay open.

Continue from [restart 37](../../../VERIFY-187.md#reproducing-restart-37)
at **job 37, probe 50**. The restart contains division coverage
alone. To count the zero words and point move once, pass
`--historical --completed-move` to the [union](check_zero_union.py).
The combined coverage is **112,118,696,798,954,875** positions
with **72,944 gaps** through first halt.

### Individual coverage in tranche 103

[Probes 50, 51, 53, 54, 55 and 57](../../../VERIFY-187.md#probes-50-51-53-54-55-and-57)
ran serially from the live caller. Each slice started at the preceding
return. They close the three later interiors of sample 12, the three
of sample 13 and the subtraction of sample 14.
Together they add **9,435,392,563,762,801** positions. The
[live caller](check_live_dispatch.py) checked all 2,123 point rows and
2,744 division returns against its instructions and tapes in one
grouped run. The entry states and shared control leave continuous
replay open.

The [whole positive total](../../../VERIFY-187.md#the-whole-positive-total-in-one-word)
fits in 256 bits: every job polynomial stays below $2^{218}$. The
[native counter](check_edge_low256.c) reproduces all **37,278,589,560,845**
positive tail bits and fixes every digit of all eight one-edge
predictions. This is a numerical identity with the signed scalar
count, not a Lean proof.

For the first time on nibbles, the [pinned compiler](../../../VERIFY-187.md#fresh-lean-under-the-12-gib-cgroup)
ran the counts-first queue at `-M24576` under the 12 GiB cgroup with a
prebuilt copy of the pinned Mathlib. It rebuilt part of the 369
prerequisites of the certificate groups before the record closed. No
stage driver has run, so the 896-module audit remains **UNVERIFIED**.

Continue from [restart 43](../../../VERIFY-187.md#reproducing-restart-43)
at **job 43, probe 58**, the comparison in sample 14. The restart
contains division coverage alone. To count the zero words and point
move once, pass `--historical --completed-move` to the [union](check_zero_union.py).
The combined coverage is **121,554,089,362,717,676** positions
with **72,938 gaps** through first halt.

### Individual coverage in tranche 104

[Probes 58, 59, 61, 62, 63, 65, 66, 67, 69, 70, 71, 73, 74, 75, 77, 78, 79, 81, 82, 83, 85, 86 and 87](../../../VERIFY-187.md#probes-58-59-61-62-63-65-66-67-69-70-71-73-74-75-77-78-79-81-82-83-85-86-and-87)
ran serially from the live caller. Each slice started at the preceding
return. They close the two later interiors of sample 14 and the three
each of samples 15 through 21. Together they add **36,751,425,076,347,607** positions.
The [live caller](check_live_dispatch.py) checked all 2,123 point rows
and 4,032 division returns against its instructions and tapes in one
grouped run. The entry states and shared control leave continuous
replay open.

The tranche 103 receipts bind a removed checkout path and the
earlier head, so the [fresh counts-first queue](../../../VERIFY-187.md#fresh-lean-under-the-12-gib-cgroup-in-tranche-104)
started again at the tranche 104 head. At `-M24576` under the
12 GiB cgroup it chained **351 of the 369** prerequisite modules of the
certificate groups, each with only the standard axioms in its local
reports. The 352nd, `HasseEdgeDrainBounds`, exceeded the lane's 9 GiB
`memory.high` with 8.7 GiB in the host's swap and was stopped by
signal. Three [default-order queues](../../../VERIFY-187.md#the-default-order-queue-and-the-first-stage-driver)
then ran the `PrefixAudit265` stage driver, the first on this host, with
byte-identical output: 2,682 named axiom reports on 265 modules
including `commonTime` and `commonCountingFPT`, with only the standard
axioms. They stopped in turn at `HasseSiteFrame`, `HassePackedStep` and
`HasseStepOverlay`, on a line break and five linter warnings; all three
fixes are verified by standalone builds, the first two also in queue
receipts. A [pre-scan](../../../VERIFY-187.md#the-pre-scan-after-step-335)
of the remaining default order reached 248 of 488 modules and found
fourteen genuine proof errors, starting with `HasseSiteProjection` and
`HasseStepRestore`, that with their importers blocked 230 of the 830
modules of the independent scope at that revision.

The next job after [restart 66](../../../VERIFY-187.md#reproducing-restart-66)
is **job 66, probe 89**, the subtraction in sample 22. The restart
contains division coverage alone. To count the zero words and point
move once, pass `--historical --completed-move` to the [union](check_zero_union.py).
The combined coverage is **158,305,514,439,065,283** positions
with **72,915 gaps** through first halt.

### Individual coverage in tranche 105

[Probe 89](../../../VERIFY-187.md#probe-89-and-restart-67) ran the sample 22
subtraction in 56 serial slices from the live tapes. Its **990,145,178,720,667**
new positions bring physical coverage to **159,295,659,617,785,950** positions
with **72,914 gaps**. The grouped replay matched all 9,800 returns and
earns no additional positions. The [reverse check](check_probe_history.py)
matched both stops of all 62 published restarts.

Use the probe-only `direct67` for **job 67, probe 90**, the first rewind
in sample 22. The [restart check](check_probe_resume.py) reports the next
job from the actual clock cut. The [union](check_zero_union.py) adds the
historical zero words and the completed point move once when given
`--checkpoint 67 --historical --completed-move`.

The [sixth diagnostic pass](../../../VERIFY-187.md#accounting-for-the-scan)
left four errors, two timeouts and 245 skipped importers. Tranche 105
addressed the original fourteen proof errors, the latest four and
the remaining strict linter reports in source. The four latest failures
and their importers account for 172 modules. The two timeouts and
their importers account for 79 more. The [deferred order](check_clock_lean.py)
puts those 79 last. The 12 GiB lane blocked fresh Lean at `-M24576` on
resume. **New Lean work remains UNVERIFIED.** All 147 edited Lean
modules lie outside the [488-module receipt](../../../VERIFY-187.md#rechecking-prior-receipts).

### Individual coverage in tranche 106

[Probe 90](../../../VERIFY-187.md#probe-90-and-restart-68) and
[probe 91](../../../VERIFY-187.md#probe-91-and-restart-69) closed
the first rewind and comparison in sample 22. Their 112 serial slices
add **3,727,551,103,164,453** observed positions. Replaying the returns
matched the 9,800 caller rows and all sample clocks. The combined
coverage reaches **163,023,210,720,950,403** positions with **72,912
gaps**. The live checks still use grouped entry and shared control.

Resume from the probe-only `direct69` with **job 69, probe 93**,
the second rewind of sample 23. Keep both `probe90.log` and `probe91.log`
in the [preceding logs](../../../VERIFY-187.md#reproducing-restarts-68-and-69).
Use `--first 69 --end 70` for the next [restart](check_probe_resume.py).
To recover the current combined total, use `--checkpoint 69 --historical
--completed-move` in the [union check](check_zero_union.py).

### Individual coverage in tranche 107

[Probe 93](../../../VERIFY-187.md#probe-93-and-restart-70) checked the
second rewind of sample 23, [probe 94](../../../VERIFY-187.md#probe-94-and-restart-71)
its subtraction and [probe 95](../../../VERIFY-187.md#probe-95-and-restart-72)
its first rewind. Together they added **4,717,696,281,885,456** positions.
Each slice started from the live caller or the preceding slice's return.
Replaying the returns matched all 9,800 caller rows and all 49 sample
clocks. With the earlier zero words and point move the combined coverage
is **167,740,907,002,835,859** positions with **72,909 gaps**. Calculated entry
states and shared control leave continuous replay open.

Resume with **job 72, probe 97**, the subtraction in sample 24.
Use the probe-only `direct72` and include `probe93.log`, `probe94.log`
and `probe95.log` in the [preceding logs](../../../VERIFY-187.md#reproducing-restarts-70-through-72).
Use `--first 72 --end 73` for the [restart](check_probe_resume.py).
The [union](check_zero_union.py) takes `--checkpoint 72 --historical
--completed-move` to recover the combined total at this stop.

### Individual coverage in tranche 108

[Probe 97](../../../VERIFY-187.md#probe-97-and-restart-73),
[probe 98](../../../VERIFY-187.md#probe-98-and-restart-74) and
[probe 99](../../../VERIFY-187.md#probe-99-and-restart-75) closed the
subtraction, first rewind and comparison in sample 24. The three runs
added **4,717,696,281,885,780** distinct positions. Each used 56 serial
slices from the live caller. Replaying 4,536 logged division returns
and 2,123 point rows reproduced all 9,800 caller rows and all 49 sample
clocks. Coverage now totals **172,458,603,284,721,639** positions with
**72,906 gaps**. Calculated entry states and shared control leave
continuous replay open.

Resume with **job 75, probe 101**, the second rewind in sample 25.
Use the probe-only `direct75` and include `probe97.log`, `probe98.log`
and `probe99.log` in the [earlier logs](../../../VERIFY-187.md#reproducing-restarts-74-and-75).
Use `--first 75 --end 76` for the [restart](check_probe_resume.py).
The [union](check_zero_union.py) recovers the combined total at this
stop with `--checkpoint 75 --historical --completed-move`.

### Individual coverage in tranche 109

[Probe 101](../../../VERIFY-187.md#probe-101-and-restart-76),
[probe 102](../../../VERIFY-187.md#probe-102-and-restart-77) and
[probe 103](../../../VERIFY-187.md#probe-103-and-restart-78) closed the
second rewind, subtraction and first rewind in sample 25. The 168
serial slices added **4,717,696,281,886,089** positions. The incremental
restart matched independent reconstruction at both stops each time.

The [first point copy](../../../VERIFY-187.md#first-point-copy) read
**6,989,042,982,892,491** more positions. The fork sent the low
one to both temporary stacks. Each restore read the zeros before
reaching its buried one. The [caller](check_live_dispatch.py) consumed
all 1,596 copy rows after 2,123 point rows, and used 4,704 logged
division returns. All 49 calls and 9,800 return records matched.
Coverage totals **184,165,342,549,500,219** distinct positions with
**72,902 gaps**. Calculated entry states and shared control leave
continuous replay open.

### Individual coverage in tranche 110

[Probes 105](../../../VERIFY-187.md#probe-105-and-restart-79),
[106](../../../VERIFY-187.md#probe-106-and-restart-80) and
[107](../../../VERIFY-187.md#probe-107-and-restart-81) closed the
remaining scheduled interiors in sample 26. They covered the
subtraction, first rewind and comparison. Within each scan the 56
slices passed their returned states directly to the next cut. The [restart](check_probe_resume.py)
matched the independent rebuild at each stop. Advancing the three
logs together from restart 78 gave the same bytes.

The [first product](check_product_probe.py) begins after the 49
sample divisions. Its operands are 1 and 2. [Probe 196](../../../VERIFY-187.md#product-probe-196-at-restart-79)
checked a forward scan. [Probe 197](../../../VERIFY-187.md#product-probe-197-at-restart-81)
checked a rewind. Both use the [live caller](check_live_dispatch.py)
to carry the six tapes between successive cuts. Across the five
probes, coverage rose by **7,086,266,805,033,860** positions to
**191,251,609,354,534,079** through first halt. The **72,897 gaps**,
calculated entries and shared control leave continuous replay open.

Resume from the [probe-only restart](../../../VERIFY-187.md#coverage-and-next-job-after-restart-81)
`direct81` for **job 81, probe 109**, the second rewind in sample 27.
Use `--first 81 --end 82`. Include the three new division logs in
the [caller inputs](../../../VERIFY-187.md#reproducing-restarts-79-through-81).
Supply the two multiplication logs separately with `--product`.
Recover coverage at restart 81 with [check_zero_union.py](check_zero_union.py)
and `--checkpoint 81 --historical --completed-move --completed-copy --completed-product`.
The [reverse audit](check_probe_history.py) with `--combined` checks the
published stops before and after the copy and each multiplication scan.

### Individual coverage in tranche 111

[Probes 109 through 111](../../../VERIFY-187.md#reproducing-restarts-82-through-84)
closed the second rewind, subtraction and first rewind in sample 27.
Probe 108 was already included. The [live caller](check_live_dispatch.py)
handed all six tapes between successive cuts in each scan. The three
scans added **4,717,696,281,886,668** distinct positions. The
[restart](check_probe_resume.py) matched both the independent rebuild
and the single advance from restart 81. Through first halt the combined
total is **195,969,305,636,420,747** positions with **72,894 gaps**.
Calculated entries and shared control leave continuous replay open.

The [reverse audit](check_probe_history.py) can now read the caller's
division logs with `--initial` and `--native`. At restart 84 it used
5,040 logged sample returns and reconstructed the other 1,232.
It matched [all 79 restarts](../../../VERIFY-187.md#reverse-audit-through-restart-84).
The [saved inputs](../../../VERIFY-187.md#coverage-and-next-job-after-restart-84)
and `direct84` supplied the start of sample 28.

### Individual coverage in tranche 112

[Probes 113, 114 and 115](../../../VERIFY-187.md#reproducing-restarts-85-through-87)
closed the subtraction, first rewind and comparison in sample 28.
Probe 112 was already counted. The [live caller](check_live_dispatch.py)
passed all six tapes between cuts. Advancing three times, advancing
once with all three logs, and rebuilding from the original order
gave identical files. The scans added **4,717,696,281,886,938**
distinct positions. With calculated entries and shared control the
combined total through first halt is **200,687,001,918,307,685**
positions with **72,891 gaps**. Continuous replay remains open.

The [reverse audit](check_probe_history.py) now accepts the caller's
move, copy and product logs. It also accepts the three original
final-division logs with `--final-logs`. It checked all 224 final
returns and replayed 8,638 suffix words. It matched
[all 82 published restarts](../../../VERIFY-187.md#reverse-audit-through-restart-87)
using 5,208 logged sample returns and 1,232 reconstructed ones.

### Individual coverage in tranche 113

[Probes 117 through 119](../../../VERIFY-187.md#reproducing-restarts-88-through-90)
closed the remaining scheduled interiors in sample 29. The caller
carried the actual tapes through 56 returns per probe. Replaying
the three logs gave the same 9,800 grouped rows. The
[input reconstruction](check_probe_inputs.py) matches the published
hashes through restart 87 without counting those rows again. Only
the three new scans contribute to the increase of **4,717,696,281,887,193**
positions. The combined total is **205,404,698,200,194,878** positions with
**72,888 gaps**. The [reverse audit](../../../VERIFY-187.md#reverse-audit-through-restart-90)
matched all 85 published restarts. A continuous run remains open.

### Individual coverage in tranche 114

[Probes 121 through 123](../../../VERIFY-187.md#reproducing-restarts-91-through-93)
covered the subtraction, first rewind and comparison of sample 30.
The 168 live returns added **4,717,696,281,887,436** positions. The caller
passed the actual tapes down each sequence of 56 slices. Supplying the
same logs to the grouped dispatcher reproduced every row. The
[reverse audit](../../../VERIFY-187.md#reverse-audit-through-restart-93)
matched both stops of all 88 published restarts. With calculated
entries and shared control, coverage reaches **210,122,394,482,082,314**
positions with **72,885 gaps**. Continuous physical replay remains open.

### Individual coverage in tranche 115

[Fifteen probes](../../../VERIFY-187.md#reverse-audit-through-restart-108)
finished the scheduled interiors in samples 31 through 35.
Each passed live tapes down 56 successive slices. The 840 new
returns added **23,588,481,409,440,339** distinct positions.
Both stops of all 103 published restarts matched. Together with
earlier observations, the coverage is **233,710,875,891,522,653
positions** with **72,870 gaps**. Entry states are calculated and
control is shared. Continuous physical replay remains open.

Use [restart 108](../../../VERIFY-187.md#coverage-and-next-job-after-restart-108)
for **job 108, probe 145**, the subtraction in sample 36. Probe 144
is already counted. Advance `direct108` with `--first 108 --end 109`
and only the new division log.

## Near-optimal jump score histograms

[Near-optimal and optimal counts, ranking and sampling by modular width](MODULAR-NEAR-OPTIMAL-JUMPS.md) uses local repair, signed seam inversion, and a [scalable prime cross-bump moment oracle](PRIME-CROSS-MOMENT-ORACLE.md). The stitched replay checks 4,608 exact profiles with every prime request served by the scalable oracle. Identified proof pieces and replay are not an end-to-end Lean complexity theorem.
