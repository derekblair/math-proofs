# One-error correction with reusable Hall-only storage

## 1. Model and result

The trusted dealer has already shared a fresh field key as the sum of
independent Shamir clause constants on an 8×8 grid. For each orientation
and each allowed deletion set D, threshold is 7−|D|. The clause assigns
one independently uniform polynomial of degree at most threshold−1,
replicating its row evaluation across all columns outside D (and
transpose analogously). All row and column base locators are distinct
and nonzero within their own axis and common across that orientation's
clauses. The 14-word/trustee parallel-promise scheme uses every singleton
D; the 44-word/trustee broader scheme uses sizes 0 and 2. It is essential
that the dealer is trusted, the original clause polynomials have the
prescribed independence, and the worker input states are those thus
provisioned. This is not a VSS protocol.

The private honest collector sees only the public grant, independent
metadata, and one reply from each member of a fixed 14-cell cohort.
One physical member can substitute its entire reply, and all others
reply correctly. There is no additional key-dependent helper, dealer
message, or oracle, and no claim about availability if more participants
are unavailable. Protected stale coalitions and the previously honest-only
seven-rook grants are unchanged; proper setup isolation and private
genuine replies remain explicit assumptions. Across attempts use fresh
sharing. Pointwise correctness applies to every supported honest
preprocessing outcome and every single response replacement.

**Results.** Among minimal 14-cell candidates (degree ≤2 on both axes),
the parallel scheme corrects if and only if the cohort has exactly two
isolated edges plus a 2-regular core on the remaining six rows and
columns. Every one of these layouts corrects with **two field words per
trustee, 28 total**, using the existing 14 stored words and no new setup
or secret-dependent helper. The broader 44-word setup cannot correct on
any minimum cohort even if trustees send their complete raw states.
This is a layout/storage tradeoff, not a comparison of security outside
the stated stale promises. The 28-word construction is an upper bound;
we do not prove general download optimality.

## 2. Exact full-state barrier and layout classification

Fix a clause and discard the cohort cells killed by D. Let r be the
number of active groups, with s groups of multiplicity one and the rest
of multiplicity two. If r<t for the clause threshold t, even genuine
states cannot determine its constant. Otherwise the minimum cross-key
distance in physical trustees is the sum of the r−t+1 cheapest group
multiplicities:

    (r−t+1) + max(0, r−t+1−s).

Indeed a polynomial difference of degree ≤t−1 can vanish in at most
t−1 distinct nonzero locators, and the product of (X−x) over the chosen
t−1 vanishing locators has nonzero constant and attains that distance.
This also proves the r<t case by vanishing on all r groups.
Independence permits these two supported worlds to agree in every other
clause, so sending arbitrary nonlinear local messages cannot increase
their cross-key distance. At distance at most two an ambiguous
transcript is created by splitting the differing trustees across the
two possible worlds, replacing at most one reply in each. This does
not require the observer to see the other trustees' replies; exact
correctness must hold even for fixed replacement values in each of
those worlds. For independent raw sharing, the minimum across clauses
is also achievable with all raw replies: decode any unique valid
codeword in the one-error ball in each clause and recover its constant.
Consequently one-error correction is possible exactly when every
clause has r≥t+2, or r=t+1 and s≤1.

The geometric minimum-cohort theorem independently forces degree ≤2
on both axes for every 14-cell one-error cohort: with degree≥3 and top
five parallel line load≤10, the other three lines hold at least four
cells, making sixth load≥2 and top five ≥11, a contradiction. Five
parallel lines plus a spill then cover ≥12, and stale-state privacy
makes distance three impossible. Thus we may restrict to degree≤2.

* **Broader 44-word provision.** Its empty-deletion clause has t=7.
  Either ≤7 groups are active, or there are exactly eight with at least
  two singleton groups because only 14 cells are present. The grouped
  criterion always fails. This is the real bottleneck in the retained
  representation, not an information-theoretic impossibility of
  the broader stale policy itself: a separate 11-private ramp can
  correct here, as in the distance-frontier note. Existing raw states
  cannot emulate that extra layer.
* **Parallel 14-word provision.** Here t=6. If only seven rows are
  occupied, all seven have degree two, and a degree-two column
  deletion leaves seven rows with two singletons. If eight are
  occupied, exactly two are singleton rows. Deleting a degree-two
  column incident to one such row either kills both singleton rows
  (r≤6), or kills one and makes a previously double row singleton
  (r=7,s≥2). Hence both singleton rows must meet singleton columns.
  There are then eight occupied columns (two singleton columns plus
  twelve other cells and maximum degree two), precisely two singleton
  columns, and those two edges are isolated. Conversely, deleting
  an isolated column leaves seven rows with one singleton; deleting a
  core column retains all eight rows. Transpose proves every clause
  is correctable exactly for the stated layouts. The 2-regular
  bipartite core decomposes into even cycles and thus two complete
  six-rook matchings. Appending the two isolated cells gives two
  eight-rook tracks, so the chosen cohort includes legitimate grants.

No privacy is added to coalitions outside the actual scope; e.g. the
original parallel scheme's three full rows plus three full columns
false positive is unchanged. Release authorization remains a separate
trusted grant check.

## 3. Two reusable syndromes from one orientation

We give one field-word contribution per trustee for each orientation.
Let alpha,beta be the isolated row locators. Assign public residue
z_i=0 to the first isolate, z_i=1 to the other, and distinct residues
to the twelve core cells by the construction below. These residues
may depend on the chosen public cohort; they are not stored masks or
extra dealer data. Use a field of order >24. This works even for
unrelated row and column locator sets, since the axes' residues are
chosen separately.

For a deletion clause j, let X_j be the surviving distinct row
locators, and for x∈X_j set

    v_x = 1 / product_{u ∈ X_j, u ≠ x}(x-u),
    C_j = -product_{u ∈ X_j}(-u).

The Lagrange weight for evaluation at zero is C_j v_x/x. The leading
coefficient identity gives `sum_x v_x Q(x)=0` when degree Q≤|X_j|−2.
Every original polynomial P has degree ≤5. We assign two aggregate
gain targets A_x and B_x to the local copies in a row and require

    sum_{i in surviving row x} w_ji = A_x,
    sum_{i in surviving row x} z_i w_ji = B_x.

For a double row there is a unique solution by distinct residues.
For a single row the constraint is B_x=z_i A_x, as enforced below.

* **Delete an isolated column.** There are seven distinct locators,
  and exactly one single surviving row, the other isolate. Use
  A_x=C_j v_x and B_x=z_other A_x. Both rows of gains annihilate P,
  and sum_x (A_x/x)P(x)=P(0).
* **Delete a core column.** There are eight locators. Use
  A_x=C_j v_x (1+k_j x), B_x=C_j v_x b_j(x), where

      b_j(x) = (1+k_j beta) (x-alpha)/(beta-alpha).

  Both degree-one multipliers annihilate P by the degree bound on
  xP. Dividing A_x by x produces the zero-evaluation row plus the
  annihilating extra constant multiple k_j C_j v_x; again the target
  is P(0). For alpha and beta the required singleton relation is
  already satisfied by residues 0 and 1. The two other singletons
  are the surviving core edges in the rows that lost a cell; assign
  their two residues b_j(x)/(1+k_j x).

The latter assignment is globally consistent: each core cell is
made such a survivor by the deletion of exactly one core column,
namely the column of the other edge in that cell's row. We choose a
parameter k_j for each of the six core columns successively. Avoid
four bad values (poles on the two isolates and the two new singleton
locators). The ratio is a nondegenerate fractional-linear map of x
fixing the two assigned isolate outputs, so the two new residues are
distinct and not 0 or 1. For any one of the two new x, the ratio as
a function of k_j is injective on its allowed domain because
x≠alpha,beta. Thus each previously assigned core residue forbids
at most two parameter values. At most ten such residues have
already been used, so there are at most 24 excluded values. These
choices can be made publicly by testing any 25 distinct field
elements; their randomness is neither needed nor used.

Define the orientation word U_i = sum_j w_ji P_j(x_i) with missing
slots weighted zero. Honest vectors obey

    sum_i U_i = 0,        sum_i z_i U_i = 0,

and the orientation secret is sum_i U_i / x_i. A corrupted coordinate
adding nonzero epsilon gives syndrome pair (epsilon,z_i epsilon);
recover the unique changed identity by the ratio and subtract
epsilon. Zero error gives (0,0). Use the transpose version for the
other orientation, which permits distinct public residues of its
own. A single physical bad trustee changes at most one coordinate
per orientation, so both components decode even when their error
values differ. Combine recovered orientation secrets. Signatures
are not needed to prove mathematical correction within the ideal
tagging/one-substitution abstraction; no real authentication or
side-channel guarantee is claimed.

For comparison, a simpler scheme sends 44 words with no extra setup:
use two orientation-split one-error *detectors* on the two
eight-rook tracks (16 words each), plus a 12-word direct core-only
reconstruction. If a track passes its key is correct; if both fail
the unique bad identity is a joint isolate, so every core reply is
genuine. Core-only reconstruction works because deleting one line
cannot remove an entire perpendicular degree-two core group.
The 28-word scheme corrects directly in a single round rather
than taking that fallback route. Not counted: context broadcast,
identity verification and transport overhead. No latency claim.

## 4. Verification and literature

The ingredient that a polynomial evaluation row annihilates low
degrees and the two-syndrome correction are standard
[Reed–Solomon coding](https://doi.org/10.1137/0108018). The new subject
of these claims is the exact cohort classification and local
gain compatibility under a fixed, independent, replicated Hall
representation, not a new MDS code, KEM or unconditional priority.
Related robust threshold constructions such as
[Bitar–Jaggi](https://arxiv.org/abs/2002.03374) vary setup/active
adversary modeling and do not provide these fixed-share identities.

Correction.lean checks the grouped-cost criterion, arithmetic empty-
clause obstruction and packing counts in the kernel. The layout proof,
coding identities and residue assignment proof above are written,
not formalized. Standalone Python controls exercise all three possible
core cycle-type partitions (6, 4+2, 2+2+2 in axis group counts),
192 oriented relabelings with varied locators at field order 29,
75,264 nonzero one-symbol substitutions, and 315 grouped-distance
tests. No real system, target, implementation verification, or
negotiation assumptions are introduced.
