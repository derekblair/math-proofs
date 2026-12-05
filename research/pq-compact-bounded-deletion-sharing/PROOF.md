# Compact bounded-deletion sharing for revocable rook grants

## Scope and result

There are q×q trustee positions. The intended grant accepts any size-g
matching of row-column positions (g-rook set). Faulty/exposed trustees
are covered by at most b full lines. Earlier honest share emissions
are covered by at most t full lines plus at most s individual cells.
Budgets count a lifetime audience for a fresh attempt, not momentarily
exposed nodes. An authenticated erasure acknowledgment seals a
participant before sending the ACK; already emitted material cannot
be recalled. The requesting agent chooses and reorders classical
messages, not trustees' real identities or the authoritative policy.

The companion exact heterogeneous construction accepts any ACK set
whose un-ACKed graph has matching number at most
k=g−b−t−s−1. It realizes the full exact grant access function, but
an explicit replicated-XOR CNF realization uses binomial(2q−2,g−1)
field words per trustee. We obtain a much smaller **promise access
structure**: every g-matching recovers, and every exposed view in an
independently defined revocation hazard family is perfectly private.
Other coalitions are not classified in this security claim; some
that have no g-matching do recover. This distinction, not a proof
of small monotone span programs for arbitrary matching graphs, is
what permits the compact result.

Assume 1≤g≤q and b≤k so that accepted ACKs can be obtained after
up to b silent lines. Require a compact-policy ACK to leave its
un-ACKed graph X covered by at most k lines, with at most
c0=floor(b/2) of the minority orientation; i.e. either at most c0
columns or at most c0 rows. This suffices to retain all the previous
minimum ACK counts under *any known silence pattern* consisting
of a rows and c columns with a+c≤b. Include those a+c lines in the
un-ACKed cover and add k−a−c lines in its majority orientation.
Then the minority count is min(a,c)≤c0 and the resulting ACK
count is the previous exact optimum
q(q−k)+min(a,c)(k−min(a,c)). With no silence use k parallel
lines. This does not retain every arbitrarily shaped ACK set,
nor every favorable ACK completion time in the denser protocol.

For such a cut the set of all trustees whose shares can be recovered
in a pending race is contained in X plus at most b+t lines and
s individual cells. Using the more favorable orientation of the
chosen cover of X, it is contained in a union of columns C and
rows A, plus a set of at most s spill cells, with

    |A| + |C| ≤ k+b+t = g−s−1,
    |C| ≤ B = min(g−1, floor(b/2)+b+t),                       (1)

or the transposed condition. This defines the protected hazard
family independently of the secret-sharing construction. Actual
fault and emission choices can be adaptive. Count an honest
dispatch before delivery; do not infer erasure from merely
failing to see a share response.

## The bounded-deletion Hall tests

For a set of cells Y and a column set D, a column-deletion test
accepts if at least g−|D| distinct rows have a cell in Y outside D.
The transpose additionally tests distinct columns after deleting
row sets. Each is monotone in Y. Every g-matching passes *all*
tests: removing |D| columns deletes at most that many matching
cells, and the remaining rows are distinct. In the absence of a
promise restriction, all deletion sizes through g−1 in even
one orientation give the exact matching access function by the
matching-cover theorem, so sparseness of the checked sizes is crucial.

In the protected hazard model take the orientation in (1). Deleting
exactly C leaves at most |A|+s≤g−|C|−1 active rows, so this test
fails. Small spill budgets allow omitting even more clause sizes.
In fact some test fails at **every size**

    d ∈ [|C|, min(B, |C|+s)].                                (2)

To prove this, let e≤s be the number of active rows outside A
after deleting C. Each of these spill rows is nonempty, with
at most s cells in total across them. To test size d=|C|+j,
where j≤s, it is enough to eliminate
r=max(0,e+j−s) of the e spill rows using j more columns.
If r>0, choose any r of the spill rows. They contain at most
(s−e)+r=j cells, because all e−r remaining rows each account for
one of the at most s total cells. The columns of those chosen
rows number at most j. Delete them and pad the deletion to j
new columns (there are enough since d≤B≤g−1<q). If r=0 simply
pad arbitrarily. In either case at most s−j spill rows remain,
so the total number of active rows is at most
|A|+s−j≤g−d−1. This proves (2), including multiple spill cells
in one row without assuming independent coordinates.

It suffices to test the size ladder

    T = { B−m(s+1) : m≥0, m(s+1)≤B }.                         (3)

Every interval in (2) contains a size in T: pick the least
size in T not below |C|, whose distance above |C| is the
remainder of (B−|C|) modulo s+1. Check all subsets of each such
size, in both orientations, and AND the answers. The scheme
has no random correctness or privacy error on these two
specified families. It is an exact separator, not a randomized
approximation on arbitrary grid inputs.

## Perfect linear realization and actual costs

Choose one independent field word for each tested clause,
subject to the XOR of all these words equaling the target
uniform gate mask R. For each column-deletion clause D, share
its component at threshold g−|D| across the q row identifiers
using an ordinary field-linear polynomial secret sharing, and
give the row's share to every cell in that row outside D.
For a transposed clause do the transpose. Within a clause,
duplicate row shares do not increase distinct evaluations.
Different clause sharings have independent private polynomial
randomness. Exactly the AND of clauses can reconstruct R; if
at least one clause fails its component is still one-time
uniform in the observer's joint view, hence the XOR mask is
perfectly hidden. Equivalently this is a monotone span program
for the separator, not for all exact matching coalitions.

Per trustee, the number of field elements and total row count
of the linear scheme are, respectively,

    W = 2 sum over d in T of binomial(q−1,d),   total q² W.

Indeed a trustee participates in column clauses not deleting
its own column, and row clauses not deleting its own row.
For fixed b,t this is polynomial in q; exponent B need not
be small when those budgets grow. Use a binary field with
enough distinct nonzero identifiers. A trusted offline dealer
and private authenticated provisioning are assumed, as for
the previous perfect shared-mask models. No computational or
probabilistic substitution is needed for this combinatorial
construction.

**8×8 case.** Take b=1,t=0,s=1,g=7: k=4,c0=0,B=1,
and T={1}. There are 16 single-deletion threshold-6 clauses
and just 14 field elements per trustee, versus 3,003 in the
companion replicated-XOR CNF for the full exact access function.
At 256 bits per field word those raw stocks are 448 vs 96,096
bytes per trustee, excluding framing, transport and controls.
The policy still has all 322,560 g-rook grant options and
minimum 32 erasure ACKs with either one silent row or column.
A seven-trustee collector can send only six evaluations for
each of sixteen clauses, 96 field words, or send all recorded
evaluations from those trustees, 98 words. Thus this is a
setup-size improvement over the exact-explicit-CNF baseline,
not a general claim about grant bytes (a selected DNF branch
needs only seven words, with much larger setup), measured
latency, or peak trust-plane work.

Within the single-deletion AND architecture all 16 clauses are
necessary for the actual worked hazard family. For each column
i take four full un-ACKed rows and that column as the exposed
line, with no spill. Deleting column i is the sole failing
clause: every other column deletion leaves a full column,
and after any one row deletion some full row remains. With
the transpose this proves necessity of every one of the sixteen
clauses, not a size lower bound for arbitrary linear schemes.

**Explicit false-positive witness.** The union of any three
whole rows and three whole columns on this grid has maximum
matching six (by the line cover and achievable six), but a
single deletion of either kind leaves another complete line
of the deleted orientation. Consequently all sixteen tests
pass. This view is outside the protected hazard family. A
deployment with arbitrary broadly correlated exposure cannot
substitute this promisingly small share count for the
full-access guarantee. Honest workflows can still require
a matching certificate for any advertised approval, but an
out-of-model coalition with enough actual stored input could
bypass that workflow.

## Independent lower bound for the full exact access function

For the unrelaxed q×q access structure, a coalition must
recover iff it has a g-matching, and every other coalition
must be perfectly private. Suppose 2≤g≤q. Condition on the
shares of g−2 entire rows, leaving at least two rows. These
known shares alone are unqualified and reveal nothing about
the secret. Restrict to any two other rows. Two cells in those
rows give exactly a qualified pair iff they lie in distinct
rows and columns: then the g−2 complete rows can fill distinct
unused columns, and if their residual matching is at most one
the union cannot reach g. This works with g=q too. The residual
pair graph is a crown graph, complete bipartite apart from
same-column pairs. Conditional correctness/privacy follow
from the original exact rules for the union with the known
rows, including for any fixed nonzero-probability conditioning.

For q≥3 any disjoint pair in these two rows can be the middle
two vertices b,c of an induced path a,b,c,d. For example use
(0,0),(1,1),(0,2),(1,0), in that order, and permute coordinates
to align the specified middle pair. The P4 share entropy
obstruction even controls the sum over those two vertices.
Write H for share entropies in the conditional scheme and let
L=H(secret)>0. Strong submodularity gives
I(a:c|b)≥L because ab and bc qualify and b does not, and
I(b:d|ac)≥L because abc and acd qualify but ac does not.
Also H(bc|ad)≥L since ad is private and abcd can recover.
The elementary entropy identity/inequality
    I(a:c|b)+I(b:d|ac)+H(bc|ad)
      = H(c|b)+H(b|a)-H(c|a)+H(c|ad)
      ≤ H(c|b)+H(b) = H(bc)
follows by expanding the conditional terms. Thus every disjoint
pair has sum of its two share entropies at least 3L conditioned
on the known rows, and hence also unconditionally. The disjointness
graph on q² cells is regular of degree (q−1)². Summing over all its
edges gives, for any perfect exact sharing (including nonlinear),

    sum of all q² share entropies ≥ (3/2) q² H(secret).

This is a linear-in-the-number-of-participants rate obstruction,
not a superpolynomial size lower bound. The classic graph P4
bound is prior; taking this conditional minor and averaging
it over the exact matching access structure is the step used
here. A stronger core bound cannot simply use a set of private
neighbors unless those neighbors are mutually independent (see
[Csirmaz and Tardos, Definition 1.1](https://arxiv.org/pdf/1302.4609)).

For a scalar monotone span program over any field (one field
symbol of secret), an integer obstruction holds at q≥3:
**at least 2q²−q rows**. Every cell is pivotal for some
g-matching, so needs at least one row in the program. Suppose
two disjoint cells both had exactly one row. Condition as
above on g−2 complete rows outside their two rows; algebraically
quotient the span space by all components from those known
rows. The nonzero target survives because the known rows alone
are unqualified. In the residual two-row graph, the disjoint
cells can be the two middle vertices b,c of an induced path
a,b,c,d: one explicit order is (0,0),(1,1),(0,2),(1,0).
Every singleton is unqualified.

For arbitrary-dimensional endpoint spans A and D, select
vectors a in A and d in D occurring in reconstructions from
ab and cd. Both are nonzero and not proportional to the
one-dimensional b and c, respectively, by singleton
unqualification. The b,c vectors span a plane containing the
target (because bc qualifies), so both a and d lie in it.
If a and c were nonparallel, ac would qualify; hence a is
parallel to c. But d is not parallel to c, so a,d span that
plane and ad qualifies, a contradiction. Thus two disjoint
cells cannot both have one row. A family of cells pairwise
sharing a row or column lies on a single line: as soon as
two share a row with differing columns, every other cell
must be on that row; the transpose is symmetric. At most q
cells are one-row holders, giving the stated count. This
scalar bound applies to the full exact access function, not
to our separator or to arbitrary vector secrets.

## Quantum and operational boundary

With an ideal trusted dealer and perfectly private classical
share provisioning, every allowed pending exposed view fails
at least one tested clause. This gives information-theoretic
hiding of the one-time gate mask even for a quantum observer
whose API messages and exposures are classical. With adaptive
choices, each prefix of a permitted monotone exposure pattern
is also in the downward-closed hazard family. Simulate the
whole ideal history with a fixed dummy mask: the restrictions
to all such histories have identical distributions for every
mask, including quantum side state produced from those
classical outputs. Visible control metadata must not encode
additional hidden share values; no deterministic public hash
or signature of a still-hidden share is assumed.

A body encrypted under independent K can carry a device-bound
capsule of U=K XOR R under separately assumed appropriate
authenticated KEM/DEM. Give U even in the clear to the observer
for the protected attempt: since R is uniform and the permitted
shares reveal none of it, U and the allowed view can be
simulated without K. Body confidentiality then uses a
suitable classical-interface QPT AEAD assumption. Device
and trustee ephemeral decapsulation/provisioning state must be
truly erased or counted in the exposure budget. Every attempt
uses independently sampled sharing with an authenticated scope;
cross-epoch or duplicate replies do not add coalition positions.
This is not a full protocol proof, a production design, or a
new cipher. No protection is claimed once another channel
or authorized device leaks the same K, upon authority
compromise, or for unauthorized views outside the promise.

## Primary comparisons and replay

- [Babai, Gál and Wigderson](https://people.cs.uchicago.edu/~laci/papers/span1.pdf)
  prove polynomial size **non-monotone** span programs for
  perfect matching. That does not imply a monotone span program
  when only present cells have available shares.
- [Monotone Circuit Complexity of Matching](https://arxiv.org/abs/2507.16105)
  gives exponential lower bounds for **Boolean monotone circuits**
  for unrestricted bipartite perfect matching, not for
  monotone span programs. The present work proves neither
  an unrestricted compact matching MSP nor its impossibility.
  [Nir, TR26-146](https://eccc.weizmann.ac.il/report/2026/146/)
  studies worst-case linear sharing across all access structures;
  it does not settle this particular full access function.
- [König's matching-cover theorem](https://arxiv.org/abs/2009.03780)
  yields the prior explicit exact CNF. Generic monotone sharing
  constructions such as [Ito, Saito and Nishizeki](https://onlinelibrary.wiley.com/doi/abs/10.1002/ecjc.4430720906)
  and ordinary field threshold sharing are prior. Here the
  domain-specific promise enables bounded deletions and the
  spill-deletion ladder. No publication priority is claimed.
- [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)
  and [RFC 5116](https://www.rfc-editor.org/rfc/rfc5116.html)
  describe relevant assumed components, not this application
  or a security level for its complete composition.

Lean checks the grant distinct-coordinate clause bound,
spill budget and ladder arithmetic, and concrete record counts.
It does not check all entropy or cryptographic arguments.
verify.py independently enumerates all 322,560 8×8 grant
matchings, 145,600 line-and-spill hazardous schedules,
sixteen indispensable clauses in that architecture,
6,718 arbitrary small multispill witnesses, a known false
positive, and the induced P4 conditional minor fixtures.
No network, actual keys, real policy, or service is exercised.
