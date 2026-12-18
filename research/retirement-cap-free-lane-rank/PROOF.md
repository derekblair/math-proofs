# Cap-free rank batches under bounded raw lane exposure

## Statement and threat model

This is a conditional access-layer composition on the fixed unary
retirement graph, not a new KEM. It removes the visible Open cap of
the prior bounded rank-batch result under an explicit budget on
cumulative raw lane exposure. Lease or authorization policy is still
enforced independently, and a challenge key itself must never be
handed out. Old Opens are retained forever and the guarantee does
not rely on resetting a counter. No refresh is necessary for the
fixed enrolled catalogue addressed here.

There are m fixed object IDs and LANE_COUNT seed vertices designated
as export lanes, with distinct domain-separated QPRF basis cells per
lane. The primitive, immutable authentication, clean enrollment,
eventual raw reveal semantics and quantum adversary/classical API
are those of the ranked-export theorem, archive SHA-256
8ab019163cafbf26d19c35ed622f3abe68ec137885bbef59dddf8eec1984c27c.
No real attack, mutable ciphertext processing, key-checking with
application ciphertexts, or side-channel interface is included. Each
object j has a fixed nonempty mandatory lane set Gamma(j); Open can
return only the object row's key, not intermediary contributions.
Its row has nonzero blocks precisely on those lanes. A raw archive
spans the cumulative union of lanes reachable from any exposed
vertex; F denotes that set. Multiple exposures count jointly.
The permitted capture sets are a fixed public family; no claim
under arbitrary raw-exposure sizes.

If F captures all mandatory lanes of an object, no protection of its
already derivable key is attempted. Let J_F be the objects having
at least one mandatory lane outside F. We seek joint privacy for
a challenge subset of those J_F, even when ALL other catalogue
objects have been opened adaptively, before and after Test, subject
only to the exact object's own Test/Open exclusion and the
permitted raw archive families. A fixed enrolled catalogue has
finitely many distinct opens, but there is no lesser cap or
lifetime counter. Begin/test/select/retire timing and lawful
reveals remain classical and adaptive for a QPT adversary.

## Exact capacitated Hall characterization

Lane i is allocated a positive integer d_i basis cells. For a fixed
capture set F, delete all columns in F from the coefficient matrix.
The full row rank condition on the surviving object rows is
equivalent to the feasibility of simultaneous independence over
a sufficiently large field, for all capture sets, precisely when

    for every permitted F and every U ⊆ J_F,
    sum_(i∈Gamma(U) minus F) d_i >= |U|.

Here Gamma(U) is the union of mandatory lane sets of those objects.
Necessity: the rows in U are supported only on that many columns.
Conversely, expand each lane into d_i columns with identical
eligibility in the object/column bipartite graph. Hall gives a
matching of J_F to distinct eligible surviving columns. Restrict
to the matching's |J_F| columns, put a separate indeterminate
on EACH eligible row and column entry, and put zero on the
others. Its determinant is a nonzero polynomial over any field:
the matching term occurs once, because different permutations
use a different entry in at least one row. Thus it cannot cancel
even in characteristic two. Empty J_F needs no determinant.

Take a product of one such minor determinant for every permitted
F and one factor for every eligible entry (forcing nonzero
coefficients, hence the declared mandatory blocks). This is nonzero:
the polynomial ring over a field is an integral domain. Its total
degree is

    deg ≤ sum_F |J_F| + sum_j sum_(i∈Gamma(j)) d_i.

If field size q exceeds this number, the standard elementary
polynomial zero bound gives nonzero probability of a good
coefficient matrix under independent uniform entries. For
completeness, that bound follows by induction on the number of
variables: regard the polynomial as a univariate in its last
variable of degree k, with leading coefficient a polynomial of
degree at most total-degree minus k. Outside the zero set of the
leading coefficient there are at most k roots in the last
variable. Combining the two failure probabilities yields at
most degree/q. Together with Hall necessity this proves an exact
allocation feasibility criterion. It is an existence theorem or
an efficiently verifiable search when the declared family can be
enumerated, not an efficient coefficient constructor for all
implicit families. The complete pattern below needs no search.

## Why it removes the visible-open cap

For any admissible complete archive F, the row vectors for J_F
are independent after deleting F. After restriction every row
outside J_F is zero. Hence any challenge subset of J_F is
independent modulo ANY other visible rows, even all of them.
Use the ancestor-closed shield theorem from the preceding packet.
For the exact-archive shield one may take the ancestors (including
self) of all unexposed export lanes: every named raw vertex avoids
this shield, because membership would reach one unexposed lane.
Any extra seed vertices in the shield cause no rank problem.
A finite family can guess this shield with a canonical compatible
choice, or use beta/q thinning; the family size/compatibility
calculation must be accounted for. No exponential computation is
silently counted as efficient.

In the final shield hybrid, export basis cells under the shield
are independent uniform even given all outside material.
A fixed complete independent row system therefore gives an
independent uniform catalogue on J_F given that outside material.
For the adaptive case this statement is not applied by conditioning
on a transcript-selected archive. Instead, fix the preselected shield
and use the prefix rank proof: an Open is either already set by
previous Opens or is independent of all previous Open and Test
constraints; a new Test is independent modulo prior Opens and Tests.
Abort before an answer that violates rank or reveals a shield
ancestor. The real and ideal score distributions at the final
hybrid are identical by induction on this classical query history,
including later adaptive exports. Exact beta/q thinning at completion
applies in both challenge worlds. The reduction is

    Adv ≤ 2 epsilon E[|I|]/beta

for a common per-source QPRF advantage estimate epsilon at matched
resources. This includes both challenge-world hybrid paths, not an
unconditional primitive advantage. If an admissible final transcript
has all but its tested objects opened, the statement still applies.

## Complete mandatory pattern: explicit and integer-optimal

Let all m objects require every one of ell lanes (ell≥1) and permit
up to f<ell cumulatively captured lanes. Write r=ell-f for the
minimum survivor count. Full rank holds if every r surviving
lanes supply at least m columns AND suitable coefficients are used.
Thus the sum of the r smallest d_i must be at least m. In sorted
order the r-th smallest is at least ceil(m/r); the other f lanes
must have at least as many, which gives lower bound
m+f*ceil(m/r). Positivity also gives ell. These are both tight:

    minimum total D = max(ell, m+f*ceil(m/r)).

If m<=r, allocate one cell per lane. Otherwise write m=r a+b,
0<=b<r. For b=0 allocate a per lane. For b>0 allocate a+1
to f+b lanes and a to the other r-b lanes. The r cheapest
lanes then sum to exactly m. This optimizes total basis calls
in this linear basis architecture, not arbitrary cryptographic
implementation cost or protected seed bits.

Use a distinct nonzero field locator a_c per basis column (field
size at least D+1). Row j indexed 0<=j<m has coefficient a_c^j
in column c. Every entry is nonzero and any m columns form an
invertible Vandermonde matrix, including in characteristic two.
Every surviving set with ≥m columns gives full rank. At f=ell-1
this degenerates sharply to m cells/lane, so there is no basis
count improvement against the direct independent-cell comparator
when one last lane must alone protect the full catalogue. This
exact obstruction explains which raw capture regime enables the
cap-free win; the visible-open guarantee itself is not weakened.

## Extra redundancy can tighten an adaptive reduction

For a shared-ancestor star, all common ancestors are never raw
exposed. Only terminal leaves may be raw exposed. Example:
permit the first full snapshot only at a cut resident solely
in at most f terminal sources; later honest descendant updates
do not add reachability. Raw exposures outside that model are
not claimed safe. With equal d per lane and all objects mandatory
on all lanes, choose to omit a uniformly random g-set of terminal
lanes with f<=g<ell and (ell-g)d>=m. Retain all common ancestors
and every nonomitted terminal in the shield.

Since ANY such retained star has enough columns for full rank,
compatibility requires only avoiding the raw exposed terminals.
For t<=f actually exposed identities,

    q = binom(ell-t,g-t)/binom(ell,g);
    beta = binom(g,f)/binom(ell,f) <= q.

Exact thinning is efficient by integer arithmetic, incorporating
adaptive histories in both worlds. For nonuniform optimum
allocation simply take g=f; its survivor bound holds by design.
Extra cells thus permit a concrete tradeoff with the reduction
loss, not a claim of higher actual cryptographic strength.

## Matched resource comparison

The direct comparator uses one independent export PRF output per
object-mandatory-lane incidence and sums them at the same sealed
evaluator, with exactly the same allowed raw captures, retained
all-other-open history, provisioning, object-slot policy and
retirement graph. Complete support means ell*m direct PRF calls
for a full batch. The optimized architecture uses D calls
inside a trusted batch and stores D basis words if fully cached.
Per-object work is not improved by this comparison. The public
coefficient matrix need not be materialized for the explicit
Vandermonde case; D public locators suffice, or use an injective
deterministic public locator schedule from column numbers. Generic
sparse support may require materialized coefficients, and matrix
certification/setup is additional.

For dense complete support, a naive batch uses mD field
multiplications and additions. A faster asymptotic option computes
the degree-(m-1) truncation at X=0 of

    sum_c Z_c/(1-a_c X),

whose coefficient j is the required Vandermonde sum. A balanced
rational product tree combines numerators/denominators by
(N1*D2+N2*D1,D1*D2). Each leaf is (Z_c,1-a_c X).
Polynomial multiplication of arithmetic cost M(k), with the
usual superlinear regularity, yields O(M(D) log D) field
operations for the tree; power-series inversion with constant
term 1 and truncation add O(M(m) log m) via Newton doubling.
These are optional arithmetic bounds, not a timing claim.
Temporary secret workspace, erasure and constant time remain
external engineering obligations.

* Eight lanes, f=2, m=512: exact minimum D=684 vs direct 4,096
  (about 5.99-fold fewer PRF calls). Cache up to 21,888 B at
  32 B/cell, versus streaming direct labels; at g=f the shield
  success bound is 1/28. Public locators can be generated.
* 64 lanes, f=4, m=512: exact total minimum is
  D=548 (36 lanes with nine cells, 28 with eight). Uniform d=9
  needs 576 cells. Using d=16 (D=1,024) still takes 32-fold fewer PRF calls
  than 32,768 direct labels, with a 32,768 B basis cache and
  g=32 for a stronger beta=35,960/635,376. This is about 17.67
  reciprocal shield probability, apart from the two-world and
  per-shield-source QPRF hybrid terms.

In both models independent lanes may be provisioned by
independently authenticated ML-KEM-768 sessions and a separately
approved KDF; bootstrap/decapsulation state must be outside
later archives or erased in the trusted clean boundary. Both
send the same 1,088-byte standardized ciphertext per lane
(and, if transmitted, same 1,184-byte encapsulation key), excluding
identical signatures, graph records and any common service
header. FIPS 203 is not changed. Relative costs are counts of
specified operations/words, not a measured throughput or
standard security-profile improvement. If the trusted sink
actually hands out target keys, or a visible ciphertext checks
a challenge key, the experiment is no longer this one.

## Primary context and replay

Capacitated Hall matching, the nonzero matching-minor argument,
Vandermonde/Reed--Solomon redundancy and generating-function
batch evaluation are standard mathematics. For related primary
context see [Shamir, polynomial secret sharing](https://dspace.mit.edu/entities/publication/91c51bfc-5678-409c-80c5-44ce8fcdbadf),
[Crampton et al., strong key-indistinguishability access control](https://arxiv.org/abs/1410.5567),
and [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)
(Table 3). The scoped composition is the cap-free coupling
of exact surviving row rank to the adaptive classical interface,
plus the matched raw exposure and reduction-loss sizing. No
priority is claimed. Replay with
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
