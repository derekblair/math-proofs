# Exact immutable-record cost of retaining only one seed

## Model and statement

There are n distinct canonical terminal slot keys. A seed vertex of a finite
static directed acyclic graph has capacity equal to the set of those keys
reachable from it (including itself if terminal). A free directed edge
derives its destination from its one source. Every destination has at most
one incoming free edge. A paid directed edge is one immutable unary wrap;
all such edges are charged, including unused ones. Arbitrary auxiliary
vertices, paths, and history-dependent aliases are allowed. Metadata is
authenticated and nonsecret. Any private usable persistent state counts
toward the seed budget; no fresh private issuer, state rollback, old-state
readback, or multi-source derivation is available after clean setup. State
changes erase in the trusted clean window atomically; only authorized
object-key access is modeled, not raw-key reads through the API. This is
a combinatorial reachability result, not a cryptographic security claim.

A retirement schedule starts with every slot live and removes one live
slot at a time. At each quiescent nonempty state a single resident seed
must reach exactly the live slots; for empty state retain none. Every next
resident seed must be reachable from its predecessor. Each allowed
retirement may be requested regardless of previous legal choices. The
full-state seed is included in the one-seed budget; setup may use temporary
workspace before it is committed. The required peak is one for every
history, not one only after a predetermined number of retirements.

The exact minimum immutable unary wrap count is zero for n=0,1, and

    (n-2) * (2^(n-1)-1)

for n>=2. In particular the 3-slot cost is 3; the 4-slot cost is 14, rather
than the 8 that suffice if only the two-live cut needs one seed. The
immutable burden is exponential when one asks for peak one.

A more general exact statement: let P be a finite family of nonempty
allowed live sets containing an initial set F, with all sets reachable
from F by declared allowed single-deletion transitions. Suppose each
slot of every allowed set can still reach its singleton through declared
transitions (singleton completeness). In particular all sinks have size one. There may be missing
moves even when both labels are present. The minimum for the same
peak-one API on P is

    #declared transitions - |P| + 1.

Empty-state transitions cost nothing. This does not assert the same
formula for simultaneous multi-slot deletion or a sink with multiple live
slots.

## Lower bound: no saving through aliases or depth

For each legal history choose an actual valid state seed, using a
consistent choice for each history prefix, and choose a directed path
realizing its next seed for every allowed next move. This is a witness tree
over finitely many histories (each step deletes one element). It exists by
the required online semantics. An offline solution that chooses the seed
for a prefix based on the next request would not suffice. The argument
also applies if all possible random branches must be correct: choose a
consistent correct realization tree. Take the union of the chosen paths
and witnessed states, keeping the original vertex identities, edge types,
and the ORIGINAL full capacities. In particular the capacity label of a
vertex is not recomputed in the union.

On a path realizing a move from T to S=T minus one element, capacities
are nested by reachability. All vertices on that path have capacity
either T or S, because there is no subset strictly between them. Exactly
one edge crosses from label T to label S, and no other label appears. In
the union subgraph, fix one label S. Write v_S for its vertex count and
h_S for the number of weakly connected components of same-label edges;
isolated vertices count. Every such component contains a witnessed state
of capacity S: any selected S-labeled vertex lies on a same-label prefix
or suffix of a chosen path (or is itself a witnessed state). The path
endpoint in that prefix or suffix is the requisite witnessed state. This
uses weak components, not directed reachability equivalence.

Every component of label T therefore supplies an outgoing crossing for
each declared child S of T: choose ANY witnessed history state in the
component, and use its realization path for that request. The path stays
within that same T-component until its unique crossing. The crossing
edges from different components or from different parent labels are
distinct. Thus the total d_S of crossing edges entering S satisfies

    d_S >= sum(h_T for each declared parent T of S).

A weak component on k vertices contains at least k-1 distinct internal
edges; consequently there are at least v_S-h_S same-label edges at S.
The total number of free edges entering its vertices (crossing or
internal) is at most v_S by the one-free-parent premise. The number of
paid edges ending at S is therefore at least d_S-h_S, even when this
lower bound is negative. Paid edges charged at different labels are
distinct.

For a singleton S we can strengthen this to d_S-1: append to the chosen
graph a directed path from every witnessed singleton state to its
canonical terminal. All vertices on those paths still have the same
singleton capacity. Every old S-component becomes connected to the
canonical terminal, so the enlarged S has one weak component; this adds
no crossing. These appended paths are from the actual static graph and
therefore cannot introduce more than the actual wraps. The allowance to
replay these paths is inherent in the definition of a resident seed's
capacity.

Let out(T) be the number of declared children of T. Omit the nonnegative
cost at the initial label F (which has no entering crossings). Summing
the previous bounds gives

    paid >= out(F)*h_F
          + sum over proper nonsinks T of (out(T)-1)*h_T
          - #proper sinks.

This uses that all proper sinks have singleton labels, on which we now
take h_S=1. Every h_T>=1 and whole displayed coefficients are
nonnegative. Thus paid>=sum out(T) - (|P|-1), as claimed. If F is itself
the only label, there are no edges, and the result is zero.

## Attainment and online updates

Enroll exactly one seed per allowed nonempty label, using its canonical
slot key for singleton labels. Put a directed edge along every declared
transition. For each proper label, make exactly one incoming edge free
(all have at least one such edge), paying one immutable unary wrap for
every other incoming edge. This meets the one-free-parent rule; choose
the seed in topological order as the free derivation from its selected
parent, using distinct domains for distinct free edges. A paid edge
routes to that same destination seed provisioned at setup. No private
copies of the other seeds persist after clean provisioning. For every
label T, any slot in T can be reached by a directed chain by singleton
completeness, and every reachable terminal belongs to T. No additional
direct derivations are needed. At a legal
retirement, derive the child seed from the current one, erase the parent
as part of the same atomic transition, and retain only the child; erase
it entirely on entering empty. This works for every legal continuation
without reopening any retired slot.

**Qualification on the general form.** For the upper bound, require that
every allowed set T can reach its singleton {x} by declared transitions
for every x in T. Accordingly the exact two-sided general result is
stated only for policies with *singleton completeness*. Sink-singleton
alone suffices for the lower bound, not for attainment. Under singleton
completeness the canonical construction has exactly the capacities and
cost asserted; no additional direct derivations are required.

In the independent policy there are 2^n-1 nonempty labels and
n*2^(n-1)-n transitions (remove the n moves from singleton to empty).
The stated formula follows by subtraction. When n=1, the sole terminal
requires no record; for n=0 no seed is retained.

## Limits and primary context

This is an exact count within a one-source paid-record DAG with at most
one incoming free edge per seed. It is not a bound for all puncturable
PRFs, all dynamic encryption, compressed/correlated non-unary helpers,
or arbitrary encodings of resident state. No leakage, active receiver,
or security-reduction claim is made. The atomic clean-window assumption
is operationally essential; `peak` counts quiescent state, not the two
temporary seeds needed during a wrap operation.

The subset representation is not itself a cryptographic novelty. For
broadcast tree/subset constructions see Naor, Naor and Lotspiech,
[Revocation and Tracing Schemes for Stateless Receivers](https://eprint.iacr.org/2001/059).
For standardized KEM scope see NIST [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final).
Neither source is used as a theorem premise. No publication-priority
claim is made.
