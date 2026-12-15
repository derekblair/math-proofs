# Exact topology criterion for passive private refresh audits

Let n workers have frozen field values X_i. The public output is exact
membership in a fixed [n,r] Reed–Solomon evaluation code C, with
0<=f<r<n. The public transcript plus complete joint views of any
static set B of at most f passive workers must have identical
distribution for any valid X,X' agreeing on X_B. Workers follow
protocol even on frozen invalid inputs. Invalid-input privacy,
Byzantine behavior, arbitrary failures, stale identity recovery
and mobile captures across separate audits are not claimed.

Links are reliable authenticated ideal private channels with
independent local tapes and no hidden setup. A captured vertex
sees incident values but links between uncaptured vertices have
no taps. All paths/schedule and lengths fixed independently of
payload. The theorem is existence on a given undirected graph,
not traffic or deployment optimality.

## Exact topology

A private audit exists iff the graph remains connected after
deleting at most f workers. Necessity: fix captured rows, random
tapes, incident messages, and total public transcript. The supported
possible inputs factor over uncaptured connected components, because
local executions can be spliced with the fixed cross-component
boundary events and all remaining tapes are independently supported.
An accepted view's supported inputs are valid by exact soundness, but
the view supports every valid input with the captured rows by perfect
privacy. The remaining inputs are an affine scaled [n-b,r-b] RS code
(b=|B|): differences factor by the product of b root terms. This
code has dimension r-b, strictly below the sum min(r-b,|A|)+
min(r-b,|D|) of the projection dimensions for every nontrivial
partition of n-b coordinates into A,D, so it is not a product.
A graph remaining connected must have degree >=f+1 at every
vertex. The exact minimum is max(n-1,ceil(n(f+1)/2)), with the
n-1 term needed for f=0 (take a tree); for f>=1 Harary attains
the degree lower bound.

Sufficiency: predetermine f+1 distinct dealers. Dealer d generates
an independent uniform codeword R^d in C and sends each other
recipient its scalar (or independent-lane vector) R^d_i.
For any adjacent pair, one direct ideal private link suffices.
Otherwise Menger gives f+1 internally vertex-disjoint paths.
Send independent additive f+1-share splittings: first f values
independently uniform, last closes their sum to the payload.

To simulate a fixed coalition B, condition on every captured
dealer's full codeword and every honest dealer's evaluations at B.
For honest-endpoint deliveries at most f routes meet B, and the
proper subset of distinct observed shares is uniform and independent
of the payload. Duplicate incoming/outgoing relay copies are filled
consistently. In sessions with a captured endpoint, the actual
payload is already known from the conditioned records; sample a full
affine-sum share vector from it and record the sender's original
random-tape values if captured. All delivery randomizations are
independent given the dealer codewords, so the entire routing
view is simulated by these allowed records despite correlated
payloads and repeated physical link/relay use. Direct edges only
open their payload at a captured endpoint. No adversary observing
additional channels, message-dependent lengths or scheduling is
included.

All workers publish Z_i=X_i+sum_d R^d_i and check Z in C. Publication
is exactly correct for any frozen X by linearity. After conditioning
on the above records and complete routing view, at least one honest
dealer's codeword remains uniform on its shortened affine fiber.
Its hidden difference subspace consists precisely of codewords
vanishing at B. This makes Z identically distributed for all valid
X with those same X_B values, including the participants' combined
local states and public decision. The authorized evaluations
themselves are independent of X. At most f whole-codeword dealers
would be insufficient in this particular architecture, since B
could observe their full masks. This is not an unconditional
dealer-count lower bound.

## 64-worker fixture and exact routed scope

Displacements ±1, ±2 and 32 on the cyclic set of 64 workers give
Harary's 5-regular graph, 160 links. The square of the cycle can
disconnect after at most four deletions only if the survivors
have two separate gaps of exactly two deletions. Rotate the shorter
surviving arc to 0,...,L-1 with L<=30. The surrounding deleted
vertices are 62,63 and L,L+1. Opposite neighbors i+32 all satisfy
L+1<i+32<62 so bridge to the other surviving arc.

For a symmetric 5-regular circulant, source 0 represents all
sources by rotation. Nonneighbors' shortest five internally
vertex-disjoint path total is an integral min-cost 5-unit flow:
split each interior vertex with capacity one, use capacity-one
physical directed arcs of cost one, and forbid arcs into source
and out of sink. Positive-cost loops cannot improve the flow.
Included code verifies routes and independently checks optimality
of each fixed-demand flow by a Bellman–Ford no-negative-residual-
cycle check. For nonadjacent endpoints with exactly five fixed
internally disjoint paths, each path must carry at least the
message entropy in the separate point-to-point model: one capture
on each other path reveals no message information, while adding
this path's view must reconstruct it. This statement does not
lower-bound joint correlated delivery coding or arbitrary
interactive multiparty protocols.

The Harary graph gives 2,179 vector hops per dealer (5 direct),
longest path 16 in one minimum-hop plan, and private payload
348,640 B for five dealers and 32 independent GF(256) lanes,
plus one 2,048 B public vector. With dealers 0,13,26,39,52 the
specific implementation plan gives maximum undirected edge
load 161 vectors and 502 phased unit-link subslots; no claim
these schedules minimize latency. Channel framing, authentication,
establishment, and public transmission costs are extra.

A stricter same-link-count routing fixture: displacements ±1, ±9 and
32 give the same 160 edges and exactly 1,281 minimum per-dealer
hop-vector sends by the same certified route model, yielding private
204,960 B, 143,680 B below Harary (about 41.21%), max path 7 in
the generated plan. Using the same dealer placement, observed maximum
edge load 80 vectors, with 165 phased subslots. Offsets ±1, ±7 and 32
tie on total hop cost and are isomorphic via an odd residue unit
(7·9 = -1 mod64), but the particular generated plan/placement need
not be preserved by that change of labels.

Within all circulants with displacements ±a,±b,32, any connected
fixture needs some odd offset, else parity separates it. Multiply
the labels by that odd offset's inverse (preserving displacement 32)
and take the other offset up to sign to get b=2,...,31. Exact flow
certificates cover every one of the 29 values b<=30, every nonneighbor
reachable by five internally disjoint paths. This alone proves
5-connectivity: a separating deletion of four vertices would leave a
nonadjacent pair disconnected, contradicting the path witnesses. The
excluded b=31 is a cyclic chain of 32 antipodal two-vertex cells;
removing the four vertices of two nonadjacent cells disconnects it.
Hence the winning total is exact within this shape and separate
routing class. No comparison to every 5-regular graph or network
coding is asserted.

With p>f+1 disjoint paths, the classic ramp extension packs p-f
field symbols as the highest p-f coefficients of a polynomial
of degree <p, giving f fresh random bottom coefficients. Send
one evaluation on each of p paths at distinct field locators.
Any f outputs are uniform independent of the whole message block
by Vandermonde rank; all p give recovery. No gain on 5-regular
graphs here, where <=5 paths connect a nonneighbor.

## Scope, prior art, exact replays

Harary 1962 https://doi.org/10.1073/pnas.48.7.1142 supplies the
classical connectivity lower-matching construction. Dolev–Dwork–
Waarts–Yung https://research.google/pubs/perfectly-secure-message-transmission/
and https://arxiv.org/abs/cs/0208041 already cover secure private
path transport and stronger active settings; Blakley–Meadows
https://doi.org/10.1007/3-540-39568-7_20 supplies ramp provenance.
HJKY https://www.cs.cornell.edu/courses/cs754/2001fa/339.PDF and
GoSSamer https://opencryptology.org/2025/1516 have active proactive
refresh conditions absent here. FIPS 203
https://csrc.nist.gov/pubs/fips/203/final gives computational key
encapsulation, not these information-theoretic private links.
No new KEM, end-to-end VSS, broad priority, or deployment claim.

Run python3 check.py and ordinary Lean 4.27.0 PassiveAuditTopology.lean.
Checks include 1,920 Harary two-gap placements, 63 target orbits,
all normalized circulant offsets, all relevant share projections,
and full joint-view invariance
on 62,500 4-worker RS raw executions. Lean checks only chord
arithmetic and selected cost fixtures, not routing or privacy.

An independent root replay also checks all 679,121 deletion subsets of sizes
0 through 4 for the original 160-link graph with `node deletion64.mjs`.
Ordinary Lean `PassiveRouting.lean` verifies the additive share privacy
bijection for a finite roster of routes: changing the underlying symbol
is bijective by shifting only one unobserved share, leaving all other
share coordinates identical. This algebraic certificate does not formalize
network topology, dealer conditioning, or the full protocol.
