# Exact graph-masked repair with distinct audited receivers

This is a passive, information-theoretic repair theorem in a fixed polynomial
epoch, with a separate composition rule. It is not active verifiable secret
sharing, a new cryptographic primitive, or a general repair bandwidth lower bound.

## Model and correctness

Let F be a finite field. A uniform polynomial P of degree at most t-1 has stable
key K equal to its coefficient of X^(t-1). A fixed committee consists of exactly
t helpers at distinct x_i. The m observed repaired locators y_j are distinct and
not among the x_i. The graph G is a fixed publicly agreed graph on the helpers.
For each repair and each edge independently, endpoints obtain one fresh uniform
field mask by one private authenticated send from a chosen endpoint to the other.
They add it with opposite signs to their weighted local contributions. Helper i
sends Z_{i,j}=l_i(y_j)P(x_i)+signed incident masks to the receiver on a fresh
private authenticated channel, where l_i is the Lagrange basis polynomial.
Summation gives exactly P(y_j). For 32 independent GF(256) lanes, process vectors
of 32 field symbols in parallel and obtain a 256-bit ideal master; channels,
packet framing and credentials are charged separately from field payload.

All m receivers' complete repair views are observed. A passive set B of up
to f helpers has observed full rows and incident masks (conservatively, throughout
these repairs); no other raw rows or additional correlations with this epoch
polynomial are supplied in the one-epoch theorem. Executions follow the protocol,
with all selected helpers available. Fresh independent masks across transactions
are essential. No active alteration, VSS, unauthenticated routing, or automatic
auth healing is modeled. If a repair receiver is not observed and channels are
private, that receiver's masked payload is not present in the adversary's view.
The same proof counts only the actual observed receivers, still charging any
separately exposed current row as an observation. Repeated repair of a single
locator supplies the same linear equation, not one equation per repeat, under
the same committee/exposure graph and with fresh masks.

## Exact privacy and simulation

Set k_i=1/prod_{a != i}(x_i-x_a), U_i=k_i P(x_i), and
D(Y)=prod_a(Y-x_a). The U_i are independent uniform field values before any
observations, K=sum_i U_i, and helper i's contribution at y_j is
D(y_j) U_i/(y_j-x_i). For each j remove known helper values and masks known
at their endpoints. The image of the incidence map for the remaining hidden
edges is exactly the vector space of zero-sum assignments on each connected
component C of G minus B: every edge column has component sum zero, and an
oriented spanning tree can realize every zero-sum vector by solving leaf to
root. A uniform mask vector therefore uniformly fills each affine fiber. Up
to independent randomness the view discloses exactly one equation per j,C:
sum_{i in C} U_i/(y_j-x_i).

For a component of size s, the m rows of this Cauchy matrix have rank min(m,s).
Indeed, for any equally sized choice of distinct y's and x's, a linear
dependence between the row functions sum_j a_j/(y_j-X) would give a polynomial
of degree less than the number of these y's vanishing at all the x's.
Evaluating its numerator at each y gives a_j=0. If s>m, the constant row
is independent of the m rows: the numerator of
a_0+sum_j a_j/(y_j-X) has degree at most m and vanishes on s>m points,
so is zero, forcing first a_0=0 by top coefficient and then every a_j=0.
If s<=m all U_i of that component are already determined. This argument
also works when the original Shamir secret is the constant term and all
locators (including targets) are nonzero: then work with constant-term
Lagrange weights at 0, reducing to the same Cauchy rows plus a constant
row by x/(y-x)=y/(y-x)-1. The Cauchy-rank proof for the transformed
rows additionally uses that their numerators vanish at X=0, distinct from
every helper locator, and independence of the stable key row follows by
the same constant-augmented span.

1. **Exactly private key:** K is uniform conditional on the full view iff
   at least one component of G minus B has more than m vertices. If none does,
   K is determined. The criterion follows by block independence and the
   elementary uniform-linear-fiber argument: adding a row independent of
   the observation matrix gives uniform new coordinate. This is not
   automatically a guarantee for mobile multi-epoch use or extra raw
   noncommittee views of P.
2. **No-collateral simulation:** conditional on the exposed helper rows and
   the m authorized receiver rows alone, the full view can be simulated
   iff there is at most one nonempty surviving component or the total
   surviving size S is at most m (for m>=1). The repair discloses rank
   sum_C min(m,|C|), against min(m,S) from the authorized receiver rows.
   Equality holds in those cases and fails for S>m and two or more
   components: if one component has size at least m, all others add rank,
   and otherwise the rank sum is S. When S<=m all live rows already follow
   from the authorized observations; this is not a key-private regime.
   Once the component sums are determined, draw independent edge masks
   where observed and uniform component-sum message vectors as above.
   Simulatable means independent of every other share given the authorized
   values, not merely that K remains unknown. In particular if s<=m, that
   component ordinarily loses all its rows.

The proofs use a full transcript of classical values. They give exact
distributional privacy even for a quantum postprocessor with no extra
side information or coherent oracle access. When m/f are chosen adaptively
from already disclosed classical views, any bound that works on *every*
supported final profile with this same committee and graph gives key secrecy:
fix the final transcript and the exposure/repair decision coins; observation
equations remain fixed, and the key-shifting fiber preserves all prior choices.
Fresh mask draws can be presampled. This does not justify choosing a different
committee or graph after each observed message and continuing to use the
single-graph rank formula.

## Exact edge counts, matched graph comparison

Let tau_m(G) be the minimum vertices whose deletion leaves no component
larger than m. Exact static key privacy after arbitrary f helper captures is
equivalent to tau_m(G)>=f+1. In the graph-mask model there is one field-vector
mask message per graph edge (no setup correlation); this is not a lower bound
over all repair protocols. For m=1, tau_1 is vertex cover, tau_1<=|E|,
and f+1 disjoint edges attain the minimum f+1 edges if t>=2(f+1).
For m=2, repeatedly remove a vertex of current degree at least two; each such
step destroys at least two edges, and residual max degree at most one means
components have size at most two. Thus tau_2<=floor(|E|/2).
The minimum 2(f+1) edges is attained if t>=3(f+1) by f+1 disjoint 3-vertex
paths. More generally f+1 disjoint trees of size m+1 suffice if they fit;
no general optimality for m>=3 is asserted. Separate target transcripts use
independent masks, so the unbatched model uses m(t+|E|) field-vector sends;
packing multiple masks into a packet changes message count but not payload.

For the stronger leakage-exact simulator, when t-f>m and t>=f+2, G must
be (f+1)-vertex-connected. Minimum degree at least f+1 gives
ceil(t(f+1)/2) edges, attained by the classical Harary graphs. Example t=13,
f=4: take the square of the cyclic 13-vertex graph and add {i,i+6} for
i=0,...,6. There are 33 edges. Deleting at most four vertices disconnects
the cycle square only if exactly two disjoint runs of two consecutive
vertices were deleted and the surviving vertices form two contiguous
arcs. The supplied Lean check verifies that every such choice has a
physical added chord between the surviving arcs. Independent Python BFS
checks all 1,093 deletion profiles.

With 32 lanes, t=13,f=4 and one repair, key-only matching requires exactly
13+5 vector sends (576 B) vs 13+33 (1,472 B) for the strongest matched
graph simulator, or 13+78 (2,912 B) for the naively complete graph.
The 576 B option is intentionally weaker, not a drop-in bandwidth improvement
for perpetual privacy. Two observed repair locators in t=15,f=4 need
15+10 sends per receiver, or 1,600 B in total, for the path construction.
These are pure private-channel payloads, with no ML-KEM, signature, deployment
or general throughput claim. The availability requirement is t participating
honest-execution helpers; ordinary later correction of e wrong share returns
by t+2e is not an active fault guarantee for this repair protocol.

## Mobile lifecycle, departure and reinstatement

A mere departure changes no polynomial; sufficient live rows must remain.
Reinstate a logical locator only under a freshly authenticated binding of
worker identity, locator and membership epoch, with previous binding revoked,
and repair only from a single agreed epoch. Securely erase the ephemeral
repair data and old channels under the larger proactive model. A reinstall
with the same copied old authentication secret is not healed by merely
labelling the request with a new epoch. Formal indistinguishability: if
the authority relies only on shared stale credential state, public messages
and independent local coins, a healthy client and an unauthorized identical
credential holder running the same abstract enrollment algorithm have equal
transcript distributions, including authority acceptance. Completeness >=1-e
and false acceptance <=e imply e>=1/2. This does not cover fresh trusted
hardware/recovery material, independently authenticated re-enrollment,
participation checks, or computationally private channels rooted in fresh
trust.

With full simulation and private channels, an observed reinstatement
transcript adds only the receiver's current row to that epoch's real exposure
set. Unobserved transcripts add no observation. Composition into the passive
mobile refresh predicate therefore charges these as stable-state observations,
not automatically as new boundary delta probes. This requires overlap and
whole-run budget to be evaluated on actual locators and captures; a repair
concurrent with refresh needs a specific epoch model. If using the weaker
key-only optimization, include every disclosed component functional in the
joint linear system: a full-sequence monic key shift must annihilate actual
epoch observations, all component functionals at each repair in the
corresponding epoch, and each boundary delta. Existence iff the stable key
row is outside the joint observation span, by the same uniform-fiber proof.
Strong simulator protection does not itself solve full share recovery in an
actively hostile/mobile network or guarantee eventual agreement/rejoin.

## Primary attribution

* Herzberg, Jarecki, Krawczyk and Yung, CRYPTO '95,
  https://www.cs.cornell.edu/courses/cs754/2001fa/339.PDF already develops
  proactive sharing and recovery. Schultz, B. Liskov and M. Liskov, PODC
  2008/TISSEC, https://publications.csail.mit.edu/abstracts/abstracts07/das/das.html
  treats resharing across changing memberships and parameters, including
  restoration of channel trust constraints. This note does not replace MPSS.
* Huang and Bruck, Generic Secure Repair for Distributed Storage, exact
  arXiv:1706.00500v1, https://www.paradise.caltech.edu/papers/etr137.pdf
  Definition 1 and Constructions 2/4 already give passive message secrecy,
  generic two-round secure repair and amortization across many symbols.
  The matched pairwise graph restriction is crucial; no claim of surpassing
  their optimal-bandwidth comparison or broad priority.
* Bell et al., Secure Single-Server Aggregation with (Poly)Logarithmic
  Overhead, https://eprint.iacr.org/2020/704, already uses graph-based
  pairwise masking in a stronger secure-aggregation framework. Harary's
  extremal construction is classical, https://doi.org/10.1073/pnas.48.7.1142.
  The focused result here is the exact multi-target Cauchy/component
  criterion and its separation from output-only simulation for polynomial
  rows, not invention of pairwise masks.
* Proactive Secret Sharing with Constant Communication, ePrint 2023/942,
  https://eprint.iacr.org/2023/942, explicitly addresses compromised
  long-term authentication and channel regeneration under a weaker
  additional assumption. No attempt here to improve end-to-end active PSS.

## Replay and trust

Run python3 check.py and pinned Lean 4.27.0 on MaskedRepair.lean. The Python
checker constructs raw polynomial-and-mask observation matrices over F101
and compares information rank with the graph criterion, across all graphs
through five helpers, specified capture profiles, 1–3 observed locators,
and separate 13/15 helper fixtures. Lean checks only the finite two-gap
chord table and byte arithmetic, with no axioms; incidence, Cauchy rank,
and protocol claims are written proofs.
