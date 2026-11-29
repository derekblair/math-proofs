# Exact hidden resources for private refresh-membership audits

Finite-field protocol mathematics only. This note studies a particular
classical ideal-channel audit, not a KEM, implementation, active VSS, or
claim to improve practical cryptographic standards.

## Model and result

For a finite field F with q elements, let C be a linear subspace of F^n
of dimension r. Each of n workers has one frozen input X_i. The required
public output is exact membership of X in C, for *every* input vector, in
honest execution even when a separate contribution source assigned
inconsistent inputs. Privacy means identical public transcript distributions
for all X in C. Do **not** read this as output-only privacy for invalid
inputs, nor soundness against arbitrary changes to a worker's claimed input.
Optional captures below are classical passive observations, not Byzantine
messages. Full classical transcripts include all public coins, public side
metadata and attempt/decision outcomes. Conditional on explicit setup, all
local random tapes are independent between parties and input-independent
(or distributions depend only on their own local input). Any private
routing, message timing, and hidden control information used for acceptance
must be covered by the corresponding link transcript; the simple version
has fixed links and a public fixed sender schedule. Auditing should be
session/epoch bound, covered by fresh authenticated private links wherever
required, and not confused with publicly signing unverified values.

For a partition P=(B_1,...,B_j) of the coordinates, let C_B^0 denote the
subspace of codewords supported within B (zero outside it) and
L_P = sum_B C_B^0. This sum is direct because supports are disjoint.
Let g_P = r - sum_B dim C_B^0. In any audit with no hidden pre-existing
cross-block correlation, the Shannon entropy of the total hidden
cross-block transcript W conditional on full public transcript T is
at least g_P log_2 q (when X is uniform valid). If there is correlated
setup, one can include setup resources S in the conditioned crossing
record, e.g. H(S,W|T) >= g_P log_2 q for complete hidden setup S.
The sharper cut version uses only a setup separator S given which all
blocks' remaining correlated setup components are mutually independent
and independent of X. Setup internal to a single block is free for
this cut lower bound. This setup-entropy bound is exact for an ideal free
inside-block model: install a uniform shared quotient state in C/L_P,
take a public representative of that state, and each block adds its own
independent uniform element of C_B^0 to the representative's restriction.
The resulting uniform mask in C needs exactly g_P log_2 q of shared
entropy and consumes local additional entropy where C_B^0 is nontrivial. With no private communications, the singleton
partition and S alone give H(S|T)>=r log_2 q if C has no nonzero
single-coordinate-supported codeword. Everywhere the use of q is field
size, not a signing/reconstruction quorum.

For a private-channel **tree** with one coordinate per node and no
pre-existing hidden shared setup, exact fixed field-symbol transmission
costs are simultaneously achievable at the edge lower bounds g_e = g_P
where P partitions into the two components separated by edge e, for
privacy against an external public observer alone. In particular
sum_e g_e is the exact total hidden field-symbol cost in this model.
The upper construction is causal distributed sampling of a uniform
codeword pad using classical minimal linear code state spaces. On
fault-free private links it uses one downward preprocessing message
per nonzero edge state and then one public round. Its secret entropy
is exactly r log_2 q (uniform mask). It creates no permanent dealer,
but an inside node may know excessive information; an honest tree
root can even know all pad symbols in a star.

## Cut lower-bound proof

Condition on a possible fixed pair (T,W), additionally on the setup
separator if needed; include all cross-block message contents and any
hidden scheduling information in W. The possible X with this full
record factor across the blocks. To see this, fix all cross-block and
public events. For each block, the existence of private internal
executions reproducing its local portions in that fixed history is a
condition only on its input restriction and its local tapes/setup.
These local existence tests can be spliced in any combination:
messages at each block boundary match the fixed history, and the
remaining tapes are independently supported. For probabilistic
systems with finite or countable transcripts we use positive
probability fibers, which is equivalent to splicing the local
positive-mass events; general measure disintegrations are out of scope.

Take such a record with T accepting. Every element of its input-support
rectangle belongs to C, by exact soundness on all frozen inputs. Fix one
supported codeword x. For any other supported y, replace only the
restriction of x to block B by that of y. The splice is also in C, so
(y-x) restricted to B and zero elsewhere lies in C_B^0. Summing over
blocks shows y-x in L_P. Thus (T,W) determines [X] in C/L_P. Uniform
valid X induces a uniform quotient with g_P log_2 q bits, independent
of T by exact valid-only privacy. It follows that
    H(W|T) >= I([X];W|T) = H([X]|T) = g_P log_2 q.
The same proof for (W,S) gives the stated setup variant. Entropy lower
bounds payload when transcripts have fixed capacities or a uniquely
decodable prefix-free description conditional on T. Do not count a
secret-dependent order, choice of endpoint, timing, or packet length as
an uncharged covert alphabet.

For a single public audit with no online private message, optimal secret
setup entropy is r log_2 q in the proper RS case: pre-sample a uniform
R in C, privately provision only R_i to worker i, and publish X_i+R_i.
The public check is exact because C is linear, and for any valid
X the public vector is uniform in C. The pad is independent of X,
one-time, and sourced by ideal trusted provisioning. The observer
does not include the whole provisioner or any retained full pad.
Hard-coding a previously observed repeat identifier or deriving fresh
information-theoretic pads from a shorter seed does not produce
additional entropy. For a batch of h independent valid vectors, apply
the singleton-partition argument to the product code with each worker's
whole h-input tuple (and all combined transcripts). If all valid
batches are perfectly hidden and a public accepting batch certificate
implies all input vectors valid, setup entropy is at least hr log_2 q,
attained by independent pads. Individual marginal privacy for each
round is not sufficient for this claim. Every exact lower bound is in
the information-theoretic classical model, not a claim about computational
pseudorandom expansion or publicly transmitted encrypted channels.

## Tree upper bound

For each edge e split coordinates into child subtree A and its complement
B. Define state S_e(c) as the class of c in C/(C_A^0+C_B^0). It is
determined by either projection c_A or c_B alone, since whole
codewords agreeing on one side differ by a word supported on the other.
For a fixed state and two compatible whole codewords c,c', their
difference is a sum of an A-supported and a B-supported word.
Consequently either projected coordinate tuple can be chosen
independently from its allowed set, and replacing the A side of one
by the A side of the other leaves a word in C. Equivalently, the
uniform distribution of c conditioned on a specified state is the
product of two uniform projected fibers.

Root the tree. Sample a local output pad coordinate and states on all
child edges together using the marginal that the uniform codeword
induces, conditioned on the incoming parent state (no parent state at
root). Send the chosen states to respective children privately.
Each child samples its local pad coordinate and outgoing child
states by the same rule with fresh independent local randomness.

Why this gives a uniform codeword: at each vertex v, conditional on
incoming state, fixed local coordinate, and all chosen child-edge
states with positive probability, each child's whole subtree
projection is uniform and independent of all other child projections.
In a feasible global codeword, replacing one child's projection by
any projection with the prescribed child state preserves code
membership. It changes neither v nor other child states nor the
incoming state (incoming state is also determined by the projection
outside v's entire subtree, which is unchanged). Iterate for each
child to see that the fiber's possible subtree tuples are the full
Cartesian product. All fibers of the matching projection have equal
size because they are linear affine fibers; thus the factorization
is exact. Downward induction gives the same output law as uniform c.
Each finite marginal is obtained by a linear image of C restricted
to an affine condition, so can be sampled by Gaussian elimination
and independent uniform coordinates, without enumerating codewords.
There is no hidden assumption of conditional independence given
only a local pad coordinate.

Each state is a vector of dimension g_e, sent once, and there is no
other private communication. Then workers publish X_i+R_i as above.
The argument proves cost optimal against even nonlinear, adaptive
audit algorithms on that same tree under the stated fixed-capacity
model, not merely against linear code realizations. It is not a
sufficiency theorem for arbitrary cyclic graphs' cut constraints.
No classical or quantum adversary is given an inside worker view
under this tree upper bound.

## RS expressions, concrete costs, and passive capture

Let C be the evaluations of degree at most r-1 at n distinct field
locators, 0<r<n. For block B, enforcing zeros on its complement means
divisibility by the product of its n-|B| distinct linear factors;
thus dim C_B^0=max(0,r-(n-|B|)). For a two-way cut of sizes a,b
(a+b=n) this gives g_e=min(r,n-r,a,b). Every nontrivial cut needs a
positive hidden amount. On any fixed graph without hidden setup
the graph therefore must be connected; each physically used public
metadata pattern with disconnected components is likewise impossible
under perfect valid-only privacy if no hidden cross-component
signaling. For a two-way partition with ideal free within-block
private operations, the cut bound is attained by sharing just one
uniform g_e-coordinate state and sampling the two projections
independently inside the blocks.

For RS n=64,r=12 with 32 independent GF(256) lanes, external-observer
setup needs 12*32=384 bytes of true pad entropy. A star sends 63*32=2,016
private vector bytes; a path has 624*32=19,968, since with
s=min(r,n-r), sum_{k=1}^{n-1} min(s,k,n-k)=s(n-s). Both are exact matched
physical tree private-payload costs before channel/framing and public
messages; both broadcast 64*32=2,048 data bytes before framing. Larger
private traffic is not additional entropy where states are correlated.
This says nothing about availability/bandwidth of actual remote links.

For up to f passive captured workers, define authorized leakage as
their true input coordinates, own local tapes/setup data, all incident
private messages and the public transcript. The privacy requirement
is identical full-view distributions for any two valid inputs with the
same authorized input values. Fix b captured identities and their inputs.
The valid coordinates of the other n-b workers form an affine copy of
a shortened RS code, dimension r-b if b<r. Indeed their difference
polynomial vanishes at all captured locators; after factoring these
b roots, remaining evaluations are scaled by nonzero factors. Now
condition on the complete captured view, fixing all tapes and messages
at captured vertices. The same fiber argument on the residual blocks
applies: any private message through an observed node is already
conditioned and does not supply hidden correlation. Apply the quotient
bound using the shortened code and replacing T by the complete
captured view. In particular, with no setup and 0<=f<r, the fixed
private graph must remain connected after deleting any f workers.
Its minimum degree is at least f+1, so at least ceil(n(f+1)/2) links
are necessary. In n64/f4 this is 160 links, and external tree optimality
does not survive even one internal articulation capture. The link
bound is not claimed sufficient for general r.

One exact inside-observer graph class is r=n-1 (single parity).
Write C as sum_i h_i X_i=0 with all h_i nonzero (minimum distance 2).
Every edge privately sends one independent uniform mask and endpoints
add opposite contributions after the h_i scaling. Publish masked
h_i X_i and check the aggregate sum. After observing incident masks
of passive captures, hidden edge masks span exactly the zero-sum
space on each residual component, by a spanning-tree flow:
assign leaf-to-root balances on each spanning tree. If residual
graph is connected, the complete view of any b<=f captures simulates
from their raw coordinates for valid inputs. Thus an (f+1)-connected
graph suffices in this special case, attaining the Harary
ceil(n(f+1)/2) edge count (one symbol per link), known in secure
summation. If r<n-1 and the only masking is a sum of independent
pairwise seed effects with local support of at most two workers,
each seed's effect must itself be a word in C (fix all other seeds
and subtract two accepted zero-input outputs), hence zero because
d(C)>=3. This excludes only that additive one-round pair-mask form,
not multiple rounds, shared setup, or arbitrary same-graph protocols.

## Limited independently replicated seeds

A different offline realization generates a scalar uniform seed per
fixed nonzero public vector v_s in C, with the same seed known in
full to every worker in its support and no others; worker i adds
sum_s (v_s)_i seed_s. Independent seeds; no channels at audit time.
For any observed set B, the seeds intercepted are exactly the ones
whose support meets B. Perfect privacy for valid X with fixed X_B
holds iff the hidden v_s span C_{complement B}^0, by uniform-linear
fibers, independent of leaked seeds. This is stricter than secrecy
of a specific private functional. Unlike this model, the generic
trusted pad provisioner gives each worker a field evaluation only,
not the seed value shared by all affected workers.

For RS and b=f<r, each seed can capably remain unobserved for at
most binom(r-1,f) different f-sets, as its support complement has at
most r-1 positions, and every f-set needs at least r-f independent
vectors. Double count pairs of hidden seeds and capture sets to get
    number of independent scalar seeds >=
      ceil((r-f) binom(n,f) / binom(r-1,f)).
When f=r-1 this exactly gives binom(n,r-1). It is attained by the
nonzero polynomial with exactly each specified (r-1)-set of roots
and one independent seed per such set. This full family is also a
(valid, not necessarily optimal) upper construction for every lower
f: take any r-f unobserved locators J and the r-f polynomials rooted
at B union (J without i), i in J. Their evaluations are nonzero
on exactly their own i within J, giving a basis. For n64/r12/f4
the lower is 15,404 vector seeds (492,928 B of true entropy for
the 32-lane version) *in this particular duplicated-full-scalar-seed
architecture*, versus an ideal evaluation-only provisioner achieving
384 B true entropy in its pad. No comparison of installation
transport, related-key strong PRF assumptions, or full active refresh.
This is combinatorial exact lower accounting, not a new PRSS primitive.

## Primary comparisons and replay

* Classical cut-and-paste product supports are standard: Bar-Yossef,
  Jayram, Kumar and Sivakumar, JCSS 2004, §6.1,
  https://people.seas.harvard.edu/~madhusudan/courses/Spring2016/papers/BJKS.pdf.
  Feige–Kilian–Naor https://www.wisdom.weizmann.ac.il/~naor/PAPERS/fkn.pdf
  and Kawachi–Yoshida https://opencryptology.org/2021/1037 study private
  simultaneous messages including general output-only privacy and shared
  randomness complexity; that stronger privacy notion also covers invalid
  inputs, unlike the primary model here. For sole parity with an external
  observer, stronger invalid-view privacy can be obtained by an independently
  provisioned secret common nonzero scalar multiplying X before masking;
  no optimal bound for that stronger resource/model is asserted.
* Forney's linear code normal/state realizations
  https://arxiv.org/abs/1306.6264 and Kashyap's exact tree state-space
  theorem https://arxiv.org/abs/0711.1383 already provide the underlying
  classical state spaces. This note connects them to an audit-level hidden
  resource lower bound and causal pad sampling. The state spaces themselves
  and ordinary minimum connectivity are not novelty claims.
* Independently replicated mask primitives are established PRSS ideas:
  Cramer, Damgard and Ishai, TCC 2005,
  https://www.iacr.org/archive/tcc2005/3378_342/3378_342.pdf.
  Harary https://doi.org/10.1073/pnas.48.7.1142 and Meadows–Purdy,
  BIT 29 (1989) 110–125, are antecedents for connectivity and private
  summation, not new parity algorithms here.
* Active and dynamic refresh deliberately exceeds this contract,
  e.g. https://opencryptology.org/2025/1516 and
  https://eprint.iacr.org/2023/942. NIST FIPS 203/204,
  https://csrc.nist.gov/pubs/fips/203/final and
  https://csrc.nist.gov/pubs/fips/204/final, standardize computational
  key encapsulation/signatures; SP 800-227 covers KEM use,
  https://csrc.nist.gov/pubs/sp/800/227/final. None supplies this
  information-theoretic independent private setup or substitutes
  for active VSS, freshness/recovery, or secure erasure. No proposal
  to deploy, publish, or claim priority or standardized performance.

Run python3 check.py and pinned ordinary Lean 4.27.0 AuditResources.lean.
Python uses exact finite field data, quotient representatives, and rational
rooted sampler distributions; checks an arbitrary code too. Lean establishes
symbolic numeric identity for RS cut dimensions and exact example arithmetic
only. Protocol, entropy and reconstruction arguments remain written proofs.
