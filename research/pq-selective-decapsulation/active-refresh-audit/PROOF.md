# What an exact active refresh audit must hide, and what an installation quorum proves

## Fixed-epoch public-audit model

Let C be a set of allowed n-coordinate refresh vectors over a finite alphabet.
For the threshold construction C is evaluations at n distinct locators of a
polynomial R of degree at most r-1; the new state P+R retains the leading
coefficient of P of degree at most r. If r>0 and n>r, C has minimum Hamming
distance d=n-r+1 (for a singleton code no nontrivial privacy assertion).
The dealer or network of inputs may be inconsistent: each worker starts
with its own frozen correctly parsed y_i; the audit parties follow protocol
on those inputs even on invalid y. Thus soundness is required in this
restricted honest-auditor experiment; active-worker soundness would imply it.

A public-only audit is a classical interactive public blackboard. The
complete transcript includes all shared randomness, messages/sender
choices, and the public accept/reject decision. The sender schedule is
public or transcript-derived (publicly visible no-op and any timing used
for acceptance is part of the transcript). Each party additionally has
local independent private randomness, independent *between parties*
conditional on the frozen input vector and shared public setup, with its
law depending at most on that party's own input. No hidden shared setup,
private channels, correlated old states as audit helpers, or secret-dependent
side communication. Input-free participants have independent local coins;
if a dealer participates here with correlated full input or acts as a
trusted verifier, that is a different model. Classical messages and this
statistical result do not lower-bound quantum messages, entangled setup,
or computational indistinguishability. Allowing an unbounded observer is
an explicit information-theoretic assumption, not a report of an effective
attack on any deployed or computational protocol.

We require completeness Pr[accept | c]>=1-delta for every c in C. Require
soundness Pr[accept | x]<=epsilon for every x at distance more than e
from every codeword. Use e=0 for exact code membership. Soundness makes no
requirement inside the permitted radius other than completeness at each
actual codeword.

## Exact obstruction and tight statistical tradeoff

The key cut-and-paste property is classical communication complexity:
for fixed transcript z over a finite or countable transcript space,
p_x(z)=p_pub(z) prod_i g_i(z,x_i). To see this, test every local tape of
party i against that party's messages and publicly visible behavior in
the fixed history z. The event of producing z is now the intersection
of these independent local tests conditioned on the matching public coins.
Reusing private coins between rounds, adaptive later questions, verification
of public signatures, and data-dependent timing included in z do not
invalidate the factorization when all stated hypotheses hold.
Thus for x,x' obtained by swapping any subset of coordinates between
c,c', pointwise
  p_c(z) p_c'(z) = p_x(z) p_x'(z).

Assume d>=2e+2. For distinct c,c', choose e+1 differing coordinate
positions and swap them. Each new vector is distance e+1 from its own
parent codeword, and distance at least d-(e+1)>=e+1 from every other
codeword, by the triangle inequality. Both are therefore covered by
soundness. Let A be the observable acceptance event. Applying Cauchy–
Schwarz separately to A and its complement gives
  sum_z sqrt(p_c(z) p_c'(z))
   <= sqrt(Pr_x[A] Pr_x'[A])
      + sqrt(Pr_c[not A] Pr_c'[not A])
   <= epsilon + delta.
For the first term use the pointwise swap product equality. Since min
of two nonnegative numbers is at most their geometric mean, TV between
the two valid transcript distributions is at least 1-epsilon-delta.
Equivalently, every pair of distinct valid vectors has overlap of
statistical mass at most epsilon+delta. Therefore if valid masks are
required to have pairwise statistical distance at most eta, necessarily
epsilon+delta+eta>=1. At eta=0 it is sharp: ignore inputs and let the
public decision be an independent Bernoulli variable of parameter
epsilon, giving delta=1-epsilon. The dependence cannot in general
be improved even for eta in [0,1]: with public probability eta reveal
all inputs and check perfectly; with remaining probability choose an
input-independent Bernoulli decision. This realizes any epsilon,delta
such that epsilon+delta=1-eta.

In particular if soundness is perfect, **every accepted transcript
identifies the entire mask on an honestly generated valid-codeword input**,
even if completeness is imperfect. Every accepted z has at most one valid
codeword in its support (it could have none if invalid inputs were used); any two
would give a positive-probability invalid splice, contradicting soundness.
Without perfect soundness the optimal pair distinguisher with equal prior
has success at least 1-(epsilon+delta)/2. For a uniform mask over M valid
codewords the MAP full-mask estimator's error is at most
min(1,(M-1)(epsilon+delta)/2): sum over transcripts of total likelihood
minus maximum is at most the sum of pairwise minimum likelihoods,
then divide by M. This last upper bound need not be useful for large M.
At d=2e+1 no such general theorem: the two binary repetition words of
length 2e+1 cover the entire input space by their radius-e balls,
and unconditional acceptance leaks nothing. This boundary example is
not a claim about all RS codes at this distance.

For r=12,n=64, d=53; the same obstruction already holds if the audit
only rejects vectors not within 12 positions of a valid zero-leading
refresh vector (d>=26). If exact audits expose every valid full refresh
vector over a perpetual run, each historical captured state row can
be related to its initial epoch by known row differences, so even
one distinct captured locator per epoch yields the master once t=r+1
distinct rows have accumulated. This implication concerns the
abstract observables and exact transcript recoverability, not active
network behavior. Authentication alone is not the missing privacy
assumption. Independently generated local signing keys which add no
hidden shared correlation do not improve this information-theoretic
bound; cryptographic hiding is a different claim. Authentication rooted
only in an already disclosed identity also does not restore a physical
identity guarantee at all (see below).

## A conditional, verifiable installation separation

This is a wrapper theorem, not a new VSS implementation. Fix an authenticated
agreed prior epoch identifier, roster of n distinct signer IDs and their
unique locators, and at most f active Byzantine identities for the whole
installation lifetime of this parent. There must be trustworthy agreement
or another mechanism to designate a common proposed descriptor; a quorum
threshold alone does not imply consensus or liveness under signature splits.
Require an ideal or proven private verifiable sharing of low-degree
polynomials: each accepted contributor is bound to **one** R of degree
at most r-1, and every honest recipient's accepted evaluation is R(x_i).
For honest random contributions the *joint view* (including public proofs,
qualification, permitted complaint disclosures and Byzantine adaptive
choices) must simulate from the actually authorized row exposures. In
particular, there must be at least one honestly sampled uniform mask not
fully observed, hidden beyond the modeled authorized evaluations.
A primitive that only proves each local ciphertext well-formed, without
degree/zero-leading and common binding, is insufficient.

The common descriptor binds parent, new epoch, ordered qualified set of
contributor commitments, indexed roster and threshold (and every other
semantic parameter). An honest worker durably stages the current new row
using all listed verified evaluations, and signs only then, at most one
descriptor per parent. Non-equivocation and authentication remain valid
through the signing window and across restoring snapshots. If there are
at least f+1 qualified contributors, one is honest when contributor IDs
are subject to the same bound. Availability of f+1 after excluding faulty
contributors requires at least f+1 actual honest candidates and an
appropriate termination/qualification guarantee; for example, 2f+1
selected candidates suffice if all honest candidates qualify and all
staged recipients can retrieve their correct outputs. Choosing an arbitrary
f+1 without vacancy handling is not such a guarantee.

Receipt arithmetic:
* Any q receipt signers include at least q-f honest installed locations.
  Their rows lie on the same P+sum R: preserved master coefficient and
  degree bound, assuming honest prior-state consistency. An honest
  participant's share remains private beyond permitted VSS leakage.
* Two q-certificates for the same parent cannot bind different descriptors
  iff the size rule guarantees intersection >f for all q-subsets, namely
  2q>n+f (for 0<=f<n and 1<=q<=n). Sufficiency follows from one honest
  overlapping signer. When this inequality fails, there exist two
  subsets whose intersection has at most f members; the local
  one-signature rule alone permits conflicting certificates in a
  model without external proposal agreement/locks. This converse
  is about certificate structure, not about an actual VSS protocol
  with an already agreed common descriptor.
* To guarantee at least t=r+1 honest installed rows in a certificate
  and leave enough signers if all f withhold, require t+f<=q<=n-f.
  Thus the minimum certificate size in this structural joint model is
  max(floor((n+f)/2)+1,t+f), feasible iff n>3f and n>=t+2f.
  For n=64,f=4,t=13 the minimum is q=35, with >=31 honest installs.
  If the caller additionally needs at least 37 certified correct
  installed rows now, require q>=41. Neither promise says enough
  are online later or establishes liveness after bad allocations.

An installed epoch is distinct from a reply session. Given q_reply distinct
**current-epoch** labeled rows with at most e_reply wrong field values,
ordinary RS unique correction needs q_reply>=t+2e_reply. Authenticating
reply metadata identifies contributors and excludes stale-epoch mixing;
it does not certify values unless explicitly value-bound. There is no
recoverability guarantee from mixed epochs or when ingesting arbitrary
unvalidated refresh deltas. Example t=13,e_reply=12 gives q_reply=37,
not 35 or an interchangeable threshold. Eventual synchronization, Byzantine
agreement, durable anti-rollback, actual recipient handling of missing
deliveries, and cryptographic proofs of mask binding/hiding are conditions
on the mechanism, not consequences of this arithmetic. Computational
implementations need a precise QPT post-quantum proof for those subroutines
and access patterns. The information-theoretic wrapper is conditional on
the ideal sharing and agreed descriptors above.

**Separate stale-identity limit.** If the only credential recognized for
rejoining is an already cloned secret, and public protocol behavior is the
only evidence, a rightful and an indistinguishable credential holder have
the same acceptance distribution. That follows by coupling their protocol
tapes and the verifier's tapes. Fresh nonce/epoch labels alone cannot
separate them. Any contract demanding completeness >=1-eps_id and false
acceptance <=eps_id then needs eps_id>=1/2. Fresh independently authenticated
re-enrollment, revocation/epoch binding and replay/rollback protection are
outside that impossibility's assumptions; merely changing packet
cryptography without a trustworthy identity transition is not.

## Primary sources and scope

* Herzberg, Jarecki, Krawczyk and Yung, CRYPTO 1995,
  https://www.cs.cornell.edu/courses/cs754/2001fa/339.PDF, is foundational
  proactive refresh with verification and recovery. The passive model is
  not a substitute for their disagreement/qualification handling.
* Cascudo, Cozzo and Giunta et al., ePrint 2024/838,
  https://opencryptology.org/2024/838, gives synchronous VSS protocols from
  symmetric-key tools with honest-majority and post-quantum motivation.
  GoSSamer, ePrint 2025/1516, https://opencryptology.org/2025/1516, reports
  efficient asynchronous dynamic proactive sharing, with dedicated
  bivariate polynomial degree verification. Those results have mechanisms
  absent in the no-private-resource audit and are not contradicted.
  Practical Post-Quantum Secure Publicly Verifiable Secret Sharing,
  ePrint 2026/813, https://opencryptology.org/2026/813, uses lattice-based
  IBE and hash-based commitments: public verifiability there is plainly
  not unconditional transcript hiding from our information-theoretic
  observer. No comparison against their runtime or bandwidth is claimed.
* Channel regeneration after extraction is a separate prerequisite
  addressed in Proactive Secret Sharing with Constant Communication,
  ePrint 2023/942, https://opencryptology.org/2023/942, using an assumed
  weaker fresh security resource than a permanent secure channel.
* The transcript factorization/cut-and-paste tool is standard; see
  Bar-Yossef, Jayram, Kumar and Sivakumar, JCSS 2004, §6.1,
  https://people.seas.harvard.edu/~madhusudan/courses/Spring2016/papers/BJKS.pdf.
  The isolated result here is its sharp application separating active
  refresh audit, unconditional validity privacy, and ordinary decoding,
  with the tolerated-radius splice and exact certificate parameters. No
  research priority, novel VSS/KEM, or deployment claim.

## Reproduction

python3 check.py verifies exact splices over a small field, the repetition
boundary, independent simulated interactive likelihoods with reused local
coins, and certificate arithmetic and intersections. Lean 4.27.0 verifies
the abstract exact rectangular support theorem and quorum arithmetic, not
the full randomized/cryptographic theorem or any VSS instantiation.
