# One-shot agent permits: exact replay-state and proof-traffic tradeoffs

## 1. Two separate games

An autonomous requester may hold many valid approvals and place requests
in arbitrary order. A trusted authority approves an immutable, finite
schedule before execution. Each permit commits to epoch, unique ordinal
within the epoch, principal, exact operation, audience, opaque object
handle, canonical public arguments, and open/close ticks. It does not
commit to secret plaintext via a public dictionary-checkable value. The
gate obtains principal authentication from a separate trusted input and
uses a non-rollback clock and durable history. Define an admitted effect
as one authorized transaction with the exact committed public fields.
Revocation, scope expansion by issuers, distributed consensus, stale
issuer policy, covert effects and endpoint compromise are not assumed
solved by these rules.

**Authorization game.** A QPT requester and untrusted proof-data source
may obtain all genuine permits and submit adaptively selected classical
requests including replays. The bad event is committing an effect not
authorized for its actual principal, scope, time and epoch, or committing
a second effect for the same identity. The guarantee does not forbid a
requester from exercising a correctly granted high-risk effect once.
Permit identities are unique; the issuer and gate are not corrupt. Distinct
permits may still authorize the same external operation if policy issues
them separately.
An immutable fixed grant may be exercised independently of the others,
and honest liveness means an unused currently valid grant is admitted
when its valid proof is available. The proof-data source may withhold it
in witness-assisted modes; their liveness is conditional in this sense.

**Confidentiality game.** Separately, use a timed KEM game (classical
snapshot/issue outside the authorization boundary, QPT computation,
possibly a QRO in its own domain). Let the requester additionally see
admission decisions and public receipts. Public receipts may be
computed from visible history, authentic grant fields, public time,
and the replay state, but not from any protected payload key or
key-dependent effect. Timing, callback, queue and failure observations,
where modeled, are part of that view. This is a restriction on the
modeled service interface, not a claim about real software.
Actual authorized retrieval of a protected plaintext or a key-dependent
result is not part of a key-indistinguishability claim.

## 2. Exact history-state lower bound, and a matching local gate

Let W be the maximum number of independently actionable permits
simultaneously valid. Fix a common tick realizing that width. The logical
model allows all subsets of those W permits to be consumed before the
next request is evaluated at that same tick (or while the same validity
set remains and the evaluation clock is fixed). Fix the public schedule,
clock, identities, immutable proofs, and other non-history inputs. A
local gate receives no changing permit witness, untrusted replay log,
or other fresh history-dependent input. Count all durable history-related
state, wherever the gate reads it, not just a variable named replay cache.

For every subset S of the W permits, let z(S) be durable state after
consuming S in fixed order. If z(S)=z(T) for different S and T, querying
a permit in their symmetric difference from those states should be
accepted once and rejected once at identical remaining inputs.
Contradiction. Thus the gate needs at least 2^W states, or W mutable
bits, even with unlimited computing power. A randomized gate with
perfect correctness must have disjoint state supports for histories
that differ in membership. If each tested coordinate is correct with
probability ≥1−δ for each encoded history, δ<1/2, the same reduction to
random access coding gives W(1−h₂(δ)) persistently stored qubits in
the unconstrained quantum-state-local-gate variant, by Nayak. The gate's
potentially destructive response to a single coordinate is fine.
The lower bound does not prohibit recovering an answer from an external
evolving witness, and makes no claim if grants are forced to execute in
a fixed total order, can be rejected despite being unused, or need not
overlap long enough for all those histories.

**Sharper asymmetric approximation bound.** Suppose every replay is
erroneously accepted with probability at most α and every unused valid
permit is erroneously rejected with probability at most β, with
α+β<1. These are uniform over every exact committed history, not
only random attempted histories; each of the 2^W committed subsets
is assumed reachable during the same shared validity state. Then m, the local history memory in bits or qubits, obeys

    m ≥ W max_{0≤π≤1} [
          h₂(π(1−α)+(1−π)β) − π h₂(α) − (1−π) h₂(β)].

Take the history bits independent with spent probability π, and define
decoder output 1 as rejected. For coordinate i its actual average
replay/fresh error probabilities a,b satisfy a≤α,b≤β. The receiver can
postprocess 1→0 with probability u and 0→1 with probability v, where
(1−a)u−av=α−a and −bu+(1−b)v=β−b. The solution is nonnegative and
u+v=(α+β−a−b)/(1−a−b)<1, so it is a valid classical output channel.
It gives exactly the target conditional rates. Information processing
therefore bounds I(B_i;state) from below by the displayed binary
asymmetric channel mutual information at π. Since history bits are
independent, quantum conditional entropy subadditivity gives
I(B;state)≥Σ_i I(B_i;state). Holevo gives I(B;state)≤m in the
absence of additional entangled/history-dependent state at the gate.
Independent public classical randomness may be conditioned on or included
as a public side register of zero mutual information with history. Take an
optimizing π. Exact state counting remains separate when α=β=0.

For perfect replay safety α=0 and fresh false-reject rate β<1, maximizing
h₂(x)−x h₂(β)/(1−β) for 0≤x≤1−β gives the closed coefficient
log₂(1+(1−β)β^(β/(1−β))), with the continuous β=0 convention.
For β=1/8 this is about 0.723 W, compared with the symmetric
1−h₂(1/8)≈0.456 coefficient. With uniformly chosen history bits it
already gives ~0.717 W. We do not assert a matching optimal
online dynamic approximate gate.

A W-bit local history encoding exists. Color the public permit validity
intervals into W slot colors so overlapping permits use distinct slots.
Greedy interval scheduling finds such a color assignment: on an interval
start reclaim any slots released strictly before the start; if no slot
is free, more than W intervals overlap. Assign a committed slot index
uniquely per permit; reset its bit on transferring it to a later grant
under a trusted monotone public schedule. Accept only a proven current
grant with clear slot, and atomically set the bit and commit the effect.
The W bits count history dependence, excluding immutable approved
metadata, trusted clock, and public schedule/cursors; recovery must keep
clock and resets consistent rather than roll back the consumption bits.
At pure overlap this matches the lower bound exactly. Duplicate-proof
handling is rejected before effect commitment, not just after a receipt.

## 3. Two witness/caching trades for a single precommitted batch

Take a batch of N=2^h simultaneous grants, N≥2, with an ordered,
domain-separated binary commitment tree. Each leaf commits to full
canonical permit fields including ordinal and epoch; interior tag,
position/depth and ordered child digests prevent ambiguity. At issuance,
sign the canonical epoch and initial root. Assume QPT EUF-CMA for the
chosen signature with classical oracle I/O, and QPT collision resistance
for the commitment hash under its stated model. Real concrete functions
do not inherit a proven numeric collision bound from digest length.
 
### 3A. Fused grant-and-consumption root with an untrusted changing witness

Bind an initially unspent flag inside each leaf and keep only the
current digest in durable history state. For proposed grant i require
an unspent-leaf path to the *current* root. Verify the reconstructed
leaf, scope and validity; replace the flag by spent, recompute the
digest using the same sibling values, and atomically commit the new
digest with the effect. The external witness node retains the tree
and must provide a current proof. The gate needs at most one root
digest of replay history, plus ordinary fixed epoch/setup metadata
and transaction storage not included in the ideal history count.
Proof traffic is h sibling digests per attempted new action.
Stale proofs fail closed unless still valid for the current root.
The initial signed root must not be reloadable as a reset, and public
effect and root updates must be jointly linearizable, not independent
non-atomic writes.

Security reduction: accepting an unissued initial root gives a signature
forgery. Otherwise maintain the true tree in the reduction. Consider the
first verified path that differs anywhere from the true path at the
requested index, including a false leaf or a false sibling digest. This
includes a path for a genuinely authorized effect if an adversary tries
to poison the updated root using altered siblings. Before that event
the replay state has tracked the true tree. Since the claimed path and the
true path give the same current root, start at that root and descend the
queried branch while the ordered child records coincide. At the first
equal digest with distinct typed mathematical inputs, an internal or leaf
hash collision is extracted from the classical request. If no such event
occurs, the scope and time checks and atomic update are exact, so neither
an unauthorized effect nor a second commit can occur. This
first-discrepancy reduction, not a union over individual submissions,
gives gap ≤ε_sig+ε_H for the appropriate maximal simulations. In a QROM for this digest the standard
bound is ε_H=O((Q+1)^3/2^ell) for an ell-bit digest, where Q includes
all hash evaluations in the extractor, not just the attacker's direct
requests (including initial tree construction and simulations). This
is a statement in the ideal model, not an ML-DSA or concrete
TupleHash reduction. The witness source can cause unavailability;
it does not become a trusted authority. A root is never a zero-state
gate. This is a grant-specific application of authenticated mutable state,
not a claim to invent accumulators or Merkle authentication.

### 3B. Immutable tree with authenticated unopened-frontier cache

Alternative: keep the immutable signed root and maintain a set of current
authenticated roots of unopened maximal subtrees. To admit the first
visit to a grant, locate its unique frontier ancestor. Verify a path
against that digest; remove the ancestor and retain the off-path
sibling commitments. The selected leaf is consumed. If no frontier
ancestor contains an ordinal, it is consumed (or outside the batch).
An induction shows authenticated frontier corresponds exactly to the
unopened set: expanding only the current ancestor replaces its leaves
by the selected leaf plus mutually disjoint off-path subtrees.
The first verified path differing from its true frontier path, even for an otherwise authorized effect, gives the same type of hash collision
or initial signature forgery as above; protected atomicity/durability
assumptions still apply. No changing witness database is needed:
the sender can derive every requested path suffix from the original
immutable signed tree, using the relevant frontier position and span.
Storage can alternatively use a static bitmap and full independent paths.

This data-movement model counts only transmitted **sibling digests** for
successful fresh requests. An expansion of each previously untouched
internal node along the path introduces one sibling digest, even if
the sender will later reveal that subtree. Leaves' own permit bodies,
root manifest, transport indexes, failures, and repeated attempts are
kept separate. If S is the set of first k consumed leaves, the number
of sibling digests transmitted so far equals the number P(S) of
internal ancestors of S, independently of order. The frontier count
then is 1+P(S)−k: start with one root, each internal expansion increases
cache count by one, each leaf consumption by minus one. At depth d
at most min(2^d,k) ancestors are possible. Simultaneous equality at
all levels holds by taking the first k bit-reversed h-bit indices,
which cycle through the 2^d prefixes by cycling their d low bits.
Consequently the exact worst-case prefix counts are

    P_max(N,k) = Σ_{d=0}^{h−1} min(2^d,k),
    F_max(N,k) = 1+P_max(N,k)−k.

In a full distinct stream P=N−1. The maximum cache over all prefixes
is N/2 digest entries: F_max is nondecreasing up to k=N/2 (at least
one level's min term increases), decreasing thereafter, and equals
N/2 at that point. These are exact within this verified frontier
algorithm, not a proof-size lower bound for arbitrary accumulators
or offline multiproofs. Processing a simultaneous predeclared batch
rather than actions one by one can use ordinary multiproofs with
different counts and timing promises.

A simple intermediate mutable-root construction uses B=2^d disjoint
blocks and signs the ordered vector of B initial roots once.
The gate keeps B current roots and uses h−d sibling digests per
action (with initial signed root vector counted separately);
separate blocks need not serialize their unrelated history roots.
If the effects themselves have common non-commuting resources,
those effects still need transactional serialization. No parallel
throughput benchmark is implied.

## 4. Composition and the atomicity boundary

If the additional receipt interface is a polynomial-time public causal
transducer of visible transcript, public policy and replay state, and
independent coins, adding it to the content KEM game cannot increase the
key distinguishing advantage: the base-game adversary internally
simulates the transducer before choosing each next request. This remains
true when a QPT algorithm queries a QRO coherently between classical
receipt calls. For this simulation use an independent public hash
domain for receipt commitments if the content theorem needs such
independence. The argument does not require observable receipt states
to be statistically independent of the ciphertext or candidate;
it requires efficiently computable public simulation using exactly
the view available in the base game.

More cautiously, if the real receipt distribution at each classical
query can be coupled to that public ideal conditional on the common
secret/visible state with failure δ_t, a hybrid per query gives at
most Σδ_t change to each candidate-world acceptance. This requires
receipt generation to be classical and not secretly entangled with
the adversary's latent register; the same adversary register
conditioned on common history can then be coupled untouched. If
unauthorized effects are also the only difference after some event,
abort at their first occurrence and charge each world's probability.
Neither accounting holds automatically because a raw key is
nonexportable or a receipt was signed. A publicly observable
key-dependent effect must be considered as a separate allowed leakage
channel, or excluded by actual policy. For deterministic g(K) in an
otherwise ideal interface its candidate game already has distinguishing
gap 1−Σ_y Pr[g(K)=y]^2, even when g returns one bit rather than a key.

**End-to-end durability limit.** If the API calls an external
non-idempotent effect, with no shared atomic durable commit, no
queryable outcome and no idempotency key, and a crash/lost receipt
can occur after either applying or not applying it, exactly-once effect
and eventual recovery are incompatible. To see this, fix identical
recovery-view histories in which the external action did and did not
commit, and no outcome receipt persisted. Same recovery behavior
must retry (risking a duplicate in the first history) or not retry
(missing the effect in the other). If recover/retry has probability p,
the two failure probabilities are at least p and 1−p respectively,
so worst-case failure ≥1/2 for this two-history ambiguity. This is not
a claim that failures occur with stated real probabilities; it is a
conditional impossibility when those histories are indistinguishable.
A verified crypto permit authorizes local transaction logic but does
not bridge this side-effect gap. A transactionally integrated or
idempotent downstream operation changes the model.

## 5. Byte accounting and boundaries

N=1,024, h=10, FIPS 204 ML-DSA-65 signatures of 3,309 bytes, and a
hypothetical 64-byte commitment digest. Separate independent signatures
per grant add 3,388,416 raw bytes and a matching replay bitmap uses
128 bytes (1,024 bits) of history. One signed root
plus full dynamic-root proofs adds 3,309+64+1,024·640=658,733 bytes
(raw root included), with 64 bytes of replay-history digest. An
immutable frontier stream adds 3,309+64+1,023·64=68,845 bytes, but may
retain 512 digest records (32,768 digest bytes, before index metadata).
A B=32 block mutable mode adds 3,309+32·64+1,024·320=333,037 bytes
and 2,048 replay digest bytes. Subtract fixed grant/body/epoch metadata
only on both comparisons; no TCP, key-directory or computation cost
is measured. These authenticate the same one-shot scopes against the
specified game, but add a collision assumption and witness availability
tradeoff absent from independent signatures. Digest length is not a
bit-security certification; these are not standardized wire encodings.
This covers a resource-side agent authorization optimization, not
a new content cipher, stronger PQ assumption, or production deployment.

Primary comparison: [RFC 9449](https://www.rfc-editor.org/rfc/rfc9449.html)
uses proof identity/replay tracking and nonce considerations;
[RFC 9396](https://www.rfc-editor.org/rfc/rfc9396.html) uses fine-grained
authorization fields; [RFC 4303](https://www.rfc-editor.org/rfc/rfc4303.html)
and [RFC 6479](https://www.rfc-editor.org/rfc/rfc6479.html) supply standard
sequence-window bitmap precedents. [Utreexo](https://eprint.iacr.org/2019/611)
and [Merkle Trees Optimized for Stateless Clients](https://eprint.iacr.org/2021/340)
demonstrate mature history-witness tradeoffs in ledger applications;
[Nayak](https://arxiv.org/abs/quant-ph/9904093) supplies the QRAC lower
bound; [Saltzer–Reed–Clark](https://web.stanford.edu/class/archive/cs/cs240/cs240.1076/readings/endtoend.pdf)
provides the end-to-end duplicate-suppression perspective.
[Quantum Oracle Recording](https://eprint.iacr.org/2023/1371) states the
collision bound for random digests and relevant variants.
[FIPS 204](https://nvlpubs.nist.gov/nistpubs/fips/NIST.FIPS.204.pdf)
and [RFC 9964](https://www.rfc-editor.org/rfc/rfc9964.html) supply
signature sizes. The work combines known mechanisms and gives
exact history/online-frontier bounds in the explicitly modeled
agent service. Exact publication priority is unverified. 
