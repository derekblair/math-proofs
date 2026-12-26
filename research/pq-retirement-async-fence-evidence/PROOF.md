# Exact asynchronous closure receipts for accumulating egress

## Model and boundary

One enrollment and grant incarnation e is to be closed. A request
tau is an immutable typed identity, binding enrollment, incarnation,
body, principal/session instance, operation and recipient. There is
a public finite roster of possibly admissible old-incarnation
requests (or a finite set of issuance types plus explicit
old request IDs). For each request a finite set of participating
gates V_tau and a monotone authorized family, determined by its
minimal authorized sets A_tau, are fixed.

In this abstract model a gate may make a recipient-bound unlock
contribution durably retrievable. The recipient may accumulate those
contributions indefinitely: no reliance on deleting their archive.
The immutable authentic opaque body and all non-gate dependencies
are already available to that recipient before the first counted
contribution. It can decode exactly after an authorized set becomes
retrievable. If a body, credential, policy release, or separate
delivery action itself can appear later, model it as another
required gate or do not classify the request as already available.
A contribution counts only when it gives irreversible historical
recipient availability, not when prepared, sent to an untrusted
staging queue, or acknowledged by a writer but unavailable to the
recipient. Physical packet reads can happen much later.

A local gate issues contributions and fences the old incarnation
in the same nonrollback linearizable local authority: it validates
the exact request, role and epoch before irreversible release.
After the durable fence no old-incarnation contributions can be
issued, including stale pending work, and already issued records
remain valid historical availability. Distinct gates may fence at
different times, with asynchronous communication and independent
crashes. No global atomic CAS across gates is posited. Signed
local facts are trusted only if they bind the actual permanent
state, exact scope and typed identity; opaque replay is excluded
by an applicable latest-state anchor or other irreversible proof.
Raw capture of pending shares, signer keys or readable plaintext
archives outside the interface is not excluded merely by a fence.

A global closure receipt means: after the receipt's publication
event, no request of the old incarnation reaches its first
decryptable availability. A request already available before the
receipt remains a historical release; its later read is not a new
publication. This is a statement about the declared interface,
not correctness of a deployed transport, physical erasure, or a
universal cryptography theorem. The raw-erasure certificate problem
is separate (prior archive SHA-256
b48f9e81f572031c41c47a46eb52e549ae3dbb136add48137555e25001dc527d).

## Exact evidence criterion

At receipt publication suppose the authentic evidence for each
request gives two disjoint sets of gate identities:

* I_tau: contributions durably available to this recipient already.
* D_tau: contributions absent at receipt and incapable of future
  old-incarnation publication (permanent negative evidence).

For a fixed E of gates with verified complete final cut logs,
take I_tau as those in E that issued its contribution before
their own final fence, and D_tau=(E intersect V_tau) minus I_tau.
The proof also allows further authentic positive availability
witnesses or negative per-request permanent tombstones.

Write Auth_tau(X) for containing some authorized set. A sufficient
and, under the independent unknown-state semantics below, exact
guarantee is that every possibly old-incarnation request obeys

    Auth_tau(I_tau) OR NOT Auth_tau(V_tau minus D_tau).

The first alternative certifies historical availability: the
positive witnesses show it was already available before the
receipt. In the second, even granting all still unresolved gates
would not suffice, since D_tau cannot contribute. Every actual
set of past plus future usable contributions is between these
evidence bounds; monotonicity proves the claim. In particular
a request absent from every fenced log has I empty; it needs
actual route blocking, not just missing positive evidence.
Where old request IDs are not prelisted, check that fresh/unseen
IDs for each eligible policy type have no all-unfenced route.

For exact necessity, assume unresolved gates can independently
have supplied nothing to tau before receipt, consistently with
the presented evidence, and can afterward supply any subset
of themselves if not known permanently blocked. There is no
separate globally effective fence on these unknown gates, no
secret-dependent status oracle, and no correlated issuance
constraint ruling out that particular history. If both
alternatives fail for some tau, we can take an evidence-compatible
history with exactly I before receipt. It had not become
available. Auth_tau(V minus D) means a permitted later addition
of some unknown contributions completes it. A receipt based
only on that evidence cannot rule out this history.

Put differently, the receipt test is optimal for the interval
of feasible states stated above. If a separate trusted coordinator
can prove correlations among unresolved gates, an exact joint
evidence model could exclude that worst history. Sufficiency
continues to hold without independence. This is not an
impossibility of distributed transaction systems.

## Why asynchronous logs suffice and how to validate them

For each source, linearize guarded publish and fence on its own
durable state. Sign a scoped final cut assertion only after the
fence is permanent. The assertion binds the exact committed
grant directory for that old incarnation. A negative membership
claim is justified by a proof against the authenticated COMPLETE
final cut, not by directory omission, delay, or a timestamp.
A positive membership claim must be evidence of actual
recipient-retrievable prior publication.

Cuts need not be simultaneous. In each fenced lane its old
epoch directory cannot grow after its local cut, so at receipt
time its local membership facts remain true. Taking their union
does not require interpreting them as a general consistent
distributed snapshot. If the whole global receipt has an exact
first-identity and faithfully replayable retrieval requirement,
the prior single-CAS mailbox suffices after the evidence check
(archive SHA-256
ba1070b7e91beb6932967f6aeb15448b193f8425741de173f9dd405b7126a531).
The old epoch remains permanently fenced, so the decision does
not become false while the global evidence is being collected.
A permanent fact scoped to one old incarnation does not need
a mutable global pointer simply to check its truth; exactly-once
logical receipt identity, stale image recovery, or cross-epoch
authority freshness can require the separately stated anchor.

With complete logs on every participating gate, every request
automatically closes: its exact final available set is either
authorized already or forever insufficient. Thus eventual
completion holds if all relevant gates eventually return valid
final-cut proofs, the coordinator is fairly scheduled, and
authenticated storage/certificates are retrievable. Some
unresponsive gates can be tolerated exactly when the displayed
evidence criterion can already be verified; no liveness during
arbitrary denial or universal wait-freedom is claimed.

## Closed forms, robust variants, and counterexamples

Under k-of-n entitlement for one request, with ell unfenced gates
and x available contributions in the complete fenced cut logs,
the criterion becomes

    x >= k  OR  x + ell < k.

The ambiguity band k-ell <= x < k cannot certify closure
from that evidence. With two AND gates A,B, fencing A suffices
for a still-pending request if A never issued; but if A did
issue and B is unresolved, B may later make the first complete
availability. A simple static route-hitting set is not sufficient
for accumulating releases. Conversely if the evidence already
shows the recipient can get both, delayed later observation
does not violate this exact closure promise.

For a blind cutoff not using past issuance logs, suppose the
already available set U of any not-yet-authorized request is
only known to have size at most f (this is a bound on PUBLISHED
gate contributions, not a raw-capture budget). Let E be a
candidate permanent fence set. Then protecting every such
pending request is equivalent to requiring, for each minimal
authorized A for that request,

    A subset of E  OR  |A intersect E| >= f+1.

If A is fully fenced, it cannot be completed after cutoff
because the request was missing something at cutoff. Otherwise
an intersection of more than f forces some fenced unissued
member. If A is not fully fenced and its intersection has at
most f gates, a compatible incomplete prehistory may have
issued exactly A intersect E (unauthorized by minimality of A),
then complete it using unfenced gates. The fully-fenced
exception matters compared with the prior raw-capture theorem:
closure here is a NO-NEW-publication property, not independent
of historical key secrecy.

With unrestricted initially pending issuance, every gate
appearing in some minimal authorized set is necessary in the
blind fence set. Leaving one such gate g outside E admits the
prehistory A minus {g}, which is unauthorized, followed by
g's later publication. Hence a blind progress guarantee after
an independently silent relevant source is impossible under
this worst-case model even if the source could later recover
and all other gates eventually fence. An evidence-aware proof
can finish in particular observed cases (not every case).
On the other hand if no prepublication contributions can
exist at all, a simple route-hitting set once again suffices.

A compact public commitment can represent a complete anchored
cut directory, but one cannot replace exact per-request
evidence with an aggregate count. For example two AND-gated
requests and one unfenced gate, cuts where the fenced gate
published only the first or only the second have the same
count but different still-blocked requests. For N independent
IDs a complete exact negative-membership interface must
distinguish all 2^N possible membership sets in its combined
proof/storage representation. This is information somewhere,
not an N-bit protected anchor lower bound: a conditional
authenticated map can put the history in public storage.

## Cryptographic limits and primary background

For the theorem the authorized-set decoding relation is an
ideal interface. Quantum-secure authenticated channels,
domain separation, signatures, and actual threshold/shared
payload confidentiality need their own assumptions and
reductions. No mutation, forgery-testing, real-key extraction
or credential handling is performed. A false receipt with raw
secret remnants is not remedied by this opaque egress theorem.
No stronger claim than a standardized primitive is inferred.

[Chandy and Lamport, Distributed Snapshots](https://lamport.azurewebsites.net/pubs/chandy.pdf)
treat general consistent global snapshots, not just monotone
per-gate final cuts. [Gray and Lamport, Consensus on Transaction Commit](https://arxiv.org/abs/cs/0408036)
covers a different transaction abstraction.
[Zanzibar](https://research.google/pubs/zanzibar-googles-consistent-global-authorization-system/)
concerns global authorization consistency, not this exact
accumulated-share criterion. See [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)
for separate KEM context. No priority or deployment claim.

Replay:
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
