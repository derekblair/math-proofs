# One durable authority for guarded opaque delivery

## Model and safety objective

This is a defensive state-machine result with abstract tokens and
dummy output words. It implements the linearization boundary of
the preceding typed-release model (archive SHA-256
48b4ae80a41755c1529424cc8519a675793f5c13f32765a0d85c341a89426e15)
relative to explicit storage/trust primitives. It is not an
implementation of physical storage, a production security
recommendation, or a new KEM.

One durable, nonrollback, linearizable compare-and-swap authority
owns the relevant guard generations, spent request identities and
a recipient-specific completion mailbox. It offers a consistent
read of its committed tuple. A CAS compares a unique, never reused
root version and replaces one whole durable authoritative state.
For example this can conceptually be a pointer to a complete
immutable state image, whose correct bytes are durably available
before the pointer CAS and bound to that root; an ordinary
rollbackable pointer alone is not this authority. No failure can
roll the authoritative root back or run two independent instances
that both claim to be it. An earlier authentic state image passed
off as current is rejected by the applicable monotonic anchor,
or the system fails closed. In-flight and sealing secrets are
not raw-snapshotted.

The request capability authenticates enrollment, principal, session
instance, operation, object, recipient namespace, guard-generation
vector, and one-use request ID j. A recipient retrieval identity
is bound to the same namespace, not handed to another session
or principal. This is authentication, not secrecy guaranteed
by the mask below. The trusted gate, fixed authentication/sealing
root, lookup route and any cryptographic channel are independent
assumptions. The authority never reveals error or key validation
feedback from a blocked pending plaintext.

Publication means the first irreversible **decryptable
availability** to the named recipient, not the physical time
a response is read. A committed mailbox record confers the
immutable historic ability of that authenticated recipient to
retrieve its result; revocation governs new authority, not
deletion of already conferred access. The recipient already
knows j for lookup before any commit acknowledgment is sent.
A deployment choosing to block historical reads, cancel old
packets, or change recipient credentials has a stricter or
different delivery policy and is not justified by this theorem.

## One-CAS publication with an opaque stage

Before commit, the trusted worker prepares a result W privately.
For each distinct staging candidate it chooses a fresh independent
secret unlock word u (same length as W), and computes a staged
opaque body M=W XOR u in this toy. Use a fresh candidate identity
and authenticate the exact body and the bound enrollment, scope,
request and intended recipient. Stage the complete body durably
in an immutable, recipient-retrievable store before attempting
publication. The worker holds u in protected transient scratch,
or under the authority's opaque protected staging state, NOT in
that public store. Any distinctly prepared ciphertext gets a new
u; a byte-identical retry can use precisely its old candidate.
Before commit neither u nor an oracle that checks guessed
decryptions is available to the agent. Independent uniform u
makes M independent of the abstract dummy W, even when two
distinct losing candidates for the same request are staged.
This pad observation is not an AEAD/authentication claim.

The candidate context and body commitment are exact in the
abstract model. A cryptographic implementation would separately
need a canonical encoding, authenticity and binding to the
correct immutable body (or a suitable authenticated commitment).
An unlock must not be usable for another body or recipient.
The pad might be replaced by an explicitly secure opaque
recipient mechanism; no concrete cipher is supplied here.

The worker reads the durable authority root and validates the
ticket's caller/recipient, current enabled bits, exact guard
generations and unspent j using that snapshot. It checks that
the authenticated staged identity belongs to the same scope
and exact prepared value. It proposes one new root state which
marks j spent AND writes into its recipient mailbox precisely
that winning candidate's identity, body binding and u (or its
trusted opaque release token). The mailbox entry is accessible
only by its bound recipient. Commit by one CAS against the
same root that was read. On CAS failure reacquire the latest
state and revalidate, or report failure. A detached successful
validation is never a permit to emit.

Revocation, session closure and guard renewal use that SAME
root, changing the applicable version monotonically. Object
retirement and its graph changes are coupled to this trusted
policy boundary before exposing any new quiescent state. The
specific physical erased bytes are outside the theorem.

## Safety and crash behavior

Prove by induction on successful CAS events. The only event
that can make a previously unavailable unlock usable is the
CAS that installs j's mailbox entry. Since the compare was
against a unique still-current state, all guard checks and the
unspent check hold at that exact event. If a revocation of a
relevant guard committed earlier, it either made validation
fail, or changed the compared root so that this CAS fails.
A later re-grant has a new generation; it does not revive the
stale ticket. Any two workers racing on j cannot both create
a mailbox entry: one wins, the other finds a changed root and
then an already committed j. Results staged by the loser are
still opaque. A duplicate valid retry notices and returns the
same committed retrieval reference for the same bound route
or reports consumed; it never installs a different candidate.
Identity equality is never used to grant a different caller.

If the authentic staged body is still available, the bound
recipient can retrieve its unlock using the committed j as
of that CAS. So that CAS is the first decryptable availability
even if retrieval happens much later. The common body store
does not have to update atomically with the CAS, because its
only precommit change was the inert durable body; before the
CAS no authorized retrieval can get an unlock. If the body
cannot be relied upon to remain available, the theorem guarantees
safety but not recovery availability. One may instead put the
body and unlock in the same candidate state image, subject to
the same trust/atomicity assumptions.

Crash cases are precise:

* Before staging is complete: no usable new body or unlock.
* After staging but before a successful CAS: no committed
  release. Pending secrets may be lost or safely erased; if
  retried as a new candidate use a fresh unlock. Old staged
  bytes do not authorize a read of uncommitted u.
* After CAS but before caller acknowledgment or physical
  delivery: the committed mailbox record is durable; a valid
  latest recovery plus body availability lets the authorized
  recipient recover the same result. That is the earlier
  logical release, not another publication. The recipient
  knows j so a lost acknowledgment is not an authority gap.
* On mismatch or unavailable trusted monotonic state: fail
  closed. Deletion of authoritative data or every staged
  replica supports denial of service, not stale grants.
  Raw capture of u, W, the mailbox access root, or precommit
  scratch is not opaque replay and voids the corresponding
  secrecy assumptions.

There is one successful authority CAS per logical release
(other failed attempts/checks are not bounded here). The
mailbox keeps one durable completion record per retained
request, including an unlock word and authenticated routing
binding, unless a separate proven receipt/garbage-collection
policy safely replaces it. No bound on physical retries,
transaction contention or exactly-once network receipt is
claimed. Availability is conditional on fairness, durability,
authentic recipient access and eventual retrieval.

## Limited independent-store impossibility

This is not an impossibility for ALL asynchronous transactions.
Fix this separation:

1. A guard store G commits revocations; a separate sink D owns
   the first decryptable availability. Before D's decisive
   transition no recipient has available authority to decode.
2. The decisive D transition is not atomic with a G read or
   update and has no shared guard lock, fence, or permit whose
   lifetime prevents G from committing the conflicting revoke.
3. G can commit a revoke while the release writer and D are
   paused, without writing any D eligibility state that would
   make the pending transition differ. Messages conveying the
   new state may be delayed until after that transition.
4. For a prepared authorized request without revocation
   there exists a successful finite execution (nontrivial
   conditional progress). Safety would require no newly
   decryptable publication after a completed revoke of its
   relevant guard.

In such a successful execution take D's first-decryptable step.
It uses local inputs and delivered messages only. There is a
scheduling boundary after its last already observed effective G
information and before that decisive D step; this is exactly
premises 2 and 3, even if the last G read was intended as a final
fresh check. Insert a completed revoke at this boundary, keep D's
local state, inputs, coins and delivered messages identical,
and then schedule the same decisive D transition. Premise 3
ensures this modified prefix is allowed. The same result
becomes decryptable after a completed revoke, contradiction.
For deterministic exact safety this suffices; for zero-error
randomness fix a successful execution's tape. No quantitative
lower bound for all randomized or time-bounded networks is
asserted.

To evade this specific theorem one may move decryptable
availability into G (the positive construction), make D the
shared online authorization/egress gate, include a revocation
fence or commit agreement that D and G both honor, block revoke
until pending publications finish or are durably canceled, or
adopt a weaker meaning of revocation. In particular merely
replicating an old signed authorization into an independent D
is not proof of fresh authority; conversely, a properly coupled
atomic transaction is explicitly not excluded.

A separate failure distinction: if a sender crash has
identical durable retry state whether a detached receiver
already consumed a result or not, and the sink provides no
durable completion/dedup witness, exact once-only physical
action plus retry delivery cannot follow from that sender
state. Retrying can duplicate in the first history; not
retrying can lose in the second. The CAS mailbox theorem
claims one logical publication, not exactly one physical
read or receiving side effect.

## Prior and replay

Classical background: [Herlihy and Wing, Linearizability](https://www.cs.columbia.edu/~wing/publications/HerlihyWing90.pdf),
[Lee et al., RIFL and durable completion records](https://web.stanford.edu/~ouster/cgi-bin/papers/rifl.pdf),
and [Gray and Lamport, Consensus on Transaction Commit](https://arxiv.org/abs/cs/0408036).
The scoped insight is moving the decryptable-availability
boundary with an opaque staged body and specifying the
independent-store impossibility at that boundary. It does
not improve a KEM or claim concurrency priority.

Replay `set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
The finite checker uses dummy symbols and a single abstract CAS.
