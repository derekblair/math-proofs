# Compact durable state for single-CAS release and independent revocation

## Resource and replay model

Use the single-authority CAS and staged opaque delivery theorem
(archive SHA-256
ba1070b7e91beb6932967f6aeb15448b193f8425741de173f9dd405b7126a531).
One durable linearization boundary validates the caller and
relevant guards, consumes each request ID at most once, and
makes an exact chosen receipt available to its bound recipient.
Logical availability is not eventual packet receipt. A valid
retry may recover the SAME historical receipt, not publish a
different result or create new authorization. Guard revocation
blocks new authorizations; it does not undo authorized prior
availability or compel deletion of plaintext a recipient keeps.

All ordinary storage is replayable and may omit items, including
authentic immutable stage data and receipts. Authentication can
say what a restored record represents, but cannot assert the
completeness of an untrusted directory. The only latest-state
authority is the nonrollback atomic state designated below, or
an explicitly counted independent trusted witness. Immediate
availability assumes the authentic current dependencies remain
accessible. Lost data can cause failure-closed, not unauthorized
publication. Pending scratch, static authentication/sealing
roots and trusted credentials are never included in a raw snapshot.
This is defensive math using abstract outputs and not a production,
deployment, KEM or real exploit claim.

## Public persistent map plus a compact trusted commitment

The authoritative state logically consists of current guard
bits/generations and a map from spent request IDs to exact committed
recipient/body/candidate bindings. A map entry, and its absence if
the map says unspent, are checked against the SAME trusted latest
root. The map need not be resident or secret inside the authority.
An update can construct a new immutable external manifest (or a
copy-on-write authenticated map with immutable child nodes), ensure
its authenticated bytes are durably available, and CAS the
trusted root to that manifest. Resolving its content requires
authenticity and exact root binding; an envelope under another
authentic historical root is not current. An absence proof must
be from the anchored map, not from a host's search result or a
recipient's failure to present a receipt. A digest/root pointer
here is part of the mutable TRUSTED state even if it is public
and carries no secret entropy.

For a computational implementation the root may be a fixed-length
collision-resistant commitment to the current authenticated map,
with proof binding against the chosen quantum computation model;
this is not an unconditional injection from all possible maps.
Use typed canonical encoding, fixed enrollment, domain separation
and CAS against the exact current root. Including a monotone
version in the authenticated root image prevents same-content
aliasing across distinct significant epochs; replay of the root
itself is still excluded by the authority premise. This requires
a trusted rollback-resistant root or external commit witness,
not merely a checksum stored in ordinary replayable storage.
The protected footprint of the standard version-plus-digest
implementation is one monotone counter and one root commitment,
not one protected entry per spent request. Paths/manifests and
body/authentication data are additional public storage.

## Remove all per-receipt secret unlock words

Let the trusted authority keep one fixed independent delivery
QPRF key K. It is not included in recoverable raw seed material
or ordinary snapshots. This is a new fixed secret resource if
such a root was not already assumed; do not reuse a graph seed
or the application exporter key in its place without an independent
domain-separation argument. Each stage has a unique canonical
label L covering enrollment, scope, request ID, recipient and
its independently assigned attempt ID. Distinct accepted stages
under a sealing key never reuse a label. An idempotent exact
retry is the same originally authenticated stage bytes, not an
encryption of new stage data at that label. Labels can include
fresh random IDs when no issuance counter is provisioned:
for Q distinct stages and independent w-bit IDs the collision
probability is at most Q(Q-1)/2^(w+1). An actual system needs
appropriate randomness even after crash. Use separately safe
authenticity and commitment of exact public stage bytes.

Use the abstract stage mask M=W XOR F_K(L). The CAS publishes
only the exact already-durable stage pointer and recipient binding
as the latest spent-map entry. Unlike the previous mailbox
description, the entry contains no unlock word. On authorized
historical retrieval, the authority checks the exact committed
map entry and the requester/recipient namespace and recomputes
F_K(L) from the fixed trusted key. An uncommitted stage, even
authentic, is not entitled to an unlock. A rejected alternate
candidate for the same request cannot get the committed one's
unlock because the receipt binds the exact candidate and body.
The archived body is independently available before publication;
the first ability to retrieve this bound pad still linearizes
at the CAS, not at later delivery. Lost acknowledgments need
only the already-known request ID to retrieve matching old
binding, and invoke no second publication. Body or current-map
unavailability fails closed.

Proof of the scoped computational hiding hop: replace this
single independent delivery PRF by a random table on its
distinct typed labels. The oracle simulation can produce every
honest staged mask from the graph results (the graph secrets
are independent for this hop) and every later pad for a
currently entitled exact binding. It never provides pad
validation on an uncommitted candidate. In the random-table
game the unissued pad of each stage is fresh uniform
independently of the other stages, including when several
pending copies mask the same result. A pad later supplied for
a legitimately committed stage is not a new confidentiality
promise about that result. If an identical result becomes
known through a different valid stage, its plaintext can
also reveal the losing stage's pad; distinct per-candidate
labels prevent that from authorizing a different secret.
The claim concerns the never-legitimately-disclosed result,
not concealment of an unused pad given known plaintext. As with the typed-key test, the
protected result must not already have been disclosed under
an equivalent scope, or inferred through an intentionally
permitted raw snapshot. Fixed authentic body/receipt inputs,
replay decisions and adaptive recipient requests can be
simulated by handles; nothing reads a rejected raw
decryption. This is conditional QPRF privacy under a classical
API with quantum computation, not a design for handling
arbitrary ciphertexts. An independent root compromise exposes
this masking layer's archive and is deliberately not covered.

Thus for any number of retained receipts, zero additional
DURABLE secret pad words are necessary per receipt. Count one
fixed delivery root and the root/counter integrity bytes; public
mask payload and authenticated metadata remain. This does not
eliminate the preexisting protected graph state or transient
scratch. For illustration, 512 receipts of 32-byte words no
longer require 16,384 bytes of per-entry protected pads; one
independent 32-byte delivery root is a chosen conditional
parameter, not a claim about total protected bytes.

An exact unconditional limit explains the assumption. If k
independent uniform lambda-bit results must be recoverable
from only a public tape P and retained secret state S, after
all other secret inputs are erased and with no private
recipient-side information, then perfect opacity and exact
recovery imply

    k lambda = H(W | P) <= H(S | P).

Thus a fixed short root cannot supply information-theoretic
opacity for arbitrary independent results in that replacement
model. Existing private recipient keys or retained independent
sender/graph inputs change which entropy is counted; our
constant-root saving is computational, not a Shannon
violation or a KEM reduction.

## Exact number of monotone states, conditional on what can boot

Consider a simple matched finite policy with n independently
consumable request IDs and r independent irreversible guard
revocations which do not disable those n counted requests.
Each change is observable: an unspent valid ID can publish
freshly, a spent one can only retry the historical receipt,
and a revoked guard no longer permits its protected fresh action.
Use fixed outcomes per committed effect for this state-count
comparison; using different exact receipt choices as additional
identities can only add states. Put L=n+r. All L effects can
occur in any order, and replays of a spent ID do not advance
the policy. A trusted anchor comprises ALL nonrollback
information on which recovery can rely. Do not count unchanged
authentication keys as mutable anchor states.

**Committed-only serial replay: exactly L+1 values.** On a
single full chain, any earlier image omits at least one effect
established later. If its anchor value recurs, supply its
authenticated old bytes and all replayable metadata at the
later occurrence. The validator sees its old genuine input.
Availability there and correct one-use/revocation behavior now
are incompatible. Thus L+1 values are needed. They suffice
with a depth counter IF an atomic trusted mechanism ensures
only the chosen checkpoint becomes an authentic BOOTABLE
image at each depth (e.g. atomically durable commit witness
binding its exact external map). Latest trusted counter
equality plus this certificate uniquely admits the current
map along that historical branch. This witness is a required
primitive, not a free consequence of putting candidate
files in immutable storage. A successful release can occur
in the same authority CAS; historical retries need no new
epoch.

**All prebound next-effect candidates bootable on the one
serial path: exactly 1+L(L+1)/2 values.** At depth k,
all L-k siblings may be authenticated as bootable conditional
on their prebound tag, and any may be selected; all remain
in the replay archive. Sibling tags must differ (they omit
different effects), and every earlier prepared tag along
a path must differ from all later tags, since earlier
candidate effects have smaller cardinality. Selecting a
later candidate of the same tag would admit an older
interface missing a committed effect. Ordered disjoint tag
blocks of lengths L,L-1,...,1 attain the bound; within a
block authenticate the exact parent, child and candidate
under its tag, selecting one by the trusted CAS. This
counts one choice per distinct authority effect as stated.
If multiple exact receipt choices for the same effect are
already bootable and considered distinguishable, apply
the prior weighted-path formula with those extra children,
not this smaller number. A preparation without a commit
certificate need not be bootable, so the previous paragraph
can match a genuine finalizer without these tags.

**All authentic cross-branch images available: exactly 2^L
values** for the same fixed-output toy. Any pair of different
effect sets is physically distinguishable by an omitted
spent/revoked bit in some direction, but a common trusted
value and a fully replayed authentic context would make
them look identical. The exact lower holds when all those
authentic images can be replayed under one fixed enrollment.
The trusted L-bit irreversible effect mask attains it, with
exact semantic mask checking on the otherwise replayable
manifest. An unqualified comparison with a computational
short hash root is invalid: the latter assumes computational
binding, and typically does not make all authentic branch
images available for adversarial selection.

A lower-bound control for the source of these assumptions:
one spent-ID receipt is omitted after its original commit,
and an old authentic snapshot declares the ID unspent. In
a second history the ID was never committed at all and the
same snapshot and empty directory are naturally observed.
Any verifier having no independent latest checkpoint or
trustworthy completeness observation must act the same in
both; it cannot both reject new publication in the first
and allow legitimate progress in the second. A proof of
receipt authenticity does not prove receipt absence.
An independent trusted append-once authority that provides
nonrollback authenticated absence could supply the missing
information, but that is another state/coordination resource
and must obey the previous final-egress boundary to check
concurrent revocation. This is not a network impossibility
with such a participating gate.

The counting result is scoped to distinguishable effective
changes. If a guard revocation permanently disables all
pending requests, some mixed states or paths are absent and
the complete n+r count does not apply. After legitimate
guard retirement it may be safe to drop stale spent data
from the live gate, but retaining historical exact receipt
lookup still requires its immutable binding or approved
distinct retention semantics. This proof gives no blanket
garbage-collection rule or physical exactly-once delivery.

## Replay and primary context

[Lee et al., RIFL](https://web.stanford.edu/~ouster/cgi-bin/papers/rifl.pdf)
motivates durable completion and retry identification.
[Angel et al., Nimble](https://www.usenix.org/conference/osdi23/presentation/angel)
addresses a different replicated rollback authority.
[NIST SP 800-108 Rev. 1](https://csrc.nist.gov/pubs/sp/800/108/r1/upd1/final)
specifies PRF-based derivation; it does not prove this
conditional quantum model. The scoped distinctions are
effect-state freshness, public authenticated maps versus
completeness, and recomputable pads versus durable payload.
No priority or production claim. Replay
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
