# Exact monotonic anchor sizes for opaque retirement recovery

## Abstract scope and requirements

Keep one fixed enrolled unary retirement graph with stable slot
keys, immutable authenticated public wrap/route records, and
the object-key-only API. A live mask starts with n live slots;
at each committed update one live slot is retired permanently.
A valid state image specifies the actual policy mask and sealed
seed state for that mask. Recovery must authorize exactly the
live slots from a legitimate most-recent image, and no recovery
may authorize a slot that the committed history retired.
There is no reinstatement. The empty-mask tombstone is a
state too. Progress assumes the current image is available;
an adversary can always deny access by destroying all copies.

The replay adversary keeps and resubmits authentic OPAQUE
images. It does not read seed plaintext, create accepted
inauthentic images, roll back a trusted anchor, or bypass the
sole trusted object-key API. The anchor is the entire
nonrollback mutable observation relevant to recovery. All
other mutable state, including untrusted clocks/logs/metadata,
may be replayed with the image and is not an independent
trusted witness. Code, one fixed enrollment identity and
authentication root stay trusted. Seal/authentication keys
and constant public graph commitments are fixed resources
and not counted as mutable anchor values. The exact theorem
optimizes the number of possible anchor values, not total
persistent secret storage, crash endurance, or trusted API
implementation. It is deterministic or zero-error for
previously authentic images. A real authenticated-sealing
primitive adds its own computational authenticity/privacy
errors and requires a separate proof against a named adversary.

The abstract anchor is an atomic monotone write of a larger
ordered value, possibly with a jump. Updates are serialized
and only a successful trusted commit changes the anchor.
Recovery cannot service Open at intermediate transaction
states. Any separately assumed finalize primitive appears
explicitly below.

## Indistinguishability principle and three exact regimes

If an authentic accepted image B is legitimately associated
to some anchor value a, then replaying that identical image
together with all its other rollbackable context at the same
trusted value a has the same recovery behavior. If a state
with value a has since retired a slot live in B, availability
at B and non-escalation in the later state contradict.
Equivalently, once all trusted observations agree, a validator
cannot distinguish the same replayable input by provenance.
Randomized fresh recovery coins cannot separate two identical
input distributions with zero error. Lower bounds count the
entire trusted mutable observation, so another nonrollback
witness is an extra resource, not a counterexample.

**Regime C (committed-only serial history).** Only previously
committed images on the current serial history are replayable.
Exactly n+1 anchor values are necessary and sufficient.
Along a maximal chain every older committed image has a still
live slot lost by any later image, so all n+1 states need
different values. Use the number of completed retirements
as monotone trusted tag. Authenticate the enrollment, tag,
mask, and sealed seed layout. At recovery accept only the
matching tag and enrollment. The only issued image of the
current tag on this serial history is the actual current
commit (or identical same-scope copies).

**Regime P (prebound alternatives, no cross-history forks).**
At a committed mask with k remaining live slots, all k
next-retirement alternatives may be issued as already
authenticated recovery images. Arbitrary one of them may
be committed using exactly its PREBOUND trusted tag.
Every issued image is replayable, including those not
chosen. No unchosen branch is advanced: all later preparation
comes from the serial selected branch. Reissues for the
same exact mask/version need no new keys/semantics or tags.
Commit produces no additional unforgeable nonreplayable
witness beyond changing the prebound anchor value. Exactly

    1 + n(n+1)/2

anchor values are necessary and sufficient.

For the lower bound, follow a fixed full serial path, issuing
all allowed siblings before committing one at each step.
The k sibling tags are distinct: if two prebound tags agree,
either sibling can be selected, and the other authentic
image can supply a key that is retired in that selection.
The initial tag also differs from every later candidate tag
because the initial image is in every archive. More generally
every old candidate remains archived at a newer preparation.
Any later candidate CAN be selected from that prefix with its
binding tag. Its live cardinality is strictly smaller than
that of the old candidate, so some old live slot is now
retired. Equal tags would violate the indistinguishability
principle. This is a comparison between actual issued tags
along one fixed path, with alternatives only at its serial
prefixes; it also covers history-dependent tag allocation.
Counting all candidate sets of sizes n,n-1,...,1 proves
necessity.

For attainment reserve disjoint ordered tag intervals of
those sizes, ordered by retirement depth. At each selected
parent index its possible next deletions by its fixed
public order of live slots, assigning the corresponding
tags in the next interval within the authentic images.
The trusted commit advances the tag to exactly the selected
child. Earlier intervals cannot match and unchosen siblings
in the current interval have different tags. Other parents
at that depth were never advanced and cannot have issued
candidate images in this serial model. Issuance is not a
commit. Preserve the authentic currently committed image
on a crash before commit; recover the new chosen image
after commit when available. Tags can be jumped into the
next interval atomically; a low-level primitive requiring
other intervening states is not modeled.

**Regime A (all authentic branches replayable in one enrollment).**
An authentic complete image for every mask is available as a
replay candidate, and each mask can be the true committed
current state under the same fixed enrollment. There is no
additional trusted witness distinguishing the runs. For
example, all images can be prebound at clean setup, with
later commits selecting a legal mask and its binding tag.
Exactly 2^n anchor values are needed. Distinct masks have
a slot live in one and not the other. If two such authentic
images could both be the legitimate current image at the
same trusted value, the actor can supply the one with the
extra live slot when the other mask is committed.
The initial trust and authentication root must be the same
across this comparison; unrelated keys/enrollments do not
qualify. A trusted n-bit retired-mask register, updated
only by setting a new bit atomically on authorized commit,
achieves this optimum. Accept only an authentic same-enrollment
blob whose mask equals that trusted mask and whose sealed
state is bound to it. Stale public routing metadata does
not change that trusted mask.

For n=512, these counts are 513, 131,329 and 2^512, or
10, 18 and 512 mutable bits respectively when ideally
packed. This excludes a fixed authentication/sealing root,
protocol metadata, resident seed sizes, and implementation
alignment. The intermediate result is a statement about
prebound *bootable* alternatives, not a universal
impossibility for a hardware commitment or external witness.

## Restricted single-deletion policies: a weighted path form

The same argument gives a useful generalization for regime P.
Fix a finite policy DAG of allowed masks and unit deletions,
with initial full mask, every allowed state reachable, and
distinct allowed successors at each node. Let d(S) be the
number of permitted next masks. The exact minimum number of
anchor values is

    1 + max over complete directed paths pi of sum_(S in pi) d(S).

Terminal states have d=0. On a maximizing path archive all
sibling candidates at each selected prefix; the above
cardinality and sibling arguments apply as written.

For the upper bound use path-local disjoint reservation
ranges. The authenticated committed image includes its
reservation high-water index, initially zero. From an image
with high-water h, allocate the next consecutive d(S) tags
h+1,...,h+d(S) to the alternatives. All children bind the
new high-water h+d(S) in their own opaque authenticated
images, regardless of child's chosen tag. Rank or tag checks
do not treat this replayable field as trusted on its own:
it is used only AFTER accepting a same-enrollment image
matching the trusted anchor. At that point all authentic
images with that current tag are the selected state images;
no other history has been advanced. Inductively all previously
issued tags on the current serial path are ≤h, no later
allocation reuses them, and the bound is the maximum
weighted path sum plus the initial zero. Issuance retries
of the same candidates are idempotent. This model excludes
retry semantics that create new distinct authorized state
identities or fresh permission histories at the same
logical transition.

## How a real commit witness changes regime P

An authenticated prepared payload is not necessarily a
bootable image. Suppose an additional trusted finalizer
authenticates exactly one chosen blob per new counter value.
Its authorization certificate binds the enrollment, counter,
entire chosen sealed image (or a collision-resistant commitment
under separately assumed quantum binding), and its activation
status. The finalizer atomically advances the nonrollback
depth and durably publishes the one matching certificate,
or supplies an equivalent available trusted commit witness.
Now recovery requires that certificate as well as current
counter equality. A forged certificate is excluded by the
authenticity premise. Unchosen prepared blobs are not
bootable, so regime C's n+1 depth slots suffice even though
prepared bytes are public and replayed. This does not refute
regime P's bound: the finalizer supplies precisely the
missing committed-choice information. If publication can
be lost after counter advance, one may fail closed but
cannot claim latest-state availability from this simple
composition. With two authentic bootable siblings under
one current counter and no such witness, their ambiguity
remains.

The operations here are abstract commit/recover actions;
there is no claim that a particular hardware register or
service implements atomic publishing, locking, durable
external writes or physical zeroization.

## Public records, opaque replay, actual disclosure

* Copying the original authenticated immutable wrap/route
  bytes changes no table content and supplies no new secret.
  Given the correct resident seeds, every reachable key is
  still the original graph closure; replaying identical rows
  adds nothing. Mutable authentic policy/route records from
  another version are different: authenticate and bind the
  enrollment/current approved graph explicitly, or this
  premise does not apply. Commitment checking is done before
  any authority-bearing operation, not after Open.
* Replaying opaque protected blobs is the model above.
  Authenticated authenticity alone does not certify
  freshness. A nonrollback observation distinguishes
  authority-bearing states; old bytes remain unintelligible
  and cannot reinstall wider rights if rejected.
* Exposure of a raw seed or object key plaintext is not
  opaque replay. Information already delivered cannot be
  erased from an adversary archive by updating a counter.
  In the fixed graph a previously disclosed seed's reachable
  rows remain in its closure despite retirement; the system
  may block its future Oracle calls, not take back the key.
  This is an explicit limit, not a real-system workflow.

Primary context: [NIST SP 800-193](https://csrc.nist.gov/pubs/sp/800/193/final)
distinguishes authenticated firmware from authorization to install
an older authentic version. [Matetic et al., ROTE](https://www.usenix.org/conference/usenixsecurity17/technical-sessions/presentation/matetic)
and [Angel et al., Nimble](https://www.usenix.org/conference/osdi23/presentation/angel)
address actual rollback-protection infrastructure and different
crash/fork models. [TEE Is Not a Healer](https://drops.dagstuhl.de/storage/00lipics/lipics-vol356-disc2025/html/LIPIcs.DISC.2025.39/LIPIcs.DISC.2025.39.html)
separates persistence assumptions in rollback-resistant storage.
The exact counts here concern the stated finite retirement
policy and prebound issue semantics, not a general impossibility,
priority claim, or failure analysis of any live service.

Replay:
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
