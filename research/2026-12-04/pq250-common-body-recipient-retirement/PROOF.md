# A shared AEAD body with independently retired recipient routes

## Fixed envelope and enrollment

This is a conditional defensive composition, not a new primitive,
a deployment guide, or generic revocation of disclosed plaintext.
Fix one trusted sender, a polynomial catalogue, and an immutable
recipient roster for each body. Use the existing unary retirement
model with atomic clean-window erasure, authenticated immutable
routing, and latest-state nonrollback. For definiteness each
recipient uses its own single-root free derivation tree on its
object slots; a valid resident cover reaches exactly its locally
live capabilities. A conventional subtree puncturing policy
suffices. The proof also supports the prior static paid-row
graphs under the authenticated-row hypothesis, but no paid rows
are needed for the concrete comparison. Recipient retirement may
proceed independently. Authentic agent-authorized Open before a
retirement and irreversible release are governed by the prior
typed atomic gate; retiring a route cannot retract old plaintext
or undo already committed release.

Within a clean independently authenticated enrollment, use
unmodified ML-KEM-768 once per recipient, for a dedicated
32-byte root known to that trusted sender and recipient custodian.
Bind sender, receiver, intended enrollment, algorithm and exact
capsule outside the KEM (for instance a bound trusted credential
and signature, assumed secure). The KEM is not an authentication
mechanism. Erase the corresponding native decapsulation secret,
setup scratch and any recoverable copies before allowed
snapshots; retaining decapsulation capability for the archived
capsule defeats this erasure model. Sender-side root/state is
trusted and not in the receiver snapshot interface. Either keep
it protected for future catalogue encoding or erase it after
the fixed catalogue is done. No receiver can reinstall its
enrollment via a replayed authenticated capsule. Every recipient
setup uses separate native key/encapsulation randomness.

For each object j sample a fresh independent 32-byte data key D_j.
Encrypt the payload ONCE using an AEAD under D_j, with typed AAD
for enrollment, body ID, version and exact roster identity.
Use a public nonce unique across distinct encryptions in the
enrollment, even if independently sampled data keys accidentally
coincide. Byte-identical reissue is not a new encryption. Let
C_j be the complete authenticated body ciphertext. Each
recipient i of this body has a distinct object key-encrypting
pad P_(i,j), the output of its designated graph key source
under the distinctly typed PRF wrap-label. Publish one row

    W_(i,j) = D_j XOR P_(i,j).

The pad label binds enrollment, body ID/version and recipient
identity with an injective, canonical syntax, separate from
free and paid graph roles. No pad is ever directly returned.
A separately authenticated immutable manifest binds the exact
body bytes (or a computationally binding commitment), every
row, roster, recipient namespace and version. XOR supplies NO
authenticity. The receiver validates the exact manifest and
typed recipient route, obtains its pad only while that route
is authorized, unmasks D_j privately and verifies/decrypts C_j.
It exposes only the authorized payload, not D_j or the pad.
One signed body must not appear as two unlinked challenge IDs;
all returns of that same audience payload count as openings of
its body ID.

Closed-catalogue rule: Open may select any authentic intended
catalogue object and can be requested adaptively/concurrently
with retirement, but no flexible decryption oracle runs on
modified or unlisted challenge-related bytes. Reject unknown
tuples, stale enrollment, wrong identity and altered manifests
before doing secret-key processing. Do not leak a data-key test,
parser/AEAD validation under attacker-selected keys, in-flight
scratch or per-primitive side channels. An accepted immutable
tuple is the exact one previously prepared by the trusted sender.
This is not a full arbitrary-ciphertext IND-CCA claim about
the archive. QPT attackers interact classically with this
API and the exposure requests: no coherent superposition
Open, decryption, snapshot, retirement or signing oracle.
Quantum computation outside these interfaces is unrestricted.

## Sharp admissibility of a protected shared-body challenge

Test an equal-length message pair for one chosen fresh body ID.
The left/right pair is supplied once before this body's first
creation; it is not a retrospective test of an already issued
body. Its roster and metadata are public and fixed, and the ordinary
interface may return ANY other authenticated body, before or
after testing; the adversary can obtain permitted full
quiescent raw receiver snapshots adaptively. Score invalid
runs with a fair bit, rather than condition on eventual
admissibility. Let E be the union of all raw exposed graph
vertices across all recipients and times. The challenge
body is admissible only if both hold:

1. No ordinary Open or prior committed same-body publication
   exposed the challenge plaintext through ANY recipient or
   other equivalent copy of that body.
2. For every recipient row of the body, its pad source is
   unreachable from E. Hidden source keys may still be live
   inside trusted unexposed authorities; eligibility is not
   equivalent to just one viewer having locally retired.
   No snapshot includes the trusted sender, native decapsulation
   state, unlocked DEKs or intermediate plaintext.

Condition 2 is the exact structural boundary for this
single-source-per-row envelope. If any alternative pad source
is in the cumulative closure, defined graph derivations and
its authentic public row determine the SAME D_j, irrespective
of retirement on any other route. Under exact authenticated
decryption, two distinct fixed candidate messages could then
be distinguished with certainty. This is an abstract
necessity statement, not a real attack procedure. Likewise an
already authorized same-body plaintext delivery directly
reveals which candidate message it was. A local revoke still
has the genuine effect of removing future guarded access on
that recipient's route, not making that legitimate historical
result unknown. Two independent recipient slots already
falsify a per-recipient secrecy statement that ignores the
other route. Independently encrypted recipient-specific private
annotations can instead be separate body IDs and undergo the
same proof even after other recipients open the common body.

We do not offer a KEK or DEK real-vs-random key-test game on
top of public ciphertexts. A known ciphertext checked under
a candidate data key can separate a true key from random
without any failure of ordinary message confidentiality.

## Conditional reduction against classical adaptive calls by QPT

Use a standard key-indistinguishability assumption for the
FIPS 203 KEM against quantum computation in the stated
enrollment game, a single-key QPRF assumption for graph
labels, a separate authenticity/binding assumption for the
fixed enrollment and manifests, and one-message
nonce-respecting AEAD privacy against quantum computation
with classical calls. Standardization alone does not prove
this composed result. No attacker decapsulation oracle is
needed for the closed enrollment; stronger KEM assumptions
may be used as sufficient conditions. Do not reuse the
native shared secret for unrelated primitives in this
construction.

1. Authenticate exact immutable routes and enrollment. Outside
   an authenticity failure the receiver handles only genuine
   tuples. The simulator can track all genuine setup/envelope
   objects and reject others without secret-dependent
   decryption. A forged accepted tuple or authenticated
   commitment collision has its own independently named
   bound. Similarly all state-machine recoveries are genuine
   latest states or fail closed under the assumed anchor.
2. Replace the independent native KEM setup outputs by
   independent uniform root words, one recipient at a time.
   The single KEM challenger supplies the candidate key
   bitstring and public capsule; the reduction can use it
   as that simulated clean root even to form public
   descendants and later allowed snapshot values. It need not
   know a decapsulation secret since setup is closed and the
   native private key is never exposed or reused. Account
   setup's ordinary correctness/failure probability separately
   if not within the authenticated ideal setup abstraction.
3. Choose an ancestor-closed shield I that contains the
   source of EVERY row of the target body and no vertex
   in the entire adaptive raw archive. Abort fairly on an
   incompatible raw exposure or eventual target. A fixed
   efficiently computable cover may use exact prior
   beta/q thinning: independently pick I, with q the
   probability it is compatible with a completed valid
   transcript, beta a known positive lower bound, then
   retain the original score with probability beta/q on
   compatible transcripts. Each admissible trajectory, in
   EITHER challenge bit world, is weighted by exactly beta.
   For example guess one of the public catalogue bodies
   at uniform probability and take the union of all its
   recipient source ancestors, stopping early on inconsistent
   exposures. No guess of the raw snapshot history is required.
   More economical covers are possible but not assumed.
4. In a chosen shield replace all its source functions
   topologically by independent random tables, as in the
   prior adaptive-shield proof (archive SHA-256
   3717ce6b3da3f228ea22ecedabab2639ed45b7689c6307236d76c0ab20cf5692).
   Incoming free parents are already randomized. In the
   optional paid case, incoming paid rows from ancestors
   are already standalone uniform pads. The honest
   emulator follows typed vertex handles on canonical
   metadata without exposing an unknown hidden seed. An
   available other-body plaintext is simulated from that
   body's own independent data key; export pads are not
   used by other role computations. All challenged-body
   wrap cells now are distinct independent uniform values,
   independent of other graph/public/leaked data. This
   preserves the same cumulative membership/abort rule.
5. Replace the challenged body's public rows by standalone
   uniform strings. Each uniform pad appears only in its
   own row; its honest internal use would return D_j, never
   exposed directly and no challenge Open is scored. No
   simulator needs D_j itself to produce these rows.
   Give C_j from the one-message AEAD challenge with the
   same context and chosen equal-length test pair, and
   simulate all other authenticated bodies under separate
   generated keys. This covers later adaptive actions and
   the final compatibility decision as part of the one
   AEAD adversary. The reduction never sees the embedded
   AEAD key. Public nonce uniqueness ensures separated
   invocations even on an accidental equal sampled DEK;
   challenge-key equality is not tested by the simulator.
   Other bodies' opens do not depend on the unknown key
   except through the ordinary adversarial choice of actions.

For a common per-recipient KEM score-switch bound epsK,
a setup/authentication failure probability epsA per world,
a graph per-source QPRF switch bound epsP, and an AEAD
difference bound epsD, a conservative score-advantage bound is

    2 R epsK + 2 epsA + (2 epsP E|I| + epsD)/beta

at matching query/work resources. Extra binding, nonce, or
setup errors not included in these terms need adding
separately. The proof neither asserts availability under
rollback of the trusted authority nor claims protection
for a native key compromised beyond the allowed exposure
game. Real key setup and authenticated graph are distinct
from consent/API enforcement.

## Matched communication and limits

Compare to fresh independent native encapsulations per
recipient/body in the SAME signed common-body model:
derive the per-route pad from that body's dedicated
independent native setup output, include the same 32-byte
mask of the common D_j, and retire each dedicated setup
pad/native decapsulation capability independently. Both
comparators use one trusted sender, same access/receipt
rules and same payload AEAD bodies. Both can be observed
at full QUIESCENT recipient snapshots of the currently
live cover. This is matched on full snapshots and the
all-alternative eligibility rule, NOT on a fixed number
of isolated raw seed reads: one shared tree ancestor can
expose more slots than one independently stored pad.

For R=8 and M=512, FIPS 203 Table 3 gives 1,088 bytes
per ML-KEM-768 ciphertext. Count those capsule bytes plus
the matching data-key rows (each 32 bytes):

    independent setup per route: 8*512*(1088+32) = 4,587,520 B
    one enrollment per recipient: 8*1088+8*512*32 = 139,776 B.

That is 4,447,744 fewer bytes in the precise counted
fields. If encapsulation public keys are transmitted,
their bytes are additional and differ by baseline
setup packaging; not needed for the displayed comparison.
The identical body/tag, context, signatures and routing
overhead are not claimed to disappear. There are still
R*M symmetric pads and graph traversal/retirement state.
The scheme cannot accept arbitrary later independent
senders without already trusted sender-side graph input,
or independently rotate the common payload after a prior
recipient has it. Ordinary HPKE also amortizes KEM setup
across messages; this is a specialized matched comparison
with independently encapsulated per-route enrollment,
NOT dominance over all reused HPKE or puncturable encryption.

Primary context: [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final),
[NIST SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final),
[Cramer and Shoup](https://www.shoup.net/papers/cca2.pdf),
and [RFC 9180 HPKE](https://www.rfc-editor.org/rfc/rfc9180.html).
The particular contribution is the guarded shared-body
exposure criterion and conditional retirement composition;
no primitive, priority, deployment or stronger-than-standard
claim. Replay
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
