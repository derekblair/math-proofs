# Exact erasure-receipt threshold with independent source failures

## What is being certified

A fixed enrolled object is backed by n distinct custody sources.
In the two-source special case BOTH contributions are required:
for example two independent uniform field words X,Y and stable key
X+Y (XOR for binary words). More generally use a monotone access
family with nonempty set of minimal authorized subsets A. Require
an exact ideal-sharing scheme: authorized subsets reconstruct the
key; every unauthorized subset of source contributions has perfect
key privacy. For k-of-n this is the usual ideal threshold model.
A general sharing implementation need not use a single word
per source. The theorem below is about certifying capability loss,
not an efficiency claim for general secret sharing.

Authorized prior direct release of the full object key is excluded
from its later-secrecy claim. An attacker can archive the raw
contributions of up to f unknown distinct sources before certified
retirement. This abstract extraction does not compromise independent
trusted attestation/authentication keys or change honest event
traces. After receipt, the attacker may obtain all contributions
that are still recoverable at noncertified sources, including
ones subsequently restored or brought back online. The logical
attester is trusted only when it has evidence of a permanent loss
of the precise capability in scope. An erased contribution copied
into the earlier archive is still available from that archive.

Receipt inputs and trusted decisions (object ID, enrollment,
source identity, fence/deletion stage, and failure schedule)
contain no secret-dependent info beyond the expressly revealed
source contributions. Receipts are authentic, typed and unique
per claimed source, and cannot use reports about a different
incarnation. Under the RAW version a valid local certificate
irrevocably prevents obtaining this contribution at the source,
including from old recoverable snapshots, source-held ancestors,
derived caches, or pending scratch. Under the OPAQUE API version
it only certifies enforced loss of future usable access inside an
unbypassable local authority; old authenticated blobs remain opaque.
Do not interpret the second claim as the first.

The global receipt may be published by the previous single-CAS
mailbox mechanism (archive SHA-256
ba1070b7e91beb6932967f6aeb15448b193f8425741de173f9dd405b7126a531).
The certifier has no side channel to verify any other source's
irreversible closure. Thus a noncertified source may still have
its share. There is no resharing, supplemental always-hidden
gate, or fresh authorized release to the adversary. This is a
defensive resource and impossibility theorem for a fixed lifecycle,
not a production deletion or encryption implementation.

## Sharp condition for a safe receipt

Let E be the distinct sources whose irreversible closure is
certified by a candidate receipt, and U the unknown pre-retirement
archive, |U|<=f. The largest remaining share set is

    U union ([n] minus E).

The receipt guarantees ideal key privacy for every permitted
archive precisely when

    |A intersection E| >= f+1 for every minimal authorized A.

If the inequality holds, at least one officially blocked member
of each A was not archived, so the largest possible available
set is unauthorized. All smaller sets also are unauthorized,
so by ideal privacy no permitted archive determines or changes
the key distribution. Conversely if a minimal A has at most f
certified members, prescribe the fixed allowed old archive
U=A intersection E. This can be a silent, passive copy, not
changing the honest certificate history. Allow all other members
of A to remain recoverable (permitted without evidence) and to
be observed afterward. The key is then determined by authorized
reconstruction. This is a finite-model necessity statement,
not instructions for an actual cryptanalytic or intrusion workflow.

This can be read as a (f+1)-fold transversal of the minimal
authorized sets. For an arbitrary allowed pre-capture family
U instead of all size-f subsets, the exact test is that no
allowed U contains A intersection E for any minimal A.
If at most g additional sources can be captured afterward,
a given A is coverable exactly when both

    |A intersection E| <= f    and    |A| <= f+g.

The first inequality is essential for the blocked members;
then enough of the other members can be assigned to the unused
old budget and at most g later captures. The bounded-later
criterion speaks about secrecy only. For example if f+g is
already below the minimum access size, it does not certify
that the system actually stopped authorizing ordinary releases
or erased any physical bytes.

The ideal result holds under adaptive raw source choices and
nonsensitive administrative scheduling: for a fixed compatible
transcript its selected sources and observed values are prescribed.
Along that truthful branch the share set is unauthorized, whose
joint marginal law is independent of the key. An adaptive
decision tree conditioned on public coins thus gives the same
weighted transcripts for each key value. The branch selection
must not be allowed unmodeled direct key tests or application
ciphertexts checking the key. For a computational replacement
of ideal isolation, one needs a separate reduction showing
only those source contributions and metadata are recoverably
exposed (e.g. the appropriate prior atomic retirement and
QPRF/AEAD abstractions, with independent keys and correct
domain/nonce syntax). Authenticated policy receipts presume
independent trusted signer keys and a named forgery budget.
ML-KEM may provision transport in another proof; a KEM does
not itself make an erasure certificate true.

## Exact independent-silent-fault boundary

Assume at most t sources can be independently silent indefinitely,
possibly crashed before they perform any effect. Responsive
sources can perform the relevant closure and eventually deliver
authenticated evidence under a fair scheduling and reliable
eventual-delivery assumption. An honest certifier is also
scheduled eventually. No timeout or silence lets the certifier
distinguish a crash that happened before closure from a crash
after closure and before publishing local evidence. Both
possibilities have the same remotely authenticated history.

A safe receipt is guaranteed to complete despite ANY such
t silent sources if and only if, for all minimal authorized A,

    |A| >= f+t+1.

Sufficiency: solicit all attestations, and publish once the
accumulated E meets the exact condition. Eventually it contains
all responsive sources, missing at most t of each A, so the
condition is met. Necessity: if some A is too small, place up
to t silent preclosure faults inside A, sufficient that at most
f of its members can attest. If already |A|<=f then prior capture
alone suffices and no receipt can certify secrecy. Otherwise
the preceding necessity proof applies to any attainable E.
Publishing anyway would incorrectly treat silence as evidence.
Global coordination may change the effect of silence only by
adding a trusted irreversible capability gate, evidence channel,
or an alternative secret-sharing policy; these are different
resources. For stable fail-closed behavior during arbitrary
permanent partitions, refusing to publish is always allowed,
but is not the stated liveness.

For k-of-n with f<k, the exact certificate cardinality is
n-k+f+1, since the smallest intersection of E with a k-set
is max(0,k+|E|-n). Thus tolerate exactly t<=k-f-1 silent
sources on this uniform-failure criterion. In particular:

* 2-of-2, no earlier raw capture: one irreversible certificate
  is enough and one independently silent source can be tolerated.
* 2-of-2, one unknown earlier raw capture: both certificates
  are necessary. Even one independently silent source prevents
  an always-completing safe receipt. With both erased there is
  still an unavailable unarchived contribution.
* 1-of-2, no earlier raw capture: both sources must certify,
  since either contribution would suffice. This is a different
  access policy, not the two-source AND example.

This does not promise ordinary key availability when a needed
source fails before retirement, or guaranteed delivery through
arbitrary unrecoverable storage loss.

## What must be atomic, and when a latest pointer matters

An atomic cross-source erase or an atomic erase-and-publish
operation is unnecessary. Instead use this causal order:

1. Each source irreversibly closes its precise local capability
   before any corresponding signed assertion becomes visible.
   If concurrent old work carries authority, the local proof also
   covers quiescing or otherwise excluding that residual output
   and scratch, in accordance with its claimed RAW or OPAQUE scope.
2. A trusted source may issue its certificate later, including
   after a crash, based on a durable trustworthy witness of
   the already irreversible effect. Reports are idempotent
   and refer to the fixed incarnation. If the witness is not
   actually recoverable after a crash, fail closed until proof
   becomes available; do not infer it from a missing file,
   untrusted clock or an ordinary stale snapshot.
3. A verifier validates the explicit certificates and checks the
   combinatorial criterion. Then it may publish the receipt.
   For exact same-receipt retry/one-shot publication, the
   previous typed authority records the selected receipt
   binding durably (e.g. one CAS with a latest-root anchor).
   Do not confuse creation of a receipt candidate with completed
   availability or with when a recipient eventually reads it.

An irreversible effect followed by a crash may quiet the
source before it could sign. That is no false receipt, even
if it temporarily costs progress. An authenticated assertion
sent BEFORE the effect allows an independent crash to leave
the last required capability alive. A receipt cannot cover
that schedule merely because the action was requested.

If a certified RAW contribution is actually irrecoverable
forever for this fixed incarnation, replay of its genuine typed
certificate remains a true statement. A simple verifier of the
retirement FACT needs no mutable global latest pointer merely
to check that old fact; it can accept different sufficient E
witnesses of the same assertion. If the publication interface
demands an exact first receipt identity and replayed retries,
durable selected-winner evidence is a separate requirement.

If opaque local state can be restored and the source only
logically disables it, a local monotonic trusted fence or
equivalent nonrollback witness is essential to make its
certificate permanent. For example authenticate the exact
current epoch/source state against a trusted latest state,
and fail closed on restoring an older live image. An ordinary
authentic old image and an ordinary authentic disabled image
cannot by themselves decide which one is latest. This achieves
the OPAQUE API property: old bytes cannot reactivate guarded
access through the source. It says nothing about RAW retrieval
of plaintext data, a decryptable old sealed archive or a retained
unfenced copy. Conversely if irreversible RAW loss is already
attested by another trusted mechanism, a latest pointer is not
logically necessary just to rule out return of that secret.
The explicit trust assumptions do the work in both cases;
this theorem cannot manufacture trustworthy erasure evidence
from a source's silence.

## Primary comparison and finite replay

[FADE, Tang et al.](https://www.cs.cuhk.hk/~cslui/PUBLICATION/tdsc12_tech.pdf)
already states the no-prior-capture threshold n-k+1 for storage
deletion. The scoped extension here is the f archived-copy term,
arbitrary authorized sets, silent-before-erase progress, and
the publication versus evidence boundary. [Reardon et al.,
Secure Data Deletion from Persistent Media](https://doi.org/10.1145/2508859.2516699)
covers physical/cryptographic erasure assumptions in a distinct
storage model. [Gray and Lamport](https://arxiv.org/abs/cs/0408036)
covers atomic commitment and failures; no novel atomic commit
or secure deletion primitive is asserted. See [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)
for the distinct KEM standard. No deployment, quantum proof of
a hardware eraser, secrecy from prior key delivery, or
stronger-than-ML-KEM cryptographic claim.

Replay `set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
The checker uses ideal bitsets/dummy states and no live system.
